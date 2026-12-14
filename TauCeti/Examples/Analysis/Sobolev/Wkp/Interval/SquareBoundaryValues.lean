/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Boundary

/-!
# The square `x²` on `(0, 1)`: point evaluation and boundary values

On the unit interval `Ω = (0, 1)` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, realized as
`TauCeti.PDE.intervalDomain 0 1`, the function `u(x) = x²` is the Sobolev class of a polynomial of
degree `2`, so it lies in `W^{2,p}(Ω)` for every `1 ≤ p ≤ ∞`
(`TauCeti.Examples.UnitIntervalSquare.squareClass`). Since `n = 1 < 2 p`, the embedding into
continuous functions on domains star-shaped with respect to a ball applies, and `Ω` is the ball of
radius `1/2` about `1/2`, so it is star-shaped with respect to every point of that ball. This file
checks what that theory returns for `u`.

* **The continuous representative and point evaluation.** The precise representative of `u` is
  `x²` at every point of `Ω`, so the bounded functional `TauCeti.Wkp.evalL` of evaluation at a
  point gives `x²` there; at `x = 1/2` it gives `1/4`.
* **Boundary values.** The continuous extension of that representative to the closure `[0, 1]`
  is `x²` on all of `[0, 1]`, so `u` has boundary values `u(0) = 0` and `u(1) = 1`. Any
  representative of `u` continuous on `[0, 1]` takes these values.
* **A derivative component.** The component of `D¹u` along the direction `v = 3` is `6x` almost
  everywhere; it has a uniformly continuous representative on `Ω`, and every representative
  continuous on `[0, 1]` takes the boundary value `6` at `1`.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.3.4.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti.Examples.UnitIntervalSquare

open Wkp
open PDE (intervalDomain lineEquiv coe_intervalDomain_eq_ball isBounded_intervalDomain)

/-! ### The domain -/

/-- The midpoint `1/2` of the interval. -/
abbrev half : EuclideanSpace ℝ (Fin 1) := lineEquiv (1 / 2)

theorem half_mem_intervalDomain : half ∈ intervalDomain 0 1 := by
  norm_num

/-- `(0, 1)` is star-shaped with respect to every point of the ball of radius `1/2` about `1/2`,
since it is that ball. -/
theorem forall_starConvex_intervalDomain :
    ∀ y ∈ ball half (1 / 2),
      StarConvex ℝ y (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [coe_intervalDomain_eq_ball, zero_add, sub_zero]
  exact fun y hy => (convex_ball _ _).starConvex hy

/-- The closure of `(0, 1)` in `ℝ¹` is the closed ball `[0, 1]` of radius `1/2` about `1/2`. -/
theorem closure_intervalDomain :
    closure (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) = closedBall half (1 / 2) := by
  rw [coe_intervalDomain_eq_ball, zero_add, sub_zero, closure_ball _ (by norm_num)]

/-! ### The Sobolev class of `x²` -/

/-- The polynomial function `x ↦ x²` on `ℝ¹`, of degree at most `2`. -/
def square : polynomialsDegLE (Fin 1) 2 :=
  ⟨fun x => x 0 ^ 2, by
    simpa [Pi.pow_def] using pow_mem_polynomialsDegLE
      ((coordinate_mem_polynomialsDegLE_iff (ι := Fin 1) (m := 1) (i := 0)).2 le_rfl) 2⟩

@[simp]
theorem coe_square : (square : EuclideanSpace ℝ (Fin 1) → ℝ) = fun x => x 0 ^ 2 :=
  (rfl)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- `x²` as an element of `W^{2,p}(0, 1)`. -/
def squareClass : Wkp volume (intervalDomain 0 1) p 2 :=
  polynomialL isBounded_intervalDomain 2 2 square

/-- The value of `x²` in `W^{2,p}(0, 1)` is `x²` almost everywhere. -/
theorem value_squareClass_ae :
    (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1)] fun x => x 0 ^ 2 :=
  value_polynomialL_ae isBounded_intervalDomain 2 2 square

/-- `W^{2,p}(0, 1)` lies above the critical exponent: `n = 1 < 2 p`. -/
theorem card_lt_two_mul :
    (Fintype.card (Fin 1) : ℝ≥0∞) < ((2 : ℕ) : ℝ≥0∞) * p ∨
      (p = 1 ∧ Fintype.card (Fin 1) ≤ 2) := by
  left
  calc ((Fintype.card (Fin 1) : ℕ) : ℝ≥0∞) = 1 := by simp
    _ < 2 * 1 := by norm_num
    _ ≤ ((2 : ℕ) : ℝ≥0∞) * p := by gcongr; exacts [by norm_num, Fact.out]

/-! ### The continuous representative and point evaluation -/

/-- Point evaluation of `x²` in `W^{2,p}(0, 1)` at `x ∈ (0, 1)` is `x²`. -/
theorem evalL_squareClass (x : intervalDomain 0 1) :
    evalL (card_lt_two_mul p) x (squareClass p) = (x : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 := by
  rw [squareClass, evalL_polynomialL, coe_square]

/-- The precise representative of `x²` in `W^{2,p}(0, 1)` is `x²` at every point of `(0, 1)`. -/
theorem preciseRepresentative_squareClass_eqOn :
    EqOn (preciseRepresentative volume (value 2 (squareClass p))) (fun x => x 0 ^ 2)
      (intervalDomain 0 1) :=
  fun x hx => by
    rw [← evalL_apply (card_lt_two_mul p) ⟨x, hx⟩]
    exact evalL_squareClass p ⟨x, hx⟩

/-- Point evaluation of `x²` in `W^{2,p}(0, 1)` at `1/2` is `1/4`. -/
theorem evalL_squareClass_half :
    evalL (card_lt_two_mul p) ⟨half, half_mem_intervalDomain⟩ (squareClass p) = 1 / 4 := by
  rw [evalL_squareClass]
  norm_num

/-! ### Boundary values -/

theorem zero_mem_closure_intervalDomain :
    0 ∈ closure (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [closure_intervalDomain, mem_closedBall, dist_zero_left, LinearIsometryEquiv.norm_map]
  norm_num

theorem single_one_mem_closure_intervalDomain :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      closure (intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [closure_intervalDomain, mem_closedBall, ← PDE.lineEquiv_ofLp_zero (EuclideanSpace.single _ _),
    LinearIsometryEquiv.dist_map, Real.dist_eq]
  norm_num

/-- A function continuous on `[0, 1]` that agrees almost everywhere on `(0, 1)` with a continuous
function `f` agrees with `f` on all of `[0, 1]`. -/
theorem eqOn_closure_of_ae_eq {f g : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : Continuous f)
    (hg : ContinuousOn g (closure (intervalDomain 0 1)))
    (hgf : g =ᵐ[volume.restrict (intervalDomain 0 1)] f) :
    EqOn g f (closure (intervalDomain 0 1)) :=
  (Measure.eqOn_open_of_ae_eq hgf (intervalDomain 0 1).isOpen (hg.mono subset_closure)
    hf.continuousOn).of_subset_closure hg hf.continuousOn subset_closure subset_rfl

/-- A representative of `x²` in `W^{2,p}(0, 1)` that is continuous on `[0, 1]` is `x²` on all of
`[0, 1]`. -/
theorem eqOn_closure_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure (intervalDomain 0 1)))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1)] g) :
    EqOn g (fun x => x 0 ^ 2) (closure (intervalDomain 0 1)) :=
  eqOn_closure_of_ae_eq (by fun_prop) hg (hgu.symm.trans (value_squareClass_ae p))

/-- The continuous representative of `x²` in `W^{2,p}(0, 1)` extends continuously to `[0, 1]`,
and the extension is `x²` on `[0, 1]`. -/
theorem exists_continuousOn_closure_eqOn_preciseRepresentative_squareClass :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn g (closure (intervalDomain 0 1)) ∧
      EqOn g (preciseRepresentative volume (value 2 (squareClass p))) (intervalDomain 0 1) ∧
      EqOn g (fun x => x 0 ^ 2) (closure (intervalDomain 0 1)) := by
  obtain ⟨g, hg, hgu⟩ := exists_continuousOn_closure_eqOn_preciseRepresentative
    isBounded_intervalDomain (by norm_num) forall_starConvex_intervalDomain (card_lt_two_mul p)
    (squareClass p)
  refine ⟨g, hg, hgu, eqOn_closure_of_continuousOn p hg ?_⟩
  filter_upwards [ae_eq_preciseRepresentative 2 (squareClass p),
    ae_restrict_mem (intervalDomain 0 1).isOpen.measurableSet] with x hx hxΩ
  rw [hx, hgu hxΩ]

/-- The boundary value of `x²` in `W^{2,p}(0, 1)` at `0` is `0`. -/
theorem apply_zero_eq_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure (intervalDomain 0 1)))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1)] g) :
    g 0 = 0 := by
  rw [eqOn_closure_of_continuousOn p hg hgu zero_mem_closure_intervalDomain]
  simp

/-- The boundary value of `x²` in `W^{2,p}(0, 1)` at `1` is `1`. -/
theorem apply_single_one_eq_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure (intervalDomain 0 1)))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (intervalDomain 0 1)] g) :
    g (EuclideanSpace.single 0 1) = 1 := by
  rw [eqOn_closure_of_continuousOn p hg hgu single_one_mem_closure_intervalDomain]
  simp

/-! ### A derivative component -/

/-- The direction `3` in `ℝ¹`. -/
abbrev three : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3

/-- The component of the weak gradient of `x²` along the direction `3` is `6x` almost
everywhere on `(0, 1)`. -/
theorem evalTupleL_iteratedGradient_squareClass_ae :
    (fun x => IteratedGradient.evalTupleL 0 ![three]
      (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
      =ᵐ[volume.restrict (intervalDomain 0 1)] fun x => 6 * x 0 := by
  rw [squareClass, toOrderL_polynomialL]
  filter_upwards [iteratedGradient_polynomialL_ae (p := p) isBounded_intervalDomain 0 2 square]
    with x hx
  rw [hx, IteratedGradient.evalTupleL_zero, iteratedGradientChain_zero, Matrix.cons_val_zero,
    innerSL_apply_apply, real_inner_comm, inner_gradient_left, coe_square]
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.pow 2
  rw [hl.fderiv, smul_apply, smul_eq_mul, congrFun (EuclideanSpace.coe_proj ℝ) three]
  simp only [three, PiLp.ofLp_single, Pi.single_eq_same]
  ring

/-- `W^{1,p}(0, 1)` lies above the critical exponent: `n = 1 < p`, or `p = 1` and `n ≤ 1`. -/
theorem card_lt_one_mul :
    (Fintype.card (Fin 1) : ℝ≥0∞) < ((1 : ℕ) : ℝ≥0∞) * p ∨
      (p = 1 ∧ Fintype.card (Fin 1) ≤ 1) := by
  rcases eq_or_ne p 1 with rfl | hp
  · exact Or.inr ⟨rfl, by simp⟩
  · left
    simpa using lt_of_le_of_ne (Fact.out : 1 ≤ p) hp.symm

/-- The component of the weak gradient of `x²` along `3` has a representative uniformly
continuous on `(0, 1)`, and it is `6x` there. -/
theorem exists_uniformContinuousOn_evalTupleL_iteratedGradient_squareClass :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, UniformContinuousOn g (intervalDomain 0 1) ∧
      (fun x => IteratedGradient.evalTupleL 0 ![three]
        (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
        =ᵐ[volume.restrict (intervalDomain 0 1)] g ∧
      EqOn g (fun x => 6 * x 0) (intervalDomain 0 1) := by
  obtain ⟨g, hg, hgu⟩ := exists_uniformContinuousOn_ae_eq_evalTupleL_iteratedGradient
    isBounded_intervalDomain (by norm_num) forall_starConvex_intervalDomain (card_lt_one_mul p)
    ![three] (squareClass p)
  have hrev : ![three] ∘ Fin.rev = ![three] := funext fun i => by fin_cases i; rfl
  rw [hrev] at hgu
  exact ⟨g, hg, hgu, Measure.eqOn_open_of_ae_eq
    (hgu.symm.trans (evalTupleL_iteratedGradient_squareClass_ae p)) (intervalDomain 0 1).isOpen
    hg.continuousOn (by fun_prop)⟩

/-- The component of the weak gradient of `x²` along `3` has boundary value `6` at `1`: every
representative of it continuous on `[0, 1]` takes the value `6` there. -/
theorem apply_single_one_eq_of_continuousOn_evalTupleL {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure (intervalDomain 0 1)))
    (hgu : (fun x => IteratedGradient.evalTupleL 0 ![three]
        (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
        =ᵐ[volume.restrict (intervalDomain 0 1)] g) :
    g (EuclideanSpace.single 0 1) = 6 := by
  rw [eqOn_closure_of_ae_eq (by fun_prop) hg
    (hgu.symm.trans (evalTupleL_iteratedGradient_squareClass_ae p))
    single_one_mem_closure_intervalDomain]
  simp

end TauCeti.Examples.UnitIntervalSquare
