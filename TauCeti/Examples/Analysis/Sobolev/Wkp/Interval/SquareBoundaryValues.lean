/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Boundary

/-!
# The square `x²` on `(0, 1)`: point evaluation and boundary values

On the unit interval `Ω = (0, 1)` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the function `u(x) = x²` is
the Sobolev class of a polynomial of degree `2`, so it lies in `W^{2,p}(Ω)` for every
`1 ≤ p ≤ ∞` (`TauCeti.Examples.UnitIntervalSquare.squareClass`). Since `n = 1 < 2 p`, the
embedding into continuous functions on domains star-shaped with respect to a ball applies, and
`Ω` is star-shaped with respect to every point of the ball of radius `1/2` about `1/2`. This file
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

/-! ### The domain -/

/-- The unit interval `(0, 1)`, as an open subset of `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
def interval : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨(fun x => x 0) ⁻¹' Ioo 0 1, isOpen_Ioo.preimage (by fun_prop)⟩

@[simp]
theorem mem_interval {x : EuclideanSpace ℝ (Fin 1)} : x ∈ interval ↔ x 0 ∈ Ioo 0 1 :=
  Iff.rfl

/-- The closure of `(0, 1)` in `ℝ¹` is `[0, 1]`. -/
theorem closure_interval :
    closure (interval : Set (EuclideanSpace ℝ (Fin 1))) = (fun x => x 0) ⁻¹' Icc 0 1 := by
  rw [← closure_Ioo zero_ne_one]
  exact ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.preimage_closure _).symm

theorem isBounded_interval : Bornology.IsBounded (interval : Set (EuclideanSpace ℝ (Fin 1))) :=
  let e := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  ((e.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).lipschitzWith.isBounded_image
    (isBounded_Ioo 0 1)).subset fun x (hx : x 0 ∈ Ioo 0 1) => ⟨x 0, hx, e.symm_apply_apply x⟩

/-- The midpoint `1/2` of the interval. -/
abbrev half : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)

theorem half_mem_interval : half ∈ interval := by
  norm_num

/-- `(0, 1)` is star-shaped with respect to every point of the ball of radius `1/2` about `1/2`,
since it is convex and contains that ball. -/
theorem forall_starConvex_interval :
    ∀ y ∈ ball half (1 / 2), StarConvex ℝ y (interval : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hconv : Convex ℝ (interval : Set (EuclideanSpace ℝ (Fin 1))) :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  intro y hy
  refine hconv.starConvex ?_
  have h := (PiLp.norm_apply_le (y - half) 0).trans_lt (mem_ball_iff_norm.1 hy)
  simp only [PiLp.sub_apply, half, PiLp.ofLp_single, Pi.single_eq_same, Real.norm_eq_abs,
    abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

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
def squareClass : Wkp volume interval p 2 :=
  polynomialL isBounded_interval 2 2 square

/-- The value of `x²` in `W^{2,p}(0, 1)` is `x²` almost everywhere. -/
theorem value_squareClass_ae :
    (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict interval]
      fun x => x 0 ^ 2 :=
  value_polynomialL_ae isBounded_interval 2 2 square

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
theorem evalL_squareClass (x : interval) :
    evalL (card_lt_two_mul p) x (squareClass p) = (x : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 := by
  rw [squareClass, evalL_polynomialL, coe_square]

/-- The precise representative of `x²` in `W^{2,p}(0, 1)` is `x²` at every point of `(0, 1)`. -/
theorem preciseRepresentative_squareClass_eqOn :
    EqOn (preciseRepresentative volume (value 2 (squareClass p))) (fun x => x 0 ^ 2) interval :=
  fun x hx => by
    rw [← evalL_apply (card_lt_two_mul p) ⟨x, hx⟩]
    exact evalL_squareClass p ⟨x, hx⟩

/-- Point evaluation of `x²` in `W^{2,p}(0, 1)` at `1/2` is `1/4`. -/
theorem evalL_squareClass_half :
    evalL (card_lt_two_mul p) ⟨half, half_mem_interval⟩ (squareClass p) = 1 / 4 := by
  rw [evalL_squareClass]
  norm_num

/-! ### Boundary values -/

theorem zero_mem_closure_interval : 0 ∈ closure (interval : Set (EuclideanSpace ℝ (Fin 1))) := by
  simp [closure_interval]

theorem single_one_mem_closure_interval :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      closure (interval : Set (EuclideanSpace ℝ (Fin 1))) := by
  simp [closure_interval]

/-- A representative of `x²` in `W^{2,p}(0, 1)` that is continuous on `[0, 1]` is `x²` on all of
`[0, 1]`. -/
theorem eqOn_closure_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure interval))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict interval] g) :
    EqOn g (fun x => x 0 ^ 2) (closure interval) :=
  (Measure.eqOn_open_of_ae_eq (hgu.symm.trans (value_squareClass_ae p)) interval.isOpen
    (hg.mono subset_closure) (by fun_prop)).of_subset_closure hg (by fun_prop) subset_closure
    subset_rfl

/-- The continuous representative of `x²` in `W^{2,p}(0, 1)` extends continuously to `[0, 1]`,
and the extension is `x²` on `[0, 1]`. -/
theorem exists_continuousOn_closure_eqOn_preciseRepresentative_squareClass :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn g (closure interval) ∧
      EqOn g (preciseRepresentative volume (value 2 (squareClass p))) interval ∧
      EqOn g (fun x => x 0 ^ 2) (closure interval) := by
  obtain ⟨g, hg, hgu⟩ := exists_continuousOn_closure_eqOn_preciseRepresentative
    isBounded_interval (by norm_num) forall_starConvex_interval (card_lt_two_mul p) (squareClass p)
  refine ⟨g, hg, hgu, eqOn_closure_of_continuousOn p hg ?_⟩
  filter_upwards [ae_eq_preciseRepresentative 2 (squareClass p),
    ae_restrict_mem interval.isOpen.measurableSet] with x hx hxΩ
  rw [hx, hgu hxΩ]

/-- The boundary value of `x²` in `W^{2,p}(0, 1)` at `0` is `0`. -/
theorem apply_zero_eq_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure interval))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict interval] g) :
    g 0 = 0 := by
  rw [eqOn_closure_of_continuousOn p hg hgu zero_mem_closure_interval]
  simp

/-- The boundary value of `x²` in `W^{2,p}(0, 1)` at `1` is `1`. -/
theorem apply_single_one_eq_of_continuousOn {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure interval))
    (hgu : (value 2 (squareClass p) : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict interval] g) :
    g (EuclideanSpace.single 0 1) = 1 := by
  rw [eqOn_closure_of_continuousOn p hg hgu single_one_mem_closure_interval]
  simp

/-! ### A derivative component -/

/-- The direction `3` in `ℝ¹`. -/
abbrev three : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3

/-- The component of the weak gradient of `x²` along the direction `3` is `6x` almost
everywhere on `(0, 1)`. -/
theorem evalTupleL_iteratedGradient_squareClass_ae :
    (fun x => IteratedGradient.evalTupleL 0 ![three]
      (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
      =ᵐ[volume.restrict interval] fun x => 6 * x 0 := by
  rw [squareClass, toOrderL_polynomialL]
  filter_upwards [iteratedGradient_polynomialL_ae (p := p) isBounded_interval 0 2 square] with x hx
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
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, UniformContinuousOn g interval ∧
      (fun x => IteratedGradient.evalTupleL 0 ![three]
        (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
        =ᵐ[volume.restrict interval] g ∧
      EqOn g (fun x => 6 * x 0) interval := by
  obtain ⟨g, hg, hgu⟩ := exists_uniformContinuousOn_ae_eq_evalTupleL_iteratedGradient
    isBounded_interval (by norm_num) forall_starConvex_interval (card_lt_one_mul p) ![three]
    (squareClass p)
  have hrev : ![three] ∘ Fin.rev = ![three] := funext fun i => by fin_cases i; rfl
  rw [hrev] at hgu
  exact ⟨g, hg, hgu, Measure.eqOn_open_of_ae_eq
    (hgu.symm.trans (evalTupleL_iteratedGradient_squareClass_ae p)) interval.isOpen
    hg.continuousOn (by fun_prop)⟩

/-- The component of the weak gradient of `x²` along `3` has boundary value `6` at `1`: every
representative of it continuous on `[0, 1]` takes the value `6` there. -/
theorem apply_single_one_eq_of_continuousOn_evalTupleL {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ContinuousOn g (closure interval))
    (hgu : (fun x => IteratedGradient.evalTupleL 0 ![three]
        (iteratedGradient 0 (toOrderL (Nat.le_add_left 1 1) (squareClass p)) x))
        =ᵐ[volume.restrict interval] g) :
    g (EuclideanSpace.single 0 1) = 6 := by
  have h : EqOn g (fun x => 6 * x 0) (closure interval) :=
    (Measure.eqOn_open_of_ae_eq (hgu.symm.trans (evalTupleL_iteratedGradient_squareClass_ae p))
      interval.isOpen (hg.mono subset_closure) (by fun_prop)).of_subset_closure hg (by fun_prop)
      subset_closure subset_rfl
  rw [h single_one_mem_closure_interval]
  simp

end TauCeti.Examples.UnitIntervalSquare
