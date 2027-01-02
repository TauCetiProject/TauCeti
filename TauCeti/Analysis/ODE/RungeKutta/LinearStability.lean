/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Function
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Complex.Inner
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Complex.HalfPlane.Unbounded
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Stability regions, A-stability and L-stability of Runge–Kutta methods

Applied to the linear test equation `y' = λ y` with step `h`, a Runge–Kutta method multiplies the
current value by its stability function `R (h λ)` (`TauCeti.ButcherTableau.stabilityFunction`),
as long as the stage equations are nonsingular, `det (1 - h λ A) ≠ 0`. The
**stability region** of a tableau is the set of `z : ℂ` with `det (1 - z A) ≠ 0` and `‖R z‖ ≤ 1`:
for `h λ` in it the numerical solution of the test equation stays bounded by its initial value,
and for a constant step `h` with `‖R (h λ)‖ > 1` it grows geometrically from any nonzero initial
value. The condition on the determinant excludes the points where the stage equations of the test
equation are singular, at which `R` takes the junk value `1`.

A tableau is **A-stable** if its stability region contains the closed left half-plane, that is, if
for every test equation whose exact flow does not amplify solutions, and whatever the step, the
stage equations are nonsingular and the method does not amplify the solution. It is
**L-stable** if moreover `‖R z‖ → 0` as `z → ∞`, so that very stiff components are damped out in a
single step.

The stability region of an explicit method is bounded, and the method is not A-stable, unless its
stability function, a polynomial, is constant; for a consistent method it is not.

This file proves these facts, and computes the stability regions of the
explicit Euler, implicit Euler, implicit midpoint and trapezoidal methods: the closed disc of
radius `1` about `-1`, the exterior of the open disc of radius `1` about `1`, and, for the last
two, the closed left half-plane. The implicit Euler method is L-stable; the implicit midpoint and
trapezoidal methods are A-stable but not L-stable, since their common stability function, equal
to `(1 + z/2) / (1 - z/2)` for `z ≠ 2`, tends to `-1` at infinity.

## Main declarations

* `TauCeti.ButcherTableau.stabilityRegion`: the stability region.
* `TauCeti.ButcherTableau.isAStable_of_isAlgebraicallyStable_of_simplifyingD` gives A-stability
  for algebraically stable tableaux with distinct nodes, nonzero weights and `D(s - 1)`.
* `TauCeti.ButcherTableau.IsAStable`, `TauCeti.ButcherTableau.IsLStable`: A-stability and
  L-stability.

## Main results

* `TauCeti.ButcherTableau.norm_oneStepSeq_increment_smul_le`: if every `h m λ` lies in the
  stability region, then `‖Y n‖ ≤ ‖Y 0‖`.
* `TauCeti.ButcherTableau.tendsto_norm_oneStepSeq_increment_smul_atTop`: with a constant step
  `h` and `‖R (h λ)‖ > 1`, the numerical solution from `Y 0 ≠ 0` is unbounded.
* `TauCeti.ButcherTableau.isBounded_stabilityRegion_iff_of_isExplicit`,
  `TauCeti.ButcherTableau.isAStable_iff_of_isExplicit`: the stability region of an explicit tableau
  is bounded unless `bᵀ A ^ m 𝟙 = 0` for every `m`, and only then is the tableau A-stable.
* `TauCeti.ButcherTableau.isBounded_stabilityRegion_of_isExplicit`,
  `TauCeti.ButcherTableau.not_isAStable_of_isExplicit`: an explicit method with `∑ i, b i ≠ 0`, for
  instance a consistent one, has a bounded stability region and is not A-stable.
* `TauCeti.stabilityRegion_explicitEuler`: the explicit Euler region is the closed disc
  `‖z + 1‖ ≤ 1`.
* `TauCeti.stabilityFunction_implicitEuler`, `TauCeti.stabilityRegion_implicitEuler`,
  `TauCeti.implicitEuler_isLStable`: the implicit Euler method has `R z = (1 - z)⁻¹` for `z ≠ 1`,
  region `1 ≤ ‖z - 1‖`, and is L-stable.
* `TauCeti.stabilityFunction_implicitMidpoint`, `TauCeti.stabilityRegion_implicitMidpoint`,
  `TauCeti.implicitMidpoint_isAStable`, `TauCeti.implicitMidpoint_not_isLStable`: the implicit
  midpoint method has `R z = (1 + z/2) / (1 - z/2)` for `z ≠ 2` and region `z.re ≤ 0`; it is
  A-stable and not L-stable.
* `TauCeti.stabilityFunction_trapezoid`, `TauCeti.stabilityRegion_trapezoid`,
  `TauCeti.trapezoid_isAStable`, `TauCeti.trapezoid_not_isLStable`: the trapezoidal rule has the
  stability function and the region of the implicit midpoint method.

## References

* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Definitions 2.5,
  3.3 and 3.5 and Sections 2.4, 3.3 and 3.4.
* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007, section Stability.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Sections IV.2 and IV.3.
-/

public section

open Finset Filter Matrix Topology

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **stability region** of a tableau: the `z : ℂ` at which `1 - z A` is invertible and the
stability function satisfies `‖R z‖ ≤ 1`. -/
def stabilityRegion : Set ℂ :=
  {z | (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 ∧ ‖T.stabilityFunction z‖ ≤ 1}

/-- A tableau is **A-stable** if its stability region contains the closed left half-plane. -/
def IsAStable : Prop := {z : ℂ | z.re ≤ 0} ⊆ T.stabilityRegion

/-- A tableau is **L-stable** if it is A-stable and `‖R z‖ → 0` as `z → ∞`. -/
def IsLStable : Prop :=
  T.IsAStable ∧ Tendsto (fun z ↦ ‖T.stabilityFunction z‖) (cocompact ℂ) (𝓝 0)

variable {T}

@[simp]
theorem mem_stabilityRegion_iff {z : ℂ} :
    z ∈ T.stabilityRegion ↔
      (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 ∧ ‖T.stabilityFunction z‖ ≤ 1 :=
  Iff.rfl

theorem isAStable_iff : T.IsAStable ↔ ∀ z : ℂ, z.re ≤ 0 → z ∈ T.stabilityRegion :=
  Iff.rfl

theorem isLStable_iff :
    T.IsLStable ↔
      T.IsAStable ∧ Tendsto (fun z ↦ ‖T.stabilityFunction z‖) (cocompact ℂ) (𝓝 0) :=
  Iff.rfl

theorem IsLStable.isAStable (hT : T.IsLStable) : T.IsAStable :=
  hT.1

theorem IsLStable.tendsto_norm_stabilityFunction (hT : T.IsLStable) :
    Tendsto (fun z ↦ ‖T.stabilityFunction z‖) (cocompact ℂ) (𝓝 0) :=
  hT.2

/-- A tableau whose stability function tends to a nonzero limit at infinity is not L-stable. -/
theorem not_isLStable_of_tendsto {w : ℂ} (hw : w ≠ 0)
    (hR : Tendsto T.stabilityFunction (cocompact ℂ) (𝓝 w)) : ¬T.IsLStable := fun hT ↦
  norm_ne_zero_iff.mpr hw (tendsto_nhds_unique hR.norm hT.tendsto_norm_stabilityFunction)

variable (T) in
/-- The origin lies in every stability region: `R 0 = 1`. -/
theorem zero_mem_stabilityRegion : (0 : ℂ) ∈ T.stabilityRegion := by
  simp

/-- For an explicit tableau `det (1 - z A) = 1`, so the stability region is the set where
`‖R z‖ ≤ 1`. -/
theorem mem_stabilityRegion_iff_of_isExplicit (hT : T.IsExplicit) {z : ℂ} :
    z ∈ T.stabilityRegion ↔ ‖T.stabilityFunction z‖ ≤ 1 := by
  simp [mem_stabilityRegion_iff, det_one_sub_smul_eq_one_of_isExplicit hT]

/-- The stability region of an A-stable tableau is unbounded, since it contains a half-plane. -/
theorem IsAStable.not_isBounded_stabilityRegion (hT : T.IsAStable) :
    ¬Bornology.IsBounded T.stabilityRegion := fun h ↦ by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
  obtain ⟨z, hz, hCz⟩ := exists_re_lt_and_lt_norm 0 C
  exact hCz.not_ge (hC z (isAStable_iff.mp hT z hz.le))

/-- The homogeneous stage equation has trivial kernel in the closed left half-plane. -/
private theorem eq_zero_of_forall_eq_mul_sum (hT : T.IsAlgebraicallyStable)
    (hc : Function.Injective T.c) (hb : ∀ i, T.b i ≠ 0) (hD : T.SimplifyingD (s - 1))
    {z : ℂ} (hz : z.re ≤ 0) {v : Fin s → ℂ} (hv : ∀ i, v i = z * ∑ j, (T.A i j : ℂ) * v j) :
    v = 0 := by
  by_contra hv0
  -- the energy estimate for the slopes `v` and the initial value `0`
  have h0 : ∑ i, (T.b i : ℂ) * v i = 0 := by
    have h := norm_add_weighted_sum_le_of_isAlgebraicallyStable
      hT (d := (0 : ℂ)) (v := v)
      zero_le_one fun i ↦ by
        simp only [zero_add, one_smul, Complex.real_smul]
        rw [hv i, Complex.real_inner_mul_self_left]
        exact mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _)
    simpa using h
  -- `D(s - 1)` determines each weighted moment of `v` from the previous one
  have hmom (q : ℕ) (hq : q ≤ s - 1) : ∑ i, (T.b i : ℂ) * T.c i ^ q * v i = 0 := by
    induction q with
    | zero => simpa using h0
    | succ q ih =>
      have hDq (j : Fin s) : ∑ i, (T.b i : ℂ) * T.c i ^ q * T.A i j =
          T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) := mod_cast simplifyingD_iff.mp hD q hq j
      have h : ∑ i, (T.b i : ℂ) * T.c i ^ q * v i =
          z / (q + 1) * (∑ i, (T.b i : ℂ) * v i - ∑ i, (T.b i : ℂ) * T.c i ^ (q + 1) * v i) := by
        calc ∑ i, (T.b i : ℂ) * T.c i ^ q * v i
            = z * ∑ i, ∑ j, (T.b i : ℂ) * T.c i ^ q * T.A i j * v j := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              conv_lhs => rw [hv i]
              simp only [mul_sum]
              exact sum_congr rfl fun j _ ↦ by ring
          _ = z * ∑ j, T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) * v j := by
              rw [sum_comm]
              simp only [← sum_mul, hDq]
          _ = _ := by
              rw [← sum_sub_distrib, mul_sum, mul_sum]
              exact sum_congr rfl fun j _ ↦ by ring
      rw [ih (by omega), h0, zero_sub, mul_neg, zero_eq_neg, mul_eq_zero] at h
      refine h.resolve_left (div_ne_zero (fun hz0 ↦ hv0 ?_) (Nat.cast_add_one_ne_zero q))
      exact funext fun i ↦ by simpa [hz0] using hv i
  have hbv : (fun i ↦ (T.b i : ℂ) * v i) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (Complex.ofReal_injective.comp hc) fun q ↦ by
        rw [← hmom q (by omega)]
        exact sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply]; ring
  refine hv0 (funext fun i ↦ ?_)
  exact (mul_eq_zero.1 (congrFun hbv i)).resolve_left
    (Complex.ofReal_ne_zero.2 (hb i))

/-- An algebraically stable tableau with distinct nodes, nonzero weights and `D(s - 1)`
is A-stable. -/
theorem isAStable_of_isAlgebraicallyStable_of_simplifyingD (hT : T.IsAlgebraicallyStable)
    (hc : Function.Injective T.c) (hb : ∀ i, T.b i ≠ 0) (hD : T.SimplifyingD (s - 1)) :
    T.IsAStable := by
  refine isAStable_iff.2 fun z hz ↦ ?_
  have hdet : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
    refine hv0 (eq_zero_of_forall_eq_mul_sum hT hc hb hD hz fun i ↦ ?_)
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hv
    simpa [mulVec, dotProduct] using congrFun hv i
  refine mem_stabilityRegion_iff.2 ⟨hdet, ?_⟩
  rw [← anStabilityFunction_const]
  refine isANStable_iff.1 (isANStable_of_isAlgebraicallyStable hT) _ (fun _ ↦ hz)
    (fun _ _ _ ↦ rfl) ?_
  rwa [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

/-! ### Explicit methods -/

section Explicit

variable (hT : T.IsExplicit)
include hT

/-- If `bᵀ A ^ m 𝟙 ≠ 0` for some `m`, the stability function of an explicit tableau, which is a
polynomial, satisfies `‖R z‖ → ∞` as `z → ∞`. -/
theorem tendsto_norm_stabilityFunction_atTop_of_isExplicit {m : ℕ}
    (hm : T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0) :
    Tendsto (fun z ↦ ‖T.stabilityFunction z‖) (cocompact ℂ) atTop := by
  have hms : m < s := lt_of_not_ge fun h ↦ hm <| by
    simp [pow_eq_zero_of_le h hT.pow_eq_zero]
  -- `R` is the value of a polynomial whose coefficient at `X ^ (m + 1)` is `bᵀ A ^ m 𝟙`.
  let c (k : ℕ) : ℂ := ((T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) : ℝ) : ℂ)
  let P : Polynomial ℂ := 1 + ∑ k ∈ range s, Polynomial.C (c k) * Polynomial.X ^ (k + 1)
  have hP (z : ℂ) : T.stabilityFunction z = P.eval z := by
    simp [stabilityFunction_eq_of_isExplicit hT, P, c, Polynomial.eval_finsetSum]
  have hcoeff : P.coeff (m + 1) = c m := by
    simp [P, Polynomial.coeff_one, Polynomial.coeff_X_pow, hms]
  have hdeg : 0 < P.degree := lt_of_lt_of_le (by exact_mod_cast m.succ_pos)
    (Polynomial.le_degree_of_ne_zero (n := m + 1)
      (by rw [hcoeff]; exact Complex.ofReal_ne_zero.mpr hm))
  simpa only [hP] using P.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop

/-- The stability region of an explicit tableau with `bᵀ A ^ m 𝟙 = 0` for every `m` is all of
`ℂ`. -/
theorem stabilityRegion_eq_univ_of_isExplicit
    (h : ∀ m, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) = 0) : T.stabilityRegion = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ by
    simp [mem_stabilityRegion_iff_of_isExplicit hT, stabilityFunction_eq_of_isExplicit hT, h]

/-- **Bounded stability regions.** The stability region of an explicit tableau is bounded if and
only if `bᵀ A ^ m 𝟙 ≠ 0` for some `m`, that is, if its stability function is not constant. -/
theorem isBounded_stabilityRegion_iff_of_isExplicit :
    Bornology.IsBounded T.stabilityRegion ↔ ∃ m, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_contra! h0
    rw [stabilityRegion_eq_univ_of_isExplicit hT h0] at h
    exact NormedSpace.unbounded_univ ℂ ℂ h
  · have h := (tendsto_norm_stabilityFunction_atTop_of_isExplicit hT hm).eventually_gt_atTop 1
    rw [← Metric.cobounded_eq_cocompact] at h
    refine Bornology.isBounded_def.mpr (h.mono fun z hz hz' ↦ ?_)
    exact hz.not_ge ((mem_stabilityRegion_iff_of_isExplicit hT).mp hz')

/-- **The stability region of an explicit method is bounded** if `∑ i, b i ≠ 0`, in particular if
the method is consistent, `∑ i, b i = 1`. -/
theorem isBounded_stabilityRegion_of_isExplicit (hb : ∑ i, T.b i ≠ 0) :
    Bornology.IsBounded T.stabilityRegion :=
  (isBounded_stabilityRegion_iff_of_isExplicit hT).mpr ⟨0, by simpa [dotProduct] using hb⟩

/-- An explicit tableau is A-stable only in the degenerate case `bᵀ A ^ m 𝟙 = 0` for every `m`, in
which its stability function is the constant `1`. -/
theorem isAStable_iff_of_isExplicit :
    T.IsAStable ↔ ∀ m, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [isAStable_iff, stabilityRegion_eq_univ_of_isExplicit hT h]⟩
  by_contra! hm
  exact h.not_isBounded_stabilityRegion ((isBounded_stabilityRegion_iff_of_isExplicit hT).mpr hm)

/-- **An explicit method is not A-stable** if `∑ i, b i ≠ 0`, in particular if it is consistent,
`∑ i, b i = 1`. -/
theorem not_isAStable_of_isExplicit (hb : ∑ i, T.b i ≠ 0) : ¬T.IsAStable := fun h ↦
  hb (by simpa [dotProduct] using (isAStable_iff_of_isExplicit hT).mp h 0)

end Explicit

/-! ### The test equation -/

section TestEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {lam : ℂ} {t₀ : ℝ} {y₀ : E}

/-- **Bounded numerical solutions.** If `h m λ` lies in the stability region for every `m < n`,
the `n`-th value of the numerical solution of `y' = λ y` is at most the initial value in norm. -/
theorem norm_oneStepSeq_increment_smul_le {h : ℕ → ℝ} {n : ℕ}
    (hz : ∀ m < n, (h m : ℂ) * lam ∈ T.stabilityRegion) :
    ‖oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ h y₀ n‖ ≤ ‖y₀‖ := by
  rw [oneStepSeq_increment_smul_eq_prod_smul fun m hm ↦ (hz m hm).1, norm_smul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ (hz m (mem_range.mp hm)).2)

/-- **Unbounded numerical solutions.** With a constant step `h` and `‖R (h λ)‖ > 1`, the
numerical solution of `y' = λ y` from a nonzero initial value tends to infinity in norm. The
stage equations are then nonsingular, `det (1 - h λ A) ≠ 0`, since otherwise `R (h λ) = 1`. -/
theorem tendsto_norm_oneStepSeq_increment_smul_atTop {h : ℝ}
    (hR : 1 < ‖T.stabilityFunction (h * lam)‖) (hy₀ : y₀ ≠ 0) :
    Tendsto (fun n ↦ ‖oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ (fun _ ↦ h) y₀ n‖)
      atTop atTop := by
  have hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0 := fun hdet ↦ by
    simp [stabilityFunction_of_det_eq_zero _ hdet] at hR
  simp_rw [oneStepSeq_increment_smul_const_eq_pow_smul hdet, norm_smul, norm_pow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hR).atTop_mul_const (norm_pos_iff.mpr hy₀)

end TestEquation

end ButcherTableau

open ButcherTableau

/-! ### The explicit Euler method -/

/-- The stability region of the explicit Euler method is the closed disc of radius `1` about
`-1`. -/
theorem stabilityRegion_explicitEuler :
    explicitEuler.stabilityRegion = Metric.closedBall (-1 : ℂ) 1 := by
  ext z
  rw [mem_stabilityRegion_iff_of_isExplicit explicitEuler_isExplicit,
    stabilityFunction_explicitEuler, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
    add_comm]

/-! ### The implicit Euler method -/

/-- For the implicit Euler tableau, `det (1 - z A) = 1 - z`. -/
theorem det_one_sub_smul_implicitEuler (z : ℂ) :
    (1 - z • implicitEuler.A.map ((↑) : ℝ → ℂ)).det = 1 - z := by
  simp [det_unique]

/-- The implicit Euler method has stability function `R z = (1 - z)⁻¹` for `z ≠ 1`. -/
theorem stabilityFunction_implicitEuler {z : ℂ} (hz : z ≠ 1) :
    implicitEuler.stabilityFunction z = (1 - z)⁻¹ := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [stabilityFunction_of_stages_one]
  simp only [implicitEuler_A, implicitEuler_b, of_apply, cons_val', cons_val_fin_one,
    Complex.ofReal_one, mul_one]
  field_simp
  ring

/-- At `z = 1`, where `det (1 - z A) = 0`, the implicit Euler method has the junk value
`R 1 = 1`. -/
@[simp]
theorem stabilityFunction_implicitEuler_one : implicitEuler.stabilityFunction 1 = 1 :=
  stabilityFunction_of_det_eq_zero _ (by rw [det_one_sub_smul_implicitEuler, sub_self])

/-- The stability region of the implicit Euler method is the exterior `1 ≤ ‖z - 1‖` of the open
disc of radius `1` about `1`. -/
theorem stabilityRegion_implicitEuler :
    implicitEuler.stabilityRegion = {z : ℂ | 1 ≤ ‖z - 1‖} := by
  ext z
  rw [mem_stabilityRegion_iff, det_one_sub_smul_implicitEuler, Set.mem_ofPred_eq]
  rcases eq_or_ne z 1 with rfl | hz
  · simp
  have hz' : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [stabilityFunction_implicitEuler hz, norm_inv, norm_sub_rev, inv_le_one₀ hz']
  exact and_iff_right (sub_ne_zero.mpr hz.symm)

/-- The implicit Euler method has `R z → 0` as `z → ∞`. -/
theorem tendsto_stabilityFunction_implicitEuler :
    Tendsto implicitEuler.stabilityFunction (cocompact ℂ) (𝓝 0) := by
  have hne : ∀ᶠ z in cocompact ℂ, z ≠ 1 := isCompact_singleton.compl_mem_cocompact
  refine Tendsto.congr' (hne.mono fun z hz ↦ (stabilityFunction_implicitEuler hz).symm) ?_
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded 1)

/-- **The implicit Euler method is L-stable.** -/
theorem implicitEuler_isLStable : implicitEuler.IsLStable := by
  refine ⟨fun z (hz : z.re ≤ 0) ↦ ?_, by
    simpa using tendsto_stabilityFunction_implicitEuler.norm⟩
  rw [stabilityRegion_implicitEuler, Set.mem_ofPred_eq]
  exact le_of_not_gt fun h ↦ hz.not_gt (re_pos_of_norm_sub_one_lt_one h)

/-- **The implicit Euler method is A-stable.** -/
theorem implicitEuler_isAStable : implicitEuler.IsAStable :=
  implicitEuler_isLStable.isAStable

/-! ### The implicit midpoint method -/

/-- For the implicit midpoint tableau, `det (1 - z A) = 1 - z / 2`. -/
theorem det_one_sub_smul_implicitMidpoint (z : ℂ) :
    (1 - z • implicitMidpoint.A.map ((↑) : ℝ → ℂ)).det = 1 - z / 2 := by
  simp [det_unique, div_eq_mul_inv]

/-- The implicit midpoint method has stability function `R z = (1 + z / 2) / (1 - z / 2)` for
`z ≠ 2`. -/
theorem stabilityFunction_implicitMidpoint {z : ℂ} (hz : z ≠ 2) :
    implicitMidpoint.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  rw [stabilityFunction_of_stages_one]
  simp only [implicitMidpoint_A, implicitMidpoint_b, of_apply, cons_val', cons_val_fin_one,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, mul_one]
  field_simp
  ring

/-- The stability region of the implicit midpoint method is the closed left half-plane. -/
theorem stabilityRegion_implicitMidpoint :
    implicitMidpoint.stabilityRegion = {z : ℂ | z.re ≤ 0} := by
  ext z
  rw [mem_stabilityRegion_iff, det_one_sub_smul_implicitMidpoint, Set.mem_ofPred_eq]
  rcases eq_or_ne z 2 with rfl | hz
  · norm_num
  have hz' : 1 - z / 2 ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
  -- `‖1 + w‖² - ‖1 - w‖² = 4 w.re` for `w = z / 2`.
  rw [and_iff_right hz', stabilityFunction_implicitMidpoint hz, norm_div,
    div_le_one (norm_pos_iff.mpr hz'), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.div_ofNat_re]
  constructor <;> intro h <;> linarith

/-- **The implicit midpoint method is A-stable.** -/
theorem implicitMidpoint_isAStable : implicitMidpoint.IsAStable :=
  isAStable_iff.mpr fun _ hz ↦ by rwa [stabilityRegion_implicitMidpoint]

/-- The implicit midpoint method has `R z → -1` as `z → ∞`. -/
theorem tendsto_stabilityFunction_implicitMidpoint :
    Tendsto implicitMidpoint.stabilityFunction (cocompact ℂ) (𝓝 (-1)) := by
  have hne : ∀ᶠ z in cocompact ℂ, z ≠ 2 := isCompact_singleton.compl_mem_cocompact
  refine Tendsto.congr' (hne.mono fun z hz ↦ ?_) (f₁ := fun z ↦ -1 + 4 * (2 - z)⁻¹) ?_
  · have hz' : 2 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    rw [stabilityFunction_implicitMidpoint hz]
    field_simp
    ring
  · rw [← Metric.cobounded_eq_cocompact]
    simpa using (tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded (2 : ℂ))).const_mul 4
      |>.const_add (-1)

/-- The implicit midpoint method is not L-stable: `R z → -1` as `z → ∞`. -/
theorem implicitMidpoint_not_isLStable : ¬implicitMidpoint.IsLStable :=
  not_isLStable_of_tendsto (by norm_num) tendsto_stabilityFunction_implicitMidpoint

/-! ### The trapezoidal rule -/

/-- For the trapezoidal tableau, `det (1 - z A) = 1 - z / 2`. -/
theorem det_one_sub_smul_trapezoid (z : ℂ) :
    (1 - z • trapezoid.A.map ((↑) : ℝ → ℂ)).det = 1 - z / 2 := by
  simp [det_fin_two, div_eq_mul_inv]

/-- The trapezoidal rule has the stability function of the implicit midpoint method, which is
`(1 + z / 2) / (1 - z / 2)` for `z ≠ 2` (`TauCeti.stabilityFunction_implicitMidpoint`). -/
theorem stabilityFunction_trapezoid :
    trapezoid.stabilityFunction = implicitMidpoint.stabilityFunction := by
  ext z
  rcases eq_or_ne z 2 with rfl | hz
  · rw [stabilityFunction_of_det_eq_zero _ (by rw [det_one_sub_smul_trapezoid]; norm_num),
      stabilityFunction_of_det_eq_zero _ (by rw [det_one_sub_smul_implicitMidpoint]; norm_num)]
  have hz' : 1 - z / 2 ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
  rw [stabilityFunction_implicitMidpoint hz,
    stabilityFunction_eq_of_forall_eq (u := ![1, (1 + z / 2) / (1 - z / 2)])
      (by rwa [det_one_sub_smul_trapezoid]) fun i ↦ by
        fin_cases i
        · simp [Fin.sum_univ_two]
        · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one, trapezoid_A, of_apply, cons_val',
            Fin.sum_univ_two, cons_val_zero, Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_ofNat, mul_one]
          field_simp
          ring]
  simp only [trapezoid_b, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
  field_simp
  ring

/-- The stability region of the trapezoidal rule is the closed left half-plane. -/
theorem stabilityRegion_trapezoid : trapezoid.stabilityRegion = {z : ℂ | z.re ≤ 0} := by
  rw [← stabilityRegion_implicitMidpoint]
  ext z
  simp only [mem_stabilityRegion_iff, det_one_sub_smul_trapezoid, det_one_sub_smul_implicitMidpoint,
    stabilityFunction_trapezoid]

/-- **The trapezoidal rule is A-stable.** -/
theorem trapezoid_isAStable : trapezoid.IsAStable :=
  isAStable_iff.mpr fun _ hz ↦ by rwa [stabilityRegion_trapezoid]

/-- The trapezoidal rule is not L-stable: `R z → -1` as `z → ∞`. -/
theorem trapezoid_not_isLStable : ¬trapezoid.IsLStable :=
  not_isLStable_of_tendsto (by norm_num)
    (stabilityFunction_trapezoid ▸ tendsto_stabilityFunction_implicitMidpoint)

end TauCeti
