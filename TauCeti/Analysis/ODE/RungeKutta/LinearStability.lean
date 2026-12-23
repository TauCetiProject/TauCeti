/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.ODE.OneStep.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Trapezoid
public import TauCeti.Analysis.ODE.RungeKutta.StabilityFunction
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Stability regions, A-stability and L-stability of Runge–Kutta methods

Applied to the linear test equation `y' = λ y` with step `h`, a Runge–Kutta method multiplies the
current value by its stability function `R (h λ)` (`TauCeti.ButcherTableau.stabilityFunction`),
as long as the stage equations are nonsingular, `det (1 - h λ A) ≠ 0`. The
**stability region** of a tableau is the set of `z : ℂ` with `det (1 - z A) ≠ 0` and `‖R z‖ ≤ 1`:
for `h λ` in it the numerical solution of the test equation stays bounded by its initial value,
and for `h λ` outside it, with `det (1 - h λ A) ≠ 0`, it grows geometrically. The condition on the
determinant excludes the points where the stage equations of the test equation are singular, at
which `R` takes the junk value `1`.

A tableau is **A-stable** if its stability region contains the closed left half-plane, that is, if
the method does not amplify any solution of a test equation that the exact flow does not amplify,
whatever the step. It is **L-stable** if moreover `‖R z‖ → 0` as `z → ∞`, so that very stiff
components are damped out in a single step.

This file proves both facts on the test equation, and computes the stability regions of the
explicit Euler, implicit Euler, implicit midpoint and trapezoidal methods: the closed disc of
radius `1` about `-1`, the exterior of the open disc of radius `1` about `1`, and, for the last
two, the closed left half-plane. The implicit Euler method is L-stable; the implicit midpoint and
trapezoidal methods are A-stable but not L-stable, since their common stability function
`(1 + z/2) / (1 - z/2)` tends to `-1` at infinity.

## Main declarations

* `TauCeti.ButcherTableau.stabilityRegion`: the stability region.
* `TauCeti.ButcherTableau.IsAStable`, `TauCeti.ButcherTableau.IsLStable`: A-stability and
  L-stability.

## Main results

* `TauCeti.ButcherTableau.oneStepSeq_increment_smul_eq_prod_smul`: on the test equation the
  numerical solution is `Y n = (∏ m < n, R (h m λ)) • Y 0`.
* `TauCeti.ButcherTableau.norm_oneStepSeq_increment_smul_le`: if every `h m λ` lies in the
  stability region, then `‖Y n‖ ≤ ‖Y 0‖`.
* `TauCeti.ButcherTableau.tendsto_norm_oneStepSeq_increment_smul_atTop`: with a constant step
  `h`, `det (1 - h λ A) ≠ 0` and `‖R (h λ)‖ > 1`, the numerical solution from `Y 0 ≠ 0` is
  unbounded.
* `TauCeti.stabilityRegion_explicitEuler`: the explicit Euler region is the closed disc
  `‖z + 1‖ ≤ 1`.
* `TauCeti.stabilityFunction_implicitEuler`, `TauCeti.stabilityRegion_implicitEuler`,
  `TauCeti.implicitEuler_isLStable`: the implicit Euler method has `R z = (1 - z)⁻¹`, region
  `1 ≤ ‖z - 1‖`, and is L-stable.
* `TauCeti.stabilityFunction_implicitMidpoint`, `TauCeti.stabilityRegion_implicitMidpoint`,
  `TauCeti.implicitMidpoint_isAStable`, `TauCeti.implicitMidpoint_not_isLStable`: the implicit
  midpoint method has `R z = (1 + z/2) / (1 - z/2)` and region `z.re ≤ 0`; it is A-stable and not
  L-stable.
* `TauCeti.stabilityFunction_trapezoid`, `TauCeti.stabilityRegion_trapezoid`,
  `TauCeti.trapezoid_isAStable`, `TauCeti.trapezoid_not_isLStable`: the trapezoidal rule has the
  stability function and the region of the implicit midpoint method.

## References

* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Definitions 2.5,
  3.3 and 3.5 and Sections 2.4, 3.3 and 3.4.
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
@[simp]
theorem zero_mem_stabilityRegion : (0 : ℂ) ∈ T.stabilityRegion := by
  simp [mem_stabilityRegion_iff]

/-- For an explicit tableau `det (1 - z A) = 1`, so the stability region is the set where
`‖R z‖ ≤ 1`. -/
theorem mem_stabilityRegion_iff_of_isExplicit (hT : T.IsExplicit) {z : ℂ} :
    z ∈ T.stabilityRegion ↔ ‖T.stabilityFunction z‖ ≤ 1 := by
  simp [mem_stabilityRegion_iff, det_one_sub_smul_eq_one_of_isExplicit hT]

/-! ### The test equation -/

section TestEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {lam : ℂ} {t₀ : ℝ} {y₀ : E}

/-- **The numerical solution of the test equation.** On `y' = λ y`, as long as the stage
equations are nonsingular, the numerical solution of a Runge–Kutta method on a mesh with steps
`h m` is `Y n = (∏ m < n, R (h m λ)) • Y 0`. -/
theorem oneStepSeq_increment_smul_eq_prod_smul {h : ℕ → ℝ} {n : ℕ}
    (hdet : ∀ m < n, (1 - ((h m : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ h y₀ n =
      (∏ m ∈ range n, T.stabilityFunction (h m * lam)) • y₀ := by
  induction n with
  | zero => simp [oneStepSeq_zero]
  | succ n ih =>
    rw [oneStepSeq_succ, add_smul_increment_eq_stabilityFunction_smul (hdet n n.lt_succ_self),
      ih fun m hm ↦ hdet m (hm.trans n.lt_succ_self), prod_range_succ, smul_smul, mul_comm]

/-- **Bounded numerical solutions.** If `h m λ` lies in the stability region for every `m < n`,
the `n`-th value of the numerical solution of `y' = λ y` is at most the initial value in norm. -/
theorem norm_oneStepSeq_increment_smul_le {h : ℕ → ℝ} {n : ℕ}
    (hz : ∀ m < n, (h m : ℂ) * lam ∈ T.stabilityRegion) :
    ‖oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ h y₀ n‖ ≤ ‖y₀‖ := by
  rw [oneStepSeq_increment_smul_eq_prod_smul fun m hm ↦ (hz m hm).1, norm_smul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ (hz m (mem_range.mp hm)).2)

/-- With a constant step `h` and `det (1 - h λ A) ≠ 0`, the numerical solution of `y' = λ y` is
`Y n = R (h λ) ^ n • Y 0`. -/
theorem oneStepSeq_increment_smul_const_eq_pow_smul {h : ℝ}
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) (n : ℕ) :
    oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ (fun _ ↦ h) y₀ n =
      T.stabilityFunction (h * lam) ^ n • y₀ := by
  rw [oneStepSeq_increment_smul_eq_prod_smul fun _ _ ↦ hdet, prod_const, card_range]

/-- **Unbounded numerical solutions.** With a constant step `h`, `det (1 - h λ A) ≠ 0` and
`‖R (h λ)‖ > 1`, the numerical solution of `y' = λ y` from a nonzero initial value tends to
infinity in norm. -/
theorem tendsto_norm_oneStepSeq_increment_smul_atTop {h : ℝ}
    (hdet : (1 - ((h : ℂ) * lam) • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0)
    (hR : 1 < ‖T.stabilityFunction (h * lam)‖) (hy₀ : y₀ ≠ 0) :
    Tendsto (fun n ↦ ‖oneStepSeq (T.increment fun _ u ↦ lam • u) t₀ (fun _ ↦ h) y₀ n‖)
      atTop atTop := by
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
  rw [det_one_sub_smul_of_stages_one]
  simp

/-- The implicit Euler method has stability function `R z = (1 - z)⁻¹` for `z ≠ 1`. -/
theorem stabilityFunction_implicitEuler {z : ℂ} (hz : z ≠ 1) :
    implicitEuler.stabilityFunction z = (1 - z)⁻¹ := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [stabilityFunction_of_stages_one _ (by simpa using hz')]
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
  calc (1 : ℝ) ≤ |(z - 1).re| := by
        rw [Complex.sub_re, Complex.one_re, abs_of_neg (by linarith)]
        linarith
    _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm _

/-- **The implicit Euler method is A-stable.** -/
theorem implicitEuler_isAStable : implicitEuler.IsAStable :=
  implicitEuler_isLStable.isAStable

/-! ### The implicit midpoint method -/

/-- For the implicit midpoint tableau, `det (1 - z A) = 1 - z / 2`. -/
theorem det_one_sub_smul_implicitMidpoint (z : ℂ) :
    (1 - z • implicitMidpoint.A.map ((↑) : ℝ → ℂ)).det = 1 - z / 2 := by
  rw [det_one_sub_smul_of_stages_one]
  simp [div_eq_mul_inv]

/-- The implicit midpoint method has stability function `R z = (1 + z / 2) / (1 - z / 2)` for
`z ≠ 2`. -/
theorem stabilityFunction_implicitMidpoint {z : ℂ} (hz : z ≠ 2) :
    implicitMidpoint.stabilityFunction z = (1 + z / 2) / (1 - z / 2) := by
  have hz' : 1 - z / 2 ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
  rw [stabilityFunction_of_stages_one _ (by simpa [div_eq_mul_inv] using hz')]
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
    div_le_one (norm_pos_iff.mpr hz'), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  constructor <;> intro h <;> nlinarith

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
