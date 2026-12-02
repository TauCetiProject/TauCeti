/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Dirichlet problem `-(c u')' = 1` on `(0, 1)`

For a constant coefficient `c > 0`, the linear Dirichlet problem

`-(c u')' = 1` in `(0, 1)`, `u(0) = u(1) = 0`,

is the simplest instance of the divergence-form problem `-(a u' + F)' = f` on an interval
(`TauCeti/Analysis/PDE/DirichletProblem/Interval.lean`), with `a = c`, `f = 1`, `F = 0` and zero
boundary values. A solution is `u ∈ W^{1,p}(0, 1)` with endpoint trace `(0, 0)` and
`∫_0^1 c u' φ' = ∫_0^1 φ` for every test function `φ`. This file computes it and checks the
statements of the general theory against it.

* **The solution.** A class `u ∈ W^{1,p}(0, 1)` solves the problem exactly when its continuous
  representative is `ū(y) = y (1 - y) / (2 c)`
  (`TauCeti.PDE.intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_iff_Ioo_zero_one`), and the
  problem has exactly one solution
  (`TauCeti.PDE.existsUnique_intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_Ioo_zero_one`).
  For `c = 1` this is `u = x (1 - x) / 2`.
* **The global Hölder estimate.** The solution satisfies `|ū| ≤ 1 / (8 c)` and is Lipschitz with
  constant `1 / (2 c)`, hence `β`-Hölder on `[0, 1]` with that constant for every `β ≤ 1`
  (`TauCeti.PDE.norm_intervalRepresentativeL_le_and_holderWith_Ioo_zero_one`). For `c = 1` its
  `C^β` norm, the supremum plus the Hölder seminorm, is at most `1 / 8 + 1 / 2 ≤ 1`, in agreement
  with the global estimate
  `TauCeti.PDE.exists_norm_intervalRepresentativeL_le_and_holderWith`, whose boundary term vanishes
  here.
* **Continuous dependence on the coefficient.** The solution for the coefficient `c'` is
  `c / c'` times the solution for `c`
  (`TauCeti.PDE.eq_smul_of_forall_setIntegral_mul_eq_Ioo_zero_one`), so the two differ in
  `W^{1,p}(0, 1)` by `|c' - c| / c'` times the norm of the first
  (`TauCeti.PDE.norm_sub_eq_of_forall_setIntegral_mul_eq_Ioo_zero_one`). Perturbing `c = 1` to
  `c' = 1 + ε` changes `u = x (1 - x) / 2` to `u / (1 + ε)`, a change of norm
  `|ε| / (1 + ε) ‖u‖`, of order `ε` in `H¹(0, 1)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Section 8.4 (one-dimensional boundary value problems).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.29 (the global Hölder estimate).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Distributions

namespace TauCeti.PDE

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {c c' : ℝ}

/-- The flux constant of `-(c u')' = 1` on `(0, 1)` with zero boundary values is `1 / 2`. -/
private theorem intervalDirichletFluxConst_const_Ioo_zero_one (hc : 0 < c) :
    intervalDirichletFluxConst 0 1 0 0 (fun t => t) (fun _ => c) = 1 / 2 := by
  rw [intervalDirichletFluxConst_def, sub_self, zero_add, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id,
    setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
  norm_num
  field_simp

/-- **The solution of `-(c u')' = 1` on `(0, 1)`.** Let `c > 0`. A solution with zero boundary
values has the continuous representative `ū(y) = y (1 - y) / (2 c)`. -/
private theorem intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq (hc : 0 < c)
    {u : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p} (htr : W1p.intervalTraceL zero_lt_one u = (0, 0))
    (hu : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t)
    (y : Icc (0 : ℝ) 1) :
    W1p.intervalRepresentativeL zero_lt_one u y = y * (1 - y) / (2 * c) := by
  have h := intervalRepresentativeL_eq_add_intervalIntegral_intervalDirichletSlope (M := c)
    zero_lt_one hc (a := fun _ => c) aestronglyMeasurable_const
    (ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩) (f := fun _ => 1) (F := fun _ => 0)
    (integrableOn_const measure_Ioo_lt_top.ne) (integrableOn_const measure_Ioo_lt_top.ne)
    (fun φ => by simpa using hu φ) y
  simp only [h, htr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, add_zero,
    intervalDirichletSlope_def, intervalDirichletFluxConst_const_Ioo_zero_one hc, zero_add]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

/-- A solution of `-(c u')' = 1` on `(0, 1)` with zero boundary values exists. -/
private theorem exists_intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq (hc : 0 < c) :
    ∃ u : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p, W1p.intervalTraceL zero_lt_one u = (0, 0) ∧
      ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
        ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t := by
  obtain ⟨u, htr, hu⟩ := exists_intervalTraceL_eq_and_forall_integral_mul_gradient_eq (p := p)
    zero_lt_one hc (a := fun _ => c) aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)
    (f := fun _ => 1) (F := fun _ => 0) (integrableOn_const measure_Ioo_lt_top.ne)
    (memLp_const 0) 0 0
  exact ⟨u, htr, fun φ => by simpa using hu φ⟩

/-- **The Dirichlet problem `-(c u')' = 1`, `u(0) = u(1) = 0` on `(0, 1)`.** Let `c > 0`. A class
`u ∈ W^{1,p}(0, 1)` has endpoint trace `(0, 0)` and satisfies `∫_0^1 c u' φ' = ∫_0^1 φ` for every
test function `φ` exactly when its continuous representative is `y (1 - y) / (2 c)`. -/
theorem intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_iff_Ioo_zero_one (hc : 0 < c)
    (u : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p) :
    (W1p.intervalTraceL zero_lt_one u = (0, 0) ∧ ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t) ↔
      ∀ y : Icc (0 : ℝ) 1, W1p.intervalRepresentativeL zero_lt_one u y = y * (1 - y) / (2 * c) := by
  refine ⟨fun h => intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc h.1 h.2, fun h => ?_⟩
  obtain ⟨u₀, htr₀, hu₀⟩ := exists_intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq (p := p) hc
  have : u = u₀ := W1p.intervalRepresentativeL_injective zero_lt_one (ContinuousMap.ext fun y => by
    rw [h, intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc htr₀ hu₀])
  exact this ▸ ⟨htr₀, hu₀⟩

/-- **Existence and uniqueness for `-(c u')' = 1` on `(0, 1)`.** For `c > 0` there is exactly one
`u ∈ W^{1,p}(0, 1)` with endpoint trace `(0, 0)` and `∫_0^1 c u' φ' = ∫_0^1 φ` for every test
function `φ`. -/
theorem existsUnique_intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_Ioo_zero_one
    (hc : 0 < c) :
    ∃! u : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p, W1p.intervalTraceL zero_lt_one u = (0, 0) ∧
      ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
        ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t := by
  obtain ⟨u₀, hu₀⟩ := exists_intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq (p := p) hc
  refine ⟨u₀, hu₀, fun u hu => W1p.intervalRepresentativeL_injective zero_lt_one
    (ContinuousMap.ext fun y => ?_)⟩
  rw [(intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_iff_Ioo_zero_one hc u).1 hu,
    (intervalTraceL_eq_zero_and_forall_setIntegral_mul_eq_iff_Ioo_zero_one hc u₀).1 hu₀]

/-- **The Hölder bound for `-(c u')' = 1` on `(0, 1)`.** Let `c > 0` and let `u ∈ W^{1,p}(0, 1)`
solve `-(c u')' = 1` with `u(0) = u(1) = 0`. Its continuous representative is bounded by
`1 / (8 c)` and is `β`-Hölder on `[0, 1]` with constant `1 / (2 c)` for every `β ≤ 1`. For `c = 1`
its `C^β` norm is at most `1 / 8 + 1 / 2 ≤ 1`. -/
theorem norm_intervalRepresentativeL_le_and_holderWith_Ioo_zero_one (hc : 0 < c)
    {u : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p} (htr : W1p.intervalTraceL zero_lt_one u = (0, 0))
    (hu : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t)
    {β : ℝ≥0} (hβ : β ≤ 1) :
    ‖W1p.intervalRepresentativeL zero_lt_one u‖ ≤ (8 * c)⁻¹ ∧
      HolderWith (2 * c)⁻¹.toNNReal β (W1p.intervalRepresentativeL zero_lt_one u) := by
  have h := intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc htr hu
  refine ⟨(ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_, ?_⟩
  · -- `0 ≤ y (1 - y) ≤ 1 / 4` on `[0, 1]`.
    obtain ⟨hy0, hy1⟩ := y.property
    have hy : 0 ≤ (y : ℝ) * (1 - y) := mul_nonneg hy0 (sub_nonneg.2 hy1)
    rw [h, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy (by positivity)), div_le_iff₀
      (by positivity), show (8 * c)⁻¹ * (2 * c) = 1 / 4 by field_simp; norm_num]
    nlinarith [sq_nonneg ((y : ℝ) - 1 / 2)]
  · -- `|y (1 - y) - z (1 - z)| = |y - z| |1 - y - z| ≤ |y - z|` on `[0, 1]`, and `[0, 1]` has
    -- diameter `1`, so Lipschitz implies `β`-Hölder with the same constant.
    have hlip : LipschitzWith (2 * c)⁻¹.toNNReal (W1p.intervalRepresentativeL zero_lt_one u) := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      obtain ⟨hy0, hy1⟩ := y.property
      obtain ⟨hz0, hz1⟩ := z.property
      rw [h, h, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
        ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * c), div_eq_inv_mul,
        show (y : ℝ) * (1 - y) - z * (1 - z) = (y - z) * (1 - y - z) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.2 ⟨by linarith, by linarith⟩)) (by positivity)
    have hD : ∀ y z : Icc (0 : ℝ) 1, edist y z ≤ (1 : ℝ≥0) := fun y z => by
      rw [edist_dist, ENNReal.coe_one, ENNReal.ofReal_le_one, Subtype.dist_eq, Real.dist_eq]
      exact abs_le.2 ⟨by linarith [y.property.1, z.property.2],
        by linarith [y.property.2, z.property.1]⟩
    simpa using (holderWith_one.2 hlip).of_le hD hβ

/-- **Dependence on the coefficient.** Let `c, c' > 0`, and let `u, v ∈ W^{1,p}(0, 1)` solve
`-(c u')' = 1` and `-(c' v')' = 1` on `(0, 1)` with zero boundary values. Then `v = (c / c') u`. -/
theorem eq_smul_of_forall_setIntegral_mul_eq_Ioo_zero_one (hc : 0 < c) (hc' : 0 < c')
    {u v : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p} (hutr : W1p.intervalTraceL zero_lt_one u = (0, 0))
    (hu : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t)
    (hvtr : W1p.intervalTraceL zero_lt_one v = (0, 0))
    (hv : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c' * W1p.gradient v t * deriv φ t = ∫ t in Ioo 0 1, φ t) :
    v = (c / c') • u := by
  refine W1p.intervalRepresentativeL_injective zero_lt_one (ContinuousMap.ext fun y => ?_)
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc' hvtr hv,
    intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc hutr hu]
  field_simp

/-- **Continuous dependence on the coefficient.** Let `c, c' > 0`, and let `u, v ∈ W^{1,p}(0, 1)`
solve `-(c u')' = 1` and `-(c' v')' = 1` on `(0, 1)` with zero boundary values. Then
`‖u - v‖ = |c' - c| / c' ‖u‖` in `W^{1,p}(0, 1)`. For `c = 1` and `c' = 1 + ε` the change is
`|ε| / (1 + ε) ‖u‖`, of order `ε`. -/
theorem norm_sub_eq_of_forall_setIntegral_mul_eq_Ioo_zero_one (hc : 0 < c) (hc' : 0 < c')
    {u v : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ p} (hutr : W1p.intervalTraceL zero_lt_one u = (0, 0))
    (hu : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c * W1p.gradient u t * deriv φ t = ∫ t in Ioo 0 1, φ t)
    (hvtr : W1p.intervalTraceL zero_lt_one v = (0, 0))
    (hv : ∀ φ : 𝓓(⟨Ioo 0 1, isOpen_Ioo⟩, ℝ),
      ∫ t in Ioo 0 1, c' * W1p.gradient v t * deriv φ t = ∫ t in Ioo 0 1, φ t) :
    ‖u - v‖ = |c' - c| / c' * ‖u‖ := by
  have huv : u - v = ((c' - c) / c') • u :=
    W1p.intervalRepresentativeL_injective zero_lt_one (ContinuousMap.ext fun y => by
      rw [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc' hvtr hv,
        intervalRepresentativeL_eq_of_forall_setIntegral_mul_eq hc hutr hu]
      field_simp)
  rw [huv, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hc']

end TauCeti.PDE
