/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Interior energy estimates with a functional on the right-hand side

Let `u ∈ H¹(Ω)` solve `-Δ u = T` weakly in `Ω`, where `T` is a functional on `H¹₀(Ω)` with
`T v ≤ N ‖v‖` in the `H¹(Ω)` norm. No boundary condition is imposed on `u`. On an open set `U` with
compact closure in `Ω`,

`‖u‖_{H¹(U)} ≤ C (‖u‖_{L²(Ω)} + N)`,

with a constant independent of `u` and `T`. This is Caccioppoli's inequality for data in the dual of
`H¹₀(Ω)`, such as a density on a hypersurface inside `Ω`, for which no function on the right-hand
side is available. Only the inequality `∫_Ω ⟪∇u, ∇v⟫ ≤ N ‖v‖` for `v ∈ H¹₀(Ω)` enters.

The proof tests with `v = ψ² u` for a cutoff `ψ` and uses the identity

`∫_Ω ‖∇(ψ u)‖² = ∫_Ω ⟪∇u, ∇(ψ² u)⟫ + ∫_Ω ‖∇ψ‖² u²`,

after which `‖v‖` is absorbed in the left side.

## Main declarations

* `TauCeti.W1p.norm_gradient_contDiffSMul_sq_eq`: the energy identity for `ψ u`.
* `TauCeti.W1p.exists_norm_restrictL_le_mul_norm_value_add`: the interior energy estimate.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Theorem 4.4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega U : Opens E}

/-- **The energy identity for `ψ u`.** For `u ∈ H¹(Ω)` and a smooth `ψ`, bounded with its gradient,
`∫_Ω ‖∇(ψ u)‖² = ∫_Ω ⟪∇u, ∇(ψ² u)⟫ + ∫_Ω ‖∇ψ‖² u²`, where `ψ² u` is written as `ψ (ψ u)`. -/
theorem W1p.norm_gradient_contDiffSMul_sq_eq {psi : E → ℝ} {M : ℝ} (hpsi : ContDiff ℝ ∞ psi)
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega 2) :
    ‖W1p.gradient (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)‖ ^ 2 =
      ⟪W1p.gradient u, W1p.gradient (W1p.contDiffSMul psi hpsi hM hpsiM hgradM
        (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u))⟫ +
        ∫ x in Omega, ‖∇ psi x‖ ^ 2 * W1p.value u x ^ 2 ∂mu := by
  set w := W1p.contDiffSMul psi hpsi hM hpsiM hgradM u
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← sub_eq_iff_eq_add',
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM w] with x hw hw' hv
  rw [hv, hw', hw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, smul_eq_mul, smul_add, smul_smul, real_inner_comm (∇ psi x),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **The interior energy estimate with a functional on the right-hand side.** Let `U` have compact
closure in `Ω`. If `u ∈ H¹(Ω)` satisfies `∫_Ω ⟪∇u, ∇v⟫ ≤ N ‖v‖` for every `v ∈ H¹₀(Ω)`, with the
`H¹(Ω)` norm on the right, then `‖u‖_{H¹(U)} ≤ C (‖u‖_{L²(Ω)} + N)`, where `C` does not depend on
`u` and `N`. -/
theorem W1p.exists_norm_restrictL_le_mul_norm_value_add (hU : U ≤ Omega)
    (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Omega) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W1p mu Omega 2) {N : ℝ≥0},
      (∀ v ∈ w1p0Submodule mu Omega 2, ⟪W1p.gradient u, W1p.gradient v⟫ ≤ N * ‖v‖) →
      ‖W1p.restrictL hU u‖ ≤ C * (‖W1p.value u‖ + N) := by
  obtain ⟨ψ, M, hψ, -, hψ1, hψc, hψΩ, hM, hψM, hgM⟩ :=
    hUc.exists_contDiff_cutoff_with_bounds Omega.isOpen hUΩ
  refine ⟨3 * M, by positivity, fun u N hweak ↦ ?_⟩
  set w := W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u
  set v := W1p.contDiffSMul ψ hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) w
  set X := ‖W1p.gradient w‖
  set b := M * ‖W1p.value u‖
  have hb : 0 ≤ b := by positivity
  have hwb : ‖W1p.value w‖ ≤ b :=
    Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u]
        with x hx
      rw [hx, norm_smul]
      gcongr
      exact hψM x)
  have hw : ‖w‖ ≤ b + X :=
    (W1p.norm_le_norm_value_add_norm_gradient w).trans (by gcongr)
  -- The equation tested with `ψ² u`.
  have hv : ⟪W1p.gradient u, W1p.gradient v⟫ ≤ 2 * M * N * (b + X) :=
    calc _ ≤ N * ‖v‖ := hweak v (W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
          ENNReal.ofNat_ne_top hψ hM _ _ hψc hψΩ w)
      _ ≤ N * (2 * M * (b + X)) := by
          gcongr
          exact (W1p.norm_contDiffSMul_le hψ hM _ _ w).trans (by gcongr)
      _ = _ := by ring
  have hu : ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 ∂mu ≤ b ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
      ((L2.integrable_inner _ _).const_mul _) (ae_of_all _ fun x ↦ ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    gcongr
    exact hgM x
  have hX2 : X ^ 2 ≤ 2 * M * N * (b + X) + b ^ 2 :=
    (W1p.norm_gradient_contDiffSMul_sq_eq hψ hM _ _ u).trans_le (add_le_add hv hu)
  have hX : X ≤ 2 * M * N + 2 * b := by
    have hMN : 0 ≤ 2 * M * N := by positivity
    by_contra! h
    nlinarith [mul_nonneg hMN hb, mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  calc ‖W1p.restrictL hU u‖ = ‖W1p.restrictL hU w‖ := by
        congr 1
        refine (W1p.restrictL_eq_of_value_ae_eq hU ?_).symm
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
          (W1p.value_contDiffSMul_ae hψ hM (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) u),
          W1p.value_restrictL_ae hU u, ae_restrict_mem U.isOpen.measurableSet] with x hx hx' hxU
        rw [hx, hx', show ψ x = 1 from interior_subset (hψ1 (subset_closure hxU)), one_smul]
    _ ≤ ‖w‖ := W1p.norm_restrictL_le hU w
    _ ≤ 3 * M * (‖W1p.value u‖ + N) := by nlinarith [mul_nonneg hM N.coe_nonneg]

end TauCeti
