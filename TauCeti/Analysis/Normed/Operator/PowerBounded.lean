/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Resolvent
import TauCeti.Analysis.Normed.Operator.Restrict

/-!
# Resolvents of power-bounded operators on invariant subspaces

Let `T` be a bounded operator on a Banach space whose powers are bounded, `‖Tⁿ‖ ≤ M`. For
`‖z‖ > 1` the resolvent of `T` is the sum of the Neumann series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ`
(`spectrum.hasSum_resolvent_of_norm_pow_le`), so it maps every closed `T`-invariant subspace `F`
into itself (`ContinuousLinearMap.resolvent_apply_mem_of_norm_pow_le`). Consequently `z` lies in
the resolvent set of the restriction `T|_F`
(`ContinuousLinearMap.mem_resolventSet_restrict_of_norm_pow_le`), and the resolvent of `T|_F` is
the restriction of the resolvent of `T` (`ContinuousLinearMap.resolvent_restrict_of_norm_pow_le`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E} {F : Submodule 𝕜 E} {M : ℝ}

/-- If the powers of a bounded operator `T` are bounded, then for `‖z‖ > 1` its resolvent
`(z - T)⁻¹` maps every closed `T`-invariant subspace `F` into itself: it is the sum of the Neumann
series `∑ z⁻⁽ⁿ⁺¹⁾ Tⁿ`, each of whose partial sums preserves `F`. -/
theorem resolvent_apply_mem_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) {x : E} (hx : x ∈ F) :
    resolvent T z x ∈ F := by
  have hs := (spectrum.hasSum_resolvent_of_norm_pow_le hM hz).mapL (apply 𝕜 E x)
  refine hF.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦
    F.sum_mem fun n _ ↦ ?_)
  rw [apply_apply, smul_apply]
  exact F.smul_mem _ (T.pow_apply_mem_of_forall_mem n hT hx)

/-- If the powers of a bounded operator `T` are bounded, `F` is a closed `T`-invariant subspace
and `‖z‖ > 1`, then `z - T|_F` is a unit whose inverse is the restriction of the resolvent of
`T`. -/
private theorem exists_units_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    ∃ u : (F →L[𝕜] F)ˣ, (u : F →L[𝕜] F) = algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT ∧
      ((u⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F) =
        (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  have hu : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - T) :=
    spectrum.mem_resolventSet_iff.mp (spectrum.mem_resolventSet_of_norm_pow_le hM hz)
  have h₁ : (algebraMap 𝕜 (E →L[𝕜] E) z - T) * resolvent T z = 1 := Ring.mul_inverse_cancel _ hu
  have h₂ : resolvent T z * (algebraMap 𝕜 (E →L[𝕜] E) z - T) = 1 := Ring.inverse_mul_cancel _ hu
  refine ⟨⟨algebraMap 𝕜 (F →L[𝕜] F) z - T.restrict hT,
    (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx,
    ?_, ?_⟩, rfl, rfl⟩
  · ext x
    have hx := congr($h₁ x)
    rw [mul_apply_eq_comp, _root_.sub_apply, algebraMap_apply, one_apply_eq_self] at hx
    rw [mul_apply_eq_comp, _root_.sub_apply, Submodule.coe_sub, algebraMap_apply,
      Submodule.coe_smul, coe_restrict_apply, coe_restrict_apply, coe_restrict_apply,
      one_apply_eq_self, hx]
  · ext x
    have hx := congr($h₂ x)
    rw [mul_apply_eq_comp, _root_.sub_apply, algebraMap_apply, one_apply_eq_self] at hx
    rw [mul_apply_eq_comp, coe_restrict_apply, _root_.sub_apply, algebraMap_apply,
      Submodule.coe_sub, Submodule.coe_smul, coe_restrict_apply, one_apply_eq_self, hx]

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then every `‖z‖ > 1` lies in the resolvent set of the restriction of `T` to `F`. -/
theorem mem_resolventSet_restrict_of_norm_pow_le (hF : IsClosed (F : Set E))
    (hT : ∀ x ∈ F, T x ∈ F) (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    z ∈ resolventSet 𝕜 (T.restrict hT) := by
  obtain ⟨u, hu, -⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  exact spectrum.mem_resolventSet_iff.mpr (hu ▸ u.isUnit)

/-- If the powers of a bounded operator `T` are bounded and `F` is a closed `T`-invariant
subspace, then for `‖z‖ > 1` the resolvent of the restriction of `T` to `F` is the restriction of
the resolvent of `T`. -/
theorem resolvent_restrict_of_norm_pow_le (hF : IsClosed (F : Set E)) (hT : ∀ x ∈ F, T x ∈ F)
    (hM : ∀ n : ℕ, ‖T ^ n‖ ≤ M) {z : 𝕜} (hz : 1 < ‖z‖) :
    resolvent (T.restrict hT) z =
      (resolvent T z).restrict fun _ hx ↦ resolvent_apply_mem_of_norm_pow_le hF hT hM hz hx := by
  obtain ⟨u, hu, hu'⟩ := exists_units_restrict_of_norm_pow_le hF hT hM hz
  rw [resolvent, ← hu, Ring.inverse_unit, hu']

end ContinuousLinearMap
