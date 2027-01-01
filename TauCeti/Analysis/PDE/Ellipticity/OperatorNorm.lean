/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.InnerProductSpace.LinearMap

/-!
# Elliptic operators from an operator-norm bound

An operator `M` on Euclidean space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and `‖M‖ ≤ Λ` is elliptic
with constant `λ` and bounded by `Λ`, by the Cauchy–Schwarz inequality
(`TauCeti.PDE.mem_ellipticCLMSet_of_le_inner_of_norm_le`). Conversely, an operator bounded by `Λ`
in the sense of `TauCeti.PDE.ellipticCLMSet` has norm at most `max Λ 0`
(`TauCeti.PDE.norm_le_of_mem_ellipticCLMSet`). The conjugate
`e ∘ T ∘ e⁻¹` of an operator `T` of a real inner product space by a linear isometry `e` onto
Euclidean space keeps the constants of `T` (`TauCeti.PDE.comp_comp_mem_ellipticCLMSet`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace PDE

/-- An operator with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for every `ξ` and operator norm at most `Λ` is elliptic
with constant `λ` and bounded by `Λ`. -/
theorem mem_ellipticCLMSet_of_le_inner_of_norm_le {ι : Type*} [Fintype ι] {lam Lam : ℝ}
    {M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ)
    (hM : ‖M‖ ≤ Lam) : M ∈ ellipticCLMSet lam Lam :=
  mem_ellipticCLMSet_iff.2 ⟨fun ξ => by rw [real_inner_comm]; exact hell ξ,
    fun η ξ => (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hM ξ) (norm_nonneg η)⟩

/-- An operator in `ellipticCLMSet λ Λ` has operator norm at most `max Λ 0`. The maximum is only
needed on the zero space, where `Λ` may be negative. -/
theorem norm_le_of_mem_ellipticCLMSet {ι : Type*} [Fintype ι] {lam Lam : ℝ}
    {M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hM : M ∈ ellipticCLMSet lam Lam) :
    ‖M‖ ≤ max Lam 0 :=
  ContinuousLinearMap.opNorm_le_of_norm_inner_le (le_max_right _ _) fun ξ η => by
    rw [Real.norm_eq_abs, mul_right_comm]
    exact ((mem_ellipticCLMSet_iff.1 hM).2 η ξ).trans (by gcongr; exact le_max_left _ _)

/-- Conjugating an operator `T` of `F` with `λ ‖ξ‖² ≤ ⟪T ξ, ξ⟫` for every `ξ` and `‖T‖ ≤ Λ` by a
linear isometry `e : F ≃ ℝ^ι` gives an elliptic operator with constant `λ` bounded by `Λ`. -/
theorem comp_comp_mem_ellipticCLMSet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) {T : F →L[ℝ] F} {lam Lam : ℝ}
    (hT : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪T ξ, ξ⟫_ℝ) (hTΛ : ‖T‖ ≤ Lam) :
    (e : F →L[ℝ] EuclideanSpace ℝ ι) ∘L T ∘L (e.symm : EuclideanSpace ℝ ι →L[ℝ] F) ∈
      ellipticCLMSet lam Lam := by
  refine mem_ellipticCLMSet_of_le_inner_of_norm_le (fun ξ => ?_) ?_
  · rw [← e.symm.norm_map, ← e.symm.inner_map_map]
    simpa using hT (e.symm ξ)
  · rwa [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

end PDE

end TauCeti
