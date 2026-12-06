/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Convolution

/-!
# Convolution bounds for equivariant operator families

For a compression error that transforms by an isometric action on the left, the squared
Frobenius seminorm of its coefficient-weighted sum is bounded by the regional second moment
per element of the subgroup. The bound applies to the difference between the Poincaré
compressions and their Bessel model, with the region swept out by the Bessel subgroup and
one level factor.

The normalization is that of the remainder estimate
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`
in `New/Spanning/Unfolding/Moments.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open TauCeti.UnitarilyInvariantSeminorm

namespace MonoidAlgebra

/-- A coefficient-weighted sum of operators has squared Frobenius seminorm bounded by the
regional second moment per element of `H`, provided the coefficients form a self-adjoint
idempotent and left translation by `H` acts isometrically on the operator values. Covariance
is required only at the translates of the support of the coefficients. -/
theorem card_mul_sq_frobenius_sum_smul_le_sum_sq_frobenius {𝕜 G K E F : Type*} [RCLike 𝕜]
    [Group G] [Group K] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {a : MonoidAlgebra 𝕜 K} (ha : IsStarProjection a) (φ : K →* G) (H : Subgroup G) [Fintype H]
    (ρ : Representation 𝕜 H F) (hρ : ∀ h x, ‖ρ h x‖ = ‖x‖) (Ω : Finset G) (D : G → E →ₗ[𝕜] F)
    (hΩ : ∀ (h : H) t, a.coeff t ≠ 0 → (h : G) * φ t ∈ Ω)
    (hD : ∀ (h : H) t, a.coeff t ≠ 0 → D ((h : G) * φ t) = ρ h ∘ₗ D (φ t)) :
    (Fintype.card H : ℝ) * frobenius 𝕜 E F (∑ t : K, a.coeff t • D (φ t)) ^ 2 ≤
      ∑ g ∈ Ω, frobenius 𝕜 E F (D g) ^ 2 := by
  let b := stdOrthonormalBasis 𝕜 E
  simp only [sq_frobenius_apply b, Finset.mul_sum, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦
    card_mul_norm_sq_sum_smul_le_sum_norm_sq ha φ H ρ hρ Ω (fun g ↦ D g (b i)) hΩ ?_
  exact fun h t ht ↦ LinearMap.congr_fun (hD h t ht) _

end MonoidAlgebra
