/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability

/-!
# Integral points and the dynamic Levi decomposition

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, and let `R → K` be an
injective homomorphism of commutative rings. The Levi decomposition `P(λ) = U(λ) ⋊ Z(λ)` is
compatible with integral points: the limit homomorphism `P(λ)(K) → Z(λ)(K)` preserves the points
that extend to `R` (`TauCeti.Cocharacter.limit_mem_integralPoints`). So if `m ∈ Z(λ)(K)`,
`n ∈ U(λ)(K)` and `m n` extends to `R`, then `m` extends to `R`
(`TauCeti.Cocharacter.levi_mem_integralPoints_of_mul_mem`).
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter

namespace TauCeti.Cocharacter

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- **The limit of an integral point is integral.** Let `λ` be a cocharacter over `R` and let
`R → K` be injective. If a point of `P(λ)(K)` extends to `R`, then so does its limit in `Z(λ)(K)`.
So `P(λ)(K) ∩ G(R)` is the product of `Z(λ)(K) ∩ G(R)` and `U(λ)(K) ∩ G(R)`, by
`TauCeti.Cocharacter.leviDecompositionInfEquiv`. -/
theorem limit_mem_integralPoints {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
    (g : parabolic K (l.baseChangeCocharacter K))
    (hg : g.val ∈ IntegralModel.integralPoints R K H) :
    limit K (l.baseChangeCocharacter K) g ∈ IntegralModel.integralPoints R K H := by
  obtain ⟨g, hP⟩ := g
  obtain ⟨w, rfl⟩ := IntegralModel.mem_integralPoints_iff_exists.mp hg
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply] at hP
  have hw : w ∈ parabolic R l := (mapValue_mem_parabolic_iff (φ := Algebra.ofId R K)
    (FaithfulSMul.algebraMap_injective R K)).mp
      ((baseChangePointsMulEquiv_mem_parabolic_iff l _).mp hP)
  refine IntegralModel.mem_integralPoints_iff_exists.mpr ⟨limit R l ⟨w, hw⟩, ?_⟩
  simp only [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply]
  rw [mapValue_limit]
  exact baseChangePointsMulEquiv_limit l _

/-- Let `λ` be a cocharacter over `R` and let `R → K` be injective. If `m n` extends to `R`, with
`m ∈ Z(λ)(K)` and `n ∈ U(λ)(K)`, then so does `m`. -/
theorem levi_mem_integralPoints_of_mul_mem {K : Type*} [CommRing K] [Algebra R K] [FaithfulSMul R K]
    (m : levi K (l.baseChangeCocharacter K)) (n : unipotent K (l.baseChangeCocharacter K))
    (h : (m * n : WithConv (K ⊗[R] H →ₐ[K] K)) ∈ IntegralModel.integralPoints R K H) :
    (m : WithConv (K ⊗[R] H →ₐ[K] K)) ∈ IntegralModel.integralPoints R K H := by
  obtain ⟨hn, hlim⟩ := mem_unipotent_iff.mp n.property
  have := limit_mem_integralPoints (leviToParabolic K _ m * ⟨n, hn⟩) (by simpa using h)
  rwa [map_mul, hlim, mul_one, ← coe_limitToLevi_apply, limitToLevi_leviToParabolic] at this

end TauCeti.Cocharacter
