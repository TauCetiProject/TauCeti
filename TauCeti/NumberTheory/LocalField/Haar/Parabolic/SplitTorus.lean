/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.DetWeight
public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus

/-!
# The modulus character of a parabolic subgroup on a split torus

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q` and
normalized valuation `v`. Let `π : H →ₐc[K] K[X]` present a homomorphism `S = D(X) → G = Spec H`
from a diagonalizable group, for instance a split torus, and let `P = P(λ)` and `N = U(λ)` be the
dynamic subgroups of a cocharacter `λ` of `S`. Suppose that `N` is smooth. This holds if `G` is
smooth, by the instance `BialgHom.smooth_quotient_unipotentDefiningHopfIdeal`. For `s ∈ S(K)`,
conjugation by `s` scales Haar measure on `N(K)` by

`δ_P(s) = ∏ a, |a(s)| ^ dim 𝔤_a = q ^ (∑ a, dim 𝔤_a * ⟨a, ν(s)⟩)`,

where `a` runs through the weights of `S` on `Lie N` and `ν(s)` is the cocharacter with
`⟨χ, ν(s)⟩ = -v(χ(s))` for every character `χ`. The exponent is `⟨2ρ_P, ν(s)⟩`, for the character
`2ρ_P` of `S` defined in `BialgHom.unipotentDetWeight`. At the value `μ(x)` of a cocharacter `μ` of
`S` this is `q ^ (-⟨2ρ_P, μ⟩ * v(x))`, so at a uniformizer it is `q ^ (-⟨2ρ_P, μ⟩)`. The convention
is that `δ_P(p)` is the factor by which `x ↦ p x p⁻¹` scales Haar measure on `N(K)`.

The multiplicity of `a` is the dimension of the weight space `𝔤_a` of the Lie algebra, also if `2a`
is a weight. For the quasi-split group `SU₃` the weights `a` and `2a` have multiplicities `2` and
`1`, and `δ_P(s) = |a(s)| ^ 4`; see `BialgHom.unipotentDetWeight_eq_pow_of_subset_pair`.

## Main results

* `BialgHom.conjModulus_unipotent_mapDomain`: the product formula.
* `BialgHom.parabolicModulusChar_mapDomain`: `δ_P(s) = q ^ ⟨2ρ_P, ν(s)⟩`, with coefficients. For a
  square root of `q` this is the value of `δ_P^{1/2}`.
* `BialgHom.parabolicModulusChar_pointsHom_cocharacter`: the value at `μ(x)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  `L`-functions*, Proc. Sympos. Pure Math. 33 (1979), §1.1 (the cocharacter `ν(s)`).
-/

public section

open ValuativeRel TauCeti TauCeti.Cocharacter

universe u w

namespace BialgHom

variable {K H : Type u} {X : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)] [CommGroup X]
  (π : H →ₐc[K] MonoidAlgebra K X) (ψ : X →* Multiplicative ℤ)
  [Algebra.Smooth K (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)]

/-- **The modulus of a parabolic subgroup on a split torus.** For smooth `U(λ)`, conjugation by
the image in `G` of a rational point `s` of `D(X)` scales Haar measure on `U(λ)(K)` by
`∏ χ, |χ(s)| ^ dim 𝔤_χ`, the product over the characters `χ` with `⟨χ, ψ⟩ > 0`. -/
theorem conjModulus_unipotent_mapDomain (s : WithConv (MonoidAlgebra K X →ₐ[K] K)) :
    (unipotent K (π.cocharacter ψ)).conjModulus
        (Subgroup.inclusion parabolic_le_normalizer_unipotent
          ⟨π.mapDomain s, levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ s)⟩) =
      ∏ᶠ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ},
        normalizedAbsoluteValue K (DiagonalizableGroup.charOfPoint s.ofConv χ : Kˣ) ^
          Module.finrank K (Derivation.adjointWeightSpace π χ) := by
  let φ : X →* ℚ≥0 := ((normalizedAbsoluteValue K : K →* ℚ≥0).comp (Units.coeHom K)).comp
    (DiagonalizableGroup.charOfPoint s.ofConv)
  have hφ (χ : X) :
      φ χ = normalizedAbsoluteValue K (DiagonalizableGroup.charOfPoint s.ofConv χ : Kˣ) := by
    simp [φ]
  have h := φ.map_finprod_mem' (s := {χ | 0 < DiagonalizableGroup.pairing χ ψ})
    (f := fun χ ↦ χ ^ Module.finrank K (Derivation.adjointWeightSpace π χ)) ?_
  · simp only [map_pow] at h
    simp only [hφ] at h
    rw [conjModulus_unipotent, unipotentAdjointDet_mapDomain, unipotentDetWeight_eq_finprod, h]
  · refine (Derivation.finite_setOf_adjointWeightSpace_ne_bot π).subset fun χ hχ h ↦ hχ.2 ?_
    beta_reduce
    rw [h, finrank_bot, pow_zero]

variable {A : Type*} [Monoid A]

/-- **The modulus character on a split torus**, with coefficients: at the image in `G` of a rational
point `s` of `D(X)`, the character of `P(λ)(K)` for the unit `u` is `u ^ ⟨2ρ_P, ν(s)⟩`, where `ν(s)`
is the cocharacter with `⟨χ, ν(s)⟩ = -v(χ(s))`. For `u = q` this is `δ_P(s)`. The exponent is
`∑ χ, dim 𝔤_χ * ⟨χ, ν(s)⟩` by `BialgHom.pairing_unipotentDetWeight`. -/
theorem parabolicModulusChar_mapDomain (u : Aˣ) (s : WithConv (MonoidAlgebra K X →ₐ[K] K)) :
    (π.cocharacter ψ).parabolicModulusChar u
        ⟨π.mapDomain s, levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ s)⟩ =
      u ^ DiagonalizableGroup.pairing (π.unipotentDetWeight ψ)
        ((normalizedValuation K).comp (DiagonalizableGroup.charOfPoint s.ofConv))⁻¹ := by
  rw [parabolicModulusChar_apply, unipotentAdjointDet_mapDomain,
    DiagonalizableGroup.pairing_inv_right, DiagonalizableGroup.pairing_def, MonoidHom.comp_apply]

/-- **The modulus character along a cocharacter** `μ` of `D(X)`: at `μ(x)` the character of
`P(λ)(K)` for the unit `u` is `u ^ (-⟨2ρ_P, μ⟩ * v(x))`. For `u = q` and a uniformizer `x` this is
`δ_P(μ(x)) = q ^ (-⟨2ρ_P, μ⟩)`. -/
theorem parabolicModulusChar_pointsHom_cocharacter (u : Aˣ) (μ : X →* Multiplicative ℤ) (x : Kˣ)
    (h : pointsHom K (π.cocharacter μ) x ∈ parabolic K (π.cocharacter ψ)) :
    (π.cocharacter ψ).parabolicModulusChar u ⟨pointsHom K (π.cocharacter μ) x, h⟩ =
      u ^ (-DiagonalizableGroup.pairing (π.unipotentDetWeight ψ) μ *
        (normalizedValuation K x).toAdd) := by
  rw [parabolicModulusChar_apply, unipotentAdjointDet_pointsHom_cocharacter, map_zpow, toAdd_zpow,
    smul_eq_mul, neg_mul]

end BialgHom
