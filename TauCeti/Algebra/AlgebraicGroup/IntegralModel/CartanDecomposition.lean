/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic

/-!
# The Cartan decomposition for a smooth integral model

Let `O` be a henselian discrete valuation ring with finite residue field and fraction field `K`, and
let `𝒢` be a smooth affine model over `O`, with connected fibres, of an affine group `G` over `K`.
Let `λ` be a cocharacter of `𝒢` over `O` such that `P(λ)` and `P(-λ)` are parabolic subgroups of
`𝒢`. This file states the Cartan decomposition `G(K) = 𝒢(O) Z(λ)⁺ 𝒢(O)` for the subgroup `𝒢(O)` of
`G(K)`, where `Z(λ)⁺` consists of the elements of `Z(λ)(K)` which are positive for `𝒢(O)`
(`Subgroup.positiveSubmonoid`). In particular `G(K) = 𝒢(O) Z(λ)(K) 𝒢(O)`.

The hypothesis on the fibres holds for a reductive model, by
`TauCeti.IntegralModel.SmoothModel.IsReductive.hasConnectedFibers`. In that case `𝒢(O)` is a
hyperspecial subgroup of `G(K)`.

## Main results

* `TauCeti.IntegralModel.SmoothModel.integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ`:
  the Cartan decomposition `G(K) = 𝒢(O) Z(λ)⁺ 𝒢(O)` for the integral points of a smooth model.
* `TauCeti.IntegralModel.SmoothModel.integralPoints_mul_levi_mul_integralPoints_eq_univ`: the
  decomposition `G(K) = 𝒢(O) Z(λ)(K) 𝒢(O)`.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing
open scoped Pointwise TensorProduct

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianLocalRing O] [Finite (ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 : SmoothModel O K H}

/-- **Cartan decomposition** for a smooth model `𝒢` of `G` with connected fibres, for instance a
reductive model. Let `λ` be a cocharacter of `𝒢` such that `P(λ)` and `P(-λ)` are parabolic
subgroups of `𝒢`. Then `G(K) = 𝒢(O) Z(λ)⁺ 𝒢(O)`, where `Z(λ)⁺` is the submonoid of positive elements
of `Z(λ)(K)` for `𝒢(O)`. Here `λ` is regarded as a cocharacter of `G` by means of the identification
of `G` with the generic fibre of `𝒢`. -/
theorem integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ (h𝒢 : 𝒢.HasConnectedFibers)
    {l : 𝒢.coord →ₐc[O] LaurentPolynomial O}
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter)) :
    let m : H →ₐc[K] LaurentPolynomial K := (l.baseChangeCocharacter K).comp
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)
    (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) *
      ((𝒢.integralPoints.positiveSubmonoid (unipotent K m) (unipotent K m.oppositeCocharacter)
        (levi K m).subtype).map (levi K m).subtype : Set (WithConv (H →ₐ[K] K))) *
      (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) = Set.univ := by
  intro m
  have : ConnectedSpace (PrimeSpectrum (ResidueField O ⊗[O] 𝒢.coord)) :=
    h𝒢.specialFiber.connectedSpace
  have : ConnectedSpace (PrimeSpectrum (K ⊗[O] 𝒢.coord)) :=
    ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
      ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso.symm) h𝒢.genericFiber).connectedSpace
  let φ := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
  have hφ : Function.Surjective φ :=
    fun a ↦ ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso a⟩
  have hU (l : K ⊗[O] 𝒢.coord →ₐc[K] LaurentPolynomial K) :
      (unipotent K (l.comp φ)).comap (BialgHom.mapDomain φ) = unipotent K l :=
    Subgroup.ext fun g ↦ (BialgHom.mem_unipotent_iff_of_surjective φ hφ l g).symm
  have hψ : Function.Surjective (BialgHom.mapDomain (A := K) φ) := by
    let e := BialgEquiv.mapDomainMulEquiv (A := K)
      (CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso))
    exact (funext (BialgEquiv.mapDomainMulEquiv_symm_apply _) :
      ⇑e.symm = BialgHom.mapDomain φ) ▸ e.symm.surjective
  rw [integralPoints_eq_map]
  refine Subgroup.map_mul_positiveSubmonoid_mul_map_eq_univ (φ := (levi K _).subtype) hψ
    (fun z ↦ ⟨⟨_, (mem_levi_iff_of_surjective φ hφ _ _).mp z.property⟩, rfl⟩) ?_
  rw [BialgHom.oppositeCocharacter_comp, hU, hU]
  exact Cocharacter.integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ K hl hl'

/-- **Cartan decomposition** `G(K) = 𝒢(O) Z(λ)(K) 𝒢(O)` for a smooth model `𝒢` of `G` with connected
fibres, for instance a reductive model, and a cocharacter `λ` of `𝒢` such that `P(λ)` and `P(-λ)`
are parabolic subgroups of `𝒢`. Here `λ` is regarded as a cocharacter of `G` by means of the
identification of `G` with the generic fibre of `𝒢`. -/
theorem integralPoints_mul_levi_mul_integralPoints_eq_univ (h𝒢 : 𝒢.HasConnectedFibers)
    {l : 𝒢.coord →ₐc[O] LaurentPolynomial O}
    (hl : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver O (.of O 𝒢.coord)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter)) :
    (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) *
      (levi K ((l.baseChangeCocharacter K).comp
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)) :
          Set (WithConv (H →ₐ[K] K))) *
      (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) = Set.univ :=
  Set.eq_univ_of_univ_subset <|
    (integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ h𝒢 hl hl').ge.trans <| by
      gcongr
      rintro _ ⟨z, -, rfl⟩
      exact z.property

end TauCeti.IntegralModel.SmoothModel
