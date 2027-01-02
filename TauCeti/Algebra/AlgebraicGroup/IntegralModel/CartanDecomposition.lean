/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Dominant
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# The Cartan decomposition for a smooth integral model

Let `O` be a henselian discrete valuation ring with finite residue field and fraction field `K`, and
let `𝒢` be a smooth affine model over `O`, with connected fibres, of an affine group `G` over `K`.
Let `λ` be a cocharacter of `𝒢` over `O` such that `P(λ)` and `P(-λ)` are parabolic subgroups of
`𝒢`. This file states the Cartan decomposition `G(K) = 𝒢(O) Z(λ)⁺ 𝒢(O)` for the subgroup `𝒢(O)` of
`G(K)`, where `Z(λ)⁺` consists of the elements of `Z(λ)(K)` which are positive for `𝒢(O)`
(`Subgroup.positiveSubmonoid`). In particular `G(K) = 𝒢(O) Z(λ)(K) 𝒢(O)`.

The file also proves that the double cosets `𝒢(O) μ(ϖ) 𝒢(O)` of different dominant cocharacters `μ`
of `𝒢` are disjoint. Here `ϖ` is a uniformizer, and `μ` is dominant if `P(λ) ⊆ P(μ)` and
`P(-λ) ⊆ P(-μ)`. This part holds over every discrete valuation ring `O`, and `P(λ)` and `P(-λ)` need
not be parabolic.

The hypothesis on the fibres holds for a reductive model, by
`TauCeti.IntegralModel.SmoothModel.IsReductive.hasConnectedFibers`. In that case `𝒢(O)` is a
hyperspecial subgroup of `G(K)`.

## Main results

* `TauCeti.IntegralModel.SmoothModel.integralPoints_mul_positiveSubmonoid_mul_integralPoints_eq_univ`:
  the Cartan decomposition `G(K) = 𝒢(O) Z(λ)⁺ 𝒢(O)` for the integral points of a smooth model.
* `TauCeti.IntegralModel.SmoothModel.integralPoints_mul_levi_mul_integralPoints_eq_univ`: the
  decomposition `G(K) = 𝒢(O) Z(λ)(K) 𝒢(O)`.
* `TauCeti.IntegralModel.SmoothModel.mem_doubleCoset_integralPoints_iff_hasRelativePosition`: the
  double coset `𝒢(O) μ(ϖ) 𝒢(O)` consists of the points of relative position `μ`.
* `TauCeti.IntegralModel.SmoothModel.eq_of_mem_doubleCoset_integralPoints`: different dominant
  cocharacters have different double cosets.
-/

public section

open CategoryTheory TauCeti.Cocharacter TauCeti.HopfAlgebra IsLocalRing
open scoped Pointwise TensorProduct

namespace TauCeti.IntegralModel.SmoothModel

universe u

/-- The base change to `K` of the coordinate ring of a smooth model with connected fibres has
connected spectrum. -/
private theorem HasConnectedFibers.connectedSpace_baseChange {O K : Type u} [CommRing O]
    [IsLocalRing O] [Field K] [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    {𝒢 : SmoothModel O K H} (h𝒢 : 𝒢.HasConnectedFibers) :
    ConnectedSpace (PrimeSpectrum (K ⊗[O] 𝒢.coord)) :=
  ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
    ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso.symm) h𝒢.genericFiber).connectedSpace

section Existence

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
  have := h𝒢.connectedSpace_baseChange
  let φ := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
  have hφ : Function.Surjective φ :=
    fun a ↦ ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso a⟩
  have hψ : Function.Surjective (BialgHom.mapDomain (A := K) φ) := fun g ↦
    ((BialgEquiv.mapDomainMulEquiv (_root_.CommHopfAlgCat.ofIso
      ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso.symm))).surjective g).imp fun _ h ↦ by
        rwa [BialgEquiv.mapDomainMulEquiv_apply,
          FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso] at h
  rw [integralPoints_eq_map]
  refine Subgroup.map_mul_positiveSubmonoid_mul_map_eq_univ (φ := (levi K _).subtype) hψ
    (fun z ↦ ⟨⟨_, (mem_levi_iff_of_surjective φ hφ _ _).mp z.property⟩, rfl⟩) ?_
  rw [BialgHom.oppositeCocharacter_comp, ← BialgHom.unipotent_eq_comap_of_surjective φ hφ,
    ← BialgHom.unipotent_eq_comap_of_surjective φ hφ]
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

end Existence

section DistinctDoubleCosets

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 : SmoothModel O K H}

/-- **Double cosets of `𝒢(O)` are relative positions.** Let `m` be a cocharacter of the model `𝒢`
and let `ϖ` be a uniformizer. A point of `G(K)` lies in the double coset `𝒢(O) m(ϖ) 𝒢(O)` exactly
when it has relative position `m`, as a point of `𝒢` with values in `K`. Here `G` is identified with
the generic fibre of `𝒢`. -/
theorem mem_doubleCoset_integralPoints_iff_hasRelativePosition
    {m : 𝒢.coord →ₐc[O] LaurentPolynomial O} {ϖ : O} (hϖ : Irreducible ϖ) {t : Kˣ}
    (ht : algebraMap O K ϖ = t) {g : WithConv (H →ₐ[K] K)} :
    g ∈ DoubleCoset.doubleCoset (pointsHom K ((m.baseChangeCocharacter K).comp
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)) t)
        𝒢.integralPoints 𝒢.integralPoints ↔
      HasRelativePosition O m ((AlgHom.baseChangePointsMulEquiv (k := O) (R := K)).symm
        (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g)) := by
  let ι := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
  let ι' := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
  let e := AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := 𝒢.coord) (R := K)
  let Φ : WithConv (H →ₐ[K] K) →* WithConv (𝒢.coord →ₐ[O] K) :=
    e.symm.toMonoidHom.comp (BialgHom.mapDomain ι)
  have hι : ι'.comp ι = BialgHom.id K _ := BialgHom.ext fun x ↦
    FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply _ x
  have hΦ : Function.Injective Φ := e.symm.injective.comp <|
    BialgHom.mapDomain_injective_of_surjective ι fun a ↦
      ⟨ι' a, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply _ a⟩
  have hm : Φ (pointsHom K ((m.baseChangeCocharacter K).comp ι') t) = pointsHom K m t := by
    refine (MulEquiv.symm_apply_eq e).mpr ?_
    rw [baseChangePointsMulEquiv_pointsHom, ← pointsHom_comp, BialgHom.comp_assoc, hι,
      BialgHom.comp_id]
  -- `Φ` maps `𝒢(O)` onto the points of `𝒢` with values in `O`.
  have hO : Φ '' 𝒢.integralPoints =
      (AlgHom.mapValue (H := 𝒢.coord) (IsScalarTower.toAlgHom O O K)).range := by
    have h : Φ.comp 𝒢.integralPointsHom = AlgHom.mapValue (IsScalarTower.toAlgHom O O K) := by
      ext x a
      simpa [Φ, e, ι] using 𝒢.integralPointsHom_apply x a
    rw [← h, MonoidHom.range_comp, 𝒢.range_integralPointsHom, Subgroup.coe_map]
  rw [hasRelativePosition_iff_mem_doubleCoset hϖ ht, ← hm, ← hO]
  exact (DoubleCoset.mem_doubleCoset_image_iff hΦ _ _ _ _).symm

/-- **Different dominant cocharacters have different double cosets.** Let `𝒢` be a smooth model of
`G` with connected fibres, for instance a reductive model, and let `l` be a cocharacter of `𝒢`. Let
`m` and `m'` be cocharacters of `𝒢` which are dominant for `l`: the dynamic parabolic subgroups
satisfy `P(l) ⊆ P(m)` and `P(-l) ⊆ P(-m)`, and likewise for `m'`. If a point of `G(K)` lies in both
double cosets `𝒢(O) m(ϖ) 𝒢(O)` and `𝒢(O) m'(ϖ) 𝒢(O)`, for a uniformizer `ϖ`, then `m = m'`. -/
theorem eq_of_mem_doubleCoset_integralPoints [IsFractionRing O K] (h𝒢 : 𝒢.HasConnectedFibers)
    {l m m' : 𝒢.coord →ₐc[O] LaurentPolynomial O}
    (hm : parabolicDefiningHopfIdeal m ≤ parabolicDefiningHopfIdeal l)
    (hm₀ : parabolicDefiningHopfIdeal m.oppositeCocharacter ≤
      parabolicDefiningHopfIdeal l.oppositeCocharacter)
    (hm' : parabolicDefiningHopfIdeal m' ≤ parabolicDefiningHopfIdeal l)
    (hm'₀ : parabolicDefiningHopfIdeal m'.oppositeCocharacter ≤
      parabolicDefiningHopfIdeal l.oppositeCocharacter)
    {ϖ : O} (hϖ : Irreducible ϖ) {t : Kˣ} (ht : algebraMap O K ϖ = t) {g : WithConv (H →ₐ[K] K)}
    (hg : g ∈ DoubleCoset.doubleCoset (pointsHom K ((m.baseChangeCocharacter K).comp
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)) t)
      𝒢.integralPoints 𝒢.integralPoints)
    (hg' : g ∈ DoubleCoset.doubleCoset (pointsHom K ((m'.baseChangeCocharacter K).comp
      (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)) t)
      𝒢.integralPoints 𝒢.integralPoints) : m = m' := by
  have := h𝒢.connectedSpace_baseChange
  exact ((mem_doubleCoset_integralPoints_iff_hasRelativePosition hϖ ht).mp
    hg).eq_of_parabolicDefiningHopfIdeal_le
      ((mem_doubleCoset_integralPoints_iff_hasRelativePosition hϖ ht).mp hg') hm hm₀ hm' hm'₀

end DistinctDoubleCosets

end TauCeti.IntegralModel.SmoothModel
