/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.RepresentationTheory.Coinvariants.Congr
public import TauCeti.RepresentationTheory.Coinvariants.Restriction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cocharacters over an extension of a splitting field

Let `T = Spec H` be an affine group over a field `k` that splits over an extension `L` of `k`, and
let `K` be an extension of `L`. Every character of `T` over `K` comes from a unique character over
`L`, so the cocharacter groups of `T` over `L` and over `K` are the same. If `L` and `K` are normal
over `k`, the identification is compatible with the restriction `Gal(K/k) → Gal(L/k)`, which is
surjective, so the coinvariants of the two Galois groups are the same too. This allows one to
compare constructions that use different splitting fields, with the algebraic closure of `k` as a
common target.

A point `t` of `T` with values in an extension `N` of `L`, together with a homomorphism
`o : Nˣ → ℤ`, defines the cocharacter `χ ↦ o (χ(t))` over `L`. It depends on the embedding of `L`
into `N`. The main result says that its class in the coinvariants over `K` depends neither on this
embedding nor on `L`.

## Main definitions

* `TauCeti.MultiplicativeType.cocharacterScalarTowerEquiv`: the isomorphism from the cocharacters
  over `L` to those over `K`.
* `TauCeti.MultiplicativeType.coinvariantsScalarTowerEquiv`: the induced isomorphism of the
  coinvariants of `Gal(L/k)` with those of `Gal(K/k)`.

## Main results

* `TauCeti.MultiplicativeType.cocharacterScalarTowerEquiv_cocharacterRepresentation`: compatibility
  with the Galois actions.
* `TauCeti.MultiplicativeType.cocharacterScalarTowerEquiv_cocharacterScalarTowerEquiv`,
  `TauCeti.MultiplicativeType.coinvariantsScalarTowerEquiv_coinvariantsScalarTowerEquiv`:
  transitivity in towers.
* `TauCeti.MultiplicativeType.coinvariantsScalarTowerEquiv_map`: naturality in the group.
* `TauCeti.MultiplicativeType.coinvariantsMk_cocharacterScalarTowerEquiv_cocharacterOfPoint`: the
  class of the cocharacter of a point does not depend on the splitting field or on its embedding.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

open Representation WithConv
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Equiv

variable {k L H : Type*} (K : Type*) [CommRing k] [CommRing L] [IsDomain L] [CommRing K]
  [ConnectedSpace (PrimeSpectrum K)] [CommRing H] [HopfAlgebra k H] [Algebra k L] [Algebra k K]
  [Algebra L K] [IsScalarTower k L K] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H)

/-- **Cocharacters over an extension `K` of a splitting field `L`** are the same as cocharacters
over `L`, because the characters are the same. -/
noncomputable def cocharacterScalarTowerEquiv :
    CocharacterGroup k L H ≃+ CocharacterGroup k K H :=
  ((groupLikeScalarTowerEquiv (K := K) hsplit).toAdditive.toIntLinearEquiv.symm.dualMap).toAddEquiv

/-- The cocharacter over `K` that corresponds to `λ` pairs with the extension of a character `χ`
over `L` as `λ` does with `χ`. -/
@[simp]
theorem cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom
    (l : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    cocharacterScalarTowerEquiv K hsplit l (.ofMul (groupLikeScalarTowerHom χ)) =
      l (.ofMul χ) := by
  simp [cocharacterScalarTowerEquiv, ← groupLikeScalarTowerEquiv_apply hsplit]

/-- The cocharacter over `L` that corresponds to `λ` is the restriction of `λ` to the characters
over `L`. -/
@[simp]
theorem cocharacterScalarTowerEquiv_symm_apply_ofMul (l : CocharacterGroup k K H)
    (χ : CharacterGroup k L H) :
    (cocharacterScalarTowerEquiv K hsplit).symm l (.ofMul χ) =
      l (.ofMul (groupLikeScalarTowerHom χ)) := by
  obtain ⟨l, rfl⟩ := (cocharacterScalarTowerEquiv K hsplit).surjective l
  rw [AddEquiv.symm_apply_apply, cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom]

variable {K} in
/-- To compare a cocharacter over `K` with the one that corresponds to a cocharacter over `L`, it
suffices to compare their pairings with the characters over `L`. -/
theorem cocharacterScalarTowerEquiv_eq_iff {l : CocharacterGroup k L H}
    {l' : CocharacterGroup k K H} :
    cocharacterScalarTowerEquiv K hsplit l = l' ↔
      ∀ χ : CharacterGroup k L H, l (.ofMul χ) = l' (.ofMul (groupLikeScalarTowerHom χ)) := by
  rw [← AddEquiv.eq_symm_apply, LinearMap.ext_iff, Additive.ofMul.surjective.forall]
  simp only [cocharacterScalarTowerEquiv_symm_apply_ofMul]

/-- If `K = L`, the isomorphism is the identity. -/
@[simp]
theorem cocharacterScalarTowerEquiv_self (l : CocharacterGroup k L H) :
    cocharacterScalarTowerEquiv L hsplit l = l :=
  (cocharacterScalarTowerEquiv_eq_iff hsplit).2 fun χ ↦ by
    rw [GroupLike.groupLikeScalarTowerHom_self]

/-- **Transitivity** in a tower `L → L' → K`. -/
@[simp]
theorem cocharacterScalarTowerEquiv_cocharacterScalarTowerEquiv {L' : Type*} [CommRing L']
    [IsDomain L'] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L'] [Algebra L' K]
    [IsScalarTower k L' K] [IsScalarTower L L' K] [Module.IsTorsionFree L' (L' ⊗[k] H)]
    (hsplit' : SplitsOver k L' H) (l : CocharacterGroup k L H) :
    cocharacterScalarTowerEquiv K hsplit' (cocharacterScalarTowerEquiv L' hsplit l) =
      cocharacterScalarTowerEquiv K hsplit l :=
  ((cocharacterScalarTowerEquiv_eq_iff hsplit).2 fun χ ↦ by
    rw [← GroupLike.groupLikeScalarTowerHom_groupLikeScalarTowerHom (L' := L'),
      cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom,
      cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom]).symm

/-- **Naturality in the group.** -/
theorem cocharacterScalarTowerEquiv_cocharacterMap {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (l : CocharacterGroup k L H') :
    cocharacterScalarTowerEquiv K hsplit (cocharacterMap L φ l) =
      cocharacterMap K φ (cocharacterScalarTowerEquiv K hsplit' l) := by
  refine (cocharacterScalarTowerEquiv_eq_iff hsplit).2 fun χ ↦ ?_
  rw [cocharacterMap_apply_ofMul, cocharacterMap_apply_ofMul, characterMap_def, characterMap_def,
    ← BialgHom.groupLikeScalarTowerHom_mapGroupLike,
    cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom]

end Equiv

section Normal

variable {k L H : Type*} (K : Type*) [Field k] [Field L] [Field K] [CommRing H] [HopfAlgebra k H]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K] [Normal k L]
  (hsplit : SplitsOver k L H)

/-- **Compatibility with the Galois actions**: an automorphism of `K` over `k` acts on cocharacters
over `L` through its restriction to `L`. -/
theorem cocharacterScalarTowerEquiv_cocharacterRepresentation (σ : K ≃ₐ[k] K)
    (l : CocharacterGroup k L H) :
    cocharacterScalarTowerEquiv K hsplit
        (cocharacterRepresentation k L H (AlgEquiv.restrictNormalHom L σ) l) =
      cocharacterRepresentation k K H σ (cocharacterScalarTowerEquiv K hsplit l) := by
  refine (cocharacterScalarTowerEquiv_eq_iff hsplit).2 fun χ ↦ ?_
  rw [AlgEquiv.cocharacterRepresentation_apply_ofMul,
    AlgEquiv.cocharacterRepresentation_apply_ofMul, ← map_inv,
    ← groupLikeScalarTowerEquiv_apply hsplit, ← groupLikeScalarTowerEquiv_smul hsplit
      σ⁻¹ (AlgEquiv.restrictNormalHom L σ⁻¹) fun a ↦
        (AlgEquiv.restrictNormal_commutes σ⁻¹ L a).symm,
    groupLikeScalarTowerEquiv_apply,
    cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom]

variable [Normal k K]

/-- **Coinvariants of cocharacters over an extension of a splitting field.** Let `K / L / k` be a
tower of fields with `L` and `K` normal over `k`. If `Spec H` splits over `L`, the coinvariants of
`Gal(L/k)` on the cocharacters over `L` are isomorphic to those of `Gal(K/k)` on the cocharacters
over `K`. -/
noncomputable def coinvariantsScalarTowerEquiv :
    (cocharacterRepresentation k L H).Coinvariants ≃+
      (cocharacterRepresentation k K H).Coinvariants :=
  let ρ := cocharacterRepresentation k L H
  let ψ : (K ≃ₐ[k] K) →* (L ≃ₐ[k] L) := AlgEquiv.restrictNormalHom L
  let ρ' : Representation ℤ (K ≃ₐ[k] K) (CocharacterGroup k L H) := ρ.comp ψ
  let e : ρ'.Equiv (cocharacterRepresentation k K H) :=
    .mk (cocharacterScalarTowerEquiv K hsplit).toIntLinearEquiv fun σ ↦ LinearMap.ext fun l ↦
      cocharacterScalarTowerEquiv_cocharacterRepresentation K hsplit σ l
  (LinearEquiv.ofBijective _ (Coinvariants.compMap_bijective ρ ψ rfl fun g ↦
    have ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective K g
    ⟨σ, congrArg ρ hσ⟩)).symm.toAddEquiv.trans (Coinvariants.congr e).toAddEquiv

/-- The isomorphism sends the class of a cocharacter over `L` to the class of the corresponding
cocharacter over `K`. -/
@[simp]
theorem coinvariantsScalarTowerEquiv_mk (l : CocharacterGroup k L H) :
    coinvariantsScalarTowerEquiv K hsplit (Coinvariants.mk _ l) =
      Coinvariants.mk _ (cocharacterScalarTowerEquiv K hsplit l) := by
  let ρ := cocharacterRepresentation k L H
  let ψ : (K ≃ₐ[k] K) →* (L ≃ₐ[k] L) := AlgEquiv.restrictNormalHom L
  -- The first isomorphism is the inverse of the map induced by the identity.
  have h (hb : Function.Bijective (Coinvariants.compMap ρ ψ rfl)) :
      (LinearEquiv.ofBijective _ hb).symm (Coinvariants.mk ρ l) = Coinvariants.mk (ρ.comp ψ) l := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, Coinvariants.compMap_mk]
  simp [coinvariantsScalarTowerEquiv, h, ρ, ψ]

/-- The inverse sends the class of a cocharacter over `K` to the class of the corresponding
cocharacter over `L`. -/
@[simp]
theorem coinvariantsScalarTowerEquiv_symm_mk (l : CocharacterGroup k K H) :
    (coinvariantsScalarTowerEquiv K hsplit).symm (Coinvariants.mk _ l) =
      Coinvariants.mk _ ((cocharacterScalarTowerEquiv K hsplit).symm l) := by
  rw [AddEquiv.symm_apply_eq, coinvariantsScalarTowerEquiv_mk, AddEquiv.apply_symm_apply]

/-- If `K = L`, the isomorphism of coinvariants is the identity. -/
@[simp]
theorem coinvariantsScalarTowerEquiv_self (c : (cocharacterRepresentation k L H).Coinvariants) :
    coinvariantsScalarTowerEquiv L hsplit c = c := by
  obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ c
  rw [coinvariantsScalarTowerEquiv_mk, cocharacterScalarTowerEquiv_self]

/-- **Transitivity** of the isomorphisms of coinvariants in a tower `L → L' → K`. -/
@[simp]
theorem coinvariantsScalarTowerEquiv_coinvariantsScalarTowerEquiv {L' : Type*} [Field L']
    [Algebra k L'] [Normal k L'] [Algebra L L'] [IsScalarTower k L L'] [Algebra L' K]
    [IsScalarTower k L' K] [IsScalarTower L L' K] (hsplit' : SplitsOver k L' H)
    (c : (cocharacterRepresentation k L H).Coinvariants) :
    coinvariantsScalarTowerEquiv K hsplit' (coinvariantsScalarTowerEquiv L' hsplit c) =
      coinvariantsScalarTowerEquiv K hsplit c := by
  obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ c
  rw [coinvariantsScalarTowerEquiv_mk, coinvariantsScalarTowerEquiv_mk,
    coinvariantsScalarTowerEquiv_mk, cocharacterScalarTowerEquiv_cocharacterScalarTowerEquiv]

/-- **Naturality in the group** of the isomorphism of coinvariants. -/
theorem coinvariantsScalarTowerEquiv_map {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (c : (cocharacterRepresentation k L H').Coinvariants) :
    coinvariantsScalarTowerEquiv K hsplit
        (Coinvariants.map _ _ (cocharacterIntertwiningMap L φ) c) =
      Coinvariants.map _ _ (cocharacterIntertwiningMap K φ)
        (coinvariantsScalarTowerEquiv K hsplit' c) := by
  obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ c
  rw [Coinvariants.map_mk, coinvariantsScalarTowerEquiv_mk, coinvariantsScalarTowerEquiv_mk,
    Coinvariants.map_mk, BialgHom.cocharacterIntertwiningMap_apply,
    BialgHom.cocharacterIntertwiningMap_apply, cocharacterScalarTowerEquiv_cocharacterMap]

end Normal

section Point

variable {k L L' N H : Type*} (K : Type*) [Field k] [Field L] [Field L'] [Field K] [CommRing N]
  [IsDomain N] [CommRing H] [HopfAlgebra k H] [Algebra k L] [Algebra k L'] [Algebra k K]
  [Algebra k N] [Algebra L K] [IsScalarTower k L K] [Algebra L' K] [IsScalarTower k L' K]
  [Algebra L N] [IsScalarTower k L N] [Algebra L' N] [IsScalarTower k L' N] [Normal k K]
  (hsplit : SplitsOver k L H) (hsplit' : SplitsOver k L' H) (o : Nˣ →* Multiplicative ℤ)
  (t : WithConv (H →ₐ[k] N))

omit [IsDomain N] [Algebra L' K] [IsScalarTower k L' K] [Algebra L' N] [IsScalarTower k L' N] in
/-- Let `K` and `N` map to an algebraically closed field `Ω`. Up to the action of `Gal(K/k)`, the
cocharacter over `K` attached to the cocharacter of a point `t` with values in `N` is described by
the values of the characters over `K` at the image of `t` in `T(Ω)`, without reference to `L`. -/
private theorem exists_cocharacterScalarTowerEquiv_apply {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω] (i : N →ₐ[k] Ω) (hK : SplitsOver k K H) :
    ∃ γ : K ≃ₐ[k] K, ∀ χ : CharacterGroup k K H, ∃ u : Nˣ,
      Units.map (i : N →* Ω) u = splitPointsMulEquiv Ω hK (AlgHom.mapValue i t) χ ∧
      cocharacterRepresentation k K H γ (cocharacterScalarTowerEquiv K hsplit
        (cocharacterOfPoint hsplit o t).toAdd) (.ofMul χ) = (o u).toAdd := by
  -- The embedding of `L` into `Ω` through `N` extends to `K`, and this extension differs from the
  -- given embedding of the normal extension `K` by an automorphism.
  have : Algebra.IsAlgebraic L K := .tower_top (K := k) L
  obtain ⟨j, hj⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K)
    (i.comp (IsScalarTower.toAlgHom k L N))
  let γ : K ≃ₐ[k] K := j.restrictNormal' K
  -- The values of `γ` and of the restriction of `j` to `L` are by definition those of the
  -- homomorphisms in the two lemmas.
  have hγ (a : L) : i (algebraMap L N a) =
      algebraMap K Ω ((γ : K →ₐ[k] K).comp (IsScalarTower.toAlgHom k L K) a) :=
    (DFunLike.congr_fun hj a).symm.trans (j.restrictNormal_commutes K (algebraMap L K a)).symm
  refine ⟨γ, fun χ ↦ ?_⟩
  obtain ⟨χ', hχ'⟩ := (groupLikeScalarTowerEquiv (K := K) hsplit).surjective (γ⁻¹ • χ)
  rw [groupLikeScalarTowerEquiv_apply] at hχ'
  refine ⟨splitPointsMulEquiv N hsplit t χ', Units.ext ?_, ?_⟩
  · rw [← smul_inv_smul γ χ, ← hχ', val_splitPointsMulEquiv_apply, ScalarAut.val_smul,
      val_groupLikeScalarTowerHom, ← ScalarAut.algebraTensorProductMap_eq_smul]
    have h := AlgHom.liftEquiv_rTensor_apply t.ofConv _ i hγ χ'.val
    rw [Algebra.TensorProduct.rTensor, ← AlgHom.id_comp (AlgHom.id k H),
      Algebra.TensorProduct.map_comp, AlgHom.comp_apply] at h
    simpa only [val_splitPointsMulEquiv_apply, Units.coe_map, MonoidHom.coe_ofClass,
      AlgHom.mapValue_apply, ofConv_toConv] using h.symm
  · rw [AlgEquiv.cocharacterRepresentation_apply_ofMul, ← hχ',
      cocharacterScalarTowerEquiv_apply_ofMul_groupLikeScalarTowerHom,
      toAdd_cocharacterOfPoint_apply_ofMul]

/-- **The class of the cocharacter of a point does not depend on the splitting field.** Let `T`
split over the extensions `L` and `L'` of `k`, both contained in the normal extension `K`, and let
`t` be a point of `T` with values in a domain `N` into which `L` and `L'` are embedded. The
cocharacters `χ ↦ o (χ(t))` over `L` and over `L'`, regarded as cocharacters over `K`, have the same
class in the coinvariants of `Gal(K/k)`. The case `L = L'` says that this class does not depend on
the embedding of `L` into `N`. -/
theorem coinvariantsMk_cocharacterScalarTowerEquiv_cocharacterOfPoint :
    Coinvariants.mk (cocharacterRepresentation k K H)
        (cocharacterScalarTowerEquiv K hsplit (cocharacterOfPoint hsplit o t).toAdd) =
      Coinvariants.mk (cocharacterRepresentation k K H)
        (cocharacterScalarTowerEquiv K hsplit' (cocharacterOfPoint hsplit' o t).toAdd) := by
  let Ω := AlgebraicClosure (FractionRing N)
  let _ : Algebra K Ω := (IsAlgClosed.lift : K →ₐ[k] Ω).toRingHom.toAlgebra
  have : IsScalarTower k K Ω := .of_algHom (IsAlgClosed.lift : K →ₐ[k] Ω)
  have hK : SplitsOver k K H := span_groupLike_eq_top_of_scalarTower hsplit
  let i := IsScalarTower.toAlgHom k N Ω
  have hi : Function.Injective i := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq N (FractionRing N) Ω,
      RingHom.coe_comp]
    exact (algebraMap (FractionRing N) Ω).injective.comp (IsFractionRing.injective N _)
  obtain ⟨γ, hγ⟩ := exists_cocharacterScalarTowerEquiv_apply K hsplit o t i hK
  obtain ⟨γ', hγ'⟩ := exists_cocharacterScalarTowerEquiv_apply K hsplit' o t i hK
  rw [← Coinvariants.mk_self_apply _ γ (cocharacterScalarTowerEquiv K hsplit _),
    ← Coinvariants.mk_self_apply _ γ' (cocharacterScalarTowerEquiv K hsplit' _)]
  refine congrArg _ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨u, hu, h⟩ := hγ χ
  obtain ⟨u', hu', h'⟩ := hγ' χ
  rw [h, h', Units.map_injective hi (hu.trans hu'.symm)]

end Point

end TauCeti.MultiplicativeType
