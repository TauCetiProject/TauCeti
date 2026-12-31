/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic

/-!
# Transport of homomorphisms along a map of extension fields

Let `A` and `B` be abelian varieties over a field `K`, and let `L` and `M` be extensions of `K`. A
`K`-algebra homomorphism `τ : L →ₐ[K] M` carries a homomorphism `f : A_L ⟶ B_L` to a homomorphism
`A_M ⟶ B_M`: extend scalars along `τ` and identify `(A_L)_M` with `A_M`. For `M = L` and `τ` an
automorphism, this is the action of `Gal(L/K)` on homomorphisms.

This is `AbelianVariety.homMapField`. It is characterized by the commutative square with the
projections `A_M ⟶ A_L` and `B_M ⟶ B_L` attached to `τ` (`AbelianVariety.baseChangeMap`), it is
compatible with the group law, with composition of homomorphisms and with composition of maps of
fields, and it carries the base change to `L` of a homomorphism over `K` to its base change to `M`.
On points, the transport of `f` applied to the transport of a point is the transport of the image of
the point. On endomorphisms the transport is a ring homomorphism `End(A_L) → End(A_M)`.

## Main definitions

* `AbelianVariety.homMapField`: the transport `Hom(A_L, B_L) → Hom(A_M, B_M)` along `τ`.
* `AbelianVariety.End.mapField`: the transport `End(A_L) → End(A_M)`, as a ring homomorphism.

## Main results

* `AbelianVariety.toSchemeHom_homMapField_baseChangeMap`: the square characterizing the transport.
* `AbelianVariety.homMapField_toAlgHom`: in a tower `K → L → M`, the transport is extension of
  scalars from `L` to `M`.
* `AbelianVariety.homMapField_baseChange`: the transport of the base change to `L` of a homomorphism
  over `K` is its base change to `M`.
* `AbelianVariety.homMapField_homMapField` and `AbelianVariety.homMapField_comp`: functoriality in
  the field and in the abelian varieties.
* `AbelianVariety.homMapField_injective` and `AbelianVariety.End.mapField_injective`: the
  transport is injective.
* `AbelianVariety.Points.baseChangeEquiv_mapHom_homMapField`: the effect on points.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}
variable {L M N : Type u} [Field L] [Algebra K L] [Field M] [Algebra K M] [Field N] [Algebra K N]

/-- **The transport of homomorphisms along a map of extension fields.** A homomorphism
`f : A_L ⟶ B_L` is carried by `τ : L →ₐ[K] M` to the homomorphism `A_M ⟶ B_M` obtained by extending
scalars along `τ`. It is a homomorphism for the pointwise group law. Its characterization is
`AbelianVariety.toSchemeHom_homMapField_baseChangeπ`. -/
noncomputable def homMapField (τ : L →ₐ[K] M) :
    (A.baseChange L ⟶ B.baseChange L) →* (A.baseChange M ⟶ B.baseChange M) :=
  letI := τ.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom τ
  (Hom.rightComp _ (B.baseChangeTowerIso L M).hom).comp <|
    (Hom.leftComp _ (A.baseChangeTowerIso L M).inv).comp <| Hom.baseChangeMonoidHom _ _ M

/-- The composite of the transport of `f` along `τ` with the projection to `B`. By
`AbelianVariety.Hom.ext_of_comp_baseChangeπ` this determines the transport. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_homMapField_baseChangeπ (τ : L →ₐ[K] M) (f : A.baseChange L ⟶ B.baseChange L) :
    Hom.toSchemeHom (homMapField τ f) ≫ B.baseChangeπ M =
      A.baseChangeMap τ ≫ Hom.toSchemeHom f ≫ B.baseChangeπ L := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algHom τ
  have hτ : IsScalarTower.toAlgHom K L M = τ := AlgHom.ext fun _ ↦ rfl
  simp only [homMapField, MonoidHom.comp_apply, Hom.rightComp_apply, Hom.leftComp_apply,
    Hom.baseChangeMonoidHom_apply, Hom.toSchemeHom_comp, Category.assoc,
    baseChangeTowerIso_hom_baseChangeπ, (isPullback_toSchemeHom_baseChange f M).w_assoc,
    baseChangeTowerIso_inv_baseChangeπ_assoc, hτ]

/-- **The transport of `f` along `τ` lies over `f`**, for the projections `A_M ⟶ A_L` and
`B_M ⟶ B_L` attached to `τ`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_homMapField_baseChangeMap (τ : L →ₐ[K] M)
    (f : A.baseChange L ⟶ B.baseChange L) :
    Hom.toSchemeHom (homMapField τ f) ≫ B.baseChangeMap τ =
      A.baseChangeMap τ ≫ Hom.toSchemeHom f := by
  apply (B.isPullback_baseChangeπ L).hom_ext
  · simp only [Category.assoc, baseChangeMap_baseChangeπ, toSchemeHom_homMapField_baseChangeπ]
  · simp only [Category.assoc, baseChangeMap_hom, Hom.toSchemeHom_comp_hom,
      reassoc_of% Hom.toSchemeHom_comp_hom (homMapField τ f)]

/-- In a tower `K → L → M`, transport along `L → M` is extension of scalars from `L` to `M`. -/
theorem homMapField_toAlgHom [Algebra L M] [IsScalarTower K L M]
    (f : A.baseChange L ⟶ B.baseChange L) :
    homMapField (IsScalarTower.toAlgHom K L M) f = (A.baseChangeTowerIso L M).inv ≫
      Hom.baseChange f M ≫ (B.baseChangeTowerIso L M).hom := by
  apply Hom.ext_of_comp_baseChangeπ
  simp only [toSchemeHom_homMapField_baseChangeπ, Hom.toSchemeHom_comp, Category.assoc,
    baseChangeTowerIso_hom_baseChangeπ, (isPullback_toSchemeHom_baseChange f M).w_assoc,
    baseChangeTowerIso_inv_baseChangeπ_assoc]

/-- In a tower `K → L → M`, transport along `L → M` is bijective if and only if extension of scalars
from `L` to `M` is. -/
theorem homMapField_toAlgHom_bijective_iff [Algebra L M] [IsScalarTower K L M] :
    Function.Bijective (homMapField (IsScalarTower.toAlgHom K L M) :
        (A.baseChange L ⟶ B.baseChange L) → (A.baseChange M ⟶ B.baseChange M)) ↔
      Function.Bijective fun f : A.baseChange L ⟶ B.baseChange L ↦ Hom.baseChange f M := by
  rw [← ((A.baseChangeTowerIso L M).homCongr (B.baseChangeTowerIso L M)).bijective.of_comp_iff']
  exact Iff.of_eq (congrArg _ (funext homMapField_toAlgHom))

/-- The base change to `L` of a homomorphism over `K` is carried to its base change to `M`, along
every map `L → M` of extensions of `K`. -/
@[simp]
theorem homMapField_baseChange (τ : L →ₐ[K] M) (f : A ⟶ B) :
    homMapField τ (Hom.baseChange f L) = Hom.baseChange f M := by
  apply Hom.ext_of_comp_baseChangeπ
  rw [toSchemeHom_homMapField_baseChangeπ, (isPullback_toSchemeHom_baseChange f L).w,
    (isPullback_toSchemeHom_baseChange f M).w, baseChangeMap_baseChangeπ_assoc]

/-- Transport along the identity of `L` is the identity. -/
@[simp]
theorem homMapField_algHom_id (f : A.baseChange L ⟶ B.baseChange L) :
    homMapField (AlgHom.id K L) f = f := by
  apply Hom.ext_of_comp_baseChangeπ
  rw [toSchemeHom_homMapField_baseChangeπ, baseChangeMap_id, Category.id_comp]

/-- Transport along `τ` and then along `σ` is transport along `σ ∘ τ`. -/
@[simp]
theorem homMapField_homMapField (σ : M →ₐ[K] N) (τ : L →ₐ[K] M)
    (f : A.baseChange L ⟶ B.baseChange L) :
    homMapField σ (homMapField τ f) = homMapField (σ.comp τ) f := by
  apply Hom.ext_of_comp_baseChangeπ
  simp only [toSchemeHom_homMapField_baseChangeπ, baseChangeMap_comp_assoc]

/-- Transport preserves identities. -/
@[simp]
theorem homMapField_id (τ : L →ₐ[K] M) :
    homMapField τ (𝟙 (A.baseChange L)) = 𝟙 (A.baseChange M) := by
  rw [← Hom.baseChange_id, homMapField_baseChange, Hom.baseChange_id]

/-- Transport preserves multiplication by `n`. -/
@[simp]
theorem homMapField_mulBy (τ : L →ₐ[K] M) (n : ℤ) :
    homMapField τ (mulBy (A.baseChange L) n) = mulBy (A.baseChange M) n := by
  rw [← baseChange_mulBy, homMapField_baseChange, baseChange_mulBy]

/-- Transport preserves composition of homomorphisms. -/
@[simp]
theorem homMapField_comp (τ : L →ₐ[K] M) (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) :
    homMapField τ (f ≫ g) = homMapField τ f ≫ homMapField τ g := by
  apply Hom.ext_of_comp_baseChangeπ
  simp only [toSchemeHom_homMapField_baseChangeπ, Hom.toSchemeHom_comp, Category.assoc,
    toSchemeHom_homMapField_baseChangeMap_assoc]

/-- Transport of homomorphisms along a map of extension fields is injective. -/
theorem homMapField_injective (τ : L →ₐ[K] M) :
    Function.Injective (homMapField τ :
      (A.baseChange L ⟶ B.baseChange L) → (A.baseChange M ⟶ B.baseChange M)) := by
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower K L M := .of_algHom τ
  have hτ : IsScalarTower.toAlgHom K L M = τ := AlgHom.ext fun _ ↦ rfl
  intro f g h
  rw [← hτ, homMapField_toAlgHom, homMapField_toAlgHom, cancel_epi, cancel_mono] at h
  exact Hom.baseChange_injective _ _ M h

/-- Two homomorphisms with the same transport along a map of extension fields are equal. -/
@[simp]
theorem homMapField_inj (τ : L →ₐ[K] M) {f g : A.baseChange L ⟶ B.baseChange L} :
    homMapField τ f = homMapField τ g ↔ f = g :=
  (homMapField_injective τ).eq_iff

/-- **The transport of endomorphisms along a map of extension fields**, as a homomorphism of rings
`End(A_L) → End(A_M)`. On the underlying homomorphisms it is `AbelianVariety.homMapField`. -/
noncomputable def End.mapField (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    End (A.baseChange L) →+* End (A.baseChange M) where
  toFun x := ofHom (homMapField τ (toHom x))
  map_one' := toHom_injective (by simp)
  map_mul' x y := toHom_injective (by simp)
  map_zero' := toHom_injective (by simp)
  map_add' x y := toHom_injective (by simp)

/-- The homomorphism underlying the transport of an endomorphism is its transport as a
homomorphism. -/
@[simp]
theorem End.toHom_mapField (τ : L →ₐ[K] M) (x : End (A.baseChange L)) :
    toHom (mapField A τ x) = homMapField τ (toHom x) :=
  toHom_ofHom _

/-- Transport of an endomorphism, read back in the endomorphism ring. -/
@[simp]
theorem End.mapField_ofHom (τ : L →ₐ[K] M) (f : A.baseChange L ⟶ A.baseChange L) :
    mapField A τ (ofHom f) = ofHom (homMapField τ f) :=
  toHom_injective (by simp)

/-- Transport of endomorphisms along a map of extension fields is injective. -/
theorem End.mapField_injective (τ : L →ₐ[K] M) : Function.Injective (mapField A τ) :=
  fun x y h ↦ toHom_injective <| homMapField_injective τ <| by simpa using congrArg toHom h

/-- Two endomorphisms with the same transport along a map of extension fields are equal. -/
@[simp]
theorem End.mapField_inj (τ : L →ₐ[K] M) {x y : End (A.baseChange L)} :
    mapField A τ x = mapField A τ y ↔ x = y :=
  (mapField_injective τ).eq_iff

/-- The base change to `L` of an endomorphism over `K` is carried to its base change to `M`. -/
@[simp]
theorem End.mapField_baseChange (τ : L →ₐ[K] M) (x : End A) :
    mapField A τ (baseChange A L x) = baseChange A M x :=
  toHom_injective (by simp)

/-- Transport of endomorphisms along the identity of `L` is the identity. -/
@[simp]
theorem End.mapField_id : mapField A (AlgHom.id K L) = RingHom.id _ :=
  RingHom.ext fun _ ↦ toHom_injective (by simp)

/-- Transport of endomorphisms along `τ` and then along `σ` is transport along `σ ∘ τ`. -/
@[simp]
theorem End.mapField_mapField (σ : M →ₐ[K] N) (τ : L →ₐ[K] M) (x : End (A.baseChange L)) :
    mapField A σ (mapField A τ x) = mapField A (σ.comp τ) x :=
  toHom_injective (by simp)

/-- **The effect of transport on points.** With points of `A_L` over `L` read in `A(L)`, and points
of `A_M` over `M` read in `A(M)`, the transport of `f` along `τ` takes `τ(P)` to `τ(f(P))`. -/
theorem Points.baseChangeEquiv_mapHom_homMapField (τ : L →ₐ[K] M)
    (f : A.baseChange L ⟶ B.baseChange L) (P : (A.baseChange L).Points L) :
    baseChangeEquiv B M M (mapHom M (homMapField τ f)
      ((baseChangeEquiv A M M).symm (map τ (baseChangeEquiv A L L P)))) =
      map τ (baseChangeEquiv B L L (mapHom L f P)) := by
  let Q := (baseChangeEquiv A M M).symm (map τ (baseChangeEquiv A L L P))
  have hQ : Q.toMul.left ≫ A.baseChangeMap τ =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ P.toMul.left := by
    apply (A.isPullback_baseChangeπ L).hom_ext
    · simp only [Q, Category.assoc, baseChangeMap_baseChangeπ, ← toMul_baseChangeEquiv_left,
        AddEquiv.apply_symm_apply, toMul_map_left]
    · rw [Category.assoc, baseChangeMap_hom, Category.assoc, reassoc_of% Over.w Q.toMul,
        Over.w P.toMul]
      -- Both structure morphisms are the spectrum of an identity map.
      exact (congr($(Spec.map_id _) ≫ _).trans (Category.id_comp _)).trans
        (congr(_ ≫ $(Spec.map_id _)).trans (Category.comp_id _)).symm
  ext1
  simp only [Q, toMul_baseChangeEquiv_left, toMul_mapHom, Over.comp_left, Category.assoc,
    toSchemeHom_homMapField_baseChangeπ, reassoc_of% hQ, toMul_map_left]

end TauCeti.AlgebraicGeometry.AbelianVariety
