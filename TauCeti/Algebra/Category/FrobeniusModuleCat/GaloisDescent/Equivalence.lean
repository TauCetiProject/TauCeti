/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars

/-!
# The equivalence of categories of Galois descent for difference modules

Let `L/K` be an extension of fields with finite Galois group `G`, and let `σ` and `τ` be compatible
automorphisms of `K` and `L`. Let `γ` be the automorphism of `G` with `γ g ∘ τ = τ ∘ g` on `L`.
Difference modules over `(K, σ)` are equivalent to difference modules over `(L, τ)` with a
semilinear action `ρ` of `G` such that `ρ (γ g) ∘ Φ = Φ ∘ ρ g`. One functor extends the scalars,
and the other one takes the invariant submodule with the restricted operator. The equivalence
restricts to the modules of finite dimension.

If `G` is the Galois group `Gal(L/K)`, then `γ g` is the conjugate `τ g τ⁻¹`, that is
`γ = RingEquiv.algAutCongr σ τ _`.

## Main definitions

* `TauCeti.FrobeniusModuleCat.GaloisDescentCat G K γ τ`: the category of difference modules over
  `(L, τ)` with Galois descent data, and equivariant horizontal maps.
* `TauCeti.FrobeniusModuleCat.GaloisDescentCat.extendScalarsFunctor` and
  `TauCeti.FrobeniusModuleCat.GaloisDescentCat.descendFunctor`: scalar extension with its
  canonical descent data, and the invariant submodule.
* `TauCeti.FrobeniusModuleCat.galoisDescentEquivalence`: these functors are inverse equivalences.
* `TauCeti.FrobeniusModuleCat.finiteGaloisDescentEquivalence`: the restriction to the modules of
  finite dimension.
* `TauCeti.FrobeniusModuleCat.FiniteGalDescentCat σ τ h` and
  `TauCeti.FrobeniusModuleCat.finiteGalDescentEquivalence`: the category with descent data and the
  equivalence in finite dimension for the group `Gal(L/K)`, with the conjugation by `τ`.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Proposition 1.9.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

/-- A difference module over `(L, τ)` with Galois descent data relative to `K`: a semilinear
action `ρ` of `G` with `ρ (γ g) ∘ Φ = Φ ∘ ρ g`. -/
structure GaloisDescentCat (G : Type*) [Group G] [MulSemiringAction G L]
    (K : Type u) [CommRing K] [Algebra K L] (γ : G ≃* G) (τ : L ≃+* L) where
  /-- The underlying difference module. -/
  obj : FrobeniusModuleCat (τ : L →+* L)
  /-- The semilinear action on the difference module. -/
  data : GaloisDescentData G K γ obj

namespace GaloisDescentCat

variable {γ : G ≃* G} {τ : L ≃+* L}

/-- A morphism of difference modules with descent data: an equivariant horizontal map. -/
@[ext]
structure Hom (M N : GaloisDescentCat G K γ τ) where
  /-- The underlying horizontal map. -/
  hom : M.obj ⟶ N.obj
  /-- The horizontal map commutes with the descent actions. -/
  isEquivariant : M.data.IsEquivariant N.data hom

instance : Category (GaloisDescentCat G K γ τ) where
  Hom := Hom
  id M := ⟨𝟙 M.obj, M.data.isEquivariant_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.isEquivariant.comp g.isEquivariant⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g k := Hom.ext (Category.assoc f.hom g.hom k.hom)

variable {M N P : GaloisDescentCat G K γ τ}

/-- Equivariant maps are determined by their underlying horizontal maps. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (M : GaloisDescentCat G K γ τ) : (𝟙 M : M ⟶ M).hom = 𝟙 M.obj := (rfl)

@[simp, reassoc] theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

/-- An isomorphism of difference modules with equivariant forward map is an isomorphism of
difference modules with descent data. -/
def isoMk (e : M.obj ≅ N.obj) (he : M.data.IsEquivariant N.data e.hom) : M ≅ N where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, he.iso_inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp] theorem isoMk_hom_hom (e : M.obj ≅ N.obj) (he : M.data.IsEquivariant N.data e.hom) :
    (isoMk e he).hom.hom = e.hom := (rfl)

@[simp] theorem isoMk_inv_hom (e : M.obj ≅ N.obj) (he : M.data.IsEquivariant N.data e.hom) :
    (isoMk e he).inv.hom = e.inv := (rfl)

/-- The functor that forgets the descent data. -/
-- The object map is exposed: the types of the projection lemmas depend on it.
@[expose] def forget (G : Type*) [Group G] [MulSemiringAction G L]
    (K : Type u) [CommRing K] [Algebra K L] (γ : G ≃* G) (τ : L ≃+* L) :
    GaloisDescentCat G K γ τ ⥤ FrobeniusModuleCat (τ : L →+* L) where
  obj M := M.obj
  map f := f.hom

@[simp] theorem forget_obj (M : GaloisDescentCat G K γ τ) : (forget G K γ τ).obj M = M.obj := (rfl)

@[simp] theorem forget_map (f : M ⟶ N) : (forget G K γ τ).map f = f.hom := (rfl)

instance : (forget G K γ τ).Faithful where
  map_injective h := hom_ext h

/-- Scalar extension along `K → L`, with the action of `G` on the scalars as descent data. -/
-- The object map is exposed: the types of the projection lemmas depend on it.
@[expose] def extendScalarsFunctor [SMulCommClass G K L] {σ : K →+* K}
    (h : (algebraMap K L).comp σ = (τ : L →+* L).comp (algebraMap K L))
    (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a)) :
    FrobeniusModuleCat σ ⥤ GaloisDescentCat G K γ τ where
  obj M := ⟨(extendScalars (algebraMap K L) h).obj M, .ofExtendScalars G γ h M hτ⟩
  map {M _} f := ⟨(extendScalars (algebraMap K L) h).map f,
    GaloisDescentData.ofExtendScalars_isEquivariant G γ h M hτ f⟩
  map_id M := hom_ext ((extendScalars (algebraMap K L) h).map_id M)
  map_comp f g := hom_ext ((extendScalars (algebraMap K L) h).map_comp f g)

section ExtendScalars

variable [SMulCommClass G K L] {σ : K →+* K}
  (h : (algebraMap K L).comp σ = (τ : L →+* L).comp (algebraMap K L))
  (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))

@[simp] theorem extendScalarsFunctor_obj_obj (V : FrobeniusModuleCat σ) :
    ((extendScalarsFunctor h hτ).obj V).obj = (extendScalars (algebraMap K L) h).obj V := (rfl)

@[simp] theorem extendScalarsFunctor_obj_data (V : FrobeniusModuleCat σ) :
    ((extendScalarsFunctor h hτ).obj V).data = .ofExtendScalars G γ h V hτ := (rfl)

@[simp] theorem extendScalarsFunctor_map_hom {V W : FrobeniusModuleCat σ} (f : V ⟶ W) :
    ((extendScalarsFunctor h hτ).map f).hom = (extendScalars (algebraMap K L) h).map f := (rfl)

end ExtendScalars

/-- The functor that takes the invariant submodule with the restricted operator. -/
-- The object map is exposed: the types of the projection lemmas depend on it.
@[expose] def descendFunctor {σ : K ≃+* K}
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L)) :
    GaloisDescentCat G K γ τ ⥤ FrobeniusModuleCat (σ : K →+* K) where
  obj M := M.data.descend h
  map {M N} f := M.data.descendMap h N.data f.hom f.isEquivariant
  map_id M := M.data.descendMap_id h
  map_comp {M N P} f g :=
    (M.data.descendMap_comp h N.data P.data f.isEquivariant g.isEquivariant).symm

section Descend

variable {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

@[simp] theorem descendFunctor_obj (M : GaloisDescentCat G K γ τ) :
    (descendFunctor h).obj M = M.data.descend h := (rfl)

@[simp] theorem descendFunctor_map (f : M ⟶ N) :
    (descendFunctor h).map f = M.data.descendMap h N.data f.hom f.isEquivariant := (rfl)

end Descend

end GaloisDescentCat

end CommRing

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] [IsGaloisGroup G K L]
  {γ : G ≃* G} {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (hτ : ∀ (g : G) (a : L), γ g • τ a = τ (g • a))

open GaloisDescentCat GaloisDescentData

/-- **Galois descent of difference modules.** Scalar extension from `(K, σ)` to `(L, τ)` is an
equivalence with the category of difference modules with descent data. Its inverse takes the
invariant submodule with the restricted operator. -/
-- The functors are exposed: the types of the lemmas on the unit and the counit depend on them.
@[expose] def galoisDescentEquivalence :
    FrobeniusModuleCat (σ : K →+* K) ≌ GaloisDescentCat G K γ τ where
  functor := extendScalarsFunctor h hτ
  inverse := descendFunctor h
  unitIso := NatIso.ofComponents (fun V ↦ descendOfExtendScalarsIso G γ h V hτ)
    fun {V _} f ↦ descendOfExtendScalarsIso_hom_naturality G γ h V hτ f
  counitIso := NatIso.ofComponents
    (fun M ↦ GaloisDescentCat.isoMk (M.data.descendIso h)
      (M.data.isEquivariant_descendIso_hom h hτ))
    fun {M N} f ↦ by
      exact GaloisDescentCat.hom_ext
        (M.data.descendIso_hom_naturality h N.data f.hom f.isEquivariant)
  functor_unitIso_comp V := by
    exact GaloisDescentCat.hom_ext
      (extendScalars_map_descendOfExtendScalarsIso_hom_comp_descendIso_hom h hτ V)

@[simp] theorem galoisDescentEquivalence_functor :
    (galoisDescentEquivalence h hτ).functor = extendScalarsFunctor h hτ := (rfl)

@[simp] theorem galoisDescentEquivalence_inverse :
    (galoisDescentEquivalence h hτ).inverse = descendFunctor h := (rfl)

@[simp] theorem galoisDescentEquivalence_unitIso_hom_app (V : FrobeniusModuleCat (σ : K →+* K)) :
    (galoisDescentEquivalence h hτ).unitIso.hom.app V =
      (descendOfExtendScalarsIso G γ h V hτ).hom := (rfl)

@[simp] theorem galoisDescentEquivalence_unitIso_inv_app (V : FrobeniusModuleCat (σ : K →+* K)) :
    (galoisDescentEquivalence h hτ).unitIso.inv.app V =
      (descendOfExtendScalarsIso G γ h V hτ).inv := (rfl)

@[simp] theorem galoisDescentEquivalence_counitIso_hom_app_hom (M : GaloisDescentCat G K γ τ) :
    ((galoisDescentEquivalence h hτ).counitIso.hom.app M).hom = (M.data.descendIso h).hom := (rfl)

@[simp] theorem galoisDescentEquivalence_counitIso_inv_app_hom (M : GaloisDescentCat G K γ τ) :
    ((galoisDescentEquivalence h hτ).counitIso.inv.app M).hom = (M.data.descendIso h).inv := (rfl)

/-- Galois descent of finite-dimensional difference modules: the restriction of
`galoisDescentEquivalence`. -/
-- The functors are exposed: the types of the lemmas on morphisms depend on their object maps.
@[expose] def finiteGaloisDescentEquivalence :
    (isFG (σ : K →+* K)).FullSubcategory ≌
      ((isFG (τ : L →+* L)).inverseImage
        (GaloisDescentCat.forget G K γ τ)).FullSubcategory :=
  (galoisDescentEquivalence h hτ).congrFullSubcategory
    (funext fun V ↦ propext (isFG_extendScalars_obj_iff (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) V))

@[simp] theorem finiteGaloisDescentEquivalence_functor_obj_obj
    (V : (isFG (σ : K →+* K)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).functor.obj V).obj =
      (extendScalarsFunctor h hτ).obj V.obj := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_inverse_obj_obj
    (M : ((isFG (τ : L →+* L)).inverseImage
      (GaloisDescentCat.forget G K γ τ)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).inverse.obj M).obj = M.obj.data.descend h := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_functor_map_hom
    {V W : (isFG (σ : K →+* K)).FullSubcategory} (f : V ⟶ W) :
    ((finiteGaloisDescentEquivalence h hτ).functor.map f).hom =
      (extendScalarsFunctor h hτ).map f.hom := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_inverse_map_hom
    {M N : ((isFG (τ : L →+* L)).inverseImage
      (GaloisDescentCat.forget G K γ τ)).FullSubcategory} (f : M ⟶ N) :
    ((finiteGaloisDescentEquivalence h hτ).inverse.map f).hom =
      M.obj.data.descendMap h N.obj.data f.hom.hom f.hom.isEquivariant := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_unitIso_hom_app_hom
    (V : (isFG (σ : K →+* K)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).unitIso.hom.app V).hom =
      (descendOfExtendScalarsIso G γ h V.obj hτ).hom := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_unitIso_inv_app_hom
    (V : (isFG (σ : K →+* K)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).unitIso.inv.app V).hom =
      (descendOfExtendScalarsIso G γ h V.obj hτ).inv := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_counitIso_hom_app_hom_hom
    (M : ((isFG (τ : L →+* L)).inverseImage
      (GaloisDescentCat.forget G K γ τ)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).counitIso.hom.app M).hom.hom =
      (M.obj.data.descendIso h).hom := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_counitIso_inv_app_hom_hom
    (M : ((isFG (τ : L →+* L)).inverseImage
      (GaloisDescentCat.forget G K γ τ)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).counitIso.inv.app M).hom.hom =
      (M.obj.data.descendIso h).inv := (rfl)

end Field

section Gal

/-! ### The Galois group `Gal(L/K)` -/

section Compat

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] (σ : K ≃+* K) (τ : L ≃+* L)
  (h : ∀ c, τ (algebraMap K L c) = algebraMap K L (σ c))

include h in
/-- If `τ` extends `σ`, then the structure map `K → L` intertwines `σ` and `τ`, as an equality of
ring homomorphisms. -/
theorem algebraMap_comp_of_compat :
    (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L) :=
  RingHom.ext fun c ↦ (h c).symm

/-- The conjugate `τ g τ⁻¹` acts on `τ a` as `τ` after `g`. -/
theorem algAutCongr_smul_apply (g : L ≃ₐ[K] L) (a : L) :
    σ.algAutCongr τ h g • τ a = τ (g • a) :=
  (RingEquiv.semiconj_algAutCongr σ τ h g a).symm

end Compat

/-- Finitely generated difference modules over `(L, τ)` with descent data for the group of
`K`-algebra automorphisms of `L`: a semilinear action `ρ` such that `ρ (τ g τ⁻¹) ∘ Φ = Φ ∘ ρ g`. -/
-- An abbreviation, so that the category structure and the lemmas on full subcategories apply.
abbrev FiniteGalDescentCat {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    (σ : K ≃+* K) (τ : L ≃+* L) (h : ∀ c, τ (algebraMap K L c) = algebraMap K L (σ c)) :=
  ((isFG (τ : L →+* L)).inverseImage
    (GaloisDescentCat.forget (L ≃ₐ[K] L) K (σ.algAutCongr τ h) τ)).FullSubcategory

/-- Galois descent of finite-dimensional difference modules for the group `Gal(L/K)`, which acts on
itself through conjugation by `τ`. -/
-- An abbreviation, so that the lemmas on `finiteGaloisDescentEquivalence` apply to it.
abbrev finiteGalDescentEquivalence {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (σ : K ≃+* K) (τ : L ≃+* L)
    (h : ∀ c, τ (algebraMap K L c) = algebraMap K L (σ c)) :
    (isFG (σ : K →+* K)).FullSubcategory ≌ FiniteGalDescentCat σ τ h :=
  finiteGaloisDescentEquivalence (algebraMap_comp_of_compat σ τ h) (algAutCongr_smul_apply σ τ h)

end Gal

end TauCeti.FrobeniusModuleCat
