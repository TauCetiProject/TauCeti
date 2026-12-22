/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.RepresentationTheory.GaloisDescent.Finite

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

namespace GaloisDescentData

/-- The scalar extension of the comparison `V ≅ (L ⊗ V)ᴳ` is inverse to the comparison
`L ⊗ (L ⊗ V)ᴳ ≅ L ⊗ V`. -/
@[reassoc]
theorem extendScalars_map_descendOfExtendScalarsIso_hom_comp_descendIso_hom
    (V : FrobeniusModuleCat (σ : K →+* K)) :
    (extendScalars (algebraMap K L) h).map (descendOfExtendScalarsIso G γ h V hτ).hom ≫
      ((ofExtendScalars G γ h V hτ).descendIso h).hom = 𝟙 _ := by
  apply hom_ext
  rw [comp_hom_f, id_hom_f]
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  -- The pure tensors are typed on the underlying module of the scalar extension, so the steps
  -- are chained with `Eq.trans` and not rewritten.
  refine (ModuleCat.comp_apply _ _ _).trans ?_
  refine (congrArg (fun x ↦ ((ofExtendScalars G γ h V hτ).descendIso h).hom.hom.f x)
    (extendScalars_map_hom_f_tmul (algebraMap K L) h _ 1 m)).trans ?_
  refine ((ofExtendScalars G γ h V hτ).descendIso_hom_tmul h 1 _).trans ?_
  exact (one_smul L _).trans (descendOfExtendScalarsIso_hom_val G γ h V hτ m)

/-- The comparison `L ⊗ Mᴳ ≅ M` is equivariant for the action on the scalars. -/
theorem isEquivariant_descendIso_hom {M : FrobeniusModuleCat (τ : L →+* L)}
    (D : GaloisDescentData G K γ M) :
    (ofExtendScalars G γ h (D.descend h) hτ).IsEquivariant D (D.descendIso h).hom := by
  let e := descendOfExtendScalarsIso G γ h (D.descend h) hτ
  let D' := ofExtendScalars G γ h (D.descend h) hτ
  -- `(D.descendIso h).hom` is the equivariant map that extends `e.inv`.
  have hinv : (D'.descendIso h).inv = (extendScalars (algebraMap K L) h).map e.hom := by
    rw [← cancel_mono (D'.descendIso h).hom, Iso.inv_hom_id]
    exact (extendScalars_map_descendOfExtendScalarsIso_hom_comp_descendIso_hom h hτ _).symm
  have he := (D'.descendHomEquiv h D e.inv).property
  rwa [descendHomEquiv_apply_val, hinv, ← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at he

end GaloisDescentData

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

@[simp] theorem galoisDescentEquivalence_counitIso_hom_app_hom (M : GaloisDescentCat G K γ τ) :
    ((galoisDescentEquivalence h hτ).counitIso.hom.app M).hom = (M.data.descendIso h).hom := (rfl)

/-- A difference module over `K` is finite-dimensional exactly when its scalar extension is. -/
theorem isFG_extendScalarsFunctor_obj_iff (V : FrobeniusModuleCat (σ : K →+* K)) :
    isFG (τ : L →+* L) ((extendScalarsFunctor h hτ).obj V).obj ↔ isFG (σ : K →+* K) V := by
  rw [(isFG _).prop_iff_of_iso (descendOfExtendScalarsIso G γ h V hτ), isFG_iff, isFG_iff]
  exact (GaloisDescent.finite_invariants_iff (ofExtendScalars G γ h V hτ).map_smul).symm

/-- Galois descent of finite-dimensional difference modules: the restriction of
`galoisDescentEquivalence`. -/
@[expose] def finiteGaloisDescentEquivalence :
    (isFG (σ : K →+* K)).FullSubcategory ≌
      ((isFG (τ : L →+* L)).inverseImage
        (GaloisDescentCat.forget G K γ τ)).FullSubcategory :=
  (galoisDescentEquivalence h hτ).congrFullSubcategory
    (funext fun V ↦ propext (isFG_extendScalarsFunctor_obj_iff h hτ V))

@[simp] theorem finiteGaloisDescentEquivalence_functor_obj_obj
    (V : (isFG (σ : K →+* K)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).functor.obj V).obj =
      (extendScalarsFunctor h hτ).obj V.obj := (rfl)

@[simp] theorem finiteGaloisDescentEquivalence_inverse_obj_obj
    (M : ((isFG (τ : L →+* L)).inverseImage
      (GaloisDescentCat.forget G K γ τ)).FullSubcategory) :
    ((finiteGaloisDescentEquivalence h hτ).inverse.obj M).obj = M.obj.data.descend h := (rfl)

end Field

/-- For the Galois group `Gal(L/K)`, the automorphism `γ` is the conjugation by `τ`: finite
difference modules descend along the actions with `ρ (τ g τ⁻¹) ∘ Φ = Φ ∘ ρ g`. -/
example {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (σ : K ≃+* K) (τ : L ≃+* L) (h : ∀ c, τ (algebraMap K L c) = algebraMap K L (σ c)) :
    (isFG (σ : K →+* K)).FullSubcategory ≌
      ((isFG (τ : L →+* L)).inverseImage
        (GaloisDescentCat.forget (L ≃ₐ[K] L) K (σ.algAutCongr τ h) τ)).FullSubcategory :=
  finiteGaloisDescentEquivalence (RingHom.ext fun c ↦ (h c).symm)
    fun g a ↦ (RingEquiv.semiconj_algAutCongr σ τ h g a).symm

end TauCeti.FrobeniusModuleCat
