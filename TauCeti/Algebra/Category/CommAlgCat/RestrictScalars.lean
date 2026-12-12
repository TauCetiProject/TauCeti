/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Restriction of scalars for commutative algebra categories

Given a ring homomorphism `k → K`, a commutative `K`-algebra is in particular a commutative
`k`-algebra, and a `K`-algebra homomorphism is a `k`-algebra homomorphism. This file packages
that change of rings as a functor `CommAlgCat K ⥤ CommAlgCat k`.

Mathlib provides the analogous `AlgCat.restrictScalars` on the
(not-necessarily-commutative) algebra category; this is its commutative counterpart.

## Main declarations

* `CommAlgCat.restrictScalarsObj`: the underlying commutative `k`-algebra of a
  commutative `K`-algebra, along a fixed ring homomorphism `k →+* K`.
* `CommAlgCat.restrictScalarsMap`: the underlying `k`-algebra morphism of a morphism of
  commutative `K`-algebras, along a fixed ring homomorphism `k →+* K`.
* `CommAlgCat.restrictScalars`: the restriction-of-scalars functor
  `CommAlgCat K ⥤ CommAlgCat k` along a fixed ring homomorphism `k →+* K`.
* `CommAlgCat.restrictScalarsMap_hom`: the underlying algebra hom of a restricted
  categorical morphism.
* `CommAlgCat.isoRestrictScalarsObjOfHom`: the canonical `k`-algebra isomorphism between a
  `k`-algebra `C` and the restriction of scalars of `C` equipped with a compatible `K`-algebra
  structure.
-/

public section

open CategoryTheory

namespace CommAlgCat

universe x u w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K]

/-- Restrict a commutative `K`-algebra to a commutative `k`-algebra along `f : k →+* K`. -/
noncomputable abbrev restrictScalarsObj (f : k →+* K) (A : CommAlgCat.{x} K) :
    CommAlgCat.{x} k :=
  letI : Algebra k A := Algebra.compHom A f
  of k A

/-- The restricted `k`-algebra structure has scalar map `algebraMap K A ∘ f`. -/
@[simp]
lemma algebraMap_restrictScalarsObj (f : k →+* K) (A : CommAlgCat.{x} K) (r : k) :
    algebraMap k (restrictScalarsObj f A) r = algebraMap K A (f r) :=
  rfl

/-- Restrict a morphism of commutative `K`-algebras to a morphism of commutative
`k`-algebras along `f : k →+* K`. -/
noncomputable abbrev restrictScalarsMap {A B : CommAlgCat.{x} K} (f : k →+* K) (χ : A ⟶ B) :
    restrictScalarsObj f A ⟶ restrictScalarsObj f B :=
  letI : Algebra k K := f.toAlgebra
  letI : Algebra k A := Algebra.compHom A f
  haveI : IsScalarTower k K A := .of_algebraMap_eq' rfl
  letI : Algebra k B := Algebra.compHom B f
  haveI : IsScalarTower k K B := .of_algebraMap_eq' rfl
  ofHom (χ.hom.restrictScalars k)

/-- The underlying algebra hom of a restricted categorical morphism is restriction of scalars
on the original algebra hom. -/
@[simp]
lemma restrictScalarsMap_hom {A B : CommAlgCat.{x} K} (f : k →+* K) (χ : A ⟶ B) :
    (restrictScalarsMap f χ).hom =
      letI : Algebra k K := f.toAlgebra
      letI : Algebra k A := Algebra.compHom A f
      haveI : IsScalarTower k K A := .of_algebraMap_eq' rfl
      letI : Algebra k B := Algebra.compHom B f
      haveI : IsScalarTower k K B := .of_algebraMap_eq' rfl
      χ.hom.restrictScalars k :=
  rfl

/-- Applying a restricted morphism is the same as applying the original morphism. -/
lemma restrictScalarsMap_hom_apply {A B : CommAlgCat.{x} K} (f : k →+* K) (χ : A ⟶ B) (a : A) :
    (restrictScalarsMap f χ).hom a = χ.hom a :=
  rfl

/-- The restriction-of-scalars functor `CommAlgCat K ⥤ CommAlgCat k` along `f : k →+* K`. -/
noncomputable abbrev restrictScalars (f : k →+* K) : CommAlgCat.{x} K ⥤ CommAlgCat.{x} k where
  obj A := restrictScalarsObj f A
  map χ := restrictScalarsMap f χ

/-- The object part of `restrictScalars` is restriction of scalars on algebras. -/
@[simp]
lemma restrictScalars_obj (f : k →+* K) (A : CommAlgCat.{x} K) :
    (restrictScalars f).obj A = restrictScalarsObj f A :=
  (rfl)

/-- The morphism part of `restrictScalars` is restriction of scalars on morphisms. -/
@[simp]
lemma restrictScalars_map (f : k →+* K) {A B : CommAlgCat.{x} K} (χ : A ⟶ B) :
    (restrictScalars f).map χ = restrictScalarsMap f χ :=
  (rfl)

/-- Restricting scalars does not change the underlying commutative ring functor. -/
@[simp]
lemma restrictScalars_comp_forget₂ (f : k →+* K) :
    restrictScalars.{x} f ⋙ forget₂ (CommAlgCat.{x} k) CommRingCat.{x} =
      forget₂ (CommAlgCat.{x} K) CommRingCat.{x} :=
  (rfl)


/-- Given a `k`-algebra `C` and a ring homomorphism `φ : K →+* C` compatible with `f : k →+* K`
(i.e. `φ.comp f = algebraMap k C`), the canonical `k`-algebra isomorphism between `C` and the
restriction of scalars along `f` of `C` equipped with the `K`-algebra structure `φ.toAlgebra`. -/
noncomputable def isoRestrictScalarsObjOfHom (f : k →+* K) (C : CommAlgCat.{x} k)
    (φ : K →+* C) (hφ : φ.comp f = algebraMap k C) :
    C ≅ restrictScalarsObj f (letI : Algebra K C := φ.toAlgebra; of K C) :=
  CommAlgCat.isoMk <|
    @AlgEquiv.ofCommutes k C C _ _ _ C.algebra (@Algebra.compHom K k C _ _ _ φ.toAlgebra f)
      (RingEquiv.refl C) fun r ↦ by
        simpa [RingHom.algebraMap_toAlgebra] using (RingHom.congr_fun hφ r).symm

@[simp]
lemma isoRestrictScalarsObjOfHom_hom_hom_apply (f : k →+* K) (C : CommAlgCat.{x} k)
    (φ : K →+* C) (hφ : φ.comp f = algebraMap k C) (c : C) :
    (isoRestrictScalarsObjOfHom f C φ hφ).hom.hom c = c :=
  (rfl)

@[simp]
lemma isoRestrictScalarsObjOfHom_inv_hom_apply (f : k →+* K) (C : CommAlgCat.{x} k)
    (φ : K →+* C) (hφ : φ.comp f = algebraMap k C) (c : C) :
    (isoRestrictScalarsObjOfHom f C φ hφ).inv.hom c = c :=
  (rfl)


/-- Restricting scalars along `RingHom.id k` is naturally isomorphic to the identity functor. -/
noncomputable def restrictScalarsIdIso (k : Type u) [CommRing k] :
    restrictScalars.{x} (RingHom.id k) ≅ 𝟭 (CommAlgCat.{x} k) :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ofHom (R := k) (X := restrictScalarsObj (RingHom.id k) A) (Y := A)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ algebraMap_restrictScalarsObj (RingHom.id k) A r }
        inv := ofHom (R := k) (X := A) (Y := restrictScalarsObj (RingHom.id k) A)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦ (algebraMap_restrictScalarsObj (RingHom.id k) A r).symm }
        hom_inv_id := hom_ext (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := hom_ext (AlgHom.ext fun _ ↦ rfl) })
    fun χ ↦ hom_ext (AlgHom.ext fun a ↦ by
      simp only [hom_comp, AlgHom.comp_apply, Functor.id_map]
      exact restrictScalarsMap_hom_apply (RingHom.id k) χ a)

/-- The forward component of `restrictScalarsIdIso k` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsIdIso_hom_app_hom_apply (k : Type u) [CommRing k] (A : CommAlgCat.{x} k)
    (a : A) :
    ((restrictScalarsIdIso.{x} k).hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of `restrictScalarsIdIso k` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsIdIso_inv_app_hom_apply (k : Type u) [CommRing k] (A : CommAlgCat.{x} k)
    (a : A) :
    ((restrictScalarsIdIso.{x} k).inv.app A).hom a = a :=
  (rfl)

/-- Restricting scalars along a composite `g.comp f` is naturally isomorphic to restricting
along `g` and then along `f`. -/
noncomputable def restrictScalarsCompIso {L : Type*} [CommRing L] (f : k →+* K) (g : K →+* L) :
    restrictScalars.{x} (g.comp f) ≅ restrictScalars.{x} g ⋙ restrictScalars.{x} f :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ofHom (R := k) (X := restrictScalarsObj (g.comp f) A)
          (Y := restrictScalarsObj f (restrictScalarsObj g A))
          { toRingHom := RingHom.id _
            commutes' := fun r ↦
              (algebraMap_restrictScalarsObj (g.comp f) A r).trans
                (algebraMap_restrictScalarsObj f (restrictScalarsObj g A) r).symm }
        inv := ofHom (R := k) (X := restrictScalarsObj f (restrictScalarsObj g A))
          (Y := restrictScalarsObj (g.comp f) A)
          { toRingHom := RingHom.id _
            commutes' := fun r ↦
              (algebraMap_restrictScalarsObj f (restrictScalarsObj g A) r).trans
                (algebraMap_restrictScalarsObj (g.comp f) A r).symm }
        hom_inv_id := hom_ext (AlgHom.ext fun _ ↦ rfl)
        inv_hom_id := hom_ext (AlgHom.ext fun _ ↦ rfl) })
    fun χ ↦ hom_ext (AlgHom.ext fun a ↦ by
      simp only [hom_comp, AlgHom.comp_apply, Functor.comp_map]
      exact (restrictScalarsMap_hom_apply (g.comp f) χ a).trans
        ((restrictScalarsMap_hom_apply f (restrictScalarsMap g χ) a).trans
          (restrictScalarsMap_hom_apply g χ a)).symm)

/-- The forward component of `restrictScalarsCompIso f g` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsCompIso_hom_app_hom_apply {L : Type*} [CommRing L] (f : k →+* K)
    (g : K →+* L) (A : CommAlgCat.{x} L) (a : A) :
    ((restrictScalarsCompIso.{x} f g).hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of `restrictScalarsCompIso f g` acts as the identity on elements. -/
@[simp]
lemma restrictScalarsCompIso_inv_app_hom_apply {L : Type*} [CommRing L] (f : k →+* K)
    (g : K →+* L) (A : CommAlgCat.{x} L) (a : A) :
    ((restrictScalarsCompIso.{x} f g).inv.app A).hom a = a :=
  (rfl)

end CommAlgCat
