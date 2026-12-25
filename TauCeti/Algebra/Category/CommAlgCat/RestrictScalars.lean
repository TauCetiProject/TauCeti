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
  `CommAlgCat K ⥤ CommAlgCat k` along a fixed ring homomorphism `k →+* K`; it is faithful
  (`CommAlgCat.faithful_restrictScalars`).
* `CommAlgCat.restrictScalarsMap_hom`: the underlying algebra hom of a restricted
  categorical morphism.
* `CommAlgCat.isoRestrictScalarsObjOfHom`: the canonical `k`-algebra isomorphism between a
  `k`-algebra `C` and the restriction of scalars of `C` equipped with a compatible `K`-algebra
  structure.
* `CommAlgCat.structureMap`: the structure map `S ⟶ T` of an algebra `T` over a `k`-algebra `S`, as
  a morphism of `k`-algebras; `CommAlgCat.homOfRestrictScalars`: a morphism of `k`-algebras between
  `S`-algebras which is compatible with the structure maps, as a morphism of `S`-algebras.
* `TauCeti.CommAlgCat.restrictScalarsHomMk`: the morphism from a restriction of scalars given by a
  compatible ring homomorphism.
* `RingHom.commAlgCatRestrictScalarsId` and `RingHom.commAlgCatRestrictScalarsComp`: identity
  and composition natural isomorphisms for `CommAlgCat.restrictScalars`.
* `CommAlgCat.restrictScalarsEquivalenceOfRingEquiv`: a ring isomorphism induces an equivalence of
  categories of commutative algebras.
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

/-- Restriction of scalars is faithful: it does not change the underlying maps. -/
instance faithful_restrictScalars (f : k →+* K) : (restrictScalars.{x} f).Faithful where
  map_injective {A B φ ψ} h := by
    ext a
    rw [← restrictScalarsMap_hom_apply f φ, ← restrictScalarsMap_hom_apply f ψ]
    exact congr($(h).hom a)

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

section StructureMap

variable {S : CommAlgCat.{x} k}

/-- The structure map `S ⟶ T` of an algebra `T` over a `k`-algebra `S`, as a morphism of
`k`-algebras to the restriction of scalars of `T`. -/
noncomputable def structureMap (T : CommAlgCat.{x} S) :
    S ⟶ restrictScalarsObj (algebraMap k S) T :=
  ofHom (Y := restrictScalarsObj (algebraMap k S) T)
    { algebraMap S T with
      commutes' r := (algebraMap_restrictScalarsObj (algebraMap k S) T r).symm }

/-- The structure map acts as the algebra map. -/
@[simp]
lemma structureMap_hom_apply (T : CommAlgCat.{x} S) (s : S) :
    (structureMap T).hom s = algebraMap S T s :=
  (rfl)

/-- Structure maps are natural. -/
@[reassoc (attr := simp)]
lemma structureMap_comp_restrictScalarsMap {T T' : CommAlgCat.{x} S} (φ : T ⟶ T') :
    structureMap T ≫ restrictScalarsMap (algebraMap k S) φ = structureMap T' := by
  ext s
  exact φ.hom.commutes s

/-- Up to `isoRestrictScalarsObjOfHom`, every morphism `φ : S ⟶ C` of `k`-algebras is a structure
map. -/
lemma comp_isoRestrictScalarsObjOfHom_hom {C : CommAlgCat.{x} k} (φ : S ⟶ C) :
    φ ≫ (isoRestrictScalarsObjOfHom (algebraMap k S) C (φ.hom : S →+* C)
        φ.hom.comp_algebraMap).hom =
      structureMap (letI : Algebra S C := (φ.hom : S →+* C).toAlgebra; of S C) := by
  let : Algebra S C := (φ.hom : S →+* C).toAlgebra
  -- The `S`-algebra structure on `C` is `φ` by definition.
  exact CommAlgCat.hom_ext <| DFunLike.ext _ _ fun s ↦
    (isoRestrictScalarsObjOfHom_hom_hom_apply _ C _ φ.hom.comp_algebraMap (φ.hom s)).trans
      (structureMap_hom_apply (of S C) s).symm

/-- A morphism of `k`-algebras between `S`-algebras which is compatible with the structure maps, as
a morphism of `S`-algebras. -/
noncomputable def homOfRestrictScalars {T T' : CommAlgCat.{x} S}
    (ψ : restrictScalarsObj (algebraMap k S) T ⟶ restrictScalarsObj (algebraMap k S) T')
    (h : structureMap T ≫ ψ = structureMap T') : T ⟶ T' :=
  ofHom { (ψ.hom.toRingHom : T →+* T') with commutes' s := congr($(h).hom s) }

/-- `homOfRestrictScalars ψ h` acts as `ψ`. -/
@[simp]
lemma homOfRestrictScalars_hom_apply {T T' : CommAlgCat.{x} S}
    (ψ : restrictScalarsObj (algebraMap k S) T ⟶ restrictScalarsObj (algebraMap k S) T')
    (h : structureMap T ≫ ψ = structureMap T') (t : T) :
    (homOfRestrictScalars ψ h).hom t = ψ.hom t :=
  (rfl)

/-- Restricting the scalars of `homOfRestrictScalars ψ h` gives back `ψ`. -/
@[simp]
lemma restrictScalarsMap_homOfRestrictScalars {T T' : CommAlgCat.{x} S}
    (ψ : restrictScalarsObj (algebraMap k S) T ⟶ restrictScalarsObj (algebraMap k S) T')
    (h : structureMap T ≫ ψ = structureMap T') :
    restrictScalarsMap (algebraMap k S) (homOfRestrictScalars ψ h) = ψ := by
  ext t
  exact (restrictScalarsMap_hom_apply (algebraMap k S) (homOfRestrictScalars ψ h) t).trans
    (homOfRestrictScalars_hom_apply ψ h t)

end StructureMap


end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

universe x u w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K]

/-- A ring homomorphism `g` from a `K`-algebra `A` to a `k`-algebra `D` which is compatible with
`f : k →+* K`, as a morphism of `k`-algebras from the restriction of scalars of `A` along `f`. -/
noncomputable def restrictScalarsHomMk (f : k →+* K) {A : CommAlgCat.{x} K} {D : CommAlgCat.{x} k}
    (g : A →+* D) (hg : (g.comp (algebraMap K A)).comp f = algebraMap k D) :
    restrictScalarsObj f A ⟶ D :=
  letI : Algebra k A := Algebra.compHom A f
  ofHom { g with commutes' r := RingHom.congr_fun hg r }

/-- `restrictScalarsHomMk f g hg` acts as `g`. -/
@[simp]
lemma restrictScalarsHomMk_hom_apply (f : k →+* K) {A : CommAlgCat.{x} K} {D : CommAlgCat.{x} k}
    (g : A →+* D) (hg : (g.comp (algebraMap K A)).comp f = algebraMap k D) (a : A) :
    (restrictScalarsHomMk f g hg).hom a = g a :=
  (rfl)

end TauCeti.CommAlgCat

namespace RingHom

universe x u w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K]

/-- Restricting scalars along an endomorphism equal to `RingHom.id k` is naturally isomorphic to
the identity functor, lifted from `AlgCat.restrictScalarsId'`. -/
noncomputable def commAlgCatRestrictScalarsId (f : k →+* k) (hf : f = RingHom.id k) :
    CommAlgCat.restrictScalars.{x} f ≅ 𝟭 (CommAlgCat.{x} k) :=
  NatIso.ofComponents
    (fun A ↦
      CommAlgCat.isoMk <|
        ((AlgCat.restrictScalarsId'.{x} f hf).app
          ((forget₂ (CommAlgCat.{x} k) (AlgCat.{x} k)).obj A)).toAlgEquiv)
    fun χ ↦ CommAlgCat.hom_ext <|
      congrArg AlgCat.Hom.hom <|
        (AlgCat.restrictScalarsId'.{x} f hf).hom.naturality
          ((forget₂ (CommAlgCat.{x} k) (AlgCat.{x} k)).map χ)

/-- The forward component of `f.commAlgCatRestrictScalarsId hf` acts as the identity on
elements. -/
lemma commAlgCatRestrictScalarsId_hom_app_hom_apply (f : k →+* k) (hf : f = RingHom.id k)
    (A : CommAlgCat.{x} k) (a : A) :
    ((f.commAlgCatRestrictScalarsId.{x} hf).hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of `f.commAlgCatRestrictScalarsId hf` acts as the identity on
elements. -/
lemma commAlgCatRestrictScalarsId_inv_app_hom_apply (f : k →+* k) (hf : f = RingHom.id k)
    (A : CommAlgCat.{x} k) (a : A) :
    ((f.commAlgCatRestrictScalarsId.{x} hf).inv.app A).hom a = a :=
  (rfl)

/-- Restricting scalars along a homomorphism `gf` equal to `g.comp f` is naturally isomorphic
to restricting along `g` and then along `f`, lifted from `AlgCat.restrictScalarsComp'`. -/
noncomputable def commAlgCatRestrictScalarsComp {L : Type*} [CommRing L] (f : k →+* K)
    (g : K →+* L) (gf : k →+* L) (hgf : gf = g.comp f) :
    CommAlgCat.restrictScalars.{x} gf ≅
      CommAlgCat.restrictScalars.{x} g ⋙ CommAlgCat.restrictScalars.{x} f :=
  NatIso.ofComponents
    (fun A ↦
      CommAlgCat.isoMk <|
        ((AlgCat.restrictScalarsComp'.{x} f g gf hgf).app
          ((forget₂ (CommAlgCat.{x} L) (AlgCat.{x} L)).obj A)).toAlgEquiv)
    fun χ ↦ CommAlgCat.hom_ext <|
      congrArg AlgCat.Hom.hom <|
        (AlgCat.restrictScalarsComp'.{x} f g gf hgf).hom.naturality
          ((forget₂ (CommAlgCat.{x} L) (AlgCat.{x} L)).map χ)

/-- The forward component of `f.commAlgCatRestrictScalarsComp g gf hgf` acts as the identity on
elements. -/
lemma commAlgCatRestrictScalarsComp_hom_app_hom_apply {L : Type*} [CommRing L] (f : k →+* K)
    (g : K →+* L) (gf : k →+* L) (hgf : gf = g.comp f) (A : CommAlgCat.{x} L) (a : A) :
    ((f.commAlgCatRestrictScalarsComp.{x} g gf hgf).hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of `f.commAlgCatRestrictScalarsComp g gf hgf` acts as the identity on
elements. -/
lemma commAlgCatRestrictScalarsComp_inv_app_hom_apply {L : Type*} [CommRing L] (f : k →+* K)
    (g : K →+* L) (gf : k →+* L) (hgf : gf = g.comp f) (A : CommAlgCat.{x} L) (a : A) :
    ((f.commAlgCatRestrictScalarsComp.{x} g gf hgf).inv.app A).hom a = a :=
  (rfl)

end RingHom

namespace CommAlgCat

universe x u w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K]

/-- A ring isomorphism induces an equivalence of categories of commutative algebras by restricting
scalars along the isomorphism and its inverse. This is the commutative counterpart of Mathlib's
`AlgCat.restrictScalarsEquivalenceOfRingEquiv`. -/
-- Exposed so `unitIso`/`counitIso` elementwise evaluation lemmas identify the underlying carrier.
@[expose] noncomputable def restrictScalarsEquivalenceOfRingEquiv (e : k ≃+* K) :
    CommAlgCat.{x} K ≌ CommAlgCat.{x} k where
  functor := restrictScalars.{x} e.toRingHom
  inverse := restrictScalars.{x} e.symm.toRingHom
  unitIso := (RingHom.commAlgCatRestrictScalarsId.{x} _ rfl).symm ≪≫
    RingHom.commAlgCatRestrictScalarsComp.{x} _ _ _ e.toRingHom_comp_symm_toRingHom.symm
  counitIso :=
    (RingHom.commAlgCatRestrictScalarsComp.{x} _ _ _ e.symm_toRingHom_comp_toRingHom.symm).symm ≪≫
    RingHom.commAlgCatRestrictScalarsId.{x} _ rfl

/-- The forward functor of `restrictScalarsEquivalenceOfRingEquiv e` is restriction of scalars
along `e`. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_functor (e : k ≃+* K) :
    (restrictScalarsEquivalenceOfRingEquiv.{x} e).functor = restrictScalars.{x} e.toRingHom :=
  (rfl)

/-- The inverse functor of `restrictScalarsEquivalenceOfRingEquiv e` is restriction of scalars
along `e.symm`. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_inverse (e : k ≃+* K) :
    (restrictScalarsEquivalenceOfRingEquiv.{x} e).inverse =
      restrictScalars.{x} e.symm.toRingHom :=
  (rfl)

/-- The forward component of the unit of `restrictScalarsEquivalenceOfRingEquiv e` acts as the
identity on elements. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_unitIso_hom_app_hom_apply (e : k ≃+* K)
    (A : CommAlgCat.{x} K) (a : A) :
    dsimp% ((restrictScalarsEquivalenceOfRingEquiv.{x} e).unitIso.hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of the unit of `restrictScalarsEquivalenceOfRingEquiv e` acts as the
identity on elements. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_unitIso_inv_app_hom_apply (e : k ≃+* K)
    (A : CommAlgCat.{x} K) (a : A) :
    dsimp% ((restrictScalarsEquivalenceOfRingEquiv.{x} e).unitIso.inv.app A).hom a = a :=
  (rfl)

/-- The forward component of the counit of `restrictScalarsEquivalenceOfRingEquiv e` acts as the
identity on elements. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_counitIso_hom_app_hom_apply (e : k ≃+* K)
    (A : CommAlgCat.{x} k) (a : A) :
    dsimp% ((restrictScalarsEquivalenceOfRingEquiv.{x} e).counitIso.hom.app A).hom a = a :=
  (rfl)

/-- The inverse component of the counit of `restrictScalarsEquivalenceOfRingEquiv e` acts as the
identity on elements. -/
@[simp]
lemma restrictScalarsEquivalenceOfRingEquiv_counitIso_inv_app_hom_apply (e : k ≃+* K)
    (A : CommAlgCat.{x} k) (a : A) :
    dsimp% ((restrictScalarsEquivalenceOfRingEquiv.{x} e).counitIso.inv.app A).hom a = a :=
  (rfl)

/-- Restricting scalars along a ring isomorphism is an equivalence of categories. -/
instance (e : k ≃+* K) : (restrictScalars.{x} e.toRingHom).IsEquivalence :=
  inferInstanceAs <| (restrictScalarsEquivalenceOfRingEquiv.{x} e).functor.IsEquivalence

/-- Restricting scalars along the inverse of a ring isomorphism is an equivalence of categories. -/
instance (e : k ≃+* K) : (restrictScalars.{x} e.symm.toRingHom).IsEquivalence :=
  inferInstanceAs <| (restrictScalarsEquivalenceOfRingEquiv.{x} e).inverse.IsEquivalence

end CommAlgCat
