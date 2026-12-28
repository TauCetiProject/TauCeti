/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Pullback of relative Picard sheaves

A morphism of schemes over a fixed base induces pullback on the relative Picard presheaves and
their fppf sheafifications. The construction uses pullback of line bundles on every test scheme.
It preserves identities and reverses composition. A morphism factoring through a section of the
base induces zero on the additive presheaf and the fppf sheaf.
Pullback on the fppf sheaf commutes with the comparison `relativePicardFppfSheafBaseChangeIso`
for arbitrary base change.

No properness, smoothness or representability hypothesis is required.

When both schemes carry sections and the morphism carries one to the other, the identifications
of the rigidified Picard functors with the relative Picard presheaves turn pullback of rigidified
classes into relative Picard pullback.

## Main declarations

* `relativePicardPresheafPullback`: pullback on the quotient `Pic(X_T) / Pic(T)`;
* `relativePicardFppfSheafPullback`: the induced morphism of additive fppf sheaves;
* `relativePicardFppfSheafPullback_app_mk`: its action on represented sections;
* `relativePicardFppfSheafPullback_eq_zero`: vanishing for maps through a base section;
* `rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom`: compatibility with
  pullback of rigidified Picard functors;
* `relativePicardFppfSheafPullback_comp_baseChangeIso_hom`: pullback commutes with the
  fppf sheaf base-change comparison.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- Horizontal pullback preserves the classes pulled back from the test scheme. -/
private lemma range_pullbackHom_fst_le_comap_pullbackMap (h : X ⟶ Y) (T : Over S) :
    (LineBundleClass.pullbackHom (pullback.fst T.hom Y.hom)).range ≤
      (LineBundleClass.pullbackHom (pullback.fst T.hom X.hom)).range.comap
        (LineBundleClass.pullbackHom (Over.pullbackLeftMap T.hom h)) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
    Over.pullbackLeftMap_fst]

/-- Line-bundle pullback descends to the relative Picard quotient. -/
private def relativePicardPullbackHom (h : X ⟶ Y) (T : Over S) :
    LineBundleClass (pullback T.hom Y.hom) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.hom Y.hom)).range →*
      LineBundleClass (pullback T.hom X.hom) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.hom X.hom)).range :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom (Over.pullbackLeftMap T.hom h))
    (range_pullbackHom_fst_le_comap_pullbackMap h T)

/-- The descended homomorphism sends a representative to its pulled-back class. -/
private lemma relativePicardPullbackHom_mk (h : X ⟶ Y) (T : Over S)
    (a : LineBundleClass (pullback T.hom Y.hom)) :
    relativePicardPullbackHom h T (QuotientGroup.mk a) =
      QuotientGroup.mk (LineBundleClass.pullback (Over.pullbackLeftMap T.hom h) a) :=
  (QuotientGroup.map_mk _ _ _ _ a).trans
    (congrArg QuotientGroup.mk (LineBundleClass.pullbackHom_apply _ a))

/-- Horizontal relative Picard pullback commutes with restriction of the test scheme. -/
private lemma relativePicardPullbackHom_naturality (h : X ⟶ Y)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') (a : LineBundleClass (pullback T.unop.hom Y.hom)) :
    relativePicardPullbackHom h T'.unop
        ((relativePicardPresheaf Y.hom).map φ (QuotientGroup.mk a)) =
      (relativePicardPresheaf X.hom).map φ
        (relativePicardPullbackHom h T.unop (QuotientGroup.mk a)) := by
  rw [relativePicardPresheaf_map_mk, relativePicardPullbackHom_mk,
    relativePicardPullbackHom_mk, relativePicardPresheaf_map_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  congr 2
  apply pullback.hom_ext <;> simp [Over.pullback_map_left, Category.assoc]

/-- Pullback along a morphism over `S` on the relative Picard presheaves. -/
def relativePicardPresheafPullback (h : X ⟶ Y) :
    relativePicardPresheaf Y.hom ⟶ relativePicardPresheaf X.hom where
  app T := CommGrpCat.ofHom (relativePicardPullbackHom h T.unop)
  naturality T T' φ := by
    ext c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    exact relativePicardPullbackHom_naturality h φ a

/-- On a class represented by a line bundle, relative Picard pullback is its actual pullback
on the induced family. -/
@[simp]
lemma relativePicardPresheafPullback_app_mk (h : X ⟶ Y) (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom Y.hom)) :
    (relativePicardPresheafPullback h).app T (QuotientGroup.mk a) =
      QuotientGroup.mk (LineBundleClass.pullback (Over.pullbackLeftMap T.unop.hom h) a) :=
  relativePicardPullbackHom_mk h T.unop a

/-- Pullback along the identity is the identity on the relative Picard presheaf. -/
@[simp]
lemma relativePicardPresheafPullback_id :
    relativePicardPresheafPullback (𝟙 X) = 𝟙 (relativePicardPresheaf X.hom) := by
  ext T c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  exact (relativePicardPullbackHom_mk (𝟙 X) T.unop a).trans <| by
    simp only [Over.pullbackLeftMap_id, LineBundleClass.pullback_id]
    rfl

/-- Relative Picard pullback reverses composition of morphisms of schemes. -/
lemma relativePicardPresheafPullback_comp (h : X ⟶ Y) (k : Y ⟶ Z) :
    relativePicardPresheafPullback (h ≫ k) =
      relativePicardPresheafPullback k ≫ relativePicardPresheafPullback h := by
  ext T c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  refine (relativePicardPullbackHom_mk (h ≫ k) T.unop a).trans ?_
  refine Eq.trans ?_ ((congrArg (relativePicardPullbackHom h T.unop)
    (relativePicardPullbackHom_mk k T.unop a)).trans
      (relativePicardPullbackHom_mk h T.unop _)).symm
  rw [Over.pullbackLeftMap_comp, LineBundleClass.pullback_comp]

section Rigidified

variable {x₀ : S ⟶ X.left} {y₀ : S ⟶ Y.left} (hx₀ : x₀ ≫ X.hom = 𝟙 S)
  (hy₀ : y₀ ≫ Y.hom = 𝟙 S)

/-- Under the identifications `rigidifiedPicardFunctorIso` of rigidified Picard functors with
relative Picard presheaves, pullback of rigidified classes along a morphism carrying `x₀` to
`y₀` is relative Picard pullback. -/
@[reassoc]
theorem rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom (h : X ⟶ Y)
    (hxy : x₀ ≫ h.left = y₀) :
    rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy ≫ (rigidifiedPicardFunctorIso X.hom x₀ hx₀).hom =
      (rigidifiedPicardFunctorIso Y.hom y₀ hy₀).hom ≫ relativePicardPresheafPullback h := by
  ext T a
  obtain ⟨P, rfl⟩ := RigidifiedLineBundleClass.mk_surjective a
  have key : (rigidifiedPicardFunctorIso X.hom x₀ hx₀).hom.app T
        ((rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T (RigidifiedLineBundleClass.mk P)) =
      (relativePicardPresheafPullback h).app T
        ((rigidifiedPicardFunctorIso Y.hom y₀ hy₀).hom.app T (RigidifiedLineBundleClass.mk P)) := by
    rw [rigidifiedPicardFunctorPullback_app_apply, rigidifiedPicardFunctorIso_hom_app_apply,
      rigidifiedPicardFunctorIso_hom_app_apply, relativePicardPresheafPullback_app_mk,
      RigidifiedLineBundleClass.toLineBundleClass_pullback,
      Over.whiskerLeft_left_eq_pullbackLeftMap]
  -- The composites apply their components in turn. The intermediate objects are values of the
  -- functors, which unfold to the class groups only at default transparency, so the composites
  -- are not rewritten but compared with `key` by `exact`.
  exact key

end Rigidified

/-- Pullback on the additive relative Picard presheaves. -/
def relativePicardAddPresheafPullback (h : X ⟶ Y) :
    relativePicardAddPresheaf Y.hom ⟶ relativePicardAddPresheaf X.hom :=
  eqToHom (relativePicardAddPresheaf_eq Y.hom) ≫
    Functor.whiskerRight (relativePicardPresheafPullback h) CommGrpCat.toAddCommGrp ≫
      eqToHom (relativePicardAddPresheaf_eq X.hom).symm

/-- Additive Picard pullback is the multiplicative pullback transported along the additive
presheaf identifications. -/
theorem relativePicardAddPresheafPullback_def (h : X ⟶ Y) :
    relativePicardAddPresheafPullback h =
      eqToHom (relativePicardAddPresheaf_eq Y.hom) ≫
        Functor.whiskerRight (relativePicardPresheafPullback h) CommGrpCat.toAddCommGrp ≫
        eqToHom (relativePicardAddPresheaf_eq X.hom).symm := by
  rw [relativePicardAddPresheafPullback]

/-- Additive Picard pullback sends a represented section to the class of the pulled-back
line bundle. -/
@[simp]
lemma relativePicardAddPresheafPullback_app_mk (h : X ⟶ Y) (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom Y.hom)) :
    (relativePicardAddPresheafPullback h).app T (relativePicardAddPresheafMk Y.hom T a) =
      relativePicardAddPresheafMk X.hom T
        (LineBundleClass.pullback (Over.pullbackLeftMap T.unop.hom h) a) := by
  have hmap : eqToHom (relativePicardAddPresheaf_eq Y.hom).symm ≫
      relativePicardAddPresheafPullback h =
      Functor.whiskerRight (relativePicardPresheafPullback h) CommGrpCat.toAddCommGrp ≫
        eqToHom (relativePicardAddPresheaf_eq X.hom).symm := by
    simp [relativePicardAddPresheafPullback]
  have hcompat := congrArg (fun k ↦ k.app T
    (Additive.ofMul (QuotientGroup.mk a : (relativePicardPresheaf Y.hom).obj T))) hmap
  rw [relativePicardAddPresheafMk_eq, relativePicardAddPresheafMk_eq]
  exact hcompat.trans <|
    congrArg ((eqToHom (relativePicardAddPresheaf_eq X.hom).symm).app T)
      (congrArg Additive.ofMul (relativePicardPresheafPullback_app_mk h T a))

/-- The additive relative Picard pullback sends identities to identities. -/
@[simp]
lemma relativePicardAddPresheafPullback_id :
    relativePicardAddPresheafPullback (𝟙 X) = 𝟙 (relativePicardAddPresheaf X.hom) := by
  simp [relativePicardAddPresheafPullback]

/-- The additive relative Picard pullback reverses composition. -/
lemma relativePicardAddPresheafPullback_comp (h : X ⟶ Y) (k : Y ⟶ Z) :
    relativePicardAddPresheafPullback (h ≫ k) =
      relativePicardAddPresheafPullback k ≫ relativePicardAddPresheafPullback h := by
  simp [relativePicardAddPresheafPullback, relativePicardPresheafPullback_comp,
    Functor.whiskerRight_comp]

/-- A map factoring through a section of the base induces zero on the relative Picard
presheaf: every pulled-back bundle then comes from the test scheme. -/
lemma relativePicardAddPresheafPullback_eq_zero (h : X ⟶ Y)
    (s : Over.mk (𝟙 S) ⟶ Y) (hs : h.left = X.hom ≫ s.left) :
    relativePicardAddPresheafPullback h = 0 := by
  ext T c
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective Y.hom T c
  rw [relativePicardAddPresheafPullback_app_mk]
  have hmap : Over.pullbackLeftMap T.unop.hom h =
      pullback.fst T.unop.hom X.hom ≫
      pullback.lift (𝟙 T.unop.left) (T.unop.hom ≫ s.left) (by simp) := by
    apply pullback.hom_ext <;> simp [hs, pullback.condition_assoc]
  have hclass : (QuotientGroup.mk (LineBundleClass.pullback
      (Over.pullbackLeftMap T.unop.hom h) a) :
      (relativePicardPresheaf X.hom).obj T) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨LineBundleClass.pullback
      (pullback.lift (𝟙 T.unop.left) (T.unop.hom ≫ s.left) (by simp)) a, ?_⟩
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, hmap]
  simp only [NatTrans.app_zero, AddCommGrpCat.hom_zero, zero_apply]
  rw [relativePicardAddPresheafMk_eq]
  exact (congrArg ((eqToHom (relativePicardAddPresheaf_eq X.hom).symm).app T)
    (congrArg Additive.ofMul hclass)).trans (map_zero _)

/-- Pullback of relative Picard fppf sheaves induced by a morphism over the fixed base. -/
def relativePicardFppfSheafPullback (h : X ⟶ Y) :
    relativePicardFppfSheaf Y.hom ⟶ relativePicardFppfSheaf X.hom :=
  (relativePicardFppfSheafHomEquiv Y.hom _).symm
    (relativePicardAddPresheafPullback h ≫ relativePicardToFppfSheaf X.hom)

/-- Picard sheaf pullback agrees with pullback of the classes defining its sections. -/
@[reassoc]
lemma relativePicardToFppfSheaf_comp_pullback (h : X ⟶ Y) :
    relativePicardToFppfSheaf Y.hom ≫ (relativePicardFppfSheafPullback h).hom =
      relativePicardAddPresheafPullback h ≫ relativePicardToFppfSheaf X.hom := by
  rw [← relativePicardFppfSheafHomEquiv_apply, relativePicardFppfSheafPullback,
    Equiv.apply_symm_apply]

/-- On a represented fppf section, Picard sheaf pullback is pullback of its line-bundle class. -/
@[simp]
lemma relativePicardFppfSheafPullback_app_mk (h : X ⟶ Y) (T : (Over S)ᵒᵖ)
    (a : LineBundleClass (pullback T.unop.hom Y.hom)) :
    (relativePicardFppfSheafPullback h).hom.app T
        ((relativePicardToFppfSheaf Y.hom).app T (relativePicardAddPresheafMk Y.hom T a)) =
      (relativePicardToFppfSheaf X.hom).app T (relativePicardAddPresheafMk X.hom T
        (LineBundleClass.pullback (Over.pullbackLeftMap T.unop.hom h) a)) := by
  simpa using congrArg (fun k ↦ k.app T (relativePicardAddPresheafMk Y.hom T a))
    (relativePicardToFppfSheaf_comp_pullback h)

/-- Pullback along the identity is the identity on the relative Picard fppf sheaf. -/
@[simp]
lemma relativePicardFppfSheafPullback_id :
    relativePicardFppfSheafPullback (𝟙 X) = 𝟙 (relativePicardFppfSheaf X.hom) := by
  apply (relativePicardFppfSheafHomEquiv X.hom _).injective
  simp only [relativePicardFppfSheafHomEquiv_apply,
    relativePicardToFppfSheaf_comp_pullback, relativePicardAddPresheafPullback_id,
    Category.id_comp, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]

/-- Relative Picard fppf sheaf pullback reverses composition. -/
lemma relativePicardFppfSheafPullback_comp (h : X ⟶ Y) (k : Y ⟶ Z) :
    relativePicardFppfSheafPullback (h ≫ k) =
      relativePicardFppfSheafPullback k ≫ relativePicardFppfSheafPullback h := by
  apply (relativePicardFppfSheafHomEquiv Z.hom _).injective
  simp only [relativePicardFppfSheafHomEquiv_apply,
    relativePicardToFppfSheaf_comp_pullback, relativePicardAddPresheafPullback_comp,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    relativePicardToFppfSheaf_comp_pullback_assoc]

/-- An isomorphism over the base induces a contravariant isomorphism of relative Picard
fppf sheaves. -/
def relativePicardFppfSheafPullbackIso (e : X ≅ Y) :
    relativePicardFppfSheaf Y.hom ≅ relativePicardFppfSheaf X.hom where
  hom := relativePicardFppfSheafPullback e.hom
  inv := relativePicardFppfSheafPullback e.inv
  hom_inv_id := by rw [← relativePicardFppfSheafPullback_comp, e.inv_hom_id,
    relativePicardFppfSheafPullback_id]
  inv_hom_id := by rw [← relativePicardFppfSheafPullback_comp, e.hom_inv_id,
    relativePicardFppfSheafPullback_id]

/-- The forward morphism is pullback along the forward map of the isomorphism. -/
@[simp]
theorem relativePicardFppfSheafPullbackIso_hom (e : X ≅ Y) :
    (relativePicardFppfSheafPullbackIso e).hom = relativePicardFppfSheafPullback e.hom := (rfl)

/-- The inverse morphism is pullback along the inverse map of the isomorphism. -/
@[simp]
theorem relativePicardFppfSheafPullbackIso_inv (e : X ≅ Y) :
    (relativePicardFppfSheafPullbackIso e).inv = relativePicardFppfSheafPullback e.inv := (rfl)

/-- A map factoring through a section of the base induces zero on the relative Picard
fppf sheaf. -/
lemma relativePicardFppfSheafPullback_eq_zero (h : X ⟶ Y)
    (s : Over.mk (𝟙 S) ⟶ Y) (hs : h.left = X.hom ≫ s.left) :
    relativePicardFppfSheafPullback h = 0 := by
  apply (relativePicardFppfSheafHomEquiv Y.hom _).injective
  simp [relativePicardFppfSheafHomEquiv_apply, relativePicardToFppfSheaf_comp_pullback,
    relativePicardAddPresheafPullback_eq_zero h s hs]

end

section BaseChange

variable {S S' : Scheme.{u}} {X Y : Over S}

/-- The relative Picard base-change square, evaluated on a class of a test scheme. -/
theorem relativePicardPresheafPullback_baseChange_app (g : S' ⟶ S) (d : X ⟶ Y)
    (T : (Over S')ᵒᵖ) (c : (relativePicardPresheaf (pullback.fst g Y.hom)).obj T) :
    (relativePicardPresheafBaseChangeIso X.hom g).hom.app T
        ((relativePicardPresheafPullback (Over.pullbackLeftHom g d)).app T c) =
      (relativePicardPresheafPullback d).app ((Over.map g).op.obj T)
        ((relativePicardPresheafBaseChangeIso Y.hom g).hom.app T c) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [relativePicardPresheafPullback_app_mk, relativePicardPresheafBaseChangeIso_hom_app_mk,
    relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardPresheafPullback_app_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  simp only [Functor.op_obj, unop_op, Over.map_obj_hom, Over.map_obj_left]
  rw [Over.pullbackRightPullbackFstIso_inv_naturality]

/-- Relative Picard pullback commutes with the base-change comparison of families. -/
@[reassoc]
theorem relativePicardPresheafPullback_comp_baseChangeIso_hom (g : S' ⟶ S) (d : X ⟶ Y) :
    relativePicardPresheafPullback (Over.pullbackLeftHom g d) ≫
        (relativePicardPresheafBaseChangeIso X.hom g).hom =
      (relativePicardPresheafBaseChangeIso Y.hom g).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardPresheafPullback d) := by
  ext T c
  exact relativePicardPresheafPullback_baseChange_app g d T c

/-- Base change of rigidified line-bundle classes commutes with pullback along a pointed
morphism. The base-changed morphism is written with the new base as its first factor. -/
theorem rigidifiedPicardFunctorBaseChangeIso_hom_naturality (g : S' ⟶ S)
    {x : S ⟶ X.left} {y : S ⟶ Y.left} (hx : x ≫ X.hom = 𝟙 S) (hy : y ≫ Y.hom = 𝟙 S)
    (h : X ⟶ Y) (hxy : x ≫ h.left = y) :
    rigidifiedPicardFunctorPullback (baseChangeSection_fst X.hom x hx (Over.mk g))
        (baseChangeSection_fst Y.hom y hy (Over.mk g)) (Over.pullbackLeftHom g h)
        (baseChangeSection_comp_pullbackLeftHom_left g hx hy h hxy) ≫
      (rigidifiedPicardFunctorBaseChangeIso X.hom g x hx).hom =
    (rigidifiedPicardFunctorBaseChangeIso Y.hom g y hy).hom ≫
      Functor.whiskerLeft (Over.map g).op (rigidifiedPicardFunctorPullback hx hy h hxy) := by
  apply (cancel_mono (Functor.whiskerLeft (Over.map g).op
    (rigidifiedPicardFunctorIso X.hom x hx).hom)).mp
  rw [Category.assoc, rigidifiedPicardFunctorBaseChangeIso_hom_comp_whiskerLeft_iso_hom]
  refine (rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom_assoc
    (baseChangeSection_fst X.hom x hx (Over.mk g))
    (baseChangeSection_fst Y.hom y hy (Over.mk g)) (Over.pullbackLeftHom g h)
    (baseChangeSection_comp_pullbackLeftHom_left g hx hy h hxy) _).trans ?_
  rw [relativePicardPresheafPullback_comp_baseChangeIso_hom,
    Category.assoc, ← Functor.whiskerLeft_comp,
    rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom,
    Functor.whiskerLeft_comp]
  rw [rigidifiedPicardFunctorBaseChangeIso_hom_comp_whiskerLeft_iso_hom_assoc]
  -- The structure map of the left-ordered slice object is its first projection.
  rfl

private theorem relativePicardFppfSheafPullback_baseChange_app_mk (g : S' ⟶ S) (h : X ⟶ Y)
    (T : (Over S')ᵒᵖ) (a : LineBundleClass (pullback T.unop.hom (pullback.fst g Y.hom))) :
    (relativePicardFppfSheafBaseChangeIso X.hom g).hom.hom.app T
        ((relativePicardFppfSheafPullback (Over.pullbackLeftHom g h)).hom.app T
          ((relativePicardToFppfSheaf (pullback.fst g Y.hom)).app T
            (relativePicardAddPresheafMk (pullback.fst g Y.hom) T a))) =
      (relativePicardFppfSheafPullback h).hom.app ((Over.map g).op.obj T)
        ((relativePicardFppfSheafBaseChangeIso Y.hom g).hom.hom.app T
          ((relativePicardToFppfSheaf (pullback.fst g Y.hom)).app T
            (relativePicardAddPresheafMk (pullback.fst g Y.hom) T a))) := by
  have hpullback := relativePicardFppfSheafPullback_app_mk (Over.pullbackLeftHom g h) T a
  simp only [Over.mk_hom] at hpullback
  rw [hpullback,
    relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk,
    relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk,
    relativePicardFppfSheafPullback_app_mk, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp]
  simp only [Functor.op_obj, Opposite.unop_op, Over.map_obj_hom, Over.map_obj_left]
  rw [Over.pullbackRightPullbackFstIso_inv_naturality]

/-- The canonical sheaf base-change comparison commutes with Picard pullback. -/
@[reassoc]
theorem relativePicardFppfSheafPullback_comp_baseChangeIso_hom (g : S' ⟶ S) (h : X ⟶ Y) :
    relativePicardFppfSheafPullback (Over.pullbackLeftHom g h) ≫
        (relativePicardFppfSheafBaseChangeIso X.hom g).hom =
      (relativePicardFppfSheafBaseChangeIso Y.hom g).hom ≫
        ((Over.map g).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).map
          (relativePicardFppfSheafPullback h) := by
  apply (relativePicardFppfSheafHomEquiv (pullback.fst g Y.hom) _).injective
  ext T c
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective (pullback.fst g Y.hom) T c
  simp only [relativePicardFppfSheafHomEquiv_apply, NatTrans.comp_app, AddCommGrpCat.comp_apply,
    ObjectProperty.FullSubcategory.comp_hom, Functor.sheafPushforwardContinuous_map_hom_app]
  exact relativePicardFppfSheafPullback_baseChange_app_mk g h T a

end BaseChange

end TauCeti.AlgebraicGeometry
