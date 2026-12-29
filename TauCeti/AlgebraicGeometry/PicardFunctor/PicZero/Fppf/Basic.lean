/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The degree-zero relative Picard fppf sheaf

For a smooth proper geometrically connected family of curves `f : X ⟶ S`, the degree-zero
relative Picard presheaf consists of the line-bundle classes having degree zero on every
geometric fibre. This file defines its fppf sheafification and embeds it into the relative Picard
fppf sheaf.

The inclusion is a monomorphism: the degree-zero presheaf is a subgroup presheaf of the relative
Picard presheaf, and sheafification of additive commutative groups preserves finite limits and
hence monomorphisms. The resulting subsheaf is the functorial `Pic⁰` used before representability.
Identifying it with an open-and-closed identity component of a representing Picard scheme needs
the geometric representability and local-constancy theorems and is not asserted here.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFppfSheaf`: the fppf sheafification of the
  degree-zero relative Picard presheaf;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroToFppfSheaf`: its sheafification map;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroToFppfSheafOfMul`: the same map on the
  underlying multiplicatively written degree-zero Picard functor;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroToFppfSheafAddHom`: the same map as an
  additive homomorphism on sections of the multiplicatively written degree-zero presheaf;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFppfSheafι`: the monomorphism from the
  degree-zero sheaf to the relative Picard fppf sheaf, compatible with the sheafification maps;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFppfSheafHomEquiv`: the universal property
  of the degree-zero sheafification.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.4--9.5.
* The Stacks Project, Tag 0B9R.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- The degree-zero relative Picard presheaf, transported from multiplicative to additive
notation before fppf sheafification. -/
def relativePicardDegreeZeroAddPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  relativePicardDegreeZeroFunctor f ⋙ CommGrpCat.toAddCommGrp

/-- The additive degree-zero relative Picard presheaf is obtained from the multiplicative one by
the equivalence between commutative groups and additive commutative groups. -/
theorem relativePicardDegreeZeroAddPresheaf_eq :
    relativePicardDegreeZeroAddPresheaf f =
      relativePicardDegreeZeroFunctor f ⋙ CommGrpCat.toAddCommGrp := by
  rw [relativePicardDegreeZeroAddPresheaf]

/-- The sections of the additive degree-zero Picard presheaf are the additive presentation of
the sections of the multiplicatively written degree-zero Picard functor. -/
def relativePicardDegreeZeroAddPresheafAddEquiv (T : (Over S)ᵒᵖ) :
    Additive ((relativePicardDegreeZeroFunctor f).obj T) ≃+
      (relativePicardDegreeZeroAddPresheaf f).obj T :=
  AddEquiv.refl _

/-- The additive presentation identifies the presheaf section with its native additive class. -/
@[simp]
theorem relativePicardDegreeZeroAddPresheaf_eqToHom_app_addEquiv
    (T : (Over S)ᵒᵖ) (c : Additive ((relativePicardDegreeZeroFunctor f).obj T)) :
    ConcreteCategory.hom (C := AddCommGrpCat.{u + 1})
      (X := (relativePicardDegreeZeroAddPresheaf f).obj T)
      (Y := CommGrpCat.toAddCommGrp.obj ((relativePicardDegreeZeroFunctor f).obj T))
      (eqToHom (by simpa only [Functor.comp_obj] using
        Functor.congr_obj (relativePicardDegreeZeroAddPresheaf_eq f) T))
      (relativePicardDegreeZeroAddPresheafAddEquiv f T c) = c := by
  rfl

/-- The inverse presentation transport is the canonical additive class equivalence. -/
@[simp]
theorem relativePicardDegreeZeroAddPresheaf_eqToHom_symm_app
    (T : (Over S)ᵒᵖ) (c : Additive ((relativePicardDegreeZeroFunctor f).obj T)) :
    ConcreteCategory.hom (C := AddCommGrpCat.{u + 1})
      (X := CommGrpCat.toAddCommGrp.obj ((relativePicardDegreeZeroFunctor f).obj T))
      (Y := (relativePicardDegreeZeroAddPresheaf f).obj T)
      (eqToHom (by simpa only [Functor.comp_obj] using
        Functor.congr_obj (relativePicardDegreeZeroAddPresheaf_eq f).symm T)) c =
      relativePicardDegreeZeroAddPresheafAddEquiv f T c := by
  rfl

/-- Pullback of a section commutes with changing the degree-zero Picard functor from
multiplicative to additive notation. -/
@[simp]
lemma relativePicardDegreeZeroAddPresheaf_map_addEquiv_ofMul {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (c : (relativePicardDegreeZeroFunctor f).obj T) :
    (relativePicardDegreeZeroAddPresheaf f).map φ
        (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)) =
      relativePicardDegreeZeroAddPresheafAddEquiv f T'
        (Additive.ofMul ((relativePicardDegreeZeroFunctor f).map φ c)) := by
  rfl

private instance : Mono (Functor.whiskerRight (relativePicardDegreeZeroFunctorι f)
    CommGrpCat.toAddCommGrp) := by
  suffices ∀ T, Mono ((Functor.whiskerRight (relativePicardDegreeZeroFunctorι f)
      CommGrpCat.toAddCommGrp).app T) from NatTrans.mono_of_mono_app _
  intro T
  exact ConcreteCategory.mono_of_injective _
    (relativePicardDegreeZeroFunctorι_app_injective f T)

/-- The inclusion of the additive degree-zero relative Picard presheaf into the additive relative
Picard presheaf. -/
def relativePicardDegreeZeroAddPresheafι :
    relativePicardDegreeZeroAddPresheaf f ⟶ relativePicardAddPresheaf f :=
  eqToHom (relativePicardDegreeZeroAddPresheaf_eq f) ≫
    Functor.whiskerRight (relativePicardDegreeZeroFunctorι f) CommGrpCat.toAddCommGrp ≫
    eqToHom (relativePicardAddPresheaf_eq f).symm

/-- The additive inclusion is the degree-zero inclusion under the additive presheaf
identifications. -/
theorem relativePicardDegreeZeroAddPresheafι_def :
    relativePicardDegreeZeroAddPresheafι f =
      eqToHom (relativePicardDegreeZeroAddPresheaf_eq f) ≫
        Functor.whiskerRight (relativePicardDegreeZeroFunctorι f) CommGrpCat.toAddCommGrp ≫
        eqToHom (relativePicardAddPresheaf_eq f).symm :=
  (rfl)

/-- The inclusion of additive presheaves sends a degree-zero section to the section of the
additive relative Picard presheaf represented by the same line-bundle class. -/
lemma relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul {T : (Over S)ᵒᵖ}
    (c : (relativePicardDegreeZeroFunctor f).obj T) (a : LineBundleClass (pullback T.unop.hom f))
    (ha : (relativePicardDegreeZeroFunctorι f).app T c = QuotientGroup.mk a) :
    (relativePicardDegreeZeroAddPresheafι f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)) =
      relativePicardAddPresheafMk f T a := by
  rw [relativePicardAddPresheafMk_eq, ← ha]
  -- Both sides unfold to `Additive.ofMul ((relativePicardDegreeZeroFunctorι f).app T c)`:
  -- `relativePicardDegreeZeroAddPresheafAddEquiv` is `AddEquiv.refl _`, the `eqToHom` components
  -- of `relativePicardDegreeZeroAddPresheafι` are identities, and the whiskered component under
  -- `CommGrpCat.toAddCommGrp` acts on `Additive.ofMul` by applying the same homomorphism.
  rfl

/-- The inclusion of the additive degree-zero relative Picard presheaf is a monomorphism. -/
instance : Mono (relativePicardDegreeZeroAddPresheafι f) := by
  unfold relativePicardDegreeZeroAddPresheafι
  infer_instance

/-- The **degree-zero relative Picard fppf sheaf** of a smooth proper geometrically connected
family of curves, obtained by sheafifying the presheaf of classes having degree zero on every
geometric fibre. -/
def relativePicardDegreeZeroFppfSheaf :
    Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
    (relativePicardDegreeZeroAddPresheaf f)

/-- The degree-zero relative Picard fppf sheaf is the fppf sheafification of the additive
degree-zero presheaf. -/
theorem relativePicardDegreeZeroFppfSheaf_eq :
    relativePicardDegreeZeroFppfSheaf f =
      (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).obj
        (relativePicardDegreeZeroAddPresheaf f) := by
  rw [relativePicardDegreeZeroFppfSheaf]

/-- The underlying presheaf of the degree-zero relative Picard fppf sheaf is the sheafification
of the additive degree-zero presheaf. -/
@[simp]
theorem relativePicardDegreeZeroFppfSheaf_obj :
    (relativePicardDegreeZeroFppfSheaf f).obj =
      sheafify (Scheme.fppfTopology.over S) (relativePicardDegreeZeroAddPresheaf f) := by
  exact congrArg (fun F : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1} ↦ F.obj)
    (relativePicardDegreeZeroFppfSheaf_eq f)

/-- The canonical map from the degree-zero relative Picard presheaf to its fppf
sheafification. -/
def relativePicardDegreeZeroToFppfSheaf :
    relativePicardDegreeZeroAddPresheaf f ⟶ (relativePicardDegreeZeroFppfSheaf f).obj :=
  (toSheafify (Scheme.fppfTopology.over S) (relativePicardDegreeZeroAddPresheaf f) :
      relativePicardDegreeZeroAddPresheaf f ⟶
        sheafify (Scheme.fppfTopology.over S) (relativePicardDegreeZeroAddPresheaf f)) ≫
    eqToHom (relativePicardDegreeZeroFppfSheaf_obj f).symm

/-- The canonical map to the degree-zero relative Picard fppf sheaf is the unit of fppf
sheafification. -/
theorem relativePicardDegreeZeroToFppfSheaf_eq :
    relativePicardDegreeZeroToFppfSheaf f =
      toSheafify (Scheme.fppfTopology.over S) (relativePicardDegreeZeroAddPresheaf f) ≫
        eqToHom (relativePicardDegreeZeroFppfSheaf_obj f).symm := by
  rw [relativePicardDegreeZeroToFppfSheaf]

/-- The additive homomorphism taking a degree-zero Picard class to its fppf sheafification. -/
def relativePicardDegreeZeroToFppfSheafAddHom (T : (Over S)ᵒᵖ) :
    Additive ((relativePicardDegreeZeroFunctor f).obj T) →+
      (relativePicardDegreeZeroFppfSheaf f).obj.obj T :=
  ((relativePicardDegreeZeroToFppfSheaf f).app T).hom.comp
    (relativePicardDegreeZeroAddPresheafAddEquiv f T).toAddMonoidHom

/-- The additive homomorphism is the Picard presheaf's sheafification map on sections. -/
@[simp]
lemma relativePicardDegreeZeroToFppfSheafAddHom_apply (T : (Over S)ᵒᵖ)
    (c : Additive ((relativePicardDegreeZeroFunctor f).obj T)) :
    relativePicardDegreeZeroToFppfSheafAddHom f T c =
      (relativePicardDegreeZeroToFppfSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T c) := by
  simp only [relativePicardDegreeZeroToFppfSheafAddHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- Degree-zero Picard classes with equal images in the Picard presheaf have equal
images under fppf sheafification. -/
lemma relativePicardDegreeZeroToFppfSheafAddHom_eq_of_ι_eq {T : (Over S)ᵒᵖ}
    {a b : (relativePicardDegreeZeroFunctor f).obj T}
    (h : (relativePicardDegreeZeroFunctorι f).app T a =
      (relativePicardDegreeZeroFunctorι f).app T b) :
    relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul a) =
      relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul b) :=
  congrArg (fun c ↦ relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul c))
    (relativePicardDegreeZeroFunctorι_app_injective f T h)

/-- The canonical map from the multiplicatively written degree-zero Picard presheaf to the
underlying presheaf of sets of its additive fppf sheafification. It sends a section `c` to the
sheafification image of `Additive.ofMul c`. -/
def relativePicardDegreeZeroToFppfSheafOfMul :
    relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat ⟶
      (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat where
  app T := TypeCat.ofHom fun c ↦
    relativePicardDegreeZeroToFppfSheafAddHom f T (Additive.ofMul c)
  naturality T T' φ := by
    ext c
    -- Expose the pointwise form hidden by the two forgetful-functor composites.
    change (relativePicardDegreeZeroToFppfSheaf f).app T'
        (relativePicardDegreeZeroAddPresheafAddEquiv f T'
          (Additive.ofMul ((relativePicardDegreeZeroFunctor f).map φ c))) =
      ((relativePicardDegreeZeroFppfSheaf f).obj.map φ)
        ((relativePicardDegreeZeroToFppfSheaf f).app T
          (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)))
    rw [← relativePicardDegreeZeroAddPresheaf_map_addEquiv_ofMul]
    exact ConcreteCategory.congr_hom
      (NatTrans.naturality (relativePicardDegreeZeroToFppfSheaf f) φ)
      (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c))

/-- The canonical map from the multiplicative degree-zero Picard presheaf sends a section to the
sheafification image of the corresponding additive section. -/
@[simp]
lemma relativePicardDegreeZeroToFppfSheafOfMul_app_apply {T : (Over S)ᵒᵖ}
    (c : (relativePicardDegreeZeroFunctor f).obj T) :
    ConcreteCategory.hom (C := Type (u + 1))
        (X := ToType ((relativePicardDegreeZeroFunctor f).obj T))
        (Y := ToType ((relativePicardDegreeZeroFppfSheaf f).obj.obj T))
        ((relativePicardDegreeZeroToFppfSheafOfMul f).app T) c =
      (relativePicardDegreeZeroToFppfSheaf f).app T
        (relativePicardDegreeZeroAddPresheafAddEquiv f T (Additive.ofMul c)) := by
  rw [relativePicardDegreeZeroToFppfSheafOfMul]
  rfl

/-- Sheafification followed by the multiplicative presentation agrees with the map on
underlying sets, after any natural transformation to the degree-zero presheaf. -/
theorem whiskerRight_relativePicardDegreeZeroToFppfSheaf_eq
    {F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1}} (φ : F ⟶ relativePicardDegreeZeroFunctor f) :
    Functor.whiskerRight
        (Functor.whiskerRight φ CommGrpCat.toAddCommGrp ≫
          eqToHom (relativePicardDegreeZeroAddPresheaf_eq f).symm ≫
          relativePicardDegreeZeroToFppfSheaf f)
        (AddCommGrpCat.toCommGrp ⋙ forget CommGrpCat) =
      Functor.whiskerRight φ (forget CommGrpCat) ≫ relativePicardDegreeZeroToFppfSheafOfMul f := by
  ext T a
  -- Normalize the carrier of the additive and multiplicative presentations before rewriting.
  change ↑(F.obj T) at a
  -- The two presentations have definitionally equal carriers, but the concrete-category
  -- composition rewrite cannot match across the unreduced Additive and Multiplicative tags.
  change Multiplicative.ofAdd
      ((relativePicardDegreeZeroToFppfSheaf f).app T
        ((eqToHom (relativePicardDegreeZeroAddPresheaf_eq f).symm).app T
          (Additive.ofMul (φ.app T a)))) =
    Multiplicative.ofAdd ((relativePicardDegreeZeroToFppfSheafOfMul f).app T (φ.app T a))
  have happ := ConcreteCategory.congr_hom
    (eqToHom_app (relativePicardDegreeZeroAddPresheaf_eq f).symm T) (Additive.ofMul (φ.app T a))
  have htransport := happ.trans
    (relativePicardDegreeZeroAddPresheaf_eqToHom_symm_app f T (Additive.ofMul (φ.app T a)))
  have h := congrArg (fun c ↦ (relativePicardDegreeZeroToFppfSheaf f).app T c) htransport
  exact congrArg Multiplicative.ofAdd
    (h.trans (relativePicardDegreeZeroToFppfSheafOfMul_app_apply f (φ.app T a)).symm)

/-- Every section of the degree-zero relative Picard fppf sheaf is fppf-locally represented by a
section of the degree-zero relative Picard presheaf. -/
instance isLocallySurjective_relativePicardDegreeZeroToFppfSheaf :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (relativePicardDegreeZeroToFppfSheaf f) := by
  rw [relativePicardDegreeZeroToFppfSheaf_eq]
  infer_instance

/-- The inclusion of the degree-zero relative Picard fppf sheaf into the full relative Picard
fppf sheaf, obtained by sheafifying the inclusion of presheaves. -/
def relativePicardDegreeZeroFppfSheafι :
    relativePicardDegreeZeroFppfSheaf f ⟶ relativePicardFppfSheaf f :=
  eqToHom (relativePicardDegreeZeroFppfSheaf_eq f) ≫
    (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).map
      (relativePicardDegreeZeroAddPresheafι f) ≫
    eqToHom (relativePicardFppfSheaf_eq f).symm

/-- The inclusion of degree-zero fppf sheaves is obtained by applying sheafification to the
inclusion of additive Picard presheaves and transporting along the defining equalities. -/
theorem relativePicardDegreeZeroFppfSheafι_eq :
    relativePicardDegreeZeroFppfSheafι f =
      eqToHom (relativePicardDegreeZeroFppfSheaf_eq f) ≫
        (presheafToSheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).map
          (relativePicardDegreeZeroAddPresheafι f) ≫
        eqToHom (relativePicardFppfSheaf_eq f).symm := by
  rw [relativePicardDegreeZeroFppfSheafι]

/-- The inclusion of the degree-zero relative Picard fppf sheaf is a monomorphism. -/
instance : Mono (relativePicardDegreeZeroFppfSheafι f) := by
  unfold relativePicardDegreeZeroFppfSheafι
  infer_instance

/-- The inclusion of degree-zero fppf sheaves is compatible with the canonical maps from the
degree-zero and full relative Picard presheaves to their fppf sheafifications. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroToFppfSheaf_comp_relativePicardDegreeZeroFppfSheafι_hom :
    relativePicardDegreeZeroToFppfSheaf f ≫ (relativePicardDegreeZeroFppfSheafι f).hom =
      relativePicardDegreeZeroAddPresheafι f ≫ relativePicardToFppfSheaf f := by
  rw [relativePicardToFppfSheaf_eq, ← Category.assoc, toSheafify_naturality]
  simp [relativePicardDegreeZeroToFppfSheaf, relativePicardDegreeZeroFppfSheafι, sheafifyMap]

/-- The inclusion of degree-zero fppf sheaves sends the image of a degree-zero presheaf section to
the image of its inclusion into the full relative Picard presheaf. -/
@[simp]
theorem relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf {T : (Over S)ᵒᵖ}
    (c : (relativePicardDegreeZeroAddPresheaf f).obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((relativePicardDegreeZeroToFppfSheaf f).app T c) =
      (relativePicardToFppfSheaf f).app T ((relativePicardDegreeZeroAddPresheafι f).app T c) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativePicardDegreeZeroToFppfSheaf_comp_relativePicardDegreeZeroFppfSheafι_hom f) T) c

/-- Injectivity of sheafification on the full Picard presheaf at a test scheme implies
injectivity on its degree-zero subpresheaf there. -/
theorem relativePicardDegreeZeroToFppfSheaf_app_injective_of_injective {T : (Over S)ᵒᵖ}
    (h : Function.Injective ((relativePicardToFppfSheaf f).app T)) :
    Function.Injective ((relativePicardDegreeZeroToFppfSheaf f).app T) := by
  intro c d hcd
  apply (AddCommGrpCat.mono_iff_injective ((relativePicardDegreeZeroAddPresheafι f).app T)).mp
    inferInstance
  apply h
  simpa only [relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf] using
    congrArg ((relativePicardDegreeZeroFppfSheafι f).hom.app T) hcd

/-- The image in the full Picard fppf sheaf of a class sheafified in degree zero agrees with
its sheafification as a class in the full relative Picard presheaf. -/
@[simp↓]
theorem relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf_mk {T : (Over S)ᵒᵖ}
    (c : (relativePicardPresheaf f).obj T)
    (hc : c ∈ (relativePicardDegreeZeroSubfunctor f).obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((relativePicardDegreeZeroToFppfSheaf f).app T
          (relativePicardDegreeZeroAddPresheafAddEquiv f T
            (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f c hc)))) =
      (relativePicardToFppfSheafOfMul f).app T c := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c
  have hclass : (relativePicardDegreeZeroFunctorι f).app T
      (relativePicardDegreeZeroFunctor.mk f c hc) = QuotientGroup.mk a := by
    rw [relativePicardDegreeZeroFunctorι_app_mk, ha]
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf,
    relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f _ _ hclass,
    ← relativePicardToFppfSheafOfMul_app_mk, ha]

/-- **Universal property of the degree-zero relative Picard fppf sheaf.** Maps from its
sheafification to an fppf sheaf `F` are naturally equivalent to maps from the additive
degree-zero presheaf to the underlying presheaf of `F`. -/
def relativePicardDegreeZeroFppfSheafHomEquiv
    (F : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}) :
    (relativePicardDegreeZeroFppfSheaf f ⟶ F) ≃
      (relativePicardDegreeZeroAddPresheaf f ⟶ F.obj) :=
  (Iso.homCongr (eqToIso (relativePicardDegreeZeroFppfSheaf_eq f)) (Iso.refl F)).trans <|
    (sheafificationAdjunction (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1}).homEquiv
      (relativePicardDegreeZeroAddPresheaf f) F

/-- The universal-property equivalence restricts a sheaf morphism along the canonical map from
the degree-zero relative Picard presheaf. -/
@[simp]
theorem relativePicardDegreeZeroFppfSheafHomEquiv_apply
    (F : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u + 1})
    (g : relativePicardDegreeZeroFppfSheaf f ⟶ F) :
    relativePicardDegreeZeroFppfSheafHomEquiv f F g =
      relativePicardDegreeZeroToFppfSheaf f ≫ g.hom := by
  rw [relativePicardDegreeZeroFppfSheafHomEquiv]
  dsimp only [Equiv.trans_apply, Iso.homCongr_apply]
  rw [Adjunction.homEquiv_unit]
  simp [relativePicardDegreeZeroToFppfSheaf, Category.assoc]

end

end TauCeti.AlgebraicGeometry
