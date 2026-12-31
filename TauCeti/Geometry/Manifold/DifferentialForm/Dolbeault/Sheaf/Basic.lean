/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Sheaves.LocalPredicate
public import TauCeti.CategoryTheory.Sites.GlobalSections
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The sheaves of smooth forms of type `(p,q)` and the Dolbeault complex of sheaves

Let `M` be a complex manifold and `F` a complex normed space. The smooth `F`-valued forms of type
`(p,q)` on the open subsets of `M` form a sheaf of complex vector spaces, whose restriction maps
are the pullbacks along the inclusions of open subsets. The operators `∂bar` commute with
restriction, so they are morphisms from the sheaf of forms of type `(p,q)` to the sheaf of forms of
type `(p,q+1)`, and for fixed `p` they form a complex of sheaves. Its complex of sections over an
open subset `U` is the Dolbeault complex of the complex manifold `U`.

The model space of `M` may be infinite-dimensional, and `F` need not be complete.

## Main declarations

* `TauCeti.typeFormsSheaf`: the sheaf of smooth `F`-valued forms of type `(p,q)`.
* `TauCeti.typeFormsSheaf.sectionsEquiv`: its sections over `U` are the forms of type `(p,q)`
  on `U`.
* `TauCeti.typeFormsSheaf.globalSectionsEquiv`: its global sections are the forms of type `(p,q)`
  on `M`.
* `TauCeti.typeFormsSheaf.delBar`: the morphism of sheaves given by `∂bar`.
* `TauCeti.dolbeaultSheafComplex`: the complex of sheaves of forms of type `(p,•)`.
* `TauCeti.dolbeaultSheafComplex.sectionsIso`: its complex of sections over `U` is the Dolbeault
  complex of `U`, naturally in `U` (`TauCeti.dolbeaultSheafComplex.sectionsIso_hom_naturality`).
* `TauCeti.dolbeaultSheafComplex.globalSectionsEquiv`: its global sections in degree `q` are the
  forms of type `(p,q)` on `M`, with the operator `∂bar` as differential.
* `TauCeti.dolbeaultSheafComplex.closedFormsEquiv`: its global sections in degree `q` killed by the
  differential are the `∂bar`-closed forms of type `(p,q)`. Those in the image of the incoming
  differential are the `∂bar`-exact forms
  (`TauCeti.dolbeaultSheafComplex.globalSectionsEquiv_symm_mem_range_iff`).

## Implementation notes

A form is a function on `M` with values in the alternating maps on the model space, so the sheaf
condition is that of the functions satisfying a local predicate
(`TopCat.subpresheafToTypes.isSheaf`). The predicate is that the function is a smooth form of type
`(p,q)`. It is local since smoothness is, and since the type is a condition at each point.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Section 6.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Section 2.6.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

universe u v w

/-! ### The sheaf of forms of type `(p,q)` -/

section Sheaf

variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : ℕ)

variable {E M} in
/-- Restriction of the forms of type `(p,q)` from `U` to a smaller open subset `V`. -/
private abbrev restrictTypeForms {U V : Opens M} (h : V ≤ U) :
    (ofComplexManifold E U).typeForms (F := F) p q →ₗ[ℂ]
      (ofComplexManifold E V).typeForms (F := F) p q :=
  mpullbackType (contMDiff_inclusion h) (isPseudoholomorphic_ofComplexManifold_inclusion h) p q

variable {E M F p q} in
private theorem restrictTypeForms_val_apply {U V : Opens M} (h : V ≤ U)
    (φ : (ofComplexManifold E U).typeForms (F := F) p q) (x : V) :
    (restrictTypeForms F p q h φ).val.val x = φ.val.val (Opens.inclusion h x) := by
  rw [restrictTypeForms, coe_mpullbackType, SmoothForm.coe_mpullback, mpullback_inclusion_apply]

variable {E M} in
private theorem restrictTypeForms_refl (U : Opens M) :
    restrictTypeForms (E := E) F p q (le_refl U) = LinearMap.id :=
  have hid : Opens.inclusion (le_refl U) = id := Set.inclusion_eq_id _
  (mpullbackType_congr hid _ _ contMDiff_id (isPseudoholomorphic_id _) p q).trans
    (mpullbackType_id _ p q)

variable {E M} in
private theorem restrictTypeForms_trans {U V W : Opens M} (h : V ≤ U) (h' : W ≤ V) :
    restrictTypeForms (E := E) F p q (h'.trans h) =
      restrictTypeForms F p q h' ∘ₗ restrictTypeForms F p q h :=
  have hcomp : Opens.inclusion (h'.trans h) = Opens.inclusion h ∘ Opens.inclusion h' :=
    (Set.inclusion_comp_inclusion h' h).symm
  (mpullbackType_congr hcomp _ _
    ((contMDiff_inclusion h).comp (contMDiff_inclusion h'))
    ((isPseudoholomorphic_ofComplexManifold_inclusion h).comp
      (isPseudoholomorphic_ofComplexManifold_inclusion h')) p q).trans
    (mpullbackType_comp _ _ _ _ p q)

/-- The presheaf of smooth forms of type `(p,q)`. -/
private def typeFormsPresheaf : TopCat.Presheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ ((ofComplexManifold E (U.unop : Opens M)).typeForms (F := F) p q)
  map h := ModuleCat.ofHom (restrictTypeForms F p q h.unop.le)
  map_id U := ModuleCat.hom_ext (restrictTypeForms_refl F p q U.unop)
  map_comp f g := ModuleCat.hom_ext (restrictTypeForms_trans F p q f.unop.le g.unop.le)

/-- The functions which are smooth forms of type `(p,q)`. This is a local condition. -/
private def typeFormsLocalPredicate :
    TopCat.LocalPredicate (fun _ : TopCat.of M ↦ E [⋀^Fin (p + q)]→L[ℝ] F) where
  pred {U} f := ∃ φ : (ofComplexManifold E (U : Opens M)).typeForms (F := F) p q, φ.val.val = f
  res {V U} i f := fun ⟨φ, hφ⟩ ↦ ⟨restrictTypeForms F p q (U := U) (V := V) i.le φ, by
    subst hφ
    exact funext fun x ↦ restrictTypeForms_val_apply _ _ _⟩
  locality {U} f h := by
    choose V hV i φ hφ using h
    have hres (x : U) : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion (i x).le)
        (f : RoughForm 𝓘(ℝ, E) (U : Opens M) F (p + q)) = (φ x).val.val :=
      funext fun y ↦ (mpullback_inclusion_apply (i x).le
        (f : RoughForm 𝓘(ℝ, E) (U : Opens M) F (p + q)) y).trans (congrFun (hφ x) y).symm
    have hf : IsSmoothForm 𝓘(ℝ, E) ∞ (f : RoughForm 𝓘(ℝ, E) (U : Opens M) F (p + q)) :=
      .of_mpullback_inclusion (fun x ↦ (i x).le) (fun x ↦ ⟨x, hV x⟩) fun x ↦ by
        rw [hres x]
        exact (φ x).val.isSmoothForm
    refine ⟨⟨⟨f, hf.mem_smoothBundleForms⟩, (mem_typeForms _ p q _).2 <|
      SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x ↦ ?_⟩⟩, rfl⟩
    have hx := ((mem_typeForms _ p q _).1 (φ x).property).apply ⟨x, hV x⟩
    rw [toEndomorphism_ofComplexManifold] at hx ⊢
    rw [congrFun (hφ x) ⟨x, hV x⟩] at hx
    exact hx

/-- The presheaf of sets underlying the presheaf of forms of type `(p,q)` is that of the functions
satisfying the local predicate. -/
private def typeFormsPresheafForgetIso :
    typeFormsPresheaf E M F p q ⋙ forget (ModuleCat.{max u v w} ℂ) ≅
      TopCat.subpresheafToTypes (typeFormsLocalPredicate E M F p q).toPrelocalPredicate :=
  NatIso.ofComponents (fun U ↦ (Equiv.ofBijective
    (fun φ : (ofComplexManifold E (U.unop : Opens M)).typeForms (F := F) p q ↦
      (⟨φ.val.val, φ, rfl⟩ : { f // (typeFormsLocalPredicate E M F p q).pred f }))
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
      fun ⟨_, φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩⟩).toIso)
    fun f ↦ by
      ext φ
      exact Subtype.ext (funext fun x ↦ restrictTypeForms_val_apply f.unop.le φ x)

/-- The sheaf of smooth `F`-valued forms of type `(p,q)` on a complex manifold `M`, as a sheaf of
complex vector spaces. Its sections over `U` are identified with the forms on the complex manifold
`U` by `TauCeti.typeFormsSheaf.sectionsEquiv`. -/
def typeFormsSheaf : TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M) where
  obj := typeFormsPresheaf E M F p q
  property := by
    have : Limits.HasLimitsOfSize.{u, u} (ModuleCat.{max u v w} ℂ) :=
      ModuleCat.hasLimitsOfSize.{u, u, max u v w}
    have : Limits.ReflectsLimitsOfSize.{u, u} (forget (ModuleCat.{max u v w} ℂ)) :=
      Limits.reflectsLimits_of_reflectsIsomorphisms
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{max u v w} ℂ)) ?_
    exact TopCat.Presheaf.isSheaf_of_iso (typeFormsPresheafForgetIso E M F p q).symm
      (TopCat.subpresheafToTypes.isSheaf _)

namespace typeFormsSheaf

variable {E M F p q}

/-- The sections of the sheaf of forms of type `(p,q)` over `U` are the forms of type `(p,q)` on
the complex manifold `U`. -/
def sectionsEquiv (U : Opens M) : (typeFormsSheaf E M F p q).obj.obj (op U) ≃ₗ[ℂ]
    (ofComplexManifold E U).typeForms (F := F) p q :=
  LinearEquiv.refl ℂ _

/-- Restriction of sections is pullback of forms along the inclusion. -/
@[simp]
theorem sectionsEquiv_map {U V : Opens M} (h : V ⟶ U)
    (s : (typeFormsSheaf E M F p q).obj.obj (op U)) :
    sectionsEquiv V ((typeFormsSheaf E M F p q).obj.map h.op s) =
      mpullbackType (contMDiff_inclusion h.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion h.le) p q (sectionsEquiv U s) :=
  (rfl)

/-- Restriction of sections does not change the values of a form. -/
theorem sectionsEquiv_map_val_apply {U V : Opens M} (h : V ⟶ U)
    (s : (typeFormsSheaf E M F p q).obj.obj (op U)) (x : V) :
    (sectionsEquiv V ((typeFormsSheaf E M F p q).obj.map h.op s)).val.val x =
      (sectionsEquiv U s).val.val (Opens.inclusion h.le x) := by
  rw [sectionsEquiv_map]
  exact restrictTypeForms_val_apply h.le _ x

/-- Two sections are equal if the corresponding forms have the same values. -/
theorem section_ext {U : Opens M} {s t : (typeFormsSheaf E M F p q).obj.obj (op U)}
    (h : ∀ x, (sectionsEquiv U s).val.val x = (sectionsEquiv U t).val.val x) : s = t :=
  (sectionsEquiv U).injective (Subtype.ext (Subtype.ext (funext h)))

/-- The operator `∂bar` on the sections over `U`. -/
private def delBarApp (U : Opens M) : (typeFormsSheaf E M F p q).obj.obj (op U) ⟶
    (typeFormsSheaf E M F p (q + 1)).obj.obj (op U) :=
  ModuleCat.ofHom <| (sectionsEquiv U).symm.toLinearMap ∘ₗ
    (ofComplexManifold E U).delBarType p q ∘ₗ (sectionsEquiv U).toLinearMap

private theorem sectionsEquiv_delBarApp (U : Opens M)
    (s : (typeFormsSheaf E M F p q).obj.obj (op U)) :
    sectionsEquiv U (delBarApp U s) = (ofComplexManifold E U).delBarType p q (sectionsEquiv U s) :=
  (sectionsEquiv U).apply_symm_apply _

variable (E M F p q) in
/-- The operator `∂bar`, as a morphism from the sheaf of forms of type `(p,q)` to the sheaf of
forms of type `(p,q+1)`. -/
def delBar : typeFormsSheaf E M F p q ⟶ typeFormsSheaf E M F p (q + 1) where
  hom :=
    { app U := delBarApp U.unop
      naturality U V f := ConcreteCategory.hom_ext _ _ fun s ↦
        (sectionsEquiv V.unop).injective <|
          (sectionsEquiv_delBarApp V.unop _).trans <|
          (congrArg _ (sectionsEquiv_map f.unop s)).trans <|
          (delBarType_mpullbackType _ _ _ p q _).trans <|
          (congrArg _ (sectionsEquiv_delBarApp U.unop s)).symm.trans
            (sectionsEquiv_map f.unop _).symm }

/-- On sections, the morphism `TauCeti.typeFormsSheaf.delBar` is the operator `∂bar` on forms. -/
@[simp]
theorem sectionsEquiv_delBar (U : Opens M) (s : (typeFormsSheaf E M F p q).obj.obj (op U)) :
    sectionsEquiv U ((delBar E M F p q).hom.app (op U) s) =
      (ofComplexManifold E U).delBarType p q (sectionsEquiv U s) :=
  sectionsEquiv_delBarApp U s

/-- The composition of two consecutive operators `∂bar` is zero. -/
@[reassoc (attr := simp)]
theorem delBar_comp_delBar : delBar E M F p q ≫ delBar E M F p (q + 1) = 0 :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (sectionsEquiv U.unop).injective <|
      (sectionsEquiv_delBar U.unop _).trans <|
      (congrArg _ (sectionsEquiv_delBar U.unop s)).trans <|
      (delBarType_delBarType_ofComplexManifold p q _).trans (map_zero (sectionsEquiv U.unop)).symm

variable (E M F p q) in
/-- The global sections of the sheaf of forms of type `(p,q)` are the forms of type `(p,q)` on
`M`, by pullback along the diffeomorphism `Diffeomorph.ofTop` of `⊤` with `M`. -/
def globalSectionsEquiv : (typeFormsSheaf E M F p q).obj.obj (op ⊤) ≃ₗ[ℂ]
    (ofComplexManifold E M).typeForms (F := F) p q :=
  sectionsEquiv ⊤ ≪≫ₗ (mpullbackTypeEquiv
    (Diffeomorph.ofTop (I := 𝓘(ℝ, E)) (n := ∞) (⊤ : Opens M) rfl)
    (by
      rw [Diffeomorph.coe_ofTop]
      exact isPseudoholomorphic_ofComplexManifold_subtype_val _) p q).symm

/-- The section over `⊤` of a form on `M` is its pullback along the inclusion of `⊤`. -/
@[simp]
theorem sectionsEquiv_globalSectionsEquiv_symm
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    sectionsEquiv ⊤ ((globalSectionsEquiv E M F p q).symm φ) =
      mpullbackType contMDiff_subtypeVal (isPseudoholomorphic_ofComplexManifold_subtype_val _)
        p q φ := by
  rw [globalSectionsEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, mpullbackTypeEquiv_apply]
  exact congr($(mpullbackType_congr Diffeomorph.coe_ofTop _ _ _ _ p q) φ)

/-- On global sections, the morphism `TauCeti.typeFormsSheaf.delBar` is the operator `∂bar` on
the forms on `M`. -/
@[simp]
theorem globalSectionsEquiv_delBar (s : (typeFormsSheaf E M F p q).obj.obj (op ⊤)) :
    globalSectionsEquiv E M F p (q + 1) ((delBar E M F p q).hom.app (op ⊤) s) =
      (ofComplexManifold E M).delBarType p q (globalSectionsEquiv E M F p q s) :=
  ((LinearEquiv.symm_apply_eq _).1 <| (sectionsEquiv ⊤).injective <| by
    rw [sectionsEquiv_globalSectionsEquiv_symm, ← delBarType_mpullbackType, sectionsEquiv_delBar,
      ← sectionsEquiv_globalSectionsEquiv_symm, LinearEquiv.symm_apply_apply]).symm

end typeFormsSheaf

end Sheaf

/-! ### The Dolbeault complex of sheaves -/

section Complex

variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The complex of the sheaves of smooth `F`-valued forms of type `(p,q)`, for `q = 0, 1, …`, with
the operators `∂bar` as differentials. -/
def dolbeaultSheafComplex (p : ℕ) :
    CochainComplex (TopCat.Sheaf (ModuleCat.{max u v w} ℂ) (TopCat.of M)) ℕ :=
  CochainComplex.of (typeFormsSheaf E M F p) (typeFormsSheaf.delBar E M F p)
    fun _ ↦ typeFormsSheaf.delBar_comp_delBar

variable {E M F}

/-- The term of degree `q` of the Dolbeault complex of sheaves is the sheaf of forms of type
`(p,q)`. -/
def dolbeaultSheafComplexXIso (p q : ℕ) :
    (dolbeaultSheafComplex E M F p).X q ≅ typeFormsSheaf E M F p q :=
  Iso.refl _

/-- Under the identification of the terms, the differential is `∂bar`. -/
@[reassoc]
theorem dolbeaultSheafComplex_d (p q : ℕ) :
    (dolbeaultSheafComplex E M F p).d q (q + 1) ≫ (dolbeaultSheafComplexXIso p (q + 1)).hom =
      (dolbeaultSheafComplexXIso p q).hom ≫ typeFormsSheaf.delBar E M F p q := by
  simp [dolbeaultSheafComplex, dolbeaultSheafComplexXIso, CochainComplex.of_d]

namespace dolbeaultSheafComplex

/-- The sections over `U` of the term of degree `q` of the Dolbeault complex of sheaves are the
term of degree `q` of the Dolbeault complex of `U`. -/
private def sectionsXIso (p q : ℕ) (U : Opens M) :
    ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{max u v w} ℂ)).obj
        (op U)).obj ((dolbeaultSheafComplex E M F p).X q) ≅ (dolbeaultComplex E U F p).X q :=
  ((sheafSections _ _).obj (op U)).mapIso (dolbeaultSheafComplexXIso p q) ≪≫
    (typeFormsSheaf.sectionsEquiv U).toModuleIso ≪≫ (dolbeaultComplexXIso p q).symm

/-- The complex of sections of the Dolbeault complex of sheaves over an open subset `U` is the
Dolbeault complex of the complex manifold `U`. -/
def sectionsIso (p : ℕ) (U : Opens M) :
    (((sheafSections (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{max u v w} ℂ)).obj
        (op U)).mapHomologicalComplex _).obj (dolbeaultSheafComplex E M F p) ≅
      dolbeaultComplex E U F p :=
  HomologicalComplex.Hom.isoOfComponents (fun q ↦ sectionsXIso p q U) fun q r hqr ↦ by
    obtain rfl : q + 1 = r := hqr
    have hdelBar : ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).obj (op U)).map
          (typeFormsSheaf.delBar E M F p q) ≫ (typeFormsSheaf.sectionsEquiv U).toModuleIso.hom =
        (typeFormsSheaf.sectionsEquiv U).toModuleIso.hom ≫
          ModuleCat.ofHom ((ofComplexManifold E U).delBarType p q) :=
      ModuleCat.hom_ext <| LinearMap.ext fun s ↦ typeFormsSheaf.sectionsEquiv_delBar U s
    have hd := congr(((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).obj (op U)).map
      $(dolbeaultSheafComplex_d (E := E) (F := F) p q))
    simp only [Functor.map_comp] at hd hdelBar
    rw [(Iso.eq_comp_inv _).mpr (dolbeaultComplex_d p q)]
    simp only [sectionsXIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Functor.mapHomologicalComplex_obj_d, reassoc_of% hd,
      reassoc_of% hdelBar]

/-- In each degree, `TauCeti.dolbeaultSheafComplex.sectionsIso` is the identification
`TauCeti.typeFormsSheaf.sectionsEquiv` of the sections over `U` with the forms on `U`. -/
@[reassoc]
theorem sectionsIso_hom_f (p q : ℕ) (U : Opens M) :
    (sectionsIso (E := E) (F := F) p U).hom.f q ≫ (dolbeaultComplexXIso p q).hom =
      ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).obj (op U)).map
        (dolbeaultSheafComplexXIso p q).hom ≫ (typeFormsSheaf.sectionsEquiv U).toModuleIso.hom := by
  simp [sectionsIso, sectionsXIso]

/-- The identification of the complex of sections over `U` with the Dolbeault complex of `U` is
natural: restriction of sections corresponds to pullback of forms along the inclusion. -/
@[reassoc]
theorem sectionsIso_hom_naturality (p : ℕ) {U V : Opens M} (h : V ⟶ U) :
    (NatTrans.mapHomologicalComplex ((sheafSections (Opens.grothendieckTopology (TopCat.of M))
        (ModuleCat.{max u v w} ℂ)).map h.op) _).app (dolbeaultSheafComplex E M F p) ≫
      (sectionsIso p V).hom =
    (sectionsIso p U).hom ≫ dolbeaultComplex.map (contMDiff_inclusion h.le)
      (isPseudoholomorphic_ofComplexManifold_inclusion h.le) p := by
  have hmap (q : ℕ) : ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).map h.op).app
        (typeFormsSheaf E M F p q) ≫ (typeFormsSheaf.sectionsEquiv V).toModuleIso.hom =
      (typeFormsSheaf.sectionsEquiv U).toModuleIso.hom ≫
        ModuleCat.ofHom (mpullbackType (contMDiff_inclusion h.le)
          (isPseudoholomorphic_ofComplexManifold_inclusion h.le) p q) :=
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ typeFormsSheaf.sectionsEquiv_map h s
  ext q : 1
  rw [← cancel_mono (dolbeaultComplexXIso p q).hom]
  simp only [HomologicalComplex.comp_f, Category.assoc, dolbeaultComplex.map_f, sectionsIso_hom_f,
    sectionsIso_hom_f_assoc, NatTrans.mapHomologicalComplex_app_f, ← hmap,
    NatTrans.naturality_assoc]

/-- The global sections of the term of degree `q` of the Dolbeault complex of sheaves are the forms
of type `(p,q)` on `M`. -/
def globalSectionsEquiv (p q : ℕ) : ((dolbeaultSheafComplex E M F p).X q).obj.obj (op ⊤) ≃ₗ[ℂ]
    (ofComplexManifold E M).typeForms (F := F) p q :=
  (((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).obj (op ⊤)).mapIso
    (dolbeaultSheafComplexXIso p q)).toLinearEquiv ≪≫ₗ typeFormsSheaf.globalSectionsEquiv E M F p q

/-- `TauCeti.dolbeaultSheafComplex.globalSectionsEquiv` is
`TauCeti.typeFormsSheaf.globalSectionsEquiv` under the identification of the terms. -/
theorem globalSectionsEquiv_apply (p q : ℕ)
    (s : ((dolbeaultSheafComplex E M F p).X q).obj.obj (op ⊤)) :
    globalSectionsEquiv p q s = typeFormsSheaf.globalSectionsEquiv E M F p q
      ((dolbeaultSheafComplexXIso p q).hom.hom.app (op ⊤) s) :=
  (rfl)

/-- On global sections, the differential of the Dolbeault complex of sheaves is the operator `∂bar`
on the forms on `M`. -/
@[simp]
theorem globalSectionsEquiv_d (p q : ℕ)
    (s : ((dolbeaultSheafComplex E M F p).X q).obj.obj (op ⊤)) :
    globalSectionsEquiv p (q + 1)
        (((dolbeaultSheafComplex E M F p).d q (q + 1)).hom.app (op ⊤) s) =
      (ofComplexManifold E M).delBarType p q (globalSectionsEquiv p q s) := by
  rw [globalSectionsEquiv_apply, globalSectionsEquiv_apply,
    ← typeFormsSheaf.globalSectionsEquiv_delBar]
  -- on sections, a composite of morphisms of sheaves is the composite of the functions
  exact congr(typeFormsSheaf.globalSectionsEquiv E M F p (q + 1)
    (($(dolbeaultSheafComplex_d p q)).hom.app (op ⊤) s))

/-- The global sections of degree `q` of the Dolbeault complex of sheaves killed by the differential
are the `∂bar`-closed forms of type `(p,q)` on `M`. -/
def closedFormsEquiv (p q : ℕ) :
    LinearMap.ker (((dolbeaultSheafComplex E M F p).d q (q + 1)).hom.app (op ⊤)).hom ≃ₗ[ℂ]
      Dolbeault.closedForms E M F p q :=
  LinearMap.kerEquivOfComp (globalSectionsEquiv p q) (globalSectionsEquiv p (q + 1))
    (LinearMap.ext (globalSectionsEquiv_d p q)) ≪≫ₗ
      LinearEquiv.ofEq _ _ (Dolbeault.closedForms_eq_ker p q).symm

/-- `TauCeti.dolbeaultSheafComplex.closedFormsEquiv` is the restriction of
`TauCeti.dolbeaultSheafComplex.globalSectionsEquiv`. -/
@[simp]
theorem coe_closedFormsEquiv_apply (p q : ℕ)
    (s : LinearMap.ker (((dolbeaultSheafComplex E M F p).d q (q + 1)).hom.app (op ⊤)).hom) :
    (closedFormsEquiv p q s).val = globalSectionsEquiv p q s.val := by
  rw [closedFormsEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearMap.coe_kerEquivOfComp_apply]

/-- The global section given by a `∂bar`-closed form. -/
@[simp]
theorem coe_closedFormsEquiv_symm_apply (p q : ℕ) (φ : Dolbeault.closedForms E M F p q) :
    ((closedFormsEquiv p q).symm φ).val = (globalSectionsEquiv p q).symm φ.val := by
  rw [LinearEquiv.eq_symm_apply, ← coe_closedFormsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The global section given by a form of type `(p,q)` on `M` is in the image of the incoming
differential exactly when the form is `∂bar`-exact. -/
theorem globalSectionsEquiv_symm_mem_range_iff (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    (globalSectionsEquiv p q).symm φ ∈ LinearMap.range (((dolbeaultSheafComplex E M F p).d
      ((ComplexShape.up ℕ).prev q) q).hom.app (op ⊤)).hom ↔
        φ ∈ Dolbeault.exactForms E M F p q :=
  -- the terms and differentials of the complex of global sections are the global sections of the
  -- terms and differentials, by definition
  (HomologicalComplex.moduleCat_mem_iff_exists_d_eq_inv
    ((((sheafSections (Opens.grothendieckTopology (TopCat.of M)) _).obj
      (op ⊤)).mapHomologicalComplex (.up ℕ)).obj (dolbeaultSheafComplex E M F p))
    (Dolbeault.exactForms E M F p) (e := fun q ↦ (globalSectionsEquiv p q).toModuleIso)
    (fun q ↦ (ofComplexManifold E M).delBarType p q)
    (fun q ↦ ModuleCat.hom_ext <| LinearMap.ext (globalSectionsEquiv_d p q))
    (Dolbeault.exactForms_zero p) (Dolbeault.exactForms_succ_eq_range p) q φ).symm

end dolbeaultSheafComplex

end Complex

end TauCeti
