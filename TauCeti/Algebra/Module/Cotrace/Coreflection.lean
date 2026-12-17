/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.Algebra.Module.Cotrace.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Coreflection into the left orthogonal of an injective family

Maps from a module left orthogonal to a family factor uniquely through the cotrace inclusion.
If the family consists of injectives, the cotrace itself belongs to the left orthogonal.
The inclusion is an isomorphism for modules already in the orthogonal.
The cotrace therefore gives a right adjoint to the inclusion of that full subcategory.

The categorical construction follows the projective-side API of
`TauCeti.Module.traceQuotient` and `TauCeti.Module.traceQuotientHomEquiv`.
-/

public section

open CategoryTheory

namespace TauCeti.Module

universe u v w

variable {R : Type u} [Ring R] {J : Type w} (E : J → ModuleCat.{v} R)
  (M : ModuleCat.{v} R)

/-- The cotrace of the family, regarded as an object of the module category. -/
abbrev cotraceSubmodule : ModuleCat.{v} R :=
  ModuleCat.of R (cotraceFamily R (fun j ↦ ↥(E j)) M)

/-- The canonical inclusion of the cotrace in the module. -/
def cotraceι : cotraceSubmodule E M ⟶ M :=
  ModuleCat.ofHom (cotraceFamily R (fun j ↦ ↥(E j)) M).subtype

/-- The underlying linear map of the cotrace inclusion is the native submodule inclusion. -/
@[simp↓]
theorem cotraceι_hom :
    (cotraceι E M).hom = (cotraceFamily R (fun j ↦ ↥(E j)) M).subtype := by
  rfl

instance : Mono (cotraceι E M) :=
  ModuleCat.mono_as_hom'_subtype (cotraceFamily R (fun j ↦ ↥(E j)) M)

variable {M} {N : ModuleCat.{v} R}

/-- A module morphism induces a morphism on cotraces by restriction. -/
def cotraceSubmoduleMap (f : M ⟶ N) : cotraceSubmodule E M ⟶ cotraceSubmodule E N :=
  ModuleCat.ofHom (f.hom.restrict fun _ hx ↦ cotraceFamily_le_comap R (fun j ↦ ↥(E j)) f.hom hx)

/-- The underlying linear map on cotraces is the native restriction. -/
@[simp]
theorem cotraceSubmoduleMap_hom (f : M ⟶ N) :
    (cotraceSubmoduleMap E f).hom =
      f.hom.restrict (fun _ hx ↦ cotraceFamily_le_comap R (fun j ↦ ↥(E j)) f.hom hx) := by
  rfl

-- Simplify composites before the inclusion can specialize to a costandard inclusion.
/-- The map on cotraces commutes with their inclusions. -/
@[reassoc (attr := simp↓)]
theorem cotraceSubmoduleMap_ι (f : M ⟶ N) :
    cotraceSubmoduleMap E f ≫ cotraceι E N = cotraceι E M ≫ f := by
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, cotraceSubmoduleMap_hom, cotraceι_hom,
    LinearMap.subtype_comp_restrict, LinearMap.domRestrict]

/-- Taking the cotrace of a family is functorial in the module. -/
@[expose, simps, implicit_reducible]
def cotraceSubmoduleFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj := cotraceSubmodule E
  map := cotraceSubmoduleMap E
  map_id M := (cancel_mono (cotraceι E M)).1 (by simp)
  map_comp {M N P} f g := (cancel_mono (cotraceι E P)).1 (by simp)

/-- The cotrace inclusions give a natural transformation to the identity functor. -/
def cotraceSubmoduleInclusion :
    cotraceSubmoduleFunctor E ⟶ 𝟭 (ModuleCat.{v} R) where
  app := cotraceι E
  naturality _ _ f := cotraceSubmoduleMap_ι E f

/-- The natural transformation has the cotrace inclusions as components. -/
@[simp]
theorem cotraceSubmoduleInclusion_app (M : ModuleCat.{v} R) :
    (cotraceSubmoduleInclusion E).app M = cotraceι E M :=
  (rfl)

/-- Taking the cotrace of a family is additive on morphisms. -/
instance : (cotraceSubmoduleFunctor E).Additive := by
  have : ∀ M, Mono ((cotraceSubmoduleInclusion E).app M) := by
    intro M
    rw [cotraceSubmoduleInclusion_app]
    exact inferInstanceAs (Mono (cotraceι E M))
  exact Functor.additive_of_mono (cotraceSubmoduleInclusion E)

/-- Restriction to the cotrace preserves identities. -/
@[simp]
theorem cotraceSubmoduleMap_id (M : ModuleCat.{v} R) :
    cotraceSubmoduleMap E (𝟙 M) = 𝟙 (cotraceSubmodule E M) :=
  (cotraceSubmoduleFunctor E).map_id M

/-- Restriction to the cotrace preserves composition. -/
@[simp]
theorem cotraceSubmoduleMap_comp {P : ModuleCat.{v} R} (f : M ⟶ N) (g : N ⟶ P) :
    cotraceSubmoduleMap E (f ≫ g) = cotraceSubmoduleMap E f ≫ cotraceSubmoduleMap E g :=
  (cotraceSubmoduleFunctor E).map_comp f g

/-- Restriction to the cotrace preserves zero morphisms. -/
@[simp]
theorem cotraceSubmoduleMap_zero (M N : ModuleCat.{v} R) :
    cotraceSubmoduleMap E (0 : M ⟶ N) = 0 :=
  (cotraceSubmoduleFunctor E).map_zero M N

/-- Restriction to the cotrace preserves addition of morphisms. -/
@[simp]
theorem cotraceSubmoduleMap_add (f g : M ⟶ N) :
    cotraceSubmoduleMap E (f + g) = cotraceSubmoduleMap E f + cotraceSubmoduleMap E g :=
  (cotraceSubmoduleFunctor E).map_add

section Comparison

variable {E} {E' : J → ModuleCat.{v} R} {M' : ModuleCat.{v} R}

/-- Pointwise isomorphisms of target families and an isomorphism of source modules induce an
isomorphism of cotraces. -/
def cotraceSubmoduleCongr (e : ∀ j, E j ≅ E' j) (a : M ≅ M') :
    cotraceSubmodule E M ≅ cotraceSubmodule E' M' :=
  (cotraceSubmoduleFunctor E).mapIso a ≪≫
    (LinearEquiv.ofEq _ _ (cotraceFamily_congr R _ M' (fun j ↦ (e j).toLinearEquiv))).toModuleIso

/-- The isomorphism of cotraces commutes with their inclusions. -/
@[reassoc (attr := simp↓)]
theorem cotraceSubmoduleCongr_hom_ι (e : ∀ j, E j ≅ E' j) (a : M ≅ M') :
    (cotraceSubmoduleCongr e a).hom ≫ cotraceι E' M' = cotraceι E M ≫ a.hom := by
  rw [← cotraceSubmoduleMap_ι]
  apply ModuleCat.hom_ext
  simp only [cotraceSubmoduleCongr, Iso.trans_hom, Functor.mapIso_hom,
    cotraceSubmoduleFunctor_map, ModuleCat.hom_comp, cotraceι_hom,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  rw [← LinearMap.comp_assoc, Submodule.subtype_comp_ofEq]

end Comparison

variable (M N)

/-- A morphism lands in the cotrace exactly when every composite into the family vanishes. -/
theorem range_le_cotraceFamily_iff_comp_eq_zero (g : N ⟶ M) :
    LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M ↔
      ∀ j (f : M ⟶ E j), g ≫ f = 0 := by
  rw [range_le_cotraceFamily_iff]
  exact ⟨fun h j f ↦ ModuleCat.hom_ext (h j f.hom),
    fun h j f ↦ congrArg ModuleCat.Hom.hom (h j (ModuleCat.ofHom f))⟩

/-- Restrict the codomain of a morphism whose image lies in the cotrace. -/
def cotraceLift (g : N ⟶ M) (h : LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M) :
    N ⟶ cotraceSubmodule E M :=
  ModuleCat.ofHom (g.hom.codRestrict _ fun x ↦ h (LinearMap.mem_range_self g.hom x))

/-- The underlying linear map of the lift is the codomain restriction to the cotrace. -/
@[simp]
theorem cotraceLift_hom (g : N ⟶ M)
    (h : LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M) :
    (cotraceLift E M N g h).hom =
      g.hom.codRestrict (cotraceFamily R (fun j ↦ ↥(E j)) M)
        (fun x ↦ h (LinearMap.mem_range_self g.hom x)) := by
  rfl

/-- Postcomposition with the inclusion recovers the morphism lifted to the cotrace. -/
@[reassoc (attr := simp↓)]
theorem cotraceLift_ι (g : N ⟶ M)
    (h : LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M) :
    cotraceLift E M N g h ≫ cotraceι E M = g :=
  ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)

/-- Factoring through the cotrace inclusion is equivalent to containment of the image. -/
theorem range_le_cotraceFamily_iff_existsUnique {M N : ModuleCat.{v} R} (g : N ⟶ M) :
    LinearMap.range g.hom ≤ cotraceFamily R (fun j ↦ ↥(E j)) M ↔
      ∃! f : N ⟶ cotraceSubmodule E M, f ≫ cotraceι E M = g := by
  constructor
  · intro h
    exact ⟨cotraceLift E M N g h, cotraceLift_ι E M N g h, fun f hf ↦
      (cancel_mono (cotraceι E M)).1 (hf.trans (cotraceLift_ι E M N g h).symm)⟩
  · rintro ⟨f, rfl, -⟩
    simpa only [ModuleCat.hom_comp, cotraceι_hom, Submodule.range_subtype] using
      LinearMap.range_comp_le_range f.hom (cotraceι E M).hom

/-- The universal additive Hom equivalence for the cotrace inclusion. -/
def cotraceHomEquiv (hN : ∀ j (f : N ⟶ E j), f = 0) :
    (N ⟶ cotraceSubmodule E M) ≃+ (N ⟶ M) where
  toFun f := f ≫ cotraceι E M
  invFun g := cotraceLift E M N g
    ((range_le_cotraceFamily_iff_comp_eq_zero E M N g).2 fun j f ↦ hN j (g ≫ f))
  left_inv f := (cancel_mono (cotraceι E M)).1 (by simp)
  right_inv g := cotraceLift_ι E M N g _
  map_add' f g := by simp only [Preadditive.add_comp]

/-- The forward map is postcomposition with the cotrace inclusion. -/
@[simp]
theorem cotraceHomEquiv_apply (hN : ∀ j (f : N ⟶ E j), f = 0)
    (f : N ⟶ cotraceSubmodule E M) :
    cotraceHomEquiv E M N hN f = f ≫ cotraceι E M := by
  rfl

/-- The inverse map is the lift to the cotrace. -/
@[simp]
theorem cotraceHomEquiv_symm_apply (hN : ∀ j (f : N ⟶ E j), f = 0) (g : N ⟶ M) :
    (cotraceHomEquiv E M N hN).symm g =
      cotraceLift E M N g
        ((range_le_cotraceFamily_iff_comp_eq_zero E M N g).2 fun j f ↦ hN j (g ≫ f)) := by
  rfl

/-- The cotrace Hom equivalence is natural in the source orthogonal to the family. -/
theorem cotraceHomEquiv_naturality_left {N' : ModuleCat.{v} R}
    (hN : ∀ j (f : N ⟶ E j), f = 0) (hN' : ∀ j (f : N' ⟶ E j), f = 0)
    (g : N' ⟶ N) (f : N ⟶ cotraceSubmodule E M) :
    cotraceHomEquiv E M N' hN' (g ≫ f) = g ≫ cotraceHomEquiv E M N hN f := by
  simp

/-- The cotrace Hom equivalence is natural in the ambient module. -/
theorem cotraceHomEquiv_naturality_right {M' : ModuleCat.{v} R}
    (hN : ∀ j (f : N ⟶ E j), f = 0) (f : N ⟶ cotraceSubmodule E M) (g : M ⟶ M') :
    cotraceHomEquiv E M' N hN (f ≫ cotraceSubmoduleMap E g) =
      cotraceHomEquiv E M N hN f ≫ g := by
  simp

/-- The cotrace is the whole module exactly when every map to the family vanishes. -/
theorem cotraceFamily_eq_top_iff_hom_eq_zero :
    cotraceFamily R (fun j ↦ ↥(E j)) M = ⊤ ↔ ∀ j (f : M ⟶ E j), f = 0 := by
  simpa only [ModuleCat.hom_id, LinearMap.range_id, top_le_iff, Category.id_comp] using
    range_le_cotraceFamily_iff_comp_eq_zero E M M (𝟙 M)

/-- A module in the left orthogonal is canonically isomorphic to its cotrace. -/
def cotraceSubmoduleIso (hM : ∀ j (f : M ⟶ E j), f = 0) : cotraceSubmodule E M ≅ M where
  hom := cotraceι E M
  inv := cotraceLift E M M (𝟙 M) (by rw [(cotraceFamily_eq_top_iff_hom_eq_zero E M).2 hM]
                                     exact le_top)
  hom_inv_id := (cancel_mono (cotraceι E M)).1 (by simp)
  inv_hom_id := cotraceLift_ι E M M (𝟙 M) _

/-- The comparison with a left orthogonal module is the cotrace inclusion. -/
@[simp]
theorem cotraceSubmoduleIso_hom (hM : ∀ j (f : M ⟶ E j), f = 0) :
    (cotraceSubmoduleIso E M hM).hom = cotraceι E M := (rfl)

/-- The inverse comparison cancels the cotrace inclusion. -/
@[reassoc (attr := simp↓)]
theorem cotraceSubmoduleIso_inv_ι (hM : ∀ j (f : M ⟶ E j), f = 0) :
    (cotraceSubmoduleIso E M hM).inv ≫ cotraceι E M = 𝟙 M := by
  rw [← cotraceSubmoduleIso_hom E M hM, Iso.inv_hom_id]

/-- An injective member of the family receives only zero maps from the cotrace. -/
theorem cotraceSubmodule_hom_eq_zero (j : J) [Injective (E j)]
    (f : cotraceSubmodule E M ⟶ E j) : f = 0 := by
  obtain ⟨g, rfl⟩ := Injective.factors f (cotraceι E M)
  exact (range_le_cotraceFamily_iff_comp_eq_zero E M (cotraceSubmodule E M) (cotraceι E M)).1
    (by simp only [cotraceι_hom, Submodule.range_subtype, le_refl]) j g

variable [∀ j, Injective (E j)]

/-- The cotrace of an injective family belongs to its left orthogonal. -/
@[simp]
theorem leftOrthogonal_cotraceSubmodule :
    (ObjectProperty.ofObj E).leftOrthogonal (cotraceSubmodule E M) :=
  (leftOrthogonal_ofObj_iff E _).2 (fun j ↦ cotraceSubmodule_hom_eq_zero E M j)

/-- The cotrace functor with values in the left orthogonal of the injective family. -/
@[expose, implicit_reducible]
def cotraceCoreflector :
    ModuleCat.{v} R ⥤ (ObjectProperty.ofObj E).leftOrthogonal.FullSubcategory :=
  (ObjectProperty.ofObj E).leftOrthogonal.lift (cotraceSubmoduleFunctor E)
    (fun X ↦ leftOrthogonal_cotraceSubmodule E X)

/-- The underlying module of the coreflection is the cotrace. -/
@[simp]
theorem cotraceCoreflector_obj_obj :
    ((cotraceCoreflector E).obj M).obj = cotraceSubmodule E M :=
  (rfl)

/-- The underlying map of the coreflection is restriction to cotraces. -/
@[simp]
theorem cotraceCoreflector_map_hom {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ((cotraceCoreflector E).map f).hom = cotraceSubmoduleMap E f :=
  (rfl)

/-- The inclusion of the left orthogonal of an injective family is left adjoint to
the cotrace functor. -/
def cotraceAdjunction :
    (ObjectProperty.ofObj E).leftOrthogonal.ι ⊣ cotraceCoreflector E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        (cotraceHomEquiv E Y X.obj ((leftOrthogonal_ofObj_iff E _).1 X.property)).toEquiv.symm.trans
          ((ObjectProperty.ofObj E).leftOrthogonal.fullyFaithfulι.homEquiv
            (X := X) (Y := (cotraceCoreflector E).obj Y)).symm
      homEquiv_naturality_left_symm := by
        intros
        simp [Functor.FullyFaithful.homEquiv]
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply ObjectProperty.hom_ext
        apply (cancel_mono (cotraceι E Y')).1
        simp [Functor.FullyFaithful.homEquiv] }

/-- The adjunction sends a morphism to its lift through the cotrace inclusion. -/
@[simp↓]
theorem cotraceAdjunction_homEquiv_apply
    (X : (ObjectProperty.ofObj E).leftOrthogonal.FullSubcategory) (f : X.obj ⟶ M) :
    ((cotraceAdjunction E).homEquiv X M f).hom =
      (cotraceHomEquiv E M X.obj ((leftOrthogonal_ofObj_iff E _).1 X.property)).symm f := by
  rw [cotraceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The counit of the cotrace adjunction is the inclusion of the cotrace. -/
@[simp]
theorem cotraceAdjunction_counit_app :
    (cotraceAdjunction E).counit.app M = cotraceι E M := by
  simp [cotraceAdjunction, Functor.FullyFaithful.homEquiv]

/-- The left orthogonal of an injective family is coreflective in the module category. -/
instance instCoreflectiveLeftOrthogonalOfObj :
    Coreflective (ObjectProperty.ofObj E).leftOrthogonal.ι where
  R := cotraceCoreflector E
  adj := cotraceAdjunction E

end TauCeti.Module
