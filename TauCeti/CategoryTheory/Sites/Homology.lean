/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Sites.Continuous

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Homology of complexes of sheaves

With only zero morphisms in the coefficient category, `J.complexToPresheaf A c`
regards a complex of sheaves of any shape as its presheaf of section complexes.
The abbreviation `HomologicalComplex.sheafPresheaf` and its characteristic equations
retain the caller's section functors and degreewise sheaves.

For any abelian coefficient category and any complex shape, `Sheaf.homologyPresheaf` computes
homology before sheafification. The isomorphism `Sheaf.sectionsHomologyIso` compares its evaluation
with the homology of sections.

Let `A` be an abelian category and `(C, J)` a site on which `A`-valued presheaves can be
sheafified. Homology in the abelian category of `A`-valued sheaves is not computed objectwise:
the inclusion of sheaves into presheaves preserves kernels but not cokernels. It is computed by
sheafifying the objectwise homology of the underlying complex of presheaves
(`CategoryTheory.GrothendieckTopology.homologyFunctorIsoSheafify`), because sheafification is exact
and a sheaf is the sheafification of its underlying presheaf.

This is how the cohomology sheaves of a complex of sheaves, for instance the higher direct images
of a morphism of sites, are compared with presheaves defined object by object.

In the same way, the last term of a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves is the
sheafification of the presheaf cokernel of `F₁ ⟶ F₂`
(`CategoryTheory.ShortComplex.ShortExact.isIso_presheafToSheaf_map_cokernelDesc`), although
`F₂ ⟶ F₃` need not be surjective on sections.

Conversely, the presheaf cokernel of a monomorphism and quasi-isomorphism of complexes of sheaves
has homology presheaves with zero sheafification
(`HomologicalComplex.isZero_presheafToSheaf_obj_homology_cokernel`), although it need not be
acyclic.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

section SectionComplexes

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [HasZeroMorphisms A] {ι : Type*} (c : ComplexShape ι)

/-- Complexes of sheaves give presheaves of section complexes, functorially in the complex.
This composes the existing forgetful and complex-of-functors functors. Its components use the
underlying section objects definitionally. -/
@[expose]
def complexToPresheaf : HomologicalComplex (Sheaf J A) c ⥤
    Cᵒᵖ ⥤ HomologicalComplex A c :=
  (sheafToPresheaf J A).mapHomologicalComplex c ⋙
    HomologicalComplex.complexOfFunctorsToFunctorToComplex

/-- The induced map on section complexes evaluates the original sheaf map in each degree. -/
lemma complexToPresheaf_map_app_f {K L : HomologicalComplex (Sheaf J A) c}
    (f : K ⟶ L) (U : Cᵒᵖ) (q : ι) :
    (((J.complexToPresheaf A c).map f).app U).f q = (f.f q).hom.app U := (rfl)

end SectionComplexes

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] {ι : Type*} (c : ComplexShape ι) (i : ι)

/-- The homology of a complex of sheaves is the sheafification of the homology of the underlying
complex of presheaves. -/
noncomputable def homologyFunctorIsoSheafify :
    HomologicalComplex.homologyFunctor (Sheaf J A) c i ≅
      (sheafToPresheaf J A).mapHomologicalComplex c ⋙
        HomologicalComplex.homologyFunctor (Cᵒᵖ ⥤ A) c i ⋙ presheafToSheaf J A :=
  -- a sheaf is the sheafification of its underlying presheaf, and sheafification is exact
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.mapHomologicalComplexIdIso _ c).symm ≪≫
      NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction J A).counit).symm c ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) c).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((presheafToSheaf J A).mapHomologicalComplexCompHomologyFunctorIso c i)

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] [Abelian A] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) [u.IsContinuous J K] {ι : Type*} (c : ComplexShape ι)

/-- The presheaf homology of the pushed-forward complex is naturally isomorphic to
the precomposition of its presheaf homology with the opposite continuous functor. -/
noncomputable def pushforwardPresheafHomologyIso (i : ι) :
    (u.sheafPushforwardContinuous A J K).mapHomologicalComplex c ⋙
      (sheafToPresheaf J A).mapHomologicalComplex c ⋙
      HomologicalComplex.homologyFunctor _ c i ≅
    (sheafToPresheaf K A).mapHomologicalComplex c ⋙
      HomologicalComplex.homologyFunctor _ c i ⋙
      (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op :=
  let W := (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op
  Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) _ ≪≫
      NatIso.mapHomologicalComplex
        (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K) _ ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm)
    (HomologicalComplex.homologyFunctor _ c i) ≪≫
    Functor.isoWhiskerLeft _ (W.mapHomologicalComplexCompHomologyFunctorIso c i)

/-- The pushforward comparison first applies homology to the complex-level comparison with
precomposition, then commutes homology with precomposition. -/
lemma pushforwardPresheafHomologyIso_hom_app (i : ι) (L : HomologicalComplex (Sheaf K A) c) :
    (u.pushforwardPresheafHomologyIso A J K c i).hom.app L =
      (HomologicalComplex.homologyFunctor _ c i).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) c ≪≫
          NatIso.mapHomologicalComplex
            (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K) c ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) c).symm).hom.app L) ≫
      (((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op).mapHomologicalComplexCompHomologyFunctorIso
        c i).hom.app
        (((sheafToPresheaf K A).mapHomologicalComplex c).obj L) := (rfl)

end CategoryTheory.Functor

namespace HomologicalComplex

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [HasZeroMorphisms A] {ι : Type*} {c : ComplexShape ι}

/-- The presheaf of section complexes of a complex of sheaves on an arbitrary site. -/
abbrev sheafPresheaf (K : HomologicalComplex (Sheaf J A) c) :
    Cᵒᵖ ⥤ HomologicalComplex A c :=
  (J.complexToPresheaf A c).obj K

/-- The section complex is obtained by applying the native sheaf-sections functor. -/
@[simp]
lemma sheafPresheaf_obj (K : HomologicalComplex (Sheaf J A) c) (U : Cᵒᵖ) :
    (sheafPresheaf K).obj U = (((sheafSections J A).obj U).mapHomologicalComplex c).obj K := by
  rw [sheafPresheaf, GrothendieckTopology.complexToPresheaf]
  rfl

/-- Evaluation in one degree recovers precisely the caller's sheaf in that degree. -/
@[simp]
lemma sheafPresheaf_comp_eval (K : HomologicalComplex (Sheaf J A) c) (q : ι) :
    sheafPresheaf K ⋙ HomologicalComplex.eval A c q = (K.X q).obj := by
  rw [sheafPresheaf, GrothendieckTopology.complexToPresheaf]
  rfl

/-- A zero term of a complex of sheaves has zero sections over every object of the site. -/
lemma isZero_sheafPresheaf_obj_X (K : HomologicalComplex (Sheaf J A) c) (q : ι)
    (h : IsZero (K.X q)) (U : Cᵒᵖ) : IsZero ((K.sheafPresheaf.obj U).X q) := by
  rw [sheafPresheaf_obj]
  exact ((sheafSections J A).obj U).map_isZero h

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [Abelian A] [HasSheafify J A] {S : ShortComplex (Sheaf J A)}

/-- **A short exact sequence of sheaves ends with a sheafified cokernel.** For a short exact
sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves, the map from the presheaf cokernel of `F₁ ⟶ F₂` to
`F₃` induced by `F₂ ⟶ F₃` becomes an isomorphism after sheafification. -/
theorem isIso_presheafToSheaf_map_cokernelDesc (hS : S.ShortExact) :
    IsIso ((presheafToSheaf J A).map
      (cokernel.desc S.f.hom S.g.hom (S.map (sheafToPresheaf J A)).zero)) := by
  let a := presheafToSheaf J A
  let ε := (sheafificationAdjunction J A).counit
  have := hS.epi_g
  -- `τ` identifies the sheafified cokernel with `F₃`; its inverse is induced by the universal
  -- property of `F₃` as the cokernel of `F₁ ⟶ F₂`
  let c := cokernel.desc S.f.hom S.g.hom (S.map (sheafToPresheaf J A)).zero
  let τ := a.map c ≫ ε.app S.X₃
  have hτ : a.map (cokernel.π S.f.hom) ≫ τ = ε.app S.X₂ ≫ S.g := by
    simp only [τ, c, ← a.map_comp_assoc, cokernel.π_desc]
    exact ε.naturality S.g
  have hψ : S.f ≫ inv (ε.app S.X₂) ≫ a.map (cokernel.π S.f.hom) = 0 := by
    have hn : ε.app S.X₁ ≫ S.f = a.map S.f.hom ≫ ε.app S.X₂ := (ε.naturality S.f).symm
    rw [← cancel_epi (ε.app S.X₁), comp_zero, reassoc_of% hn, IsIso.hom_inv_id_assoc,
      ← a.map_comp, cokernel.condition, a.map_zero]
  let ψ := hS.gIsCokernel.desc (CokernelCofork.ofπ _ hψ)
  have hgψ : S.g ≫ ψ = inv (ε.app S.X₂) ≫ a.map (cokernel.π S.f.hom) :=
    hS.gIsCokernel.fac (CokernelCofork.ofπ _ hψ) WalkingParallelPair.one
  have : IsIso τ := ⟨ψ, by
    rw [← cancel_epi (a.map (cokernel.π S.f.hom)), reassoc_of% hτ, hgψ,
      IsIso.hom_inv_id_assoc, Category.comp_id], by
    rw [← cancel_epi S.g, reassoc_of% hgψ, hτ, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm⟩
  exact IsIso.of_isIso_comp_right (a.map c) (ε.app S.X₃)

end CategoryTheory.ShortComplex.ShortExact

namespace HomologicalComplex

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [Abelian A] [HasSheafify J A] {ι : Type*} {c : ComplexShape ι}

/-- **The presheaf cokernel of a monic quasi-isomorphism of sheaf complexes is locally
acyclic.** For a monomorphism and quasi-isomorphism `f` of complexes of sheaves, the cokernel of
the underlying map of complexes of presheaves has homology presheaves with zero sheafification:
sheafification is exact and recovers `f` from its underlying map of presheaves. -/
theorem isZero_presheafToSheaf_obj_homology_cokernel {K L : HomologicalComplex (Sheaf J A) c}
    (f : K ⟶ L) [Mono f] [QuasiIso f] (i : ι) :
    IsZero ((presheafToSheaf J A).obj ((ShortComplex.cokernelSequence
      (((sheafToPresheaf J A).mapHomologicalComplex c).map f)).X₃.homology i)) := by
  let a := (presheafToSheaf J A).mapHomologicalComplex c
  let S := ShortComplex.cokernelSequence (((sheafToPresheaf J A).mapHomologicalComplex c).map f)
  -- sheafifying the underlying presheaf map recovers `f`, up to the counit isomorphism
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl _) c ≪≫
    NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction J A).counit) c ≪≫
    Functor.mapHomologicalComplexIdIso _ c
  have : QuasiIso (S.map a).f :=
    quasiIso_of_arrow_mk_iso f _ (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality f).symm).symm
  exact ((exactAt_iff_isZero_homology _ _).1
    (((TauCeti.cokernelSequence_shortExact _).map_of_exact a).acyclic_X₃ this i)).of_iso
      (((presheafToSheaf J A).mapHomologicalComplexCompHomologyFunctorIso c i).app S.X₃).symm

end HomologicalComplex

open Opposite

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  (A : Type*) [Category* A] [Abelian A] {ι : Type*} (c : ComplexShape ι)

/-- The homology presheaf of a complex of sheaves in degree `i`. -/
-- The resolution comparison needs the composite functor to reduce on both objects and maps.
noncomputable abbrev homologyPresheaf (J : GrothendieckTopology C) (i : ι) :
    HomologicalComplex (Sheaf J A) c ⥤ Cᵒᵖ ⥤ A :=
  (sheafToPresheaf J A).mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor _ c i

/-- Homology of the complex of sections over `V` is the value at `V` of the homology presheaf. -/
noncomputable def sectionsHomologyIso (V : C) (i : ι) :
    ((sheafSections J A).obj (op V)).mapHomologicalComplex c ⋙
      HomologicalComplex.homologyFunctor _ c i ≅
    homologyPresheaf A c J i ⋙ (evaluation Cᵒᵖ A).obj (op V) :=
  Functor.isoWhiskerLeft ((sheafToPresheaf J A).mapHomologicalComplex c)
    (((evaluation Cᵒᵖ A).obj (op V)).mapHomologicalComplexCompHomologyFunctorIso c i)

/-- The hom component is the homology comparison for evaluation at the given object. -/
@[simp]
lemma sectionsHomologyIso_hom_app (V : C) (i : ι) (K : HomologicalComplex (Sheaf J A) c) :
    (sectionsHomologyIso (J := J) A c V i).hom.app K =
      (((evaluation Cᵒᵖ A).obj (op V)).mapHomologicalComplexCompHomologyFunctorIso c i).hom.app
        (((sheafToPresheaf J A).mapHomologicalComplex c).obj K) := by
  -- Unfold the whiskering to expose the component of the evaluation comparison.
  unfold sectionsHomologyIso
  rfl

/-- The inv component is the homology comparison for evaluation at the given object. -/
@[simp]
lemma sectionsHomologyIso_inv_app (V : C) (i : ι) (K : HomologicalComplex (Sheaf J A) c) :
    (sectionsHomologyIso (J := J) A c V i).inv.app K =
      (((evaluation Cᵒᵖ A).obj (op V)).mapHomologicalComplexCompHomologyFunctorIso c i).inv.app
        (((sheafToPresheaf J A).mapHomologicalComplex c).obj K) := by
  -- Unfold the whiskering to expose the component of the evaluation comparison.
  unfold sectionsHomologyIso
  rfl

end CategoryTheory.Sheaf
