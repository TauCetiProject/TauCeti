/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.FunctionModule
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Basic
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cohomology

/-!
# The sheaves of forms of type `(p,q)` are fine and acyclic

Let `M` be a complex manifold and `F` a complex normed space. A smooth real function on an open
subset `U` of `M` multiplies the smooth `F`-valued forms of type `(p,q)` on `U`, and this makes the
sheaf of these forms a sheaf of modules over the sheaf of smooth real functions on `M`. So if `M`
is finite-dimensional, Hausdorff and `σ`-compact, then the sheaf of forms of type `(p,q)` is fine,
by smooth partitions of unity, and has no cohomology in positive degrees.

Fineness is an instance of the general result
`SheafOfModules.isFine_toSheaf_obj_of_smoothSheafCommRing`: the abelian sheaf underlying a sheaf of
modules over the smooth real functions is fine. It applies to `TauCeti.typeFormsModuleSheaf`, and
`TauCeti.typeFormsSheaf.isFine` transports it to `TauCeti.typeFormsSheaf` along the isomorphism
`TauCeti.typeFormsModuleSheaf.toSheafIso`. Acyclicity then is
`TopCat.Sheaf.IsFine.subsingleton_H_of_pos`.

The operator `∂bar` is not linear over the smooth functions, so it is a morphism of the sheaves
of complex vector spaces `TauCeti.typeFormsSheaf` and not of the sheaves of modules constructed
here.

## Main declarations

* `TauCeti.typeFormsModuleSheaf`: the forms of type `(p,q)` as a sheaf of modules over the sheaf
  of smooth real functions.
* `TauCeti.typeFormsModuleSheaf.toSheafIso`: its underlying abelian sheaf is that of
  `TauCeti.typeFormsSheaf`.
* `TauCeti.typeFormsModuleSheaf.sectionsEquiv`: its sections over `U` are the forms on `U`, with
  the pointwise multiplication by smooth functions
  (`TauCeti.typeFormsModuleSheaf.sectionsEquiv_smul`).
* `TauCeti.typeFormsSheaf.isFine`: the sheaf of forms of type `(p,q)` is fine.
* `TauCeti.typeFormsSheaf.subsingleton_H_of_pos`: it has no cohomology in positive degrees.
* `TauCeti.dolbeaultSheafComplex.subsingleton_H'_X_top_of_pos`: the terms of the Dolbeault complex
  of sheaves have no cohomology over `M` in positive degrees.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Sections 4
  and 6.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

universe v w

/-! ### The sheaf of modules over the smooth functions -/

section ModuleSheaf

-- The sheaf of smooth real functions on `M` has values in the universe of `M`, which therefore is
-- that of `ℝ`.
variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : ℕ)

/-- The smooth functions on `U` act on the sections over `U` of the sheaf of forms of type `(p,q)`,
since these are the forms of type `(p,q)` on `U`. -/
private abbrev moduleSections (U : Opens M) :
    Module C^∞⟮𝓘(ℝ, E), U; ℝ⟯ ((typeFormsSheaf E M F p q).obj.obj (op U)) :=
  (typeFormsSheaf.sectionsEquiv U).toAddEquiv.module _

attribute [local instance] moduleSections

variable {E M F p q} in
private theorem sectionsEquiv_moduleSections_smul {U : Opens M} (g : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
    (s : (typeFormsSheaf E M F p q).obj.obj (op U)) :
    typeFormsSheaf.sectionsEquiv U (g • s) = g • typeFormsSheaf.sectionsEquiv U s :=
  (typeFormsSheaf.sectionsEquiv U).apply_symm_apply _

/-- The action of `moduleSections` for the sections of the presheaf of rings and the presheaf of
abelian groups underlying the two sheaves. -/
private abbrev modulePresheafSections (U : (Opens (TopCat.of M))ᵒᵖ) :
    Module (((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (smoothSheafCommRing 𝓘(ℝ, E) 𝓘(ℝ) M ℝ)).obj.obj U)
      (((typeFormsSheaf E M F p q).obj ⋙
        forget₂ (ModuleCat.{max v w} ℂ) AddCommGrpCat.{max v w}).obj U) :=
  letI := moduleSections E M F p q U.unop
  Module.compHom ((typeFormsSheaf E M F p q).obj.obj U)
    (smoothSheafRing.forget₂SectionsEquiv 𝓘(ℝ, E) 𝓘(ℝ) ℝ (U.unop : Opens M)).toRingHom

attribute [local instance] modulePresheafSections in
/-- The sheaf of smooth `F`-valued forms of type `(p,q)` on a complex manifold `M`, as a sheaf of
modules over the sheaf of smooth real functions on `M`. -/
def typeFormsModuleSheaf : SheafOfModules.{max v w}
    ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
      (smoothSheafCommRing 𝓘(ℝ, E) 𝓘(ℝ) M ℝ)) where
  val := PresheafOfModules.ofPresheaf ((typeFormsSheaf E M F p q).obj ⋙
    forget₂ (ModuleCat.{max v w} ℂ) AddCommGrpCat) fun {U V} f g s ↦ by
      -- The forgetful functors do not change the sections or the restriction maps, so the lemmas on
      -- `typeFormsSheaf` apply to the underlying presheaf of abelian groups by unfolding them.
      apply (typeFormsSheaf.sectionsEquiv (V.unop : Opens M)).injective
      refine (typeFormsSheaf.sectionsEquiv_map f.unop _).trans ?_
      refine (congrArg _ (sectionsEquiv_moduleSections_smul (U := U.unop)
        (smoothSheafRing.forget₂SectionsEquiv _ _ _ _ g) s)).trans ?_
      refine Eq.trans ?_ (sectionsEquiv_moduleSections_smul (U := V.unop)
        (smoothSheafRing.forget₂SectionsEquiv _ _ _ _ _) _).symm
      refine (mpullbackType_contMDiffMap_smul
        (⟨Opens.inclusion f.unop.le, contMDiff_inclusion f.unop.le⟩ :
          C^∞⟮𝓘(ℝ, E), (V.unop : Opens M); 𝓘(ℝ, E), (U.unop : Opens M)⟯)
        (isPseudoholomorphic_ofComplexManifold_inclusion f.unop.le) _ _).trans ?_
      exact congrArg₂ (· • ·)
        (ContMDiffMap.ext fun x ↦ (smoothSheafRing.forget₂SectionsEquiv_map_apply f.unop g x).symm)
        (typeFormsSheaf.sectionsEquiv_map f.unop s).symm
  isSheaf := ((sheafCompose _ (forget₂ (ModuleCat.{max v w} ℂ) AddCommGrpCat)).obj
    (typeFormsSheaf E M F p q)).property

namespace typeFormsModuleSheaf

/-- The abelian sheaf underlying the module sheaf of forms of type `(p,q)` is the one underlying
the sheaf of complex vector spaces `TauCeti.typeFormsSheaf`. -/
def toSheafIso : (SheafOfModules.toSheaf _).obj (typeFormsModuleSheaf E M F p q) ≅
    (sheafCompose _ (forget₂ (ModuleCat.{max v w} ℂ) AddCommGrpCat)).obj
      (typeFormsSheaf E M F p q) :=
  Iso.refl _

variable {E M F p q}

/-- The sections over `U` of the module sheaf of forms of type `(p,q)` are the forms of type
`(p,q)` on the complex manifold `U`. -/
def sectionsEquiv (U : Opens M) : (typeFormsModuleSheaf E M F p q).val.obj (op U) ≃+
    (ofComplexManifold E U).typeForms (F := F) p q :=
  (typeFormsSheaf.sectionsEquiv U).toAddEquiv

-- The next three lemmas are for rewriting and not for `simp`, which first simplifies the types of
-- sections in their left-hand sides (by `CategoryTheory.sheafCompose_obj_obj`).
/-- The identifications of the sections of the module sheaf and of the sheaf of complex vector
spaces with the forms on `U` agree under `TauCeti.typeFormsModuleSheaf.toSheafIso`. -/
theorem sectionsEquiv_toSheafIso_hom (U : Opens M)
    (s : ((SheafOfModules.toSheaf _).obj (typeFormsModuleSheaf E M F p q)).obj.obj (op U)) :
    typeFormsSheaf.sectionsEquiv U ((toSheafIso E M F p q).hom.hom.app (op U) s) =
      sectionsEquiv U s :=
  (rfl)

/-- A section `g` over `U` of the sheaf of smooth real functions multiplies the sections of the
module sheaf of forms of type `(p,q)` as the corresponding smooth function on `U` multiplies
forms. -/
theorem sectionsEquiv_smul (U : Opens M)
    (g : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
      (smoothSheafCommRing 𝓘(ℝ, E) 𝓘(ℝ) M ℝ)).obj.obj (op U))
    (s : (typeFormsModuleSheaf E M F p q).val.obj (op U)) :
    sectionsEquiv U (g • s) =
      smoothSheafRing.forget₂SectionsEquiv 𝓘(ℝ, E) 𝓘(ℝ) ℝ U g • sectionsEquiv U s :=
  sectionsEquiv_moduleSections_smul (smoothSheafRing.forget₂SectionsEquiv _ _ _ U g) s

/-- Restriction of sections of the module sheaf is pullback of forms along the inclusion. -/
theorem sectionsEquiv_map {U V : Opens M} (h : V ⟶ U)
    (s : (typeFormsModuleSheaf E M F p q).val.obj (op U)) :
    sectionsEquiv V ((typeFormsModuleSheaf E M F p q).val.map h.op s) =
      mpullbackType (contMDiff_inclusion h.le)
        (isPseudoholomorphic_ofComplexManifold_inclusion h.le) p q (sectionsEquiv U s) :=
  typeFormsSheaf.sectionsEquiv_map h s

end typeFormsModuleSheaf

end ModuleSheaf

/-! ### Fineness and acyclicity -/

namespace typeFormsSheaf

/-- On a finite-dimensional, Hausdorff and `σ`-compact complex manifold, the sheaf of smooth forms
of type `(p,q)` is fine. -/
instance isFine {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : ℕ) :
    TopCat.Sheaf.IsFine ((sheafCompose _ (forget₂ (ModuleCat.{max v w} ℂ) AddCommGrpCat)).obj
      (typeFormsSheaf E M F p q)) :=
  have : FiniteDimensional ℝ E := .complexToReal E
  .of_iso (typeFormsModuleSheaf.toSheafIso E M F p q)

/-- **Acyclicity of the sheaves of forms of type `(p,q)`.** On a finite-dimensional, Hausdorff and
`σ`-compact complex manifold, the sheaf of smooth forms of type `(p,q)` has no cohomology in
positive degrees. -/
theorem subsingleton_H_of_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (p q n : ℕ) (hn : 0 < n) :
    Subsingleton (((sheafCompose _ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat)).obj
      (typeFormsSheaf E M F p q)).H n) :=
  TopCat.Sheaf.IsFine.subsingleton_H_of_pos n hn

end typeFormsSheaf

/-- **Acyclicity of the terms of the Dolbeault complex of sheaves.** On a finite-dimensional,
Hausdorff and `σ`-compact complex manifold `M`, the terms of the Dolbeault complex of sheaves have
no cohomology over `M` in positive degrees. -/
theorem dolbeaultSheafComplex.subsingleton_H'_X_top_of_pos {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (p q n : ℕ) (hn : 0 < n) :
    Subsingleton (((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex E M F p).X q)).H'.{0} n (⊤ : Opens M)) :=
  have : TopCat.Sheaf.IsFine ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj ((dolbeaultSheafComplex E M F p).X q)) :=
    .of_iso ((sheafCompose _ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).mapIso
      (dolbeaultSheafComplexXIso p q)).symm
  TopCat.Sheaf.IsFine.subsingleton_H'_top_of_pos n hn

end TauCeti
