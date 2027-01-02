/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.FunctionModule
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Basic
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cohomology

/-!
# The sheaves of smooth forms are fine and acyclic

Let `M` be a smooth manifold, possibly with boundary or corners, and `F` a real normed space. A
smooth real function on an open subset `U` of `M` multiplies the smooth `F`-valued `k`-forms on `U`,
and this makes the sheaf of these forms a sheaf of modules over the sheaf of smooth real functions
on `M`. So if `M` is finite-dimensional, Hausdorff and `σ`-compact, then the sheaf of smooth
`k`-forms is fine, by smooth partitions of unity, and has no cohomology in positive degrees.

Fineness is an instance of the general result
`SheafOfModules.isFine_toSheaf_obj_of_smoothSheafCommRing`: the abelian sheaf underlying a sheaf of
modules over the smooth real functions is fine. The exterior derivative is not linear over the
smooth functions, so it is a morphism of the abelian sheaves `TauCeti.smoothFormSheaf` and not of
the sheaves of modules constructed here.

## Main declarations

* `TauCeti.smoothFormModuleSheaf`: the smooth `k`-forms as a sheaf of modules over the sheaf of
  smooth real functions.
* `TauCeti.smoothFormModuleSheaf.toSheafIso`: its underlying abelian sheaf is
  `TauCeti.smoothFormSheaf`.
* `TauCeti.smoothFormModuleSheaf.sectionsEquiv`: its sections over `U` are the forms on `U`.
* `TauCeti.smoothFormSheaf.isFine`: the sheaf of smooth `k`-forms is fine.
* `TauCeti.smoothFormSheaf.subsingleton_H_of_pos`: it has no cohomology in positive degrees.
* `TauCeti.smoothDeRhamSheafComplex.subsingleton_H'_X_top_of_pos`: the terms of the de Rham complex
  of sheaves have no cohomology over `M` in positive degrees.

## References

* The construction follows `TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Module`, the
  same result for forms of type `(p,q)`.
* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter IV, Sections 4
  and 6.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

universe v w

/-! ### The sheaf of modules over the smooth functions -/

section ModuleSheaf

-- The sheaf of smooth real functions on `M` has values in the universe of `M`, which therefore is
-- that of `ℝ`.
variable {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)

/-- The smooth functions on `U` act on the sections over `U` of the sheaf of smooth forms, since
these are the smooth forms on `U`. -/
private abbrev smoothFormModuleSections (U : (Opens (TopCat.of M))ᵒᵖ) :
    Module (((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (smoothSheafCommRing I 𝓘(ℝ) M ℝ)).obj.obj U) ((smoothFormPresheaf I M F k).obj U) :=
  Module.compHom (SmoothForm I (U.unop : Opens M) F k)
    (smoothSheafRing.forget₂SectionsEquiv I 𝓘(ℝ) ℝ (U.unop : Opens M)).toRingHom

-- Without this, a product in the sections over `U` is not recognized as a product of a smooth
-- function and a form on `U`.
attribute [local instance] smoothFormModuleSections in
/-- **The sheaf of smooth `F`-valued `k`-forms as a sheaf of modules** over the sheaf of smooth real
functions on `M`, with the pointwise multiplication
(`TauCeti.smoothFormModuleSheaf.sectionsEquiv_smul`). -/
def smoothFormModuleSheaf : SheafOfModules.{max v w}
    ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj (smoothSheafCommRing I 𝓘(ℝ) M ℝ)) where
  val := PresheafOfModules.ofPresheaf (smoothFormPresheaf I M F k) fun {U V} f g φ ↦ by
    refine (SmoothForm.mpullback_contMDiffMap_smul
      (⟨Opens.inclusion f.unop.le, contMDiff_inclusion f.unop.le⟩ :
        C^∞⟮I, (V.unop : Opens M); I, (U.unop : Opens M)⟯)
      (smoothSheafRing.forget₂SectionsEquiv I 𝓘(ℝ) ℝ (U.unop : Opens M) g) φ).trans ?_
    exact congrArg (· • _) (ContMDiffMap.ext fun x ↦
      (smoothSheafRing.forget₂SectionsEquiv_map_apply f.unop g x).symm)
  isSheaf := smoothFormPresheaf_isSheaf I M F k

namespace smoothFormModuleSheaf

/-- The abelian sheaf underlying `TauCeti.smoothFormModuleSheaf` is the sheaf of smooth forms. -/
def toSheafIso : (SheafOfModules.toSheaf _).obj (smoothFormModuleSheaf I M F k) ≅
    smoothFormSheaf I M F k :=
  Iso.refl _

variable {I M F k}

/-- The sections over `U` of the sheaf of modules of smooth forms are the smooth forms on `U`. -/
def sectionsEquiv (U : Opens M) :
    (smoothFormModuleSheaf I M F k).val.obj (op U) ≃+ SmoothForm I U F k :=
  AddEquiv.refl _

/-- The isomorphism `TauCeti.smoothFormModuleSheaf.toSheafIso` does not change a section, seen as a
form. -/
@[simp]
theorem toSheafIso_hom_hom_app_apply (U : Opens M)
    (s : ((SheafOfModules.toSheaf _).obj (smoothFormModuleSheaf I M F k)).obj.obj (op U)) :
    (toSheafIso I M F k).hom.hom.app (op U) s = sectionsEquiv U s :=
  (rfl)

/-- The inverse of `TauCeti.smoothFormModuleSheaf.toSheafIso` sends a form on `U` to the section it
is. -/
@[simp]
theorem toSheafIso_inv_hom_app_apply (U : Opens M) (φ : SmoothForm I U F k) :
    (toSheafIso I M F k).inv.hom.app (op U) φ = (sectionsEquiv U).symm φ :=
  (rfl)

/-- A smooth function multiplies a section, seen as a form, pointwise. -/
@[simp]
theorem sectionsEquiv_smul (U : Opens M)
    (g : ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
      (smoothSheafCommRing I 𝓘(ℝ) M ℝ)).obj.obj (op U))
    (s : (smoothFormModuleSheaf I M F k).val.obj (op U)) :
    sectionsEquiv U (g • s) =
      smoothSheafRing.forget₂SectionsEquiv I 𝓘(ℝ) ℝ U g • sectionsEquiv U s :=
  (rfl)

/-- Restriction of sections is the pullback of forms along the inclusion. Not `@[simp]`: `simp`
rewrites the sheaf of rings in the type of the restriction map first. -/
theorem sectionsEquiv_map {U V : Opens M} (h : V ⟶ U)
    (s : (smoothFormModuleSheaf I M F k).val.obj (op U)) :
    sectionsEquiv V ((smoothFormModuleSheaf I M F k).val.map h.op s) =
      SmoothForm.mpullback (Opens.inclusion h.le) (contMDiff_inclusion h.le) (sectionsEquiv U s) :=
  (rfl)

end smoothFormModuleSheaf

end ModuleSheaf

/-! ### Fineness and acyclicity -/

namespace smoothFormSheaf

/-- **The sheaf of smooth forms is fine** on a finite-dimensional, Hausdorff and `σ`-compact
smooth manifold, possibly with boundary or corners. -/
instance isFine {E : Type v} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    (smoothFormSheaf I M F k).IsFine :=
  .of_iso (smoothFormModuleSheaf.toSheafIso I M F k)

/-- **The sheaf of smooth forms is acyclic**: on a finite-dimensional, Hausdorff and `σ`-compact
smooth manifold it has no cohomology in positive degrees. -/
theorem subsingleton_H_of_pos {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k n : ℕ) (hn : 0 < n) :
    Subsingleton ((smoothFormSheaf I M F k).H n) :=
  TopCat.Sheaf.IsFine.subsingleton_H_of_pos n hn

end smoothFormSheaf

/-- **Acyclicity of the terms of the de Rham complex of sheaves.** On a finite-dimensional,
Hausdorff and `σ`-compact smooth manifold `M`, possibly with boundary or corners, the terms of the
de Rham complex of sheaves have no cohomology over `M` in positive degrees. -/
theorem smoothDeRhamSheafComplex.subsingleton_H'_X_top_of_pos {E : Type} {H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k n : ℕ) (hn : 0 < n) :
    Subsingleton (((smoothDeRhamSheafComplex I M F).X k).H' n (⊤ : Opens (TopCat.of M))) :=
  -- The terms are the sheaves of forms by definition (`smoothDeRhamSheafComplex_X`).
  TopCat.Sheaf.IsFine.subsingleton_H'_top_of_pos (F := smoothFormSheaf I M F k) n hn

end TauCeti
