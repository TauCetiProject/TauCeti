/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# Holomorphic functions on an open subset as functions on an open submanifold

An open subset `V` of a complex manifold `X` is itself a complex manifold. The holomorphic
functions on `V`, as sections over `V` of the structure sheaf of `X`, are global sections of the
structure sheaf of the manifold `V` (`TauCeti.holomorphicStructureSheaf.restrictTop`). This is
compatible with restriction from `X` and with germs
(`TauCeti.holomorphicStructureSheaf.restrictTop_map`,
`TauCeti.holomorphicStructureSheaf.stalkPrecomp_subtypeVal_germ`).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X] (V : Opens X)

variable {V} in
/-- Constant functions restrict to constant functions. -/
theorem map_algebraMap {U : Opens X} (h : V ≤ U) (c : ℂ) :
    (holomorphicStructureSheaf I X).presheaf.map (homOfLE h).op (algebraMap ℂ _ c) =
      algebraMap ℂ _ c :=
  holomorphicStructureSheaf.ext fun x ↦ (map_apply _ _ x).trans
    ((algebraMap_apply _ c _).trans (algebraMap_apply _ c x).symm)

/-- Sections of the structure sheaf of `X` over an open subset `V`, as global holomorphic functions
on the complex manifold `V`. -/
def restrictTop :
    (holomorphicStructureSheaf I X).presheaf.obj (op V) →+*
      (holomorphicStructureSheaf I V).presheaf.obj (op ⊤) :=
  ((holomorphicStructureSheaf I V).presheaf.map
    (homOfLE fun v _ ↦ v.property : (⊤ : Opens V) ⟶
      (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj V).op).hom.comp
    (precomp I V Subtype.val contMDiff_subtypeVal (op V))

/-- Pointwise, `restrictTop I X V g` is `g`. -/
@[simp]
theorem restrictTop_apply (g : (holomorphicStructureSheaf I X).presheaf.obj (op V))
    (x : ↥(⊤ : Opens V)) :
    toFun I V (op ⊤) (restrictTop I X V g) x = toFun I X (op V) g x.val :=
  (map_apply _ _ x).trans (precomp_apply I V _ contMDiff_subtypeVal (op V) g _)

/-- Restricting a global section to `V` and viewing it on the manifold `V` is precomposition with
the inclusion of `V`. -/
theorem restrictTop_map (g : (holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) :
    restrictTop I X V ((holomorphicStructureSheaf I X).presheaf.map (homOfLE le_top).op g) =
      precompTop I V Subtype.val contMDiff_subtypeVal g :=
  holomorphicStructureSheaf.ext fun x ↦ (restrictTop_apply I X V _ x).trans
    ((map_apply _ g x.val).trans (precompTop_apply I V _ contMDiff_subtypeVal g x).symm)

/-- The constant functions on `V` are the constant functions on the manifold `V`. -/
@[simp]
theorem restrictTop_algebraMap (c : ℂ) :
    restrictTop I X V (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  holomorphicStructureSheaf.ext fun x ↦ (restrictTop_apply I X V _ x).trans
    ((algebraMap_apply _ c _).trans (algebraMap_apply _ c x).symm)

/-- Pulling back along the inclusion of `V` the germ of a section over `V` gives the germ of the
same function on the manifold `V`. -/
theorem stalkPrecomp_subtypeVal_germ (v : V)
    (g : (holomorphicStructureSheaf I X).presheaf.obj (op V)) :
    stalkPrecomp I V Subtype.val contMDiff_subtypeVal v
      ((holomorphicStructureSheaf I X).presheaf.germ V v.val v.property g) =
      (holomorphicStructureSheaf I V).presheaf.germ ⊤ v trivial (restrictTop I X V g) :=
  (stalkPrecomp_germ I V Subtype.val contMDiff_subtypeVal v V v.property g).trans
    ((holomorphicStructureSheaf I V).presheaf.germ_res_apply
      (homOfLE fun w _ ↦ w.property : (⊤ : Opens V) ⟶
        (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj V) v trivial
      (precomp I V Subtype.val contMDiff_subtypeVal (op V) g)).symm

end TauCeti.holomorphicStructureSheaf
