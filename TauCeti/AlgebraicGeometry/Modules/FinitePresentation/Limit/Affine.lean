/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Finitely presented sheaves on affine inverse limits

A finite family of finitely presented modules, each on the limit of an affine inverse system over
the same filtered index category, admits finitely presented models at one common stage, so chart
coefficients can be approximated together.

Each module separately comes from a stage by
`CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_isFinitePresentation`, and the models are
pulled back to a common later stage.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace TauCeti

/-- For finitely presented sheaves on finitely many affine limits with the same filtered
index category, there is one stage and a separate finitely presented model in each diagram.
Pullback along that diagram's cone projection recovers the given sheaf. This is a
common-stage corollary of the affine case of the Stacks Project,
[Lemma 32.10.2(1), Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_finitePresentation_models_at_common_stage_of_affine_limits
    {I : Type u} [Category.{u} I] [IsFiltered I]
    {A : Type*} [Finite A] (D : A → Iᵒᵖ ⥤ Scheme.{u})
    [∀ a i, IsAffine ((D a).obj i)] (c : ∀ a, Cone (D a))
    (hc : ∀ a, IsLimit (c a)) (M : ∀ a, (c a).pt.Modules)
    [∀ a, (M a).IsFinitePresentation] :
    ∃ (i : I) (N : ∀ a, ((D a).obj (op i)).Modules),
      (∀ a, (N a).IsFinitePresentation) ∧
      ∀ a, Nonempty ((pullback ((c a).π.app (op i))).obj (N a) ≅ M a) := by
  classical
  let := Fintype.ofFinite A
  choose i _ N hN h using fun a ↦ (hc a).exists_pullback_obj_iso_of_isFinitePresentation
    (op IsFiltered.nonempty.some) (M a)
  let common := IsFiltered.cocone (Discrete.functor fun a ↦ (i a).unop)
  let stageMap (a : A) : (i a).unop ⟶ common.pt := common.ι.app ⟨a⟩
  let g (a : A) := (D a).map (stageMap a).op
  let P (a : A) := (pullback (g a)).obj (N a)
  refine ⟨common.pt, P, fun a ↦ ?_, fun a ↦ ?_⟩
  · have := hN a
    exact isFinitePresentation_pullback (g a) (N a)
  · exact ⟨(pullbackComp ((c a).π.app (op common.pt)) (g a)).app (N a) ≪≫
      (pullbackCongr ((c a).w (stageMap a).op)).app (N a) ≪≫ (h a).some⟩

end TauCeti
