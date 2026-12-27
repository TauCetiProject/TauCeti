/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Finitely presented sheaves on finitely many limits at a common stage

A finite family of finitely presented modules, each on the limit of a cofiltered diagram of schemes
with affine transition morphisms, all over the same index category, admits finitely presented models
at one common stage, so chart coefficients can be approximated together.

Each module separately comes from a stage by
`CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_isFinitePresentation`, and the models are
pulled back to a common later stage.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace TauCeti

/-- For finitely presented sheaves on the limits of finitely many diagrams with the same cofiltered
index category, affine transition morphisms and a quasi-compact quasi-separated stage each, there is
one stage and a separate finitely presented model in each diagram. Pullback along that diagram's
cone projection recovers the given sheaf. This is a common-stage corollary of the Stacks Project,
[Lemma 32.10.2(1), Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_finitePresentation_models_at_common_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    {A : Type*} [Finite A] (D : A → I ⥤ Scheme.{u})
    [∀ a {i j} (f : i ⟶ j), IsAffineHom ((D a).map f)] (c : ∀ a, Cone (D a))
    (hc : ∀ a, IsLimit (c a)) (i₀ : A → I) [∀ a, CompactSpace ((D a).obj (i₀ a))]
    [∀ a, QuasiSeparatedSpace ((D a).obj (i₀ a))] (M : ∀ a, (c a).pt.Modules)
    [∀ a, (M a).IsFinitePresentation] :
    ∃ (i : I) (N : ∀ a, ((D a).obj i).Modules),
      (∀ a, (N a).IsFinitePresentation) ∧
      ∀ a, Nonempty ((pullback ((c a).π.app i)).obj (N a) ≅ M a) := by
  classical
  let := Fintype.ofFinite A
  choose i _ N hN h using fun a ↦
    (hc a).exists_pullback_obj_iso_of_isFinitePresentation (i₀ a) (M a)
  let common := IsCofiltered.cone (Discrete.functor i)
  let stageMap (a : A) : common.pt ⟶ i a := common.π.app ⟨a⟩
  let g (a : A) := (D a).map (stageMap a)
  let P (a : A) := (pullback (g a)).obj (N a)
  refine ⟨common.pt, P, fun a ↦ ?_, fun a ↦ ?_⟩
  · have := hN a
    exact isFinitePresentation_pullback (g a) (N a)
  · exact ⟨(pullbackComp ((c a).π.app common.pt) (g a)).app (N a) ≪≫
      (pullbackCongr ((c a).w (stageMap a))).app (N a) ≪≫ (h a).some⟩

end TauCeti
