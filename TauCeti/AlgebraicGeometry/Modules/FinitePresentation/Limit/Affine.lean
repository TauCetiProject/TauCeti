/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Colimit
public import TauCeti.AlgebraicGeometry.Limits.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# Finitely presented sheaves on affine inverse limits

A finitely presented module on an affine inverse limit is pulled back from
a finitely presented module at a stage. A finite family over the same filtered
index category admits models at one common stage, so chart coefficients can be
approximated together.

`CategoryTheory.Functor.exists_finitePresentation_model_of_ring_colimit` gives
the model over a stage ring. `CategoryTheory.Functor.exists_isoSpec_colimit_of_isLimit`
transports its descent isomorphism to the given affine limit and its projections.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Limits hiding pullback

universe u

namespace CategoryTheory.Functor

/-- A finitely presented sheaf on a cofiltered limit of affine schemes is pulled back
from a finitely presented sheaf at a stage of the diagram. This is the affine case of the
Stacks Project, [Lemma 32.10.2(1), Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_finitePresentation_model_of_affine_limit
    {I : Type u} [Category.{u} I] [IsFiltered I] (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ i, IsAffine (D.obj i)] (c : Cone D) (hc : IsLimit c)
    (M : c.pt.Modules) [M.IsFinitePresentation] :
    ∃ (i : I) (N : (D.obj (op i)).Modules), N.IsFinitePresentation ∧
      Nonempty ((pullback (c.π.app (op i))).obj N ≅ M) := by
  obtain ⟨e, he⟩ := D.exists_isoSpec_colimit_of_isLimit c hc
  obtain ⟨i, P, hP, ⟨h⟩⟩ :=
    (D.rightOp ⋙ Scheme.Γ).exists_finitePresentation_model_of_ring_colimit
      ((pullback e.inv).obj M)
  have := hP
  refine ⟨i, (pullback (D.obj (op i)).isoSpec.hom).obj P,
    isFinitePresentation_pullback _ P, ⟨?_⟩⟩
  exact (pullbackCompIsoOfCommSq ⟨he i⟩).app P ≪≫
    (pullback e.hom).mapIso h ≪≫ (pullbackCompIsoId e.hom_inv_id).app M

end CategoryTheory.Functor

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
  choose i N hN h using fun a ↦
    (D a).exists_finitePresentation_model_of_affine_limit (c a) (hc a) (M a)
  let common := IsFiltered.cocone (Discrete.functor i)
  let stageMap (a : A) : i a ⟶ common.pt := common.ι.app ⟨a⟩
  let g (a : A) := (D a).map (stageMap a).op
  let P (a : A) := (pullback (g a)).obj (N a)
  refine ⟨common.pt, P, fun a ↦ ?_, fun a ↦ ?_⟩
  · have := hN a
    exact isFinitePresentation_pullback (g a) (N a)
  · exact ⟨(pullbackComp ((c a).π.app (op common.pt)) (g a)).app (N a) ≪≫
      (pullbackCongr ((c a).w (stageMap a).op)).app (N a) ≪≫ (h a).some⟩

end TauCeti
