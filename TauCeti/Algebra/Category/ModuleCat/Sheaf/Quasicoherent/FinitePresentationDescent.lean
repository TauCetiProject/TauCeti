/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Refinement
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Basic

/-!
# Descent of finite presentation along a covering family

If the restrictions of a sheaf of modules to the members of a cover are finitely presented, then
the original sheaf is finitely presented. Mathlib's `SheafOfModules.QuasicoherentData.bind`
assembles local presentations; the
generators and relations of each assembled presentation have the same finite index types as the
corresponding local presentation. This supplies a descent criterion used for finite locally free
sheaves, whose defining condition includes finite presentation.

Local presentations can also be carried along a continuous and cocontinuous functor `G` of sites
which is a left adjoint: the pushforward along an isomorphism `S ⟶ G_* R` of sheaves of rings
preserves finite presentation (`SheafOfModules.isFinitePresentation_pushforward_of_isLeftAdjoint`).
This is the finite-presentation analogue of
`SheafOfModules.isFiniteType_pushforward_of_isLeftAdjoint`, and its proof follows Mathlib's
`SheafOfModules.isQuasicoherent_pushforward` and
`SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe u v u₁

noncomputable section

namespace SheafOfModules

section Shrink

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Shrinking the covering family of finite quasicoherent data keeps each selected local
presentation, so the generators and relations of the shrunk data remain finite. -/
instance _root_.SheafOfModules.QuasicoherentData.isFinitePresentation_shrink
    {M : _root_.SheafOfModules.{u} R} (q : M.QuasicoherentData)
    [q.IsFinitePresentation] : q.shrink.IsFinitePresentation where
  isFinite_presentation i := by
    dsimp only [_root_.SheafOfModules.QuasicoherentData.shrink]
    exact _root_.SheafOfModules.QuasicoherentData.IsFinitePresentation.isFinite_presentation _

end Shrink

variable {C : Type u₁} [Category.{v} C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
  [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Assembling finite local presentations along a cover gives a finite presentation on the
resulting common cover. -/
instance _root_.SheafOfModules.QuasicoherentData.isFinitePresentation_bind
    (M : _root_.SheafOfModules.{u} R) {I : Type u} (X : I → C)
    (hX : J.CoversTop X) (D : ∀ i, (M.over (X i)).QuasicoherentData)
    [∀ i, (D i).IsFinitePresentation] :
    (_root_.SheafOfModules.QuasicoherentData.bind M X hX D).IsFinitePresentation where
  -- Each assembled presentation is a local presentation mapped along an equivalence and then
  -- transported along an isomorphism; both steps preserve finiteness.
  isFinite_presentation i := by
    dsimp only [_root_.SheafOfModules.QuasicoherentData.bind]
    apply +allowSynthFailures _root_.SheafOfModules.instIsFiniteOfIsIso
    apply +allowSynthFailures _root_.SheafOfModules.Presentation.isFinite_map

/-- A sheaf of modules is finitely presented if its restrictions to a covering family are
finitely presented. -/
theorem _root_.SheafOfModules.IsFinitePresentation.of_coversTop
    (M : _root_.SheafOfModules.{u} R) {I : Type u} (X : I → C)
    (hX : J.CoversTop X) [∀ i, (M.over (X i)).IsFinitePresentation] :
    M.IsFinitePresentation := by
  let D (i : I) : (M.over (X i)).QuasicoherentData :=
    (_root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (M.over (X i))).choose
  let _ : ∀ i, (D i).IsFinitePresentation := fun i =>
    (_root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      (M.over (X i))).choose_spec
  exact ⟨(_root_.SheafOfModules.QuasicoherentData.bind M X hX D).shrink,
    inferInstance⟩

end SheafOfModules

end

end TauCeti

namespace SheafOfModules

universe u v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{u}]
  (G : D ⥤ C) [G.IsContinuous K J] [G.IsCocontinuous K J]
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R)
  [G.IsLeftAdjoint] [hφ : IsIso φ]
  [hG : ∀ X, Functor.IsContinuous (Over.post (X := X) G) (K.over _) (J.over _)]
  [HasPullbacks C] [HasPullbacks D]

/-- The pushforward of a module of finite presentation along a left adjoint continuous functor, with
an isomorphism of structure sheaves, is of finite presentation. -/
theorem isFinitePresentation_pushforward_of_isLeftAdjoint
    (η : (pushforward φ).obj (unit R) ≅ unit S) {M : SheafOfModules.{u} R}
    [hM : M.IsFinitePresentation] : ((pushforward φ).obj M).IsFinitePresentation := by
  obtain ⟨P, _⟩ := IsFinitePresentation.exists_quasicoherentData M
  let Q := P.pushforward G φ η (preservesColimitsOfSize_pushforward_overPost_comp_overMap G φ)
  have : Q.IsFinitePresentation := ⟨fun i ↦ by
    apply +allowSynthFailures Presentation.isFinite_map⟩
  exact ⟨Q.shrink, inferInstance⟩

end SheafOfModules
