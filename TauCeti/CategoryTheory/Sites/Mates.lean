/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates under continuous direct image

Precomposition of sheaves reverses the order of the two adjunctions in a mate
comparison of continuous functors.
-/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Functor

section SiteMate

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    {G : C ⥤ E} {H : D ⥤ F}
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (M : GrothendieckTopology E) (N : GrothendieckTopology F)
    [L₁.IsContinuous J K] [R₁.IsContinuous K J]
    [L₂.IsContinuous M N] [R₂.IsContinuous N M]
    [G.IsContinuous J M] [H.IsContinuous K N]
    (A : Type*) [Category* A] (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- Precomposition of sheaves takes mates of site transformations to mates for the
induced sheaf adjunctions, reversing the order of the two adjunctions. -/
theorem mateEquiv_sheafPushforwardContinuousNatTrans (α : TwoSquare G L₁ L₂ H) :
    letI := G.isContinuous_comp L₂ J M N
    letI := L₁.isContinuous_comp H J K N
    letI := R₁.isContinuous_comp G K J M
    letI := H.isContinuous_comp R₂ K N M
    mateEquiv (G := H.sheafPushforwardContinuous A K N)
        (H := G.sheafPushforwardContinuous A J M)
        (adj₂.sheafPushforwardContinuous M N) (adj₁.sheafPushforwardContinuous J K)
        (sheafPushforwardContinuousNatTrans α A J N) =
      sheafPushforwardContinuousNatTrans (mateEquiv adj₁ adj₂ α) A K M := by
  apply NatTrans.ext
  funext P
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  have h :
      P.obj.map (R₂.map (H.map (adj₁.counit.app V.unop))).op ≫
        P.obj.map (R₂.map (α.app (R₁.obj V.unop))).op ≫
        P.obj.map (adj₂.unit.app (G.obj (R₁.obj V.unop))).op =
      P.obj.map ((R₂.map (H.map (adj₁.counit.app V.unop))).op ≫
        (R₂.map (α.app (R₁.obj V.unop))).op ≫
        (adj₂.unit.app (G.obj (R₁.obj V.unop))).op) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
  conv_lhs => simp [mateEquiv]
  conv_rhs => simp [mateEquiv, ← Functor.map_comp]
  exact h

end SiteMate

end CategoryTheory.Functor
