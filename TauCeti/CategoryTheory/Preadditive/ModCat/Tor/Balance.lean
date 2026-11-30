/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Abelian.LeftDerived.Balance
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective

/-!
# Computing Tor from a projective resolution of the right module

For an essentially small preadditive category, `Tor⁽ᶜ⁾ₙ(G, F)` can be computed using a
projective resolution of either the right module `G` or the left module `F`. The comparison
between the two partial derived functors is natural in both modules.

Tensoring with a projective preserves homology by the preservation of monomorphisms and
cokernels. This is the exactness used in Mitchell, *Rings with several objects*,
Proposition 10.1 and Corollary 10.2. The balance comparison then uses the two augmentations
of the total tensor complex, as in Weibel, *An Introduction to Homological Algebra*,
Theorem 2.7.2.
-/

public section

noncomputable section

open CategoryTheory Category Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The tensor product derived in the right module. Its first argument is the fixed left module.
The slices reduce to the partial derived functors for use with the projective resolution API. -/
@[expose]
def torRight (n : ℕ) : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj F := (tensor.flip.obj F).leftDerived n
  map f := NatTrans.leftDerived (tensor.flip.map f) n

@[simp]
theorem torRight_obj (n : ℕ) (F : ModCat.{w} C) :
    (torRight n).obj F = (tensor.flip.obj F).leftDerived n :=
  (rfl)

@[simp]
theorem torRight_map (n : ℕ) {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (torRight n).map f = NatTrans.leftDerived (tensor.flip.map f) n :=
  (rfl)

private theorem tensor_preservesHomology_of_projective_right (G : ModCat.{w} Cᵒᵖ)
    (_hG : Projective G) : (tensor.obj G).PreservesHomology :=
  (tensor.obj G).preservesHomology_of_preservesMonos_and_cokernels

private theorem tensor_preservesHomology_of_projective_left (F : ModCat.{w} C)
    (_hF : Projective F) : (tensor.flip.obj F).PreservesHomology :=
  (tensor.flip.obj F).preservesHomology_of_preservesMonos_and_cokernels

/-- The two partial derived functors of the coend tensor product agree naturally in both modules. -/
def torIsoLeftDerivedFlip (n : ℕ) : tor (C := C) n ≅ (torRight n).flip := by
  let h₁ := tensor_preservesHomology_of_projective_left (C := C)
  let h₂ := tensor_preservesHomology_of_projective_right (C := C)
  let e (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
      ((tor n).obj G).obj F ≅ ((torRight n).obj F).obj G :=
    ProjectiveResolution.leftDerivedBalanceIso tensor
      (projectiveResolution G) (projectiveResolution F) n h₁ h₂
  refine NatIso.ofComponents (fun G ↦ NatIso.ofComponents (e G) ?_) ?_
  · intro F F' f
    have h := ProjectiveResolution.leftDerivedBalanceIso_hom_naturality tensor
      (projectiveResolution G) (projectiveResolution F) n h₁ h₂
      (projectiveResolution G) (projectiveResolution F') (𝟙 G) f
    rw [tensor.map_id, NatTrans.leftDerived_id, NatTrans.id_app, id_comp,
      ((tensor.flip.obj F').leftDerived n).map_id, comp_id] at h
    exact h
  · intro G G' g
    apply NatTrans.ext
    funext F
    have h := ProjectiveResolution.leftDerivedBalanceIso_hom_naturality tensor
      (projectiveResolution G) (projectiveResolution F) n h₁ h₂
      (projectiveResolution G') (projectiveResolution F) g (𝟙 F)
    rw [((tensor.obj G').leftDerived n).map_id, id_comp, tensor.flip.map_id,
      NatTrans.leftDerived_id, NatTrans.id_app, id_comp] at h
    exact h

/-- Compute Tor using any projective resolution of the right module and tensoring it with the
fixed left module. -/
def torIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((tor n).obj G).obj F ≅ (((tensor.flip.obj F).mapHomologicalComplex
      (.down ℕ)).obj P.complex).homology n :=
  ((torIsoLeftDerivedFlip n).app G).app F ≪≫ P.isoLeftDerivedObj (tensor.flip.obj F) n

/-- Positive-degree Tor vanishes when the right module is projective. -/
theorem isZero_tor_succ_of_projective_right (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective G] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) :=
  IsZero.of_iso ((tensor.flip.obj F).isZero_leftDerived_obj_projective_succ n G)
    (((torIsoLeftDerivedFlip (n + 1)).app G).app F)

end TauCeti.ModCat
