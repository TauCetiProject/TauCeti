/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Lifts from a geometric fibre to base-changed étale neighbourhoods

A lift of a geometric point to an étale neighbourhood of the base induces a
map from the geometric fibre to the iterated base change of that neighbourhood.
These maps commute with morphisms of pointed neighbourhoods.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y) {p : Z ⟶ Spec (.of Ω)} {q : Z ⟶ X} (w : p ≫ y = q ≫ f)

/-- A lift of the geometric point to an étale neighbourhood induces a morphism
from the identity neighbourhood of the fibre to the iterated base change.
The construction uses only commutativity of the square. -/
def geometricFiberToEtale (V : Y.Etale) (v : (pointSmallEtale y).fiber.obj V) :
    Etale.mk (𝟙 Z) ⟶ q.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V) := by
  let a : Z ⟶ (f.smallEtaleBaseChange.obj V).left :=
    pullback.lift (p ≫ v.left) q
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (Over.w v)).trans w))
  have ha : a ≫ (f.smallEtaleBaseChange.obj V).hom = (𝟙 Z) ≫ q :=
    (pullback.lift_snd _ _ _).trans (Category.id_comp q).symm
  exact MorphismProperty.Over.homMk (pullback.lift a (𝟙 Z) ha) (pullback.lift_snd _ _ _)

/-- The fibre map to the iterated base change projects to the given lift of the geometric point. -/
@[reassoc (attr := simp)]
theorem geometricFiberToEtale_left_fst_fst (V : Y.Etale)
    (v : (pointSmallEtale y).fiber.obj V) :
    dsimp% (f.geometricFiberToEtale y w V v).left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f =
      p ≫ v.left := by
  unfold geometricFiberToEtale
  -- The left component of the over-category morphism is the iterated pullback lift.
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- The fibre maps commute with maps of pointed neighbourhoods. -/
@[reassoc]
theorem geometricFiberToEtale_comp {U V : Y.Etale} (i : U ⟶ V)
    (v : (pointSmallEtale y).fiber.obj U) :
    f.geometricFiberToEtale y w U v ≫ q.smallEtaleBaseChange.map (f.smallEtaleBaseChange.map i) =
      f.geometricFiberToEtale y w V ((pointSmallEtale y).fiber.map i v) := by
  apply q.smallEtaleBaseChange_comp_hom_ext f
  let a := f.geometricFiberToEtale y w U v
  let i' := f.smallEtaleBaseChange.map i
  -- Compare the projections to the neighbourhood on the base.
  calc
    (a ≫ q.smallEtaleBaseChange.map i').left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f =
      a.left ≫ (q.smallEtaleBaseChange.map i').left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f :=
      Category.assoc _ _ _
    _ = a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫
        i'.left ≫ pullback.fst V.hom f :=
      congrArg (a.left ≫ ·) ((reassoc_of% (q.smallEtaleBaseChange_map_left_fst i')) _)
    _ = a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫
        pullback.fst U.hom f ≫ i.left :=
      congrArg (fun k ↦ a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫ k)
        (f.smallEtaleBaseChange_map_left_fst i)
    _ = p ≫ v.left ≫ i.left := f.geometricFiberToEtale_left_fst_fst_assoc y w U v i.left
    _ = _ := (f.geometricFiberToEtale_left_fst_fst y w V ((pointSmallEtale y).fiber.map i v)).symm

end AlgebraicGeometry.Scheme.Hom
