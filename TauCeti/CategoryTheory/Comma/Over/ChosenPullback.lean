/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import TauCeti.CategoryTheory.Comma.Over

/-!
# Base change of chosen pullbacks in over categories

The pullback functor gives chosen pullbacks of pairs and triples of arrows over a common base.
These choices use the projections from the original over category, as needed for descent data.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Over

noncomputable section

variable {C : Type*} [Category* C] [HasPullbacks C] {X S : C} (f : X ⟶ S)

/-- The chosen pullback of a pair of arrows obtained by base change. -/
-- The domain of each projection reduces to the base-changed pullback object.
@[expose]
def chosenPullback {T U V : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    ChosenPullback ((Over.pullback f ⋙ Over.forget X).map a)
      ((Over.pullback f ⋙ Over.forget X).map b) where
  pullback := Limits.pullback (Limits.pullback a b).hom f
  p₁ := (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.fst a b)
  p₂ := (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.snd a b)
  condition := ((IsPullback.of_hasPullback a b).map (Over.pullback f ⋙ Over.forget X)).w
  isLimit := ((IsPullback.of_hasPullback a b).map (Over.pullback f ⋙ Over.forget X)).isLimit
  p := (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.fst a b ≫ a)
  hp₁ := ((Over.pullback f ⋙ Over.forget X).map_comp _ _).symm

/-- The vertex of the chosen square is the base change of the original pullback. -/
@[simp]
lemma chosenPullback_pullback {T U V : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    (chosenPullback f a b).pullback = Limits.pullback (Limits.pullback a b).hom f :=
  (rfl)

/-- The first projection is the base change of the original first projection. -/
@[simp]
lemma chosenPullback_p₁ {T U V : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    (chosenPullback f a b).p₁ = (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.fst a b) :=
  (rfl)

/-- The second projection is the base change of the original second projection. -/
@[simp]
lemma chosenPullback_p₂ {T U V : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    (chosenPullback f a b).p₂ = (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.snd a b) :=
  (rfl)

/-- The structure map is the base change of the original structure map. -/
@[simp]
lemma chosenPullback_p {T U V : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    (chosenPullback f a b).p =
      (Over.pullback f ⋙ Over.forget X).map (Limits.pullback.fst a b ≫ a) :=
  (rfl)

/-- The chosen wide pullback of three arrows obtained by base change. -/
-- The projection types use the chosen wide pullback object over the middle factor.
@[expose]
def chosenPullback₃ {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    ChosenPullback₃ (chosenPullback f a b) (chosenPullback f b c) (chosenPullback f a c) :=
  let F := Over.pullback f ⋙ Over.forget X
  let r := Limits.pullback.fst (Limits.pullback.snd a b) (Limits.pullback.fst b c)
  let t := Limits.pullback.snd (Limits.pullback.snd a b) (Limits.pullback.fst b c)
  let outer := Limits.pullback.lift (r ≫ Limits.pullback.fst a b)
    (t ≫ Limits.pullback.snd b c) (by
      simp [r, t, Limits.pullback.condition, Limits.pullback.condition_assoc])
  { chosenPullback := chosenPullback f (Limits.pullback.snd a b) (Limits.pullback.fst b c)
    p := F.map ((r ≫ Limits.pullback.fst a b) ≫ a)
    p₁ := F.map (r ≫ Limits.pullback.fst a b)
    p₃ := F.map (t ≫ Limits.pullback.snd b c)
    hp₁ := (F.map_comp _ _).symm
    hp₃ := (F.map_comp _ _).symm
    l :=
      { f := F.map outer
        f_p₁ := by
          simp only [chosenPullback_p₁]
          exact (F.map_comp outer (Limits.pullback.fst a c)).symm.trans
            (congrArg F.map (Limits.pullback.lift_fst _ _ _))
        f_p₂ := by
          simp only [chosenPullback_p₂]
          exact (F.map_comp outer (Limits.pullback.snd a c)).symm.trans
            (congrArg F.map (Limits.pullback.lift_snd _ _ _))
        f_p := by
          simp only [chosenPullback_p]
          refine (F.map_comp outer (Limits.pullback.fst a c ≫ a)).symm.trans ?_
          exact congrArg F.map (Limits.pullback.lift_fst_assoc _ _ _ _) } }

/-- The pullback over the middle factor is the base change of the corresponding pullback. -/
@[simp]
lemma chosenPullback₃_chosenPullback {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T)
    (c : W ⟶ T) :
    (chosenPullback₃ f a b c).chosenPullback =
      chosenPullback f (Limits.pullback.snd a b) (Limits.pullback.fst b c) :=
  (rfl)

/-- The comparison to the pullback of the outer factors is the base change of the
canonical map to that pullback. -/
@[simp]
lemma chosenPullback₃_l_f {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    (chosenPullback₃ f a b c).l.f = (Over.pullback f ⋙ Over.forget X).map
      (Limits.pullback.lift
        (Limits.pullback.fst (Limits.pullback.snd a b) (Limits.pullback.fst b c) ≫
          Limits.pullback.fst a b)
        (Limits.pullback.snd (Limits.pullback.snd a b) (Limits.pullback.fst b c) ≫
          Limits.pullback.snd b c)
        (by simp [Limits.pullback.condition, Limits.pullback.condition_assoc])) :=
  (rfl)

/-- The wide pullback structure map is the base change of the original structure map. -/
@[simp]
lemma chosenPullback₃_p {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    (chosenPullback₃ f a b c).p = (Over.pullback f ⋙ Over.forget X).map
      ((Limits.pullback.fst (Limits.pullback.snd a b) (Limits.pullback.fst b c) ≫
        Limits.pullback.fst a b) ≫ a) :=
  (rfl)

/-- The first wide pullback projection is the base change of the original first projection. -/
@[simp]
lemma chosenPullback₃_p₁ {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    (chosenPullback₃ f a b c).p₁ = (Over.pullback f ⋙ Over.forget X).map
      (Limits.pullback.fst (Limits.pullback.snd a b) (Limits.pullback.fst b c) ≫
        Limits.pullback.fst a b) :=
  (rfl)

/-- The third wide pullback projection is the base change of the original third projection. -/
@[simp]
lemma chosenPullback₃_p₃ {T U V W : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    (chosenPullback₃ f a b c).p₃ = (Over.pullback f ⋙ Over.forget X).map
      (Limits.pullback.snd (Limits.pullback.snd a b) (Limits.pullback.fst b c) ≫
        Limits.pullback.snd b c) :=
  (rfl)

end

end CategoryTheory.Over
