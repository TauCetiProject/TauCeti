/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.RestrictFront
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# The nerve of an over category

For an object `b` of a category `B`, the forgetful functor `Over b ⥤ B` induces a map of simplicial
sets `CategoryTheory.nerve.overForget b : nerve (Over b) ⟶ nerve B`. For `B` with objects in
`Type u` and morphisms in `Type v`, the objects of `Over b` lie in `Type (max u v)`, so this map is
not a `nerveMap`, which asks for two categories in the same universes. It is defined on simplices
instead.

A string `b₀ ⟶ ⋯ ⟶ bₙ` of composable arrows of `B` and an index `j` give the string
`b₀ ⟶ ⋯ ⟶ b_j` of objects over `b_j`, with structure maps the arrows `b_i ⟶ b_j` of the original
string. This is `CategoryTheory.ComposableArrows.frontOver`. It lifts the front face of the string
to the nerve of `Over b_j`, and it is compatible with the arrows of the string and with the
simplicial operators.

In particular a string is a string over its last object, in a universal way, so `nerve B` is the
colimit of the nerves of the slices `Over b` over `b : B`
(`CategoryTheory.nerve.isColimitOverCocone`).

For a simplicial set `E` over `nerve B`, the pullbacks of `E` along the maps
`nerve (Over b) ⟶ nerve B` form a diagram `SSet.overPullback` of simplicial sets on `B`.

## Main declarations

* `CategoryTheory.nerve.overForget`: the map from the nerve of `Over b` to the nerve of `B`.
* `CategoryTheory.ComposableArrows.frontOver`: the front face of a string, as a string of objects
  over its last object.
* `CategoryTheory.ComposableArrows.frontOver_comp_map`: composing the structure maps with an arrow
  of the string gives a front face of a longer front face.
* `CategoryTheory.ComposableArrows.frontOver_whiskerLeft`: the front faces of a reindexed string.
* `CategoryTheory.ComposableArrows.frontOver_last_comp_forget`,
  `CategoryTheory.ComposableArrows.frontOver_last_comp_map`: a string is a string over its last
  object, and every string over `b` arises from it by the structure map of its last object.
* `CategoryTheory.nerve.overDiagram`, `CategoryTheory.nerve.overCocone`: the nerves of the slices
  of `B`, and the nerve of `B` as a cocone over them.
* `CategoryTheory.nerve.isColimitOverCocone`: this cocone is a colimit.
* `SSet.overPullback p`: for `p : E ⟶ nerve B`, the diagram `b ↦ E ×_{N(B)} N(B/b)`.
* `SSet.overPullback_map_pullbackMk`: its action on pairs of simplices.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe v u

namespace CategoryTheory

variable {B : Type u} [Category.{v} B]

/-- The map from the nerve of `Over b` to the nerve of `B` that the forgetful functor induces. The
two categories may have objects in different universes, so it is not a `nerveMap`. -/
def nerve.overForget (b : B) : nerve (Over b) ⟶ nerve B where
  app n := ↾fun s ↦ ((Over.forget b).mapComposableArrows _).obj s

@[simp]
lemma nerve.overForget_app (b : B) {n : SimplexCategoryᵒᵖ} (s : (nerve (Over b)).obj n) :
    dsimp% (nerve.overForget b).app n s = ((Over.forget b).mapComposableArrows _).obj s := (rfl)

/-- Composing the structure maps with a morphism of `B` does not change the underlying string. -/
@[reassoc (attr := simp)]
lemma nerveMap_overMap_comp_overForget {b b' : B} (f : b ⟶ b') :
    nerveMap (Over.map f) ≫ nerve.overForget b' = nerve.overForget b :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    congrArg (s ⋙ ·) (Over.mapForget_eq f)

namespace ComposableArrows

/-- The reindexing of a string along `g`, as a string of objects over the `j`-th object, when the
values of `g` are at most `j`. -/
private def toOverObj {k n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1)) (g : ⦋k⦌ ⟶ ⦋n⦌)
    (hg : ∀ i, g.toOrderHom i ≤ j) : ComposableArrows (Over (s.obj j)) k :=
  Functor.toOver (s.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) (s.obj j)
    (fun i ↦ s.map (homOfLE (hg i))) (fun _ ↦ (s.map_comp _ _).symm)

/-- Composing the structure maps of `toOverObj s i g` with the arrow from the `i`-th to the `j`-th
object gives `toOverObj s j g`. -/
private lemma toOverObj_comp_map {k n : ℕ} (s : ComposableArrows B n) {i j : Fin (n + 1)}
    (h : i ≤ j) (g : ⦋k⦌ ⟶ ⦋n⦌) (hg : ∀ l, g.toOrderHom l ≤ i) :
    toOverObj s i g hg ⋙ Over.map (s.map (homOfLE h)) =
      toOverObj s j g fun l ↦ (hg l).trans h := by
  have key {f f' : ∀ l, s.obj (g.toOrderHom l) ⟶ s.obj j} {w w'} (hf : ∀ l, f l = f' l) :
      Functor.toOver (s.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) (s.obj j) f w =
        Functor.toOver (s.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) (s.obj j) f' w' := by
    obtain rfl := funext hf
    rfl
  exact key (w := fun _ ↦ (Category.assoc _ _ _).symm.trans
    ((s.map_comp _ _).symm =≫ s.map (homOfLE h))) fun _ ↦ (s.map_comp _ _).symm

/-- Equal operators give equal reindexed strings of objects over the `j`-th object. -/
private lemma toOverObj_congr {k n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1))
    {g g' : ⦋k⦌ ⟶ ⦋n⦌} (h : g = g') (hg : ∀ i, g.toOrderHom i ≤ j) :
    toOverObj s j g hg = toOverObj s j g' (h ▸ hg) := by
  subst h
  rfl

/-- The front face `b₀ ⟶ ⋯ ⟶ b_j` of a string `b₀ ⟶ ⋯ ⟶ bₙ`, as a string of objects over `b_j`: the
structure map of `b_i` is the arrow `b_i ⟶ b_j` of the string. -/
-- The object map must reduce, so that the structure maps have their stated types.
@[expose]
def frontOver {n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1)) :
    ComposableArrows (Over (s.obj j)) j :=
  Functor.toOver (s.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.subinterval 0 j
      ((Nat.zero_add _).trans_le j.is_le))).toFunctor) (s.obj j)
    (fun i ↦ s.map (homOfLE (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt))))
    (fun _ ↦ (s.map_comp _ _).symm)

/-- Forgetting the structure maps of `s.frontOver j` gives the front face of `s`. -/
@[simp]
lemma frontOver_comp_forget {n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1)) :
    s.frontOver j ⋙ Over.forget (s.obj j) =
      s.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.subinterval 0 j
        ((Nat.zero_add _).trans_le j.is_le))).toFunctor :=
  Functor.toOver_comp_forget _ _ _ fun _ ↦ (s.map_comp _ _).symm

/-- The map to the nerve of `B` sends `s.frontOver j` to the front face of `s`. -/
@[simp]
lemma overForget_app_frontOver {n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1)) :
    dsimp% (nerve.overForget (s.obj j)).app (op ⦋j⦌) (s.frontOver j) =
      (nerve B).map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op s :=
  s.frontOver_comp_forget j

/-- The structure maps of `s.frontOver j` are the arrows of `s` to its `j`-th object. -/
@[simp]
lemma frontOver_obj_hom {n : ℕ} (s : ComposableArrows B n) (j : Fin (n + 1)) (i : Fin (j + 1)) :
    ((s.frontOver j).obj i).hom = s.map (homOfLE (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt))) :=
  (rfl)

/-- Composing the structure maps of the front face over the `i`-th object with the arrow from the
`i`-th to the `j`-th object gives a front face of the front face over the `j`-th object. -/
lemma frontOver_comp_map {n : ℕ} (s : ComposableArrows B n) {i j : Fin (n + 1)} (h : i ≤ j) :
    s.frontOver i ⋙ Over.map (s.map (homOfLE h)) =
      (s.frontOver j).whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.subinterval 0 i
        (by simpa using h))).toFunctor :=
  toOverObj_comp_map s h _ _

/-- Equal strings have equal front faces, up to the identification of their `j`-th objects. -/
lemma frontOver_comp_map_eqToHom {n : ℕ} {s t : ComposableArrows B n} (h : s = t)
    (j : Fin (n + 1)) :
    s.frontOver j ⋙ Over.map (eqToHom congr(($h).obj j)) = t.frontOver j := by
  subst h
  rw [eqToHom_refl, Over.mapId_eq]
  rfl

/-- The front face at `j` of the reindexing of a string along `f` is the reindexing of the front
face at `f j` along the restriction of `f` to front faces. -/
lemma frontOver_whiskerLeft {m n : ℕ} (s : ComposableArrows B n) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (j : Fin (m + 1)) :
    (s.whiskerLeft (SimplexCategory.toCat.map f).toFunctor).frontOver j =
      (s.frontOver (f.toOrderHom j)).whiskerLeft
        (SimplexCategory.toCat.map (f.restrictFront j)).toFunctor :=
  toOverObj_congr s _ (SimplexCategory.Hom.restrictFront_comp_subinterval f j).symm
    fun i ↦ f.toOrderHom.monotone (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt))

/-- The front face of a string at its last object is the string itself, with its arrows to the last
object as structure maps. -/
private lemma frontOver_last {n : ℕ} (s : ComposableArrows B n) :
    s.frontOver (Fin.last n) =
      Functor.toOver s (s.obj (Fin.last n)) (fun i ↦ s.map (homOfLE i.le_last))
        (fun _ ↦ (s.map_comp _ _).symm) :=
  -- The front face of full length is the identity operator. The remaining `rfl` is reindexing along
  -- the identity, which is composition with an identity functor.
  (toOverObj_congr s _ (TauCeti.SimplexCategory.subinterval_zero_eq_id _) fun i ↦ i.le_last).trans
    rfl

/-- The front face of a string at its last object is the string itself, as a string of objects over
its last object: forgetting the structure maps gives back the string. -/
-- High priority, as `frontOver_comp_forget` also applies, and leaves a reindexing of `s`.
@[simp high]
lemma frontOver_last_comp_forget {n : ℕ} (s : ComposableArrows B n) :
    s.frontOver (Fin.last n) ⋙ Over.forget (s.obj (Fin.last n)) = s := by
  rw [frontOver_last]
  exact Functor.toOver_comp_forget s _ _ fun _ ↦ (s.map_comp _ _).symm

/-- A string `t` of objects over `b` is determined by its underlying string and the structure map
`t_n ⟶ b` of its last object: composing the arrows to the last object with this structure map gives
the structure maps of `t`. -/
-- Tried before subterms, as `simp` would first rewrite the object `(t ⋙ Over.forget b).obj _` in
-- the types on the left side, which then no longer matches.
@[simp↓]
lemma frontOver_last_comp_map {n : ℕ} {b : B} (t : ComposableArrows (Over b) n) :
    frontOver (t ⋙ Over.forget b) (Fin.last n) ⋙ Over.map (t.obj (Fin.last n)).hom = t := by
  rw [frontOver_last]
  -- Both ends are functors given by the underlying string of `t` and a family of structure maps,
  -- by definition of `Over.map` and `Functor.toOver`; the two families agree since the arrows of
  -- `t` are arrows over `b`.
  calc
    _ = Functor.toOver (t ⋙ Over.forget b) b
        (fun i ↦ (t.map (homOfLE i.le_last)).left ≫ (t.obj (Fin.last n)).hom)
        (fun f ↦ by rw [Over.w, Over.w]; exact Over.w (t.map f)) := rfl
    _ = Functor.toOver (t ⋙ Over.forget b) b (fun i ↦ (t.obj i).hom)
        (fun f ↦ Over.w (t.map f)) := by simp only [Over.w]
    _ = t := rfl

end ComposableArrows

namespace nerve

variable (B)

/-- The diagram `b ↦ nerve (Over b)` of the nerves of the slices of a category `B`. A morphism `f`
acts by composition with `f` on the structure maps. -/
-- Exposed, like `overCocone`, so that strings of objects over `b` are simplices of its value there.
@[expose, simps! obj map]
def overDiagram : B ⥤ SSet.{max u v} :=
  Over.mapFunctor B ⋙ nerveFunctor.{v, max u v}

/-- The nerve of `B` as a cocone over the nerves of its slices, by the forgetful functors
`Over b ⥤ B`. -/
@[expose, simps]
def overCocone : Cocone (overDiagram B) where
  pt := nerve B
  ι.app b := nerve.overForget b
  ι.naturality _ _ f := (nerveMap_overMap_comp_overForget f).trans (Category.comp_id _).symm

/-- **The nerve of a category is the colimit of the nerves of its slices.** A string
`b₀ ⟶ ⋯ ⟶ bₙ` lifts to a string over its last object `bₙ`, and every lift of it to a string over an
object `b` is the image of that one under the structure map `bₙ ⟶ b`. -/
def isColimitOverCocone : IsColimit (overCocone B) :=
  evaluationJointlyReflectsColimits _ fun n ↦
    { desc t := ↾fun s ↦ t.ι.app (s.obj (Fin.last _)) (ComposableArrows.frontOver s (Fin.last _))
      -- In `fac` and `uniq`, the type of `h` spells out how `overDiagram B` and `overCocone B` act
      -- on strings: by definition, by composition with `Over.map` and with `Over.forget`.
      fac t b := by
        refine ConcreteCategory.hom_ext _ _ fun (s : ComposableArrows (Over b) _) ↦ ?_
        have h : t.ι.app b (ComposableArrows.frontOver (s ⋙ Over.forget b) (Fin.last _) ⋙
              Over.map (s.obj (Fin.last _)).hom) =
            t.ι.app _ (ComposableArrows.frontOver (s ⋙ Over.forget b) (Fin.last _)) :=
          ConcreteCategory.congr_hom (t.w (s.obj (Fin.last _)).hom) _
        rw [ComposableArrows.frontOver_last_comp_map] at h
        exact h.symm
      uniq t m hm := by
        refine ConcreteCategory.hom_ext _ _ fun (s : ComposableArrows B _) ↦ ?_
        have h : m (ComposableArrows.frontOver s (Fin.last _) ⋙ Over.forget _) =
            t.ι.app _ (ComposableArrows.frontOver s (Fin.last _)) :=
          ConcreteCategory.congr_hom (hm (s.obj (Fin.last _))) _
        rw [ComposableArrows.frontOver_last_comp_forget] at h
        exact h }

end nerve

end CategoryTheory

namespace SSet

open FunctorToTypes

variable {B : Type u} [Category.{v} B] {E : SSet.{max u v}} (p : E ⟶ nerve B)

/-- For a simplicial set `E` over the nerve of `B`, the diagram that sends an object `b` to the
pullback of `E` along the nerve of the forgetful functor `Over b ⥤ B`. A morphism `f` acts by
composition with `f` on the objects over `b`. -/
-- It is `implicit_reducible`, so that its values and the pullbacks agree as objects in the
-- composites with the projections of the pullbacks, also for `simp` and `reassoc`.
@[expose, implicit_reducible, simps obj]
noncomputable def overPullback : B ⥤ SSet.{max u v} where
  obj b := pullback p (nerve.overForget b)
  map f := pullback.map _ _ _ _ (𝟙 E) (nerveMap (Over.map f)) (𝟙 _) (by simp) (by simp)
  map_id b := by
    ext : 1 <;> simp [Over.mapId_eq]
  map_comp f g := by
    ext : 1 <;> simp [Over.mapComp_eq]

@[reassoc, simp]
lemma overPullback_map_fst {b b' : B} (f : b ⟶ b') :
    (overPullback p).map f ≫ pullback.fst p (nerve.overForget b') = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc, simp]
lemma overPullback_map_snd {b b' : B} (f : b ⟶ b') :
    (overPullback p).map f ≫ pullback.snd p (nerve.overForget b') =
      pullback.snd _ _ ≫ nerveMap (Over.map f) :=
  pullback.lift_snd _ _ _

/-- The action of the diagram `overPullback p` on pairs of simplices: it keeps the simplex of `E`
and composes the structure maps of the string with the morphism of `B`. -/
@[simp]
lemma overPullback_map_pullbackMk {b b' : B} (f : b ⟶ b') {n : SimplexCategoryᵒᵖ} (x : E.obj n)
    (y : (nerve (Over b)).obj n) (h : p.app n x = (nerve.overForget b).app n y) :
    (dsimp% ((overPullback p).map f).app n (pullbackMk x y h)) =
      pullbackMk (f := p) (g := nerve.overForget b') x ((nerveMap (Over.map f)).app n y) (h.trans
        congr(($(nerveMap_overMap_comp_overForget f)).app n y).symm) := by
  refine pullback_app_ext ?_ ?_
  · exact congr(($(overPullback_map_fst p f)).app n _).trans (by simp)
  · exact congr(($(overPullback_map_snd p f)).app n _).trans (by simp)

end SSet
