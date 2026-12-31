/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Weighted
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Comma
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Comma.StructuredArrow.Pullback

/-!
# The nerves of the costructured arrow categories of a functor

Let `p : E ⥤ B` be a functor. For an object `b` of `B`, a string of composable arrows of
`CostructuredArrow p b` is a string of `E` with a string of `Over b` over the same string of `B`. So
the nerve of `CostructuredArrow p b` is the pullback of `nerveMap p` along the map
`CategoryTheory.nerve.overForget b` from the nerve of `Over b` to the nerve of `B`. This is natural
in `b`: the diagram `b ↦ nerve (CostructuredArrow p b)` is isomorphic to the diagram
`SSet.overPullback (nerveMap p)`.

Under this isomorphism the comparison map `SSet.toWeightedNerve (nerveMap p)` becomes a map from the
nerve of `E` to the weighted nerve of the diagram `b ↦ nerve (CostructuredArrow p b)`. It sends a
string `x₀ ⟶ ⋯ ⟶ xₙ` to the simplex over `p x₀ ⟶ ⋯ ⟶ p xₙ` whose `j`-th member is the string
`(x₀, p x₀ ⟶ p x_j) ⟶ ⋯ ⟶ (x_j, 𝟙)` of `CostructuredArrow p (p x_j)`. On the fibres over `b` it is
the nerve of the functor `CategoryTheory.Functor.Fiber.toCostructuredArrow p b`, which sends `x` to
`(x, 𝟙)`.

For `E` with objects in `Type u` and `E` and `B` with morphisms in `Type v`, the objects of
`CostructuredArrow p b` lie in `Type (max u v)`. So the maps between its nerve and the nerves of `E`
and of the fibre are not of the form `nerveMap`, which asks for two categories in the same
universes. They are defined on simplices, and they are equal to the maps `nerveMap` when `Type u` is
`Type (max u v)`.

## Main definitions

* `CategoryTheory.ComposableArrows.frontCostructuredArrow`: the front face of a string of `E`, as a
  string of costructured arrows to the image of its last object.
* `CategoryTheory.Functor.nerveCostructuredArrowProj`: the map from the nerve of
  `CostructuredArrow p b` to the nerve of `E`.
* `CategoryTheory.Functor.nerveCostructuredArrowCocone`: the nerve of `E` as a cocone under the
  nerves of the categories `CostructuredArrow p b`.
* `CategoryTheory.Functor.nerveCostructuredArrowIso`: the isomorphism of the diagram
  `b ↦ nerve (CostructuredArrow p b)` with `SSet.overPullback (nerveMap p)`.
* `CategoryTheory.Functor.nerveToWeightedNerve`: the comparison map from the nerve of `E` to the
  weighted nerve of the diagram `b ↦ nerve (CostructuredArrow p b)`.
* `CategoryTheory.Functor.nerveFiberToCostructuredArrow`: the map from the nerve of the fibre over
  `b` to the nerve of `CostructuredArrow p b`.

## Main results

* `CategoryTheory.Functor.isPullback_nerveMap_toOver`: the nerve of `CostructuredArrow p b` is a
  pullback.
* `CategoryTheory.Functor.isColimitNerveCostructuredArrowCocone`: the nerve of `E` is the colimit of
  the nerves of the categories `CostructuredArrow p b` over the objects `b` of `B`.
* `CategoryTheory.Functor.toWeightedNerve_nerveMap_comp_weightedNerveMap_inv`: the map
  `nerveToWeightedNerve` is `SSet.toWeightedNerve (nerveMap p)` under the isomorphism of the
  diagrams.
* `Functor.nerveFiberIso_hom_comp_fiberMap_nerveToWeightedNerve_comp_weightedNerveFiberIso_hom`:
  the comparison map on the fibres.

## References

* J. Lurie, *Kerodon*, Notation 5.3.3.23 (tag 036R).
-/

public section

open CategoryTheory Limits Opposite Simplicial SSet

universe v v₁ v₂ u u₁ u₂ w

namespace CategoryTheory

namespace ComposableArrows

variable {E : Type u₁} {B : Type u₂} [Category.{v₁} E] [Category.{v₂} B]

/-- The front face `x₀ ⟶ ⋯ ⟶ x_j` of a string `x₀ ⟶ ⋯ ⟶ xₙ` of `E`, as a string of
`CostructuredArrow p (p.obj x_j)`: the structure map of `x_i` is the image under `p` of the arrow
`x_i ⟶ x_j` of the string. -/
-- The object map must reduce, so that the structure maps have their stated types.
@[expose]
def frontCostructuredArrow {n : ℕ} (s : ComposableArrows E n) (p : E ⥤ B) (j : Fin (n + 1)) :
    ComposableArrows (CostructuredArrow p (p.obj (s.obj j))) j :=
  s.frontOver j ⋙ CostructuredArrow.post (𝟭 E) p (s.obj j)

variable {n : ℕ} (s : ComposableArrows E n) (p : E ⥤ B) (j : Fin (n + 1))

/-- Forgetting the structure maps of `s.frontCostructuredArrow p j` gives the front face of `s`. -/
@[simp]
lemma frontCostructuredArrow_comp_proj :
    s.frontCostructuredArrow p j ⋙ CostructuredArrow.proj p _ =
      s.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.subinterval 0 j
        ((Nat.zero_add _).trans_le j.is_le))).toFunctor := by
  rw [frontCostructuredArrow, Functor.assoc]
  -- `CostructuredArrow.post` keeps the underlying objects and arrows, so its composite with the
  -- projection is by definition `Over.forget`.
  exact s.frontOver_comp_forget j

/-- The structure maps of `s.frontCostructuredArrow p j` are the images of the arrows of `s` to its
`j`-th object. -/
@[simp]
lemma frontCostructuredArrow_obj_hom (i : Fin (j + 1)) :
    ((s.frontCostructuredArrow p j).obj i).hom =
      p.map (s.map (homOfLE (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt)))) := (rfl)

/-- The last object of `s.frontCostructuredArrow p j` is the pair of `x_j` and the identity of
`p.obj x_j`. -/
lemma frontCostructuredArrow_obj_last :
    (s.frontCostructuredArrow p j).obj (Fin.last j) = CostructuredArrow.mk (𝟙 (p.obj (s.obj j))) :=
  congr(CostructuredArrow.mk (p.map $(s.map_id j))).trans congr(CostructuredArrow.mk $(p.map_id _))

/-- The functor to `Over (p.obj x_j)` sends `s.frontCostructuredArrow p j` to the front face of the
image of `s`, with its maps to the `j`-th object. -/
@[simp]
lemma frontCostructuredArrow_comp_toOver :
    s.frontCostructuredArrow p j ⋙ CostructuredArrow.toOver p _ =
      frontOver (s ⋙ p) j := (rfl)

/-- Composing the structure maps of the front face at `i` with the image of the arrow from the
`i`-th to the `j`-th object gives a front face of the front face at `j`. -/
lemma frontCostructuredArrow_comp_map {i j : Fin (n + 1)} (h : i ≤ j) :
    s.frontCostructuredArrow p i ⋙ CostructuredArrow.map (p.map (s.map (homOfLE h))) =
      (s.frontCostructuredArrow p j).whiskerLeft (SimplexCategory.toCat.map
        (SimplexCategory.subinterval 0 i (by simpa using h))).toFunctor := by
  -- `whiskerLeft` is by definition a composition of functors, so by `Functor.assoc` the right side
  -- of both goals is the reindexing of a composite with the front face of `s` at `j`.
  refine CostructuredArrow.functor_ext_of_comp_toOver ?_ ?_
  · rw [Functor.assoc, CostructuredArrow.map_comp_proj, frontCostructuredArrow_comp_proj]
    have hij : SimplexCategory.subinterval 0 i (by simpa using h) ≫
        SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le) =
          SimplexCategory.subinterval 0 i ((Nat.zero_add _).trans_le i.is_le) :=
      TauCeti.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ rfl
    refine .trans ?_ ((Functor.assoc _ _ _).trans
      congr(whiskerLeft $(s.frontCostructuredArrow_comp_proj p j) _)).symm
    -- Both sides are by definition values of the functor `nerve E` at `s`.
    exact congr((nerve E).map (Quiver.Hom.op $hij) s).symm
  · rw [Functor.assoc, CostructuredArrow.map_comp_toOver, ← Functor.assoc,
      frontCostructuredArrow_comp_toOver]
    refine .trans ?_ ((Functor.assoc _ _ _).trans
      congr(whiskerLeft $(s.frontCostructuredArrow_comp_toOver p j) _)).symm
    exact frontOver_comp_map (s ⋙ p) h

/-- Forgetting the structure maps of the front face of full dimension gives back the string. -/
-- High priority, as `frontCostructuredArrow_comp_proj` also applies and leaves a reindexing of `s`.
@[simp high]
lemma frontCostructuredArrow_last_comp_proj :
    s.frontCostructuredArrow p (Fin.last n) ⋙ CostructuredArrow.proj p _ = s := by
  rw [frontCostructuredArrow, Functor.assoc]
  -- As above, `CostructuredArrow.post` followed by the projection is by definition `Over.forget`.
  exact s.frontOver_last_comp_forget

/-- A string of costructured arrows is the front face of full dimension of its underlying string of
`E`, composed with the structure map of its last object. -/
-- Tried before subterms, for the same reason as `frontOver_last_comp_map`.
@[simp↓]
lemma frontCostructuredArrow_last_comp_map {b : B}
    (s : ComposableArrows (CostructuredArrow p b) n) :
    frontCostructuredArrow (s ⋙ CostructuredArrow.proj p b) p (Fin.last n) ⋙
      CostructuredArrow.map (s.obj (Fin.last n)).hom = s := by
  refine CostructuredArrow.functor_ext_of_comp_toOver ?_ ?_
  · rw [Functor.assoc, CostructuredArrow.map_comp_proj]
    exact frontCostructuredArrow_last_comp_proj _ p
  · rw [Functor.assoc, CostructuredArrow.map_comp_toOver, ← Functor.assoc,
      frontCostructuredArrow_comp_toOver]
    -- By definition `toOver p b` keeps the structure maps, and `toOver p b ⋙ Over.forget b` is
    -- `proj p b ⋙ p`.
    exact frontOver_last_comp_map (s ⋙ CostructuredArrow.toOver p b)

/-- The front face at `j` of the reindexing of a string along `f` is the reindexing of the front
face at `f j` along the restriction of `f` to front faces. -/
lemma frontCostructuredArrow_whiskerLeft {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    (s.whiskerLeft (SimplexCategory.toCat.map f).toFunctor).frontCostructuredArrow p j =
      (s.frontCostructuredArrow p (f.toOrderHom j)).whiskerLeft
        (SimplexCategory.toCat.map (f.restrictFront j)).toFunctor := by
  -- `whiskerLeft` is by definition a composition of functors, so by `Functor.assoc` the right side
  -- of both goals is the reindexing of a composite with the front face of `s` at `f j`.
  refine CostructuredArrow.functor_ext_of_comp_toOver ?_ ?_
  · rw [frontCostructuredArrow_comp_proj]
    refine .trans ?_ ((Functor.assoc _ _ _).trans
      congr(whiskerLeft $(s.frontCostructuredArrow_comp_proj p (f.toOrderHom j)) _)).symm
    -- Both sides are by definition values of the functor `nerve E` at `s`.
    exact congr((nerve E).map (Quiver.Hom.op
      $(SimplexCategory.Hom.restrictFront_comp_subinterval f j)) s).symm
  · rw [frontCostructuredArrow_comp_toOver]
    refine .trans ?_ ((Functor.assoc _ _ _).trans
      congr(whiskerLeft $(s.frontCostructuredArrow_comp_toOver p (f.toOrderHom j)) _)).symm
    exact frontOver_whiskerLeft (s ⋙ p) f j

end ComposableArrows

namespace Functor

section Maps

variable {E : Type u} {B : Type w} [Category.{v} E] [Category.{v} B] (p : E ⥤ B)

/-- The map from the nerve of `CostructuredArrow p b` to the nerve of `E` that the projection
induces. The two categories may have objects in different universes, so it is not a `nerveMap`; see
`CategoryTheory.Functor.nerveCostructuredArrowProj_eq_nerveMap`. -/
def nerveCostructuredArrowProj (b : B) : nerve (CostructuredArrow p b) ⟶ nerve E where
  app n := ↾fun s ↦ ((CostructuredArrow.proj p b).mapComposableArrows _).obj s

@[simp]
lemma nerveCostructuredArrowProj_app (b : B) {n : SimplexCategoryᵒᵖ}
    (s : (nerve (CostructuredArrow p b)).obj n) :
    dsimp% (p.nerveCostructuredArrowProj b).app n s =
      ((CostructuredArrow.proj p b).mapComposableArrows _).obj s := (rfl)

/-- When the universe of the objects of `E` contains that of the morphisms, the map
`nerveCostructuredArrowProj` is the nerve of the projection. -/
lemma nerveCostructuredArrowProj_eq_nerveMap {E : Type (max u v)} {B : Type w}
    [Category.{v} E] [Category.{v} B] (p : E ⥤ B) (b : B) :
    p.nerveCostructuredArrowProj b = nerveMap (CostructuredArrow.proj p b) := (rfl)

/-- Composing the structure maps with a morphism of `B` does not change the underlying string. -/
@[reassoc (attr := simp)]
lemma nerveMap_costructuredArrowMap_comp_nerveCostructuredArrowProj {b b' : B} (f : b ⟶ b') :
    nerveMap (CostructuredArrow.map (S := p) f) ≫ p.nerveCostructuredArrowProj b' =
      p.nerveCostructuredArrowProj b := (rfl)

/-- For a composite `q ⋙ p`, the projections to `E'` and `E` commute with the functor
`CostructuredArrow.pre q p b` and with `q`. -/
@[reassoc]
lemma nerveMap_pre_comp_nerveCostructuredArrowProj {E' : Type u} [Category.{v} E'] (q : E' ⥤ E)
    (b : B) :
    nerveMap (CostructuredArrow.pre q p b) ≫ p.nerveCostructuredArrowProj b =
      (q ⋙ p).nerveCostructuredArrowProj b ≫ nerveMap q := (rfl)

/-- The nerve of `E` as a cocone under the nerves of the categories `CostructuredArrow p b`. -/
-- Exposed so that the legs of the cocone have their stated types, between nerves.
@[expose, simps]
def nerveCostructuredArrowCocone : Cocone (CostructuredArrow.functor p ⋙ nerveFunctor) where
  pt := nerve E
  ι := { app := p.nerveCostructuredArrowProj }

/-- **The nerve of `E` is the colimit of the nerves of the categories `CostructuredArrow p b`**: a
string `x₀ ⟶ ⋯ ⟶ xₙ` of `E` with a structure map `p xₙ ⟶ b` comes from the string over `p xₙ`
whose last structure map is the identity. -/
noncomputable def isColimitNerveCostructuredArrowCocone :
    IsColimit p.nerveCostructuredArrowCocone :=
  evaluationJointlyReflectsColimits _ fun n ↦
    { desc t := ↾fun s ↦ t.ι.app _ (ComposableArrows.frontCostructuredArrow s p (Fin.last _))
      -- In `fac` and `uniq`, the type of `h` spells out how the diagram and the cocone act on
      -- strings: by definition, by composition with `CostructuredArrow.map` and `.proj`.
      fac t b := by
        refine ConcreteCategory.hom_ext _ _
          fun (s : ComposableArrows (CostructuredArrow p b) _) ↦ ?_
        have h : t.ι.app b (ComposableArrows.frontCostructuredArrow
              (s ⋙ CostructuredArrow.proj p b) p (Fin.last _) ⋙
                CostructuredArrow.map (s.obj (Fin.last _)).hom) =
            t.ι.app _ (ComposableArrows.frontCostructuredArrow
              (s ⋙ CostructuredArrow.proj p b) p (Fin.last _)) :=
          ConcreteCategory.congr_hom (t.w (s.obj (Fin.last _)).hom) _
        rw [ComposableArrows.frontCostructuredArrow_last_comp_map] at h
        exact h.symm
      uniq t m hm := by
        refine ConcreteCategory.hom_ext _ _ fun (s : ComposableArrows E _) ↦ ?_
        have h : m (ComposableArrows.frontCostructuredArrow s p (Fin.last _) ⋙
              CostructuredArrow.proj p _) =
            t.ι.app _ (ComposableArrows.frontCostructuredArrow s p (Fin.last _)) :=
          ConcreteCategory.congr_hom (hm (p.obj (s.obj (Fin.last _)))) _
        rw [ComposableArrows.frontCostructuredArrow_last_comp_proj] at h
        exact h }

/-- The map from the nerve of the fibre of `p` over `b` to the nerve of `CostructuredArrow p b` that
the functor `x ↦ (x, 𝟙)` induces. The two categories may have objects in different universes, so it
is not a `nerveMap`; see
`CategoryTheory.Functor.nerveFiberToCostructuredArrow_eq_nerveMap`. -/
def nerveFiberToCostructuredArrow (b : B) :
    nerve (p.Fiber b) ⟶ nerve (CostructuredArrow p b) where
  app n := ↾fun s ↦ ((Fiber.toCostructuredArrow p b).mapComposableArrows _).obj s

@[simp]
lemma nerveFiberToCostructuredArrow_app (b : B) {n : SimplexCategoryᵒᵖ}
    (s : (nerve (p.Fiber b)).obj n) :
    dsimp% (p.nerveFiberToCostructuredArrow b).app n s =
      ((Fiber.toCostructuredArrow p b).mapComposableArrows _).obj s := (rfl)

/-- When the universe of the objects of `E` contains that of the morphisms, the map
`nerveFiberToCostructuredArrow` is the nerve of `Fiber.toCostructuredArrow p b`. -/
lemma nerveFiberToCostructuredArrow_eq_nerveMap {E : Type (max u v)} {B : Type w}
    [Category.{v} E] [Category.{v} B] (p : E ⥤ B) (b : B) :
    p.nerveFiberToCostructuredArrow b = nerveMap (Fiber.toCostructuredArrow p b) := (rfl)

/-- The composite of `nerveFiberToCostructuredArrow` with the projection is the nerve of the
inclusion of the fibre. -/
@[reassoc (attr := simp)]
lemma nerveFiberToCostructuredArrow_comp_proj (b : B) :
    p.nerveFiberToCostructuredArrow b ≫ p.nerveCostructuredArrowProj b =
      nerveMap Fiber.fiberInclusion := by
  refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine (NatTrans.comp_app_apply _ _ _ _).trans ((p.nerveCostructuredArrowProj_app b _).trans ?_)
  rw [nerveFiberToCostructuredArrow_app]
  -- `Functor.mapComposableArrows` and `nerveMap` act on the string `s` by definition as the
  -- composition with a functor.
  exact (Functor.assoc _ _ _).trans congr(s ⋙ $(Fiber.toCostructuredArrow_comp_proj p b))

end Maps

variable {E B : Type u} [Category.{v} E] [Category.{v} B] (p : E ⥤ B)

/-- The nerve of `CostructuredArrow p b` is the pullback of the nerve of `E` along the map from the
nerve of `Over b` to the nerve of `B`: a string of composable arrows of `CostructuredArrow p b` is a
string of `E` with a string of `Over b` over the same string of `B`. -/
theorem isPullback_nerveMap_toOver (b : B) :
    IsPullback (p.nerveCostructuredArrowProj b) (nerveMap (CostructuredArrow.toOver p b))
      (nerveMap p) (nerve.overForget b) := by
  -- All maps except `nerve.overForget b` act on a string by definition as the composition with a
  -- functor, so the conditions on simplices are equations of functors.
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun s ↦
      (nerve.overForget_app b (s ⋙ CostructuredArrow.toOver p b)).symm
  · exact fun s t h ↦ CostructuredArrow.functor_ext_of_comp_toOver h.1 h.2
  · exact fun s t h ↦ s.exists_costructuredArrow_comp_proj_eq_and_comp_toOver_eq t
      (h.trans (nerve.overForget_app b t))

/-- The isomorphisms of the nerves of the costructured arrow categories with the pullbacks are
natural in the object of `B`. -/
private lemma isoPullback_hom_naturality {b b' : B} (f : b ⟶ b') :
    nerveMap (CostructuredArrow.map f) ≫ (p.isPullback_nerveMap_toOver b').isoPullback.hom =
      (p.isPullback_nerveMap_toOver b).isoPullback.hom ≫ (overPullback (nerveMap p)).map f := by
  refine pullback.hom_ext ?_ ?_
  · simp
  · simpa using congr(nerveMap $(CostructuredArrow.map_comp_toOver (p := p) f))

/-- The nerves of the categories `CostructuredArrow p b` are the pullbacks of the nerve of `E` along
the maps from the nerves of the categories `Over b` to the nerve of `B`, naturally in `b`. -/
noncomputable def nerveCostructuredArrowIso :
    CostructuredArrow.functor p ⋙ nerveFunctor ≅ overPullback (nerveMap p) :=
  NatIso.ofComponents (fun b ↦ (p.isPullback_nerveMap_toOver b).isoPullback)
    p.isoPullback_hom_naturality

/-- The first projection of the pullback corresponds to the map to the nerve of `E`. -/
@[reassoc (attr := simp)]
lemma nerveCostructuredArrowIso_hom_app_fst (b : B) :
    dsimp% p.nerveCostructuredArrowIso.hom.app b ≫ pullback.fst (nerveMap p) (nerve.overForget b) =
      p.nerveCostructuredArrowProj b :=
  (p.isPullback_nerveMap_toOver b).isoPullback_hom_fst

/-- The second projection of the pullback corresponds to the map to the nerve of `Over b`. -/
@[reassoc (attr := simp)]
lemma nerveCostructuredArrowIso_hom_app_snd (b : B) :
    dsimp% p.nerveCostructuredArrowIso.hom.app b ≫ pullback.snd (nerveMap p) (nerve.overForget b) =
      nerveMap (CostructuredArrow.toOver p b) :=
  (p.isPullback_nerveMap_toOver b).isoPullback_hom_snd

/-- The inverse isomorphism, followed by the map to the nerve of `E`, is the first projection. -/
@[simp]
lemma nerveCostructuredArrowIso_inv_app_proj (b : B) :
    dsimp% p.nerveCostructuredArrowIso.inv.app b ≫ p.nerveCostructuredArrowProj b =
      pullback.fst (nerveMap p) (nerve.overForget b) :=
  (p.isPullback_nerveMap_toOver b).isoPullback_inv_fst

/-- The reassociated form of `nerveCostructuredArrowIso_inv_app_proj`. -/
-- `reassoc` does not reassociate the left side, because the value of the diagram at `b` is the
-- nerve of `CostructuredArrow p b` only after unfolding `CostructuredArrow.functor`.
@[simp]
lemma nerveCostructuredArrowIso_inv_app_proj_assoc (b : B) {Z : SSet.{max u v}} (h : nerve E ⟶ Z) :
    dsimp% p.nerveCostructuredArrowIso.inv.app b ≫ p.nerveCostructuredArrowProj b ≫ h =
      pullback.fst (nerveMap p) (nerve.overForget b) ≫ h :=
  (p.isPullback_nerveMap_toOver b).isoPullback_inv_fst_assoc h

/-- The inverse isomorphism, followed by the map to the nerve of `Over b`, is the second
projection. -/
@[simp]
lemma nerveCostructuredArrowIso_inv_app_toOver (b : B) :
    dsimp% p.nerveCostructuredArrowIso.inv.app b ≫ nerveMap (CostructuredArrow.toOver p b) =
      pullback.snd (nerveMap p) (nerve.overForget b) :=
  (p.isPullback_nerveMap_toOver b).isoPullback_inv_snd

/-- The reassociated form of `nerveCostructuredArrowIso_inv_app_toOver`. It is not generated by
`reassoc` for the same reason as `nerveCostructuredArrowIso_inv_app_proj_assoc`. -/
@[simp]
lemma nerveCostructuredArrowIso_inv_app_toOver_assoc (b : B) {Z : SSet.{max u v}}
    (h : nerve (Over b) ⟶ Z) :
    dsimp% p.nerveCostructuredArrowIso.inv.app b ≫ nerveMap (CostructuredArrow.toOver p b) ≫ h =
      pullback.snd (nerveMap p) (nerve.overForget b) ≫ h :=
  (p.isPullback_nerveMap_toOver b).isoPullback_inv_snd_assoc h

/-- The comparison map from the nerve of `E` to the weighted nerve of the diagram
`b ↦ nerve (CostructuredArrow p b)`. It sends a string `x₀ ⟶ ⋯ ⟶ xₙ` to the simplex over
`p x₀ ⟶ ⋯ ⟶ p xₙ` whose `j`-th member is the string `(x₀, p x₀ ⟶ p x_j) ⟶ ⋯ ⟶ (x_j, 𝟙)` of
`CostructuredArrow p (p x_j)`. Under the isomorphism `nerveCostructuredArrowIso` it is the map
`SSet.toWeightedNerve (nerveMap p)`, by
`CategoryTheory.Functor.toWeightedNerve_nerveMap_comp_weightedNerveMap_inv`. -/
-- The string must reduce, so that the simplices of the family have their stated types.
@[expose]
def nerveToWeightedNerve :
    nerve E ⟶ (CostructuredArrow.functor p ⋙ nerveFunctor).weightedNerve where
  app _ := ↾fun s ↦
    { base := (p.mapComposableArrows _).obj s
      fib j := ComposableArrows.frontCostructuredArrow s p j
      map_app_fib h := ComposableArrows.frontCostructuredArrow_comp_map s p h }
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s ↦ by
    -- The two strings of `B` are equal by definition, so the transport is along an identity.
    refine weightedNerve.Simplex.ext (by exact rfl) fun j ↦ ?_
    exact congr(($((CostructuredArrow.functor p ⋙ nerveFunctor).map_id _)).app _ _).trans
      (ComposableArrows.frontCostructuredArrow_whiskerLeft s p f.unop j)

/-- The string of `B` under the image of `s` is the image of `s` under `p`. -/
@[simp]
lemma nerveToWeightedNerve_app_base {n : SimplexCategoryᵒᵖ} (s : (nerve E).obj n) :
    dsimp% (p.nerveToWeightedNerve.app n s).base = (p.mapComposableArrows _).obj s := (rfl)

/-- The `j`-th simplex in the family of the image of `s` is the front face `x₀ ⟶ ⋯ ⟶ x_j` of `s`
with the images under `p` of its maps to `x_j`. -/
@[simp]
lemma nerveToWeightedNerve_app_fib {n : SimplexCategoryᵒᵖ} (s : (nerve E).obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% (p.nerveToWeightedNerve.app n s).fib j =
      ComposableArrows.frontCostructuredArrow s p j := (rfl)

/-- The comparison map is a map over the nerve of `B`. -/
@[reassoc (attr := simp)]
lemma nerveToWeightedNerve_π :
    p.nerveToWeightedNerve ≫ weightedNerve.π _ = nerveMap p :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    weightedNerve.π_app (p.nerveToWeightedNerve.app _ s)

/-- The isomorphism `nerveCostructuredArrowIso` of diagrams carries the comparison map
`nerveToWeightedNerve` to `SSet.toWeightedNerve (nerveMap p)`. -/
@[reassoc (attr := simp)]
lemma nerveToWeightedNerve_comp_weightedNerveMap_hom :
    p.nerveToWeightedNerve ≫ weightedNerve.map p.nerveCostructuredArrowIso.hom =
      toWeightedNerve (nerveMap p) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h : (p.mapComposableArrows _).obj s = ((toWeightedNerve (nerveMap p)).app n s).base :=
    (toWeightedNerve_app_base (nerveMap p) s).symm
  let t := ComposableArrows.frontCostructuredArrow s p
  -- The `j`-th simplex of the image of `s` under the composite.
  have hfib (j) :
      ((p.nerveToWeightedNerve ≫ weightedNerve.map p.nerveCostructuredArrowIso.hom).app n s).fib j =
        (p.nerveCostructuredArrowIso.hom.app (p.obj (s.obj j))).app (op ⦋j⦌) (t j) :=
    (weightedNerve.map_app_fib p.nerveCostructuredArrowIso.hom (p.nerveToWeightedNerve.app n s)
      j).trans congr((p.nerveCostructuredArrowIso.hom.app (p.obj (s.obj j))).app (op ⦋j⦌)
        $(p.nerveToWeightedNerve_app_fib s j))
  -- Compare the two components of the `j`-th simplices, which are pairs of a string of `E` and a
  -- string of objects over the `j`-th object. The equations `h₁` and `h₂` of maps are applied to
  -- simplices as terms and not by `rw`, because the types depend on the `j`-th object of the
  -- string: it is `p.obj (s.obj j)` only after unfolding `weightedNerve.map` and
  -- `nerveToWeightedNerve`.
  refine weightedNerve.Simplex.ext h fun j ↦ FunctorToTypes.pullback_app_ext ?_ ?_
  · refine .trans ?_ (fst_toWeightedNerve_app_fib (nerveMap p) s j).symm
    have h₁ := overPullback_map_fst (nerveMap p) (eqToHom congr(($h).obj j))
    have h₂ := p.nerveCostructuredArrowIso_hom_app_fst (p.obj (s.obj j))
    rw [hfib]
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    refine congr(($h₁).app (op ⦋j⦌) _).trans ?_
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans congr(($h₂).app (op ⦋j⦌) (t j))
  · refine .trans ?_ (snd_toWeightedNerve_app_fib (nerveMap p) s j).symm
    refine .trans ?_ (ComposableArrows.frontOver_comp_map_eqToHom h j)
    have h₁ := overPullback_map_snd (nerveMap p) (eqToHom congr(($h).obj j))
    have h₂ := p.nerveCostructuredArrowIso_hom_app_snd (p.obj (s.obj j))
    rw [hfib]
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    refine congr(($h₁).app (op ⦋j⦌) _).trans ?_
    refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
    -- `nerveMap (Over.map _)` acts on a string by definition as the composition with `Over.map _`.
    refine congrArg (· ⋙ Over.map _) ?_
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans congr(($h₂).app (op ⦋j⦌) (t j))

/-- The comparison map `SSet.toWeightedNerve (nerveMap p)`, followed by the map of weighted nerves
that the inverse of `nerveCostructuredArrowIso` induces, is `nerveToWeightedNerve`. -/
@[reassoc (attr := simp)]
theorem toWeightedNerve_nerveMap_comp_weightedNerveMap_inv :
    toWeightedNerve (nerveMap p) ≫ weightedNerve.map p.nerveCostructuredArrowIso.inv =
      p.nerveToWeightedNerve := by
  rw [← nerveToWeightedNerve_comp_weightedNerveMap_hom, Category.assoc, ← weightedNerve.map_comp,
    Iso.hom_inv_id, weightedNerve.map_id, Category.comp_id]

/-- On the nerve of the fibre over `b`, the comparison map is the nerve of `x ↦ (x, 𝟙)` followed by
the inclusion of the value of the diagram at `b`. -/
@[reassoc (attr := simp)]
lemma nerveMap_fiberInclusion_comp_nerveToWeightedNerve (b : B) :
    nerveMap (Fiber.fiberInclusion : p.Fiber b ⥤ E) ≫ p.nerveToWeightedNerve =
      p.nerveFiberToCostructuredArrow b ≫
        weightedNerve.ι (CostructuredArrow.functor p ⋙ nerveFunctor) b := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h : (s ⋙ Fiber.fiberInclusion) ⋙ p = (Functor.const _).obj b :=
    (Functor.assoc _ _ _).trans congr(s ⋙ $(Fiber.fiberInclusion_comp_eq_const))
  refine weightedNerve.Simplex.ext h fun j ↦ ?_
  -- Both strings have the same objects of `E`. The structure map at `i` is on one side the image
  -- under `p` of an arrow of the fibre, and on the other side a transport along an equality.
  refine CostructuredArrow.functor_ext
    ((ComposableArrows.frontCostructuredArrow_comp_proj (s ⋙ Fiber.fiberInclusion) p j).trans
      congr(ComposableArrows.whiskerLeft (s ⋙ $((Fiber.toCostructuredArrow_comp_proj p b).symm))
        _)) fun i ↦ ?_
  let g : i.castLE j.isLt ⟶ j := homOfLE (Fin.le_def.2 (Nat.le_of_lt_succ i.isLt))
  have hg : ((s ⋙ Fiber.fiberInclusion) ⋙ p).map g ≫ eqToHom congr(($h).obj j) =
      eqToHom congr(($h).obj (i.castLE j.isLt)) := by
    rw [Functor.congr_hom h g]
    simp
  -- The structure map at `i` of the front face, after the transport to `b`.
  have hF : (((ComposableArrows.frontCostructuredArrow (s ⋙ Fiber.fiberInclusion) p j) ⋙
      CostructuredArrow.map (eqToHom congr(($h).obj j))).obj i).hom =
        ((s ⋙ Fiber.fiberInclusion) ⋙ p).map g ≫ eqToHom congr(($h).obj j) :=
    (CostructuredArrow.map_obj_hom _ _).trans
      congr($(ComposableArrows.frontCostructuredArrow_obj_hom (s ⋙ Fiber.fiberInclusion) p j i) ≫ _)
  -- The structure map at `i` of the image of `s` under `Fiber.toCostructuredArrow p b`.
  have hG : ((s ⋙ Fiber.toCostructuredArrow p b).obj (i.castLE j.isLt)).hom =
      eqToHom congr(($h).obj (i.castLE j.isLt)) :=
    Fiber.toCostructuredArrow_obj_hom p b _
  -- `hF` applies because `CostructuredArrow.functor p ⋙ nerveFunctor` sends an arrow `f` to
  -- `nerveMap (CostructuredArrow.map f)` by definition, which acts on a string by composition.
  -- `hG` applies because the `j`-th simplex of `weightedNerve.ι _ b` is by definition a front face.
  refine .trans ?_ (hF.trans hg).symm
  exact congr($(eqToHom_map p _) ≫ $hG).trans (eqToHom_trans _ _)

/-- On the fibres over `b`, the comparison map is the nerve of the functor
`Fiber.toCostructuredArrow p b`, under the isomorphisms of the fibre of `nerveMap p` with the nerve
of the fibre of `p` and of the fibre of the weighted nerve with the value of the diagram. -/
theorem nerveFiberIso_hom_comp_fiberMap_nerveToWeightedNerve_comp_weightedNerveFiberIso_hom
    (b : B) :
    (nerve.fiberIso p b).hom ≫
        fiber.map p.nerveToWeightedNerve p.nerveToWeightedNerve_π (nerveEquiv.symm b) ≫
          (weightedNerve.fiberIso (CostructuredArrow.functor p ⋙ nerveFunctor) b).hom =
      p.nerveFiberToCostructuredArrow b := by
  let Φ := CostructuredArrow.functor p ⋙ nerveFunctor
  have key : (nerve.fiberIso p b).hom ≫
      fiber.map p.nerveToWeightedNerve p.nerveToWeightedNerve_π (nerveEquiv.symm b) =
        p.nerveFiberToCostructuredArrow b ≫ (weightedNerve.fiberIso Φ b).inv := by
    refine (cancel_mono (fiber (weightedNerve.π Φ) (nerveEquiv.symm b)).ι).1 ?_
    -- The equations are composed as terms: `rw` does not identify the string `nerveEquiv.symm b`
    -- with a vertex of the nerve in the types of these maps.
    have h₁ := (nerve.fiberIso p b).hom ≫=
      fiber.map_ι p.nerveToWeightedNerve p.nerveToWeightedNerve_π (nerveEquiv.symm b)
    have h₂ := nerve.fiberIso_hom_ι p b =≫ p.nerveToWeightedNerve
    have h₃ := p.nerveFiberToCostructuredArrow b ≫= weightedNerve.fiberIso_inv_ι (Φ := Φ) b
    exact ((Category.assoc _ _ _).trans h₁).trans <| (Category.assoc _ _ _).symm.trans <|
      (h₂.trans (p.nerveMap_fiberInclusion_comp_nerveToWeightedNerve b)).trans <|
        h₃.symm.trans (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv _).1 key)

end Functor

end CategoryTheory
