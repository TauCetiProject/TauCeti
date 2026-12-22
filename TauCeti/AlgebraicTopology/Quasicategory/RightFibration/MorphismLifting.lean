/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice

/-!
# Lifting morphisms of homotopy categories along right and left fibrations

Let `q : D ⟶ C` be a right fibration of simplicial sets, and let `h(q)` be the functor
`SSet.mapHomotopyCategory q` between the homotopy categories.

* Every morphism `W ⟶ h(q) T` is the image of a morphism into `T`, up to an isomorphism of its
  source: the functor from objects over `T` to objects over `h(q) T` is essentially surjective
  (`SSet.RightFibration.essSurj_overPost_mapHomotopyCategory`).
* Suppose that `C` is a quasicategory, and let `e` be a vertex of `D` whose image is a terminal
  vertex of `C`. For two objects over the class of `e`, the morphisms between their images are the
  images of unique morphisms over `e`: the functor `Over.forget e ⋙ h(q)` is fully faithful
  (`SSet.RightFibration.full_overForget_comp_mapHomotopyCategory`,
  `SSet.RightFibration.faithful_overForget_comp_mapHomotopyCategory`). Indeed, the composite
  `D_{/e} ⟶ C_{/q(e)} ⟶ C` is a trivial fibration, and a morphism over `e` in the homotopy category
  of `D` lifts to an edge of `D_{/e}`.

The dual statements hold for left fibrations and initial vertices, with objects under `e`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.1.2.5 and Section 1.2.12.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C D : SSet.{u}} (q : D ⟶ C) [Quasicategory C]

/-- Every vertex is the value of a map out of a point. -/
private lemma exists_app_eq (e : D _⦋0⦌) :
    ∃ (p : Δ[0] ⟶ D) (k : Δ[0] _⦋0⦌), p.app _ k = e :=
  ⟨const e, yonedaEquiv (𝟙 _), by simp⟩

omit [Quasicategory C] in
/-- The functor of homotopy categories induced by a composite, on morphisms. -/
private lemma mapHomotopyCategory_comp_map {B : SSet.{u}} [Quasicategory B] (r : B ⟶ D)
    {x y : B _⦋0⦌} (φ : mk x ⟶ mk y) : (mapHomotopyCategory (r ≫ q)).map φ =
      (mapHomotopyCategory q).map ((mapHomotopyCategory r).map φ) := by
  obtain ⟨η, rfl⟩ := homMk_surjective φ
  -- Both sides are the class of the image of `η`.
  rfl

namespace RightFibration

variable [RightFibration q]

omit [Quasicategory C] in
/-- A morphism of the homotopy category with target `h(q) T` is the image of a morphism with
target `T`. -/
private lemma exists_map_eq {a b : C.HomotopyCategory} (f : a ⟶ b) :
    ∀ (T : D.HomotopyCategory) (hT : (mapHomotopyCategory q).obj T = b),
      ∃ (W : D.HomotopyCategory) (hW : (mapHomotopyCategory q).obj W = a) (g : W ⟶ T),
        (mapHomotopyCategory q).map g = eqToHom hW ≫ f ≫ eqToHom hT.symm := by
  induction f using HomotopyCategory.hom_rec with
  | @homMk x y e =>
    intro T hT
    induction T with | mk t
    obtain rfl : q.app _ t = y := HomotopyCategory.objEquiv.symm.injective hT
    obtain ⟨w, e', -, he'⟩ := CartesianFibration.exists_isCartesian_lift (p := q) e
    obtain rfl : q.app _ w = x := by rw [← (e'.map q).src_eq, he', e.src_eq]
    obtain rfl : e'.map q = e := Edge.ext he'
    -- Both `eqToHom`s are identities, their sources and targets being equal by definition.
    exact ⟨.mk w, rfl, homMk e', ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | comp f g hf hg =>
    intro T hT
    obtain ⟨V, rfl, g', hg'⟩ := hg T hT
    obtain ⟨W, rfl, f', hf'⟩ := hf V rfl
    exact ⟨W, rfl, f' ≫ g', by simp [hf', hg']⟩

omit [Quasicategory C] in
/-- A right fibration lifts morphisms of homotopy categories with prescribed target, up to an
isomorphism of the source. -/
instance essSurj_overPost_mapHomotopyCategory (T : D.HomotopyCategory) :
    (Over.post (X := T) (mapHomotopyCategory q)).EssSurj where
  mem_essImage Y := by
    obtain ⟨W, hW, g, hg⟩ := exists_map_eq q Y.hom T rfl
    exact ⟨Over.mk g, ⟨Over.isoMk (eqToIso hW) (by simpa using hg.symm)⟩⟩

variable {q} {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

/-- For a right fibration `q` and a vertex `p` of its source with terminal image, the functor of
homotopy categories induced by the composite `D_{/p} ⟶ D ⟶ C` is an equivalence. -/
private lemma isEquivalence_mapHomotopyCategory_π_comp
    (h : C.IsTerminalVertex (q.app _ (p.app _ k))) :
    (mapHomotopyCategory (slice.π p ≫ q)).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : 𝟙 Δ[0] ≫ p ≫ q = yonedaEquiv.symm (q.app _ (p.app _ k)) := by
    rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, hk, Category.assoc]
  refine (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨slice p, slice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (slice.π p ≫ q)) ?_).isEquivalence_mapHomotopyCategory
  rw [← slice.map_π _ _ hp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (slice.rlp_map_of_rightFibration q p hp)
    ((isTerminalVertex_iff_rlp_monomorphisms_π _).1 h)

/-- An object over the class of `p k` in the homotopy category is given by the leg of a cone over
the diagram `p` on a point. -/
private lemma exists_eq_over_mk [Quasicategory D] (X : Over (HomotopyCategory.mk (p.app _ k))) :
    ∃ x : (slice p) _⦋0⦌, X = Over.mk (homMk (slice.leg x k)) := by
  obtain ⟨W, ⟨⟨⟩⟩, b⟩ := X
  induction W with | mk w
  obtain ⟨f, rfl⟩ := homMk_surjective (x := w) (y := p.app _ k) b
  obtain ⟨x, rfl, hx⟩ := slice.exists_leg_edge_eq_of_vertex f
  exact ⟨x, by rw [Edge.ext hx]; rfl⟩

/-- A morphism over the class of `p k` in the homotopy category is the image of a morphism of the
homotopy category of the slice over `p`. -/
private lemma exists_map_π_eq_left [Quasicategory D] {x x' : (slice p) _⦋0⦌}
    (a : Over.mk (homMk (slice.leg x k)) ⟶ Over.mk (homMk (slice.leg x' k))) :
    ∃ φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x',
      (mapHomotopyCategory (slice.π p)).map φ = a.left := by
  obtain ⟨α, hα⟩ := homMk_surjective (x := (slice.π p).app _ x) (y := (slice.π p).app _ x') a.left
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff α (slice.leg x' k) (slice.leg x k)).1
    ((congrArg (· ≫ _) hα).trans (Over.w a))
  obtain ⟨η, rfl⟩ := slice.exists_edge_map_π_eq_of_vertex α t
  exact ⟨homMk η, hα⟩

/-- Let `q` be a right fibration and `e` a vertex of its source with terminal image. Then `q`
lifts morphisms between the images of two objects over `e` to morphisms over `e`. -/
theorem full_overForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsTerminalVertex (q.app _ e)) :
    (Over.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Full where
  map_surjective {X Y} g := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := exists_eq_over_mk X
    obtain ⟨x', rfl⟩ := exists_eq_over_mk Y
    have := isEquivalence_mapHomotopyCategory_π_comp he
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory (slice.π p ≫ q)).map_surjective
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk x') g
    exact ⟨Over.homMk ((mapHomotopyCategory (slice.π p)).map φ)
      (slice.mapHomotopyCategory_map_comp_homMk_leg φ k),
      (mapHomotopyCategory_comp_map q _ φ).symm.trans hφ⟩

/-- Let `q` be a right fibration and `e` a vertex of its source with terminal image. Then two
morphisms over `e` with the same image under `q` are equal. -/
theorem faithful_overForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsTerminalVertex (q.app _ e)) :
    (Over.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Faithful where
  map_injective {X Y} a a' h := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := exists_eq_over_mk X
    obtain ⟨x', rfl⟩ := exists_eq_over_mk Y
    obtain ⟨φ, hφ⟩ := exists_map_π_eq_left a
    obtain ⟨φ', hφ'⟩ := exists_map_π_eq_left a'
    have := isEquivalence_mapHomotopyCategory_π_comp he
    have key : φ = φ' := (mapHomotopyCategory (slice.π p ≫ q)).map_injective <| by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map, hφ, hφ']
      exact h
    exact Over.OverMorphism.ext (by rw [← hφ, ← hφ', key])

end RightFibration

namespace LeftFibration

variable [LeftFibration q]

omit [Quasicategory C] in
/-- A morphism of the homotopy category with source `h(q) T` is the image of a morphism with
source `T`. -/
private lemma exists_map_eq {a b : C.HomotopyCategory} (f : a ⟶ b) :
    ∀ (T : D.HomotopyCategory) (hT : (mapHomotopyCategory q).obj T = a),
      ∃ (W : D.HomotopyCategory) (hW : (mapHomotopyCategory q).obj W = b) (g : T ⟶ W),
        (mapHomotopyCategory q).map g = eqToHom hT ≫ f ≫ eqToHom hW.symm := by
  induction f using HomotopyCategory.hom_rec with
  | @homMk x y e =>
    intro T hT
    induction T with | mk t
    obtain rfl : q.app _ t = x := HomotopyCategory.objEquiv.symm.injective hT
    obtain ⟨w, e', -, he'⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) e
    obtain rfl : q.app _ w = y := by rw [← (e'.map q).tgt_eq, he', e.tgt_eq]
    obtain rfl : e'.map q = e := Edge.ext he'
    -- Both `eqToHom`s are identities, their sources and targets being equal by definition.
    exact ⟨.mk w, rfl, homMk e', ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  | comp f g hf hg =>
    intro T hT
    obtain ⟨V, rfl, f', hf'⟩ := hf T hT
    obtain ⟨W, rfl, g', hg'⟩ := hg V rfl
    exact ⟨W, rfl, f' ≫ g', by simp [hf', hg']⟩

omit [Quasicategory C] in
/-- A left fibration lifts morphisms of homotopy categories with prescribed source, up to an
isomorphism of the target. -/
instance essSurj_underPost_mapHomotopyCategory (T : D.HomotopyCategory) :
    (Under.post (X := T) (mapHomotopyCategory q)).EssSurj where
  mem_essImage Y := by
    obtain ⟨W, hW, g, hg⟩ := exists_map_eq q Y.hom T rfl
    exact ⟨Under.mk g, ⟨Under.isoMk (eqToIso hW) (by simp [hg])⟩⟩

variable {q} {p : Δ[0] ⟶ D} {k : Δ[0] _⦋0⦌}

/-- For a left fibration `q` and a vertex `p` of its source with initial image, the functor of
homotopy categories induced by the composite `D_{p/} ⟶ D ⟶ C` is an equivalence. -/
private lemma isEquivalence_mapHomotopyCategory_π_comp
    (h : C.IsInitialVertex (q.app _ (p.app _ k))) :
    (mapHomotopyCategory (coslice.π p ≫ q)).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  have hk : yonedaEquiv.symm k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp : 𝟙 Δ[0] ≫ p ≫ q = yonedaEquiv.symm (q.app _ (p.app _ k)) := by
    rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, hk, Category.assoc]
  refine (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨coslice p, coslice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (coslice.π p ≫ q)) ?_).isEquivalence_mapHomotopyCategory
  rw [← coslice.map_π _ _ hp]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (coslice.rlp_map_of_leftFibration q p hp)
    ((isInitialVertex_iff_rlp_monomorphisms_π _).1 h)

/-- An object under the class of `p k` in the homotopy category is given by the leg of a cocone
under the diagram `p` on a point. -/
private lemma exists_eq_under_mk [Quasicategory D] (X : Under (HomotopyCategory.mk (p.app _ k))) :
    ∃ x : (coslice p) _⦋0⦌, X = Under.mk (homMk (coslice.leg x k)) := by
  obtain ⟨⟨⟨⟩⟩, W, b⟩ := X
  induction W with | mk w
  obtain ⟨f, rfl⟩ := homMk_surjective (x := p.app _ k) (y := w) b
  obtain ⟨x, rfl, hx⟩ := coslice.exists_leg_edge_eq_of_vertex f
  exact ⟨x, by rw [Edge.ext hx]; rfl⟩

/-- A morphism under the class of `p k` in the homotopy category is the image of a morphism of the
homotopy category of the coslice under `p`. -/
private lemma exists_map_π_eq_right [Quasicategory D] {x x' : (coslice p) _⦋0⦌}
    (a : Under.mk (homMk (coslice.leg x k)) ⟶ Under.mk (homMk (coslice.leg x' k))) :
    ∃ φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x',
      (mapHomotopyCategory (coslice.π p)).map φ = a.right := by
  obtain ⟨α, hα⟩ :=
    homMk_surjective (x := (coslice.π p).app _ x) (y := (coslice.π p).app _ x') a.right
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff (coslice.leg x k) α (coslice.leg x' k)).1
    ((congrArg (homMk _ ≫ ·) hα).trans (Under.w a))
  obtain ⟨η, rfl⟩ := coslice.exists_edge_map_π_eq_of_vertex α t
  exact ⟨homMk η, hα⟩

/-- Let `q` be a left fibration and `e` a vertex of its source with initial image. Then `q` lifts
morphisms between the images of two objects under `e` to morphisms under `e`. -/
theorem full_underForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsInitialVertex (q.app _ e)) :
    (Under.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Full where
  map_surjective {X Y} g := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := exists_eq_under_mk X
    obtain ⟨x', rfl⟩ := exists_eq_under_mk Y
    have := isEquivalence_mapHomotopyCategory_π_comp he
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory (coslice.π p ≫ q)).map_surjective
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk x') g
    exact ⟨Under.homMk ((mapHomotopyCategory (coslice.π p)).map φ)
      (coslice.homMk_leg_comp_mapHomotopyCategory_map φ k),
      (mapHomotopyCategory_comp_map q _ φ).symm.trans hφ⟩

/-- Let `q` be a left fibration and `e` a vertex of its source with initial image. Then two
morphisms under `e` with the same image under `q` are equal. -/
theorem faithful_underForget_comp_mapHomotopyCategory {e : D _⦋0⦌}
    (he : C.IsInitialVertex (q.app _ e)) :
    (Under.forget (HomotopyCategory.mk e) ⋙ mapHomotopyCategory q).Faithful where
  map_injective {X Y} a a' h := by
    have := quasicategory_of_innerFibration q
    obtain ⟨p, k, rfl⟩ := exists_app_eq e
    obtain ⟨x, rfl⟩ := exists_eq_under_mk X
    obtain ⟨x', rfl⟩ := exists_eq_under_mk Y
    obtain ⟨φ, hφ⟩ := exists_map_π_eq_right a
    obtain ⟨φ', hφ'⟩ := exists_map_π_eq_right a'
    have := isEquivalence_mapHomotopyCategory_π_comp he
    have key : φ = φ' := (mapHomotopyCategory (coslice.π p ≫ q)).map_injective <| by
      rw [mapHomotopyCategory_comp_map, mapHomotopyCategory_comp_map, hφ, hφ']
      exact h
    exact Under.UnderMorphism.ext (by rw [← hφ, ← hφ', key])

end LeftFibration

end SSet
