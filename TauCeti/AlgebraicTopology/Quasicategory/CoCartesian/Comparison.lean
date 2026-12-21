/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation

/-!
# Comparing coCartesian edges along composites and base changes

Two comparisons of coCartesian edges for a composite of maps of simplicial sets.

* `SSet.Edge.IsCoCartesian.map_of_comp`: for `p : X ⟶ Y` and an inner fibration `q : Y ⟶ Z` over
  a quasicategory, a `(p ≫ q)`-coCartesian edge `e` of `X` has a `q`-coCartesian image as soon as
  some `p`-coCartesian edge with the same source and the same image in `Z` does. The two edges
  differ by an equivalence of the fibre of `p ≫ q`.
* `SSet.Edge.isCoCartesian_iff_map_of_isPullback`: an edge of a base-changed coCartesian
  fibration is coCartesian exactly when its projection is coCartesian.
* `SSet.Edge.isCoCartesian_comp_iff_of_isPullback`: in a pullback square along a coCartesian
  fibration `p : X ⟶ S` over a quasicategory, an edge of the base change whose image in `S'` is
  coCartesian is coCartesian over `S` exactly when its image in `X` is `p`-coCartesian.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X X' Y Z : SSet.{u}}

/-- **Comparison of coCartesian edges along a composite.** Let `q : Y ⟶ Z` be an inner fibration
over a quasicategory and let `e` be a `(p ≫ q)`-coCartesian edge of `X`. If some `p`-coCartesian
edge `f` with the same source as `e` and the same image in `Z` has a `q`-coCartesian image in `Y`,
then so does `e`: the two edges differ by an equivalence of the fibre of `p ≫ q`. -/
lemma Edge.IsCoCartesian.map_of_comp {p : X ⟶ Y} {q : Y ⟶ Z} [InnerFibration q] [Quasicategory Z]
    {x y z : X _⦋0⦌} {e : Edge x y} (he : e.IsCoCartesian (p ≫ q)) {f : Edge x z}
    (hf : f.IsCoCartesian p) (hfq : (f.map p).IsCoCartesian q)
    (hfe : (f.map (p ≫ q)).edge = (e.map (p ≫ q)).edge) : (e.map p).IsCoCartesian q := by
  let t := (p ≫ q).app _ y
  have hzt : (p ≫ q).app _ z = t := by
    rw [← (f.map (p ≫ q)).tgt_eq, hfe, (e.map (p ≫ q)).tgt_eq]
  let z' : (fiber (p ≫ q) t : SSet) _⦋0⦌ :=
    ⟨z, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simpa using hzt)⟩
  let y' : (fiber (p ≫ q) t : SSet) _⦋0⦌ :=
    ⟨y, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp [t])⟩
  -- The comparison edge is an equivalence in the fibre over `t`, so its image in `Y` is an
  -- equivalence and hence `q`-coCartesian.
  obtain ⟨a, ha, c, _⟩ := (hf.comp hfq).exists_isEquivalence (y := z') (y' := y') he hfe.symm
  exact hfq.of_compStruct (((ha.map _).map p).isCoCartesian q) (c.map p)

/-- In the base change of a coCartesian fibration over a quasicategory, an edge is coCartesian
exactly when its projection to the original total space is coCartesian. -/
lemma Edge.isCoCartesian_iff_map_of_isPullback {S S' : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b)
    [CoCartesianFibration p] [Quasicategory S] {x y : X' _⦋0⦌} (e : Edge x y) :
    e.IsCoCartesian p' ↔ (e.map t).IsCoCartesian p := by
  refine ⟨fun he ↦ ?_, fun h ↦ h.of_isPullback sq⟩
  have := CoCartesianFibration.of_isPullback sq
  obtain ⟨z, g, hg, hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p)
    ((e.map t).map p)
  have hgb : p.app _ g.edge = b.app _ (e.map p').edge := calc
    _ = ((e.map t).map p).edge := hge
    _ = (e.map (p' ≫ b)).edge := e.map_map_edge_of_comp_eq sq.w
    _ = _ := (e.map_map_edge_of_comp_eq rfl).symm
  -- Compare the given edge with the pullback of the chosen coCartesian lift.
  obtain ⟨w, f, hft, hfp'⟩ := Edge.exists_map_edge_eq_of_isPullback sq g (e.map p') hgb
  have hf : f.IsCoCartesian p' := (hg.of_edge_eq hft.symm).of_isPullback sq
  let v := p'.app _ y
  have hw : p'.app _ w = v := by rw [← (f.map p').tgt_eq, hfp', (e.map p').tgt_eq]
  let w' : (fiber p' v : SSet) _⦋0⦌ :=
    ⟨w, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simpa using hw)⟩
  let y' : (fiber p' v : SSet) _⦋0⦌ :=
    ⟨y, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp [v])⟩
  -- The comparison in the fibre maps to an equivalence in the original total space.
  obtain ⟨a, ha, c, _⟩ := hf.exists_isEquivalence (y := w') (y' := y') he hfp'.symm
  exact (hg.of_edge_eq hft.symm).of_compStruct
    (((ha.map _).map t).isCoCartesian p) (c.map t)

/-- **CoCartesian edges of a base change.** In a pullback square with sides `t : X' ⟶ X`,
`p' : X' ⟶ S'`, `p : X ⟶ S` and `b : S' ⟶ S`, where `p` is a coCartesian fibration over a
quasicategory, let `f` be an edge of `X'` whose image in `S'` is `b`-coCartesian. Then `f` is
`(p' ≫ b)`-coCartesian exactly when its image in `X` is `p`-coCartesian. -/
lemma Edge.isCoCartesian_comp_iff_of_isPullback {S S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b) [CoCartesianFibration p]
    [Quasicategory S] {x' y' : X' _⦋0⦌} (f : Edge x' y') (hf : (f.map p').IsCoCartesian b) :
    f.IsCoCartesian (p' ≫ b) ↔ (f.map t).IsCoCartesian p := by
  have := CoCartesianFibration.of_isPullback sq
  exact (isCoCartesian_comp_iff hf).trans (isCoCartesian_iff_map_of_isPullback sq f)

end SSet
