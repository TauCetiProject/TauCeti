/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Lifting edges and their classes along maps of simplicial sets

Let `p : X ⟶ S` be a map of simplicial sets. The class of an edge of `X` in the homotopy category
of `X` determines the class of its image under `p`, and conversely as far as the functor of homotopy
categories induced by `p` is full or faithful. Along an inner fibration to a quasicategory more is
true: an edge of `X` can be corrected within its homotopy class so that it lies strictly over any
edge of `S` homotopic to its image. This turns constructions up to homotopy into strict ones, for
instance when functors are extended along a monomorphism.

## Main results

* `SSet.HomotopyCategory.exists_homMk_map_eq`, `SSet.HomotopyCategory.homMk_eq_of_homMk_map_eq`:
  fullness and faithfulness on homotopy categories, for edges.
* `SSet.Edge.isEquivalence_iff_of_homMk_eq`: homotopic edges are equivalences together.
* `SSet.InnerFibration.exists_compStruct`: inner fibrations lift composites of edges over a given
  `2`-simplex.
* `SSet.InnerFibration.exists_map_eq_and_homMk_eq`: inner fibrations lift homotopies of edges.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and §2.3.1.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace HomotopyCategory

/-- Homotopic edges stay homotopic after their endpoints are transported along equalities. -/
lemma homMk_ofEq_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e e' : Edge x y}
    (h : homMk e = homMk e') (hx : x = x') (hy : y = y') :
    homMk (e.ofEq hx hy) = homMk (e'.ofEq hx hy) := by
  subst hx hy
  exact h

/-- A map of simplicial sets sends edges with the same class to edges with the same class. -/
lemma homMk_map_congr {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : homMk e = homMk e') : homMk (e.map f) = homMk (e'.map f) :=
  (mapHomotopyCategory_map_homMk f e).symm.trans
    ((congrArg (mapHomotopyCategory f).map h).trans (mapHomotopyCategory_map_homMk f e'))

/-- Edges whose images under `f` have the same class have the same class, if `f` is faithful on
homotopy categories. -/
lemma homMk_eq_of_homMk_map_eq {X Y : SSet.{u}} (f : X ⟶ Y) [(mapHomotopyCategory f).Faithful]
    {x y : X _⦋0⦌} {e e' : Edge x y} (h : homMk (e.map f) = homMk (e'.map f)) :
    homMk e = homMk e' :=
  (mapHomotopyCategory f).map_injective ((mapHomotopyCategory_map_homMk f e).trans
    (h.trans (mapHomotopyCategory_map_homMk f e').symm))

/-- If `f` is full on homotopy categories, then every edge between images of vertices under `f` has
the class of the image of an edge. -/
lemma exists_homMk_map_eq {X Y : SSet.{u}} [Quasicategory X] (f : X ⟶ Y)
    [(mapHomotopyCategory f).Full] {x y : X _⦋0⦌} (e : Edge (f.app _ x) (f.app _ y)) :
    ∃ d : Edge x y, homMk (d.map f) = homMk e := by
  obtain ⟨d, hd⟩ := (mapHomotopyCategory f).map_surjective (X := mk x) (Y := mk y) (homMk e)
  obtain ⟨d, rfl⟩ := homMk_surjective d
  exact ⟨d, (mapHomotopyCategory_map_homMk f d).symm.trans hd⟩

end HomotopyCategory

/-- Being an equivalence of a quasicategory depends only on the class of an edge in the homotopy
category. -/
lemma Edge.isEquivalence_iff_of_homMk_eq {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    {e e' : Edge x y} (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    e.IsEquivalence ↔ e'.IsEquivalence := by
  rw [isEquivalence_iff_isIso_homotopyCategoryHomMk, h,
    isEquivalence_iff_isIso_homotopyCategoryHomMk]

/-- **Composites over a given triangle.** Along an inner fibration `p : X ⟶ S`, two consecutive
edges `e` and `f` of `X` whose images are the two short edges of a `2`-simplex `τ` of `S` have a
composite exhibited by a `2`-simplex over `τ`. -/
lemma InnerFibration.exists_compStruct {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (τ : S _⦋2⦌) {x y z : X _⦋0⦌} (e : Edge x y) (f : Edge y z)
    (h₂ : S.δ 2 τ = p.app _ e.edge) (h₀ : S.δ 0 τ = p.app _ f.edge) :
    ∃ (g : Edge x z) (c : Edge.CompStruct e f g), p.app _ c.simplex = τ := by
  obtain ⟨σ₀, hσ₂, hσ₀⟩ := horn₂₁.isPushout.exists_desc (yonedaEquiv.symm e.edge)
    (yonedaEquiv.symm f.edge) (by simp)
  have sq : CommSq σ₀ Λ[2, 1].ι p (yonedaEquiv.symm τ) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [reassoc_of% hσ₂, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₂,
        yonedaEquiv_symm_comp]
    · rw [reassoc_of% hσ₀, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₀,
        yonedaEquiv_symm_comp]⟩
  have := mem_innerFibrations p _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  obtain ⟨s, hs⟩ := yonedaEquiv.symm.surjective sq.lift
  have hs₂ : X.δ 2 s = e.edge := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs, ← horn.ι_ι 1 2 (by decide), Category.assoc,
      sq.fac_left, hσ₂])
  have hs₀ : X.δ 0 s = f.edge := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs, ← horn.ι_ι 1 0 (by decide), Category.assoc,
      sq.fac_left, hσ₀])
  obtain ⟨x', y', z', e', f', g, c, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [c.d₂] at hs₂
  rw [c.d₀] at hs₀
  obtain rfl : x' = x := by rw [← e.src_eq, ← e'.src_eq, hs₂]
  obtain rfl : y' = y := by rw [← e.tgt_eq, ← e'.tgt_eq, hs₂]
  obtain rfl : z' = z := by rw [← f.tgt_eq, ← f'.tgt_eq, hs₀]
  obtain rfl : e' = e := Edge.ext hs₂
  obtain rfl : f' = f := Edge.ext hs₀
  exact ⟨g, c, yonedaEquiv.symm.injective (by rw [← yonedaEquiv_symm_comp, hs, sq.fac_right])⟩

/-- **Correcting a lift within its homotopy class.** Let `p` be an inner fibration to a
quasicategory and `e` an edge whose image under `p` is homotopic to an edge `e'` with the same
endpoints. Then `e` is homotopic to an edge `f` lying strictly over `e'`. -/
lemma InnerFibration.exists_map_eq_and_homMk_eq {X S : SSet.{u}} [Quasicategory S] (p : X ⟶ S)
    [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y) (e' : Edge (p.app _ x) (p.app _ y))
    (h : HomotopyCategory.homMk (e.map p) = HomotopyCategory.homMk e') :
    ∃ f : Edge x y, f.map p = e' ∧ HomotopyCategory.homMk f = HomotopyCategory.homMk e := by
  obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (e.map p) (.id _) e').1 (by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  obtain ⟨f, d, hd⟩ := InnerFibration.exists_compStruct p c.simplex e (.id y) (by simp)
    (by rw [c.d₀, ← Edge.map_id, Edge.map_edge])
  refine ⟨f, Edge.ext ?_, ?_⟩
  · rw [← c.d₁, ← hd, Edge.map_edge, ← d.d₁, δ_naturality_apply]
  · rw [← HomotopyCategory.homMk_comp_homMk d, HomotopyCategory.homMk_id, Category.comp_id]

end SSet
