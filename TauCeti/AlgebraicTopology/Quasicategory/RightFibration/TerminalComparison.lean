/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Maps preserving universal vertices of right and left fibrations

For a specified map over a common base, check terminality in the two total
spaces of right fibrations, or initiality in the total spaces of left fibrations.
Preservation of one such vertex gives a weak homotopy equivalence after every
base change. Use the fibre versions to specialize to vertices of the base.
No fibrancy is imposed on the base.

The argument applies the slice comparison of J. Lurie, *Higher Topos Theory*,
Proposition 4.4.4.5, to the source and target of the map, and its dual in the
left fibration case.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Simplicial Opposite

universe u

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

private lemma compare_projections {A B D K : SSet.{u}} (hf : f ≫ q = p)
    (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ S) (g : A ⟶ B) (k : B ⟶ D)
    (hg : g ≫ b = a ≫ f) (hk : k ≫ d = b ≫ q)
    (ha : (monomorphisms SSet.{u}).rlp a) (hb : (monomorphisms SSet.{u}).rlp b)
    (h₁ : (monomorphisms SSet.{u}).rlp k) (h₂ : (monomorphisms SSet.{u}).rlp (g ≫ k))
    (u : K ⟶ S) : IsWeakHomotopyEquivalence ((Over.pullback u).map
      (Over.homMk f hf : Over.mk p ⟶ Over.mk q)).left := by
  exact isWeakHomotopyEquivalence_overPullbackMap_of_rlp_monomorphisms
    (Over.homMk f hf : Over.mk p ⟶ Over.mk q)
    (Over.homMk a rfl : Over.mk (a ≫ p) ⟶ Over.mk p)
    (Over.homMk b rfl : Over.mk (b ≫ q) ⟶ Over.mk q)
    (Over.homMk g (by
      dsimp only [CategoryTheory.Over.mk_hom]
      rw [← Category.assoc, hg, Category.assoc, hf]))
    (Over.homMk k hk : Over.mk (b ≫ q) ⟶ Over.mk d)
    (Over.OverMorphism.ext (by simpa only [Over.comp_left, Over.homMk_left] using hg))
    ha hb h₁ h₂ u

/-- A map of right fibrations preserving a terminal vertex is a weak homotopy
equivalence after arbitrary base change. -/
theorem RightFibration.isWeakHomotopyEquivalence_overPullbackMap_of_isTerminalVertex
    {K : SSet.{u}}
    [RightFibration p] [RightFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsTerminalVertex x) (hy : Y.IsTerminalVertex (f.app _ x)) (u : K ⟶ S) :
    IsWeakHomotopyEquivalence ((Over.pullback u).map
      (Over.homMk f hf : Over.mk p ⟶ Over.mk q)).left := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp]
  let g := slice.map _ _ h
  have h' : 𝟙 Δ[0] ≫ yonedaEquiv.symm (f.app _ x) ≫ q = yonedaEquiv.symm (p.app _ x) :=
    (Category.id_comp _).trans (yonedaEquiv_symm_comp_of_triangle hf x)
  let k := slice.map _ _ h'
  have hg := slice.map_π _ _ h
  have hk := slice.map_π _ _ h'
  refine compare_projections hf _ _ _ g k hg hk
    ((isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx)
    ((isTerminalVertex_iff_rlp_monomorphisms_π _).1 hy)
    (slice.rlp_map_of_rightFibration q _ h') ?_ u
  simp only [g, k, slice.map_comp, Category.id_comp, hf]
  exact slice.rlp_map_of_rightFibration p _ _

/-- A map of right fibrations preserving a terminal vertex induces a weak
homotopy equivalence on every fibre. -/
theorem RightFibration.isWeakHomotopyEquivalence_fiber_map_of_isTerminalVertex
    [RightFibration p] [RightFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsTerminalVertex x) (hy : Y.IsTerminalVertex (f.app _ x)) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) :=
  (isWeakHomotopyEquivalence_fiber_map_iff_overPullbackMap hf s).2
    (RightFibration.isWeakHomotopyEquivalence_overPullbackMap_of_isTerminalVertex hf hx hy _)

/-- A map of left fibrations preserving an initial vertex is a weak homotopy
equivalence after arbitrary base change. -/
theorem LeftFibration.isWeakHomotopyEquivalence_overPullbackMap_of_isInitialVertex
    {K : SSet.{u}}
    [LeftFibration p] [LeftFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (hy : Y.IsInitialVertex (f.app _ x)) (u : K ⟶ S) :
    IsWeakHomotopyEquivalence ((Over.pullback u).map
      (Over.homMk f hf : Over.mk p ⟶ Over.mk q)).left := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp]
  let g := coslice.map _ _ h
  have h' : 𝟙 Δ[0] ≫ yonedaEquiv.symm (f.app _ x) ≫ q = yonedaEquiv.symm (p.app _ x) :=
    (Category.id_comp _).trans (yonedaEquiv_symm_comp_of_triangle hf x)
  let k := coslice.map _ _ h'
  have hg := coslice.map_π _ _ h
  have hk := coslice.map_π _ _ h'
  refine compare_projections hf _ _ _ g k hg hk
    ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
    ((isInitialVertex_iff_rlp_monomorphisms_π _).1 hy)
    (coslice.rlp_map_of_leftFibration q _ h') ?_ u
  simp only [g, k, coslice.map_comp, Category.id_comp, hf]
  exact coslice.rlp_map_of_leftFibration p _ _

/-- A map of left fibrations preserving an initial vertex induces a weak
homotopy equivalence on every fibre. -/
theorem LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_isInitialVertex
    [LeftFibration p] [LeftFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (hy : Y.IsInitialVertex (f.app _ x)) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) :=
  (isWeakHomotopyEquivalence_fiber_map_iff_overPullbackMap hf s).2
    (LeftFibration.isWeakHomotopyEquivalence_overPullbackMap_of_isInitialVertex hf hx hy _)

end SSet
