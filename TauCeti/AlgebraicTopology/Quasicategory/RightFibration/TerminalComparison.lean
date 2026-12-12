/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice

/-!
# Maps preserving universal vertices of right and left fibrations

A map between right fibrations that carries a terminal vertex to a terminal vertex
is a weak homotopy equivalence on each fibre. The dual statement for left
fibrations concerns initial vertices. No fibrancy is imposed on the base.

Compare the two slices over the slice of the base. Both comparison maps are
trivial fibrations, as are the two slice projections to the total spaces.
Two applications of two out of three on fibres give the result.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Simplicial Opposite

universe u

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

private lemma compare_fiber_map {A B T : SSet.{u}}
    (hf : f ≫ q = p) (a : A ⟶ X) (b : B ⟶ Y) (g : A ⟶ B) (k : B ⟶ T) (t : T ⟶ S)
    (hg : g ≫ b = a ≫ f) (hk : k ≫ t = b ≫ q) (ha : (monomorphisms SSet.{u}).rlp a)
    (hb : (monomorphisms SSet.{u}).rlp b) (h₁ : (monomorphisms SSet.{u}).rlp k)
    (h₂ : (monomorphisms SSet.{u}).rlp (g ≫ k)) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) := by
  have hw : g ≫ b ≫ q = a ≫ p := by rw [← Category.assoc, hg, Category.assoc, hf]
  have hw' : (g ≫ k) ≫ t = a ≫ p := by rw [Category.assoc, hk, hw]
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map k hk s) h₁)
  have : IsWeakHomotopyEquivalence (fiber.map g hw s ≫ fiber.map k hk s) := by
    rw [← fiber.map_comp]
    exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map (g ≫ k) hw' s) h₂)
  have := IsWeakHomotopyEquivalence.of_postcomp (fiber.map g hw s) (fiber.map k hk s)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map b (q' := q) rfl s) hb)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a (q' := p) rfl s) ha)
  have heq : fiber.map a (q' := p) rfl s ≫ fiber.map f hf s =
      fiber.map g hw s ≫ fiber.map b (q' := q) rfl s := by
    rw [← fiber.map_comp, ← fiber.map_comp]
    congr 1
    exact hg.symm
  have : IsWeakHomotopyEquivalence (fiber.map a (q' := p) rfl s ≫ fiber.map f hf s) := by
    rw [heq]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_precomp (fiber.map a (q' := p) rfl s) (fiber.map f hf s)

/-- A map of right fibrations preserving a terminal vertex induces a weak
homotopy equivalence on every fibre. -/
theorem RightFibration.isWeakHomotopyEquivalence_fiber_map_of_isTerminalVertex
    [RightFibration p] [RightFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsTerminalVertex x) (hy : Y.IsTerminalVertex (f.app _ x)) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp]
  have h' : 𝟙 Δ[0] ≫ yonedaEquiv.symm (f.app _ x) ≫ q = yonedaEquiv.symm (p.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp, ← hf]
    rfl
  refine compare_fiber_map hf _ _ (slice.map _ _ h) (slice.map _ _ h') _
    (slice.map_π _ _ _) (slice.map_π _ _ _)
    ((isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx)
    ((isTerminalVertex_iff_rlp_monomorphisms_π _).1 hy)
    (slice.rlp_map_of_rightFibration q _ _) ?_ s
  simp only [slice.map_comp, Category.id_comp, hf]
  exact slice.rlp_map_of_rightFibration p _ _

/-- A map of left fibrations preserving an initial vertex induces a weak
homotopy equivalence on every fibre. -/
theorem LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_isInitialVertex
    [LeftFibration p] [LeftFibration q] (hf : f ≫ q = p) {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (hy : Y.IsInitialVertex (f.app _ x)) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f hf s) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp]
  have h' : 𝟙 Δ[0] ≫ yonedaEquiv.symm (f.app _ x) ≫ q = yonedaEquiv.symm (p.app _ x) := by
    rw [Category.id_comp, yonedaEquiv_symm_comp, ← hf]
    rfl
  refine compare_fiber_map hf _ _ (coslice.map _ _ h) (coslice.map _ _ h') _
    (coslice.map_π _ _ _) (coslice.map_π _ _ _)
    ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)
    ((isInitialVertex_iff_rlp_monomorphisms_π _).1 hy)
    (coslice.rlp_map_of_leftFibration q _ _) ?_ s
  simp only [coslice.map_comp, Category.id_comp, hf]
  exact coslice.rlp_map_of_leftFibration p _ _

end SSet
