/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Homotopy equivalences over a base and their restrictions to fibres

An `SSet.IsHomotopyEquivalenceOver` has an inverse over the same base with both
inverse laws witnessed by homotopies constant over the base. Restricting them by
`SSet.Homotopy.fiberMap` gives equivalences on fibres without fibrancy assumptions.

The section criterion `SSet.isHomotopyEquivalenceOver_of_section`, transfer of fibrewise
weak equivalences along a section, and the pullback-hom criterion
`SSet.isHomotopyEquivalenceOver_of_rlp_pullbackObjObjπ` feed the fibrewise Whitehead
theorems for left and right fibrations in `RightFibration/Whitehead.lean`.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.2.3.6, (b) ⇒ (a). The restriction of a
  homotopy inverse to each fibre works even without the right fibration hypotheses.
* J. Lurie, *Kerodon*, 4.2.5.4.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite HomotopicalAlgebra

universe u

namespace SSet

variable {X Y S : SSet.{u}}

variable {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

/-- A simplicial homotopy equivalence over `S`. Both composites are homotopic to
identities by homotopies which are constant in the base. -/
structure IsHomotopyEquivalenceOver (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) : Prop where
  /-- The map lies over the base. -/
  w : f ≫ q = p
  /-- An inverse up to homotopies over the base exists. -/
  exists_inverse : ∃ (g : Y ⟶ X) (H : Homotopy (f ≫ g) (𝟙 X)) (K : Homotopy (g ≫ f) (𝟙 Y)),
    g ≫ p = q ∧ H.h ≫ p = fst X Δ[1] ≫ p ∧ K.h ≫ q = fst Y Δ[1] ≫ q

/-- A homotopy over the base restricts to the fibres. -/
noncomputable def Homotopy.fiberMap {g : X ⟶ Y} (H : Homotopy f g)
    (hf : f ≫ q = p) (hg : g ≫ q = p) (hH : H.h ≫ q = fst X Δ[1] ≫ p)
    (s : S _⦋0⦌) : Homotopy (fiber.map f hf s) (fiber.map g hg s) :=
  .mk' (fiber.lift ((fiber p s).ι ▷ Δ[1] ≫ H.h) q s
      (by rw [Category.assoc, hH, whiskerRight_fst_assoc, fiber.ι_comp, comp_const]))
    (by rw [← cancel_mono (fiber q s).ι]; simp)
    (by rw [← cancel_mono (fiber q s).ι]; simp)

/-- Including the restricted homotopy into the total space recovers the original homotopy
on the cylinder over the fibre. -/
@[reassoc (attr := simp)]
lemma Homotopy.fiberMap_h_ι {g : X ⟶ Y} (H : Homotopy f g)
    (hf : f ≫ q = p) (hg : g ≫ q = p) (hH : H.h ≫ q = fst X Δ[1] ≫ p)
    (s : S _⦋0⦌) :
    (H.fiberMap hf hg hH s).h ≫ (fiber q s).ι = (fiber p s).ι ▷ Δ[1] ≫ H.h := by
  rw [Homotopy.fiberMap, Homotopy.mk'_h, fiber.lift_ι]

/-- A simplicial homotopy equivalence over `S` induces a weak homotopy equivalence
on each fibre, even without any fibrancy assumptions. -/
theorem IsHomotopyEquivalenceOver.isWeakHomotopyEquivalence_fiber_map
    (h : IsHomotopyEquivalenceOver p q f) (s : S _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map f h.w s) := by
  obtain ⟨hf, g, H, K, hg, hH, hK⟩ := h
  refine IsWeakHomotopyEquivalence.of_homotopy (fiber.map f hf s)
    (g := fiber.map g hg s) ?_ ?_
  · rw [← fiber.map_comp, ← fiber.map_id]
    exact H.fiberMap _ _ hH s
  · rw [← fiber.map_comp, ← fiber.map_id]
    exact K.fiberMap _ _ hK s

/-- A map recovered from a section of one leg of a span of trivial fibrations
over `S` is a homotopy equivalence over `S`. -/
theorem isHomotopyEquivalenceOver_of_section {T : SSet.{u}} (i : X ⟶ T) (a : T ⟶ X)
    (b : T ⟶ Y) (hia : i ≫ a = 𝟙 X) (hib : i ≫ b = f) (w : b ≫ q = a ≫ p)
    (ha : (monomorphisms SSet.{u}).rlp a) (hb : (monomorphisms SSet.{u}).rlp b) :
    IsHomotopyEquivalenceOver p q f := by
  have := isSplitEpi_of_rlp_monomorphisms hb
  let j := section_ b
  have hj : j ≫ b = 𝟙 Y := IsSplitEpi.id b
  have hf : f ≫ q = p := by rw [← hib, Category.assoc, w, ← Category.assoc, hia, Category.id_comp]
  have hg : (j ≫ a) ≫ p = q := by rw [Category.assoc, ← w, ← Category.assoc, hj, Category.id_comp]
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp_monomorphisms hb (f ≫ j) i
    (by rw [Category.assoc, hj, Category.comp_id, hib])
  obtain ⟨K, hK⟩ := exists_homotopy_of_rlp_monomorphisms ha ((j ≫ a) ≫ i) j
    (by rw [Category.assoc, hia, Category.comp_id])
  refine ⟨hf, j ≫ a, .mk' (H.h ≫ a) ?_ ?_, .mk' (K.h ≫ b) ?_ ?_, hg, ?_, ?_⟩
  · rw [H.h₀_assoc, Category.assoc]
  · rw [H.h₁_assoc, hia]
  · rw [K.h₀_assoc, Category.assoc, hib]
  · rw [K.h₁_assoc, hj]
  · rw [Homotopy.mk'_h, Category.assoc, ← w, reassoc_of% hH]
    simp [reassoc_of% hj, hf]
  · rw [Homotopy.mk'_h, Category.assoc, w, reassoc_of% hK]
    simp [reassoc_of% hia, ← Category.assoc, hg]

/-- For a common replacement whose first leg is trivial, weak equivalence on
the fibres of `f` passes to the other leg. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_retract_section {T : SSet.{u}} (i : X ⟶ T)
    (a : T ⟶ X) (b : T ⟶ Y) (hia : i ≫ a = 𝟙 X) (hib : i ≫ b = f)
    (w : b ≫ q = a ≫ p) (ha : (monomorphisms SSet.{u}).rlp a)
    (hf : f ≫ q = p) (s : S _⦋0⦌) (h : IsWeakHomotopyEquivalence (fiber.map f hf s)) :
    IsWeakHomotopyEquivalence (fiber.map b w s) := by
  have hi : i ≫ a ≫ p = p := by rw [← Category.assoc, hia, Category.id_comp]
  have hₐ : IsWeakHomotopyEquivalence (fiber.map a (q := a ≫ p) rfl s) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map a (q := a ≫ p) rfl s) ha)
  refine (isWeakHomotopyEquivalence_section_comp_iff
    (s := fiber.map a (q := a ≫ p) rfl s) _ (fiber.map i hi s) ?_).1 ?_
  · rw [← fiber.map_comp]
    simp [hia]
  · rw [← fiber.map_comp]
    simpa [hib] using h

/-- A map `f` over the base with the left lifting property against `p`, whose pullback-hom
against `q` is a trivial fibration, is a homotopy equivalence over the base. -/
theorem isHomotopyEquivalenceOver_of_rlp_pullbackObjObjπ
    (P : internalHom.PullbackObjObj f q) (hP : (monomorphisms SSet.{u}).rlp P.π)
    [HasLiftingProperty f p] (hf : f ≫ q = p) :
    IsHomotopyEquivalenceOver p q f := by
  have sq : CommSq (𝟙 X) f p q := ⟨by rw [hf, Category.id_comp]⟩
  obtain ⟨K, hK⟩ := exists_homotopy_of_rlp_pullbackObjObjπ P hP (sq.lift ≫ f) (𝟙 Y)
    (by rw [← Category.assoc, sq.fac_left, Category.id_comp, Category.comp_id])
    (by rw [Category.assoc, hf, sq.fac_right, Category.id_comp])
  exact ⟨hf, sq.lift, .mk' (fst X Δ[1]) (by rw [ι₀_fst, sq.fac_left]) (ι₁_fst _), K, sq.fac_right,
    by rw [Homotopy.mk'_h], by simpa [hf, sq.fac_right] using hK⟩

end SSet
