/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Spans of trivial fibrations over a simplicial set

Two simplicial sets over a fixed base admit a common replacement if they are the
ends of a span of trivial Kan fibrations over the base. This is an equivalence
relation. Splitting one leg gives a map between the ends whose restriction to
each fibre is a weak homotopy equivalence.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {E S : SSet.{u}}

variable {F G : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {r : G ⟶ S}

/-- A common replacement of two maps to `S` by trivial fibrations over `S`. -/
def HasTrivialFibrationSpan (p : E ⟶ S) (q : F ⟶ S) : Prop :=
  ∃ (T : SSet.{u}) (f : T ⟶ E) (g : T ⟶ F), f ≫ p = g ≫ q ∧
    (monomorphisms SSet.{u}).rlp f ∧ (monomorphisms SSet.{u}).rlp g

/-- Unpack a common replacement into a commuting span and its two lifting properties. -/
theorem hasTrivialFibrationSpan_iff : HasTrivialFibrationSpan p q ↔
    ∃ (T : SSet.{u}) (f : T ⟶ E) (g : T ⟶ F), f ≫ p = g ≫ q ∧
      (monomorphisms SSet.{u}).rlp f ∧ (monomorphisms SSet.{u}).rlp g :=
  Iff.rfl

namespace HasTrivialFibrationSpan

/-- A trivial Kan fibration over the base yields a span with the identity as its other leg. -/
lemma of_rlp {f : E ⟶ F} (hf : (monomorphisms SSet.{u}).rlp f) (q : F ⟶ S) :
    HasTrivialFibrationSpan (f ≫ q) q :=
  ⟨E, 𝟙 _, f, Category.id_comp _, MorphismProperty.id_mem _ _, hf⟩

@[refl]
lemma refl (p : E ⟶ S) : HasTrivialFibrationSpan p p :=
  ⟨E, 𝟙 _, 𝟙 _, rfl, MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _⟩

@[symm]
lemma symm (h : HasTrivialFibrationSpan p q) : HasTrivialFibrationSpan q p := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  exact ⟨T, g, f, w.symm, hg, hf⟩

@[trans]
lemma trans (h : HasTrivialFibrationSpan p q) (h' : HasTrivialFibrationSpan q r) :
    HasTrivialFibrationSpan p r := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  obtain ⟨U, i, j, w', hi, hj⟩ := h'
  refine ⟨pullback g i, pullback.fst g i ≫ f, pullback.snd g i ≫ j, ?_, ?_, ?_⟩
  · rw [Category.assoc, w, pullback.condition_assoc, w', Category.assoc]
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback g i).flip hi) hf
  · exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback g i) hg) hj

/-- A common replacement induces an actual map over the base which is a weak
homotopy equivalence on each fibre. No fibrancy conditions are needed. -/
theorem exists_isWeakHomotopyEquivalence_fiber_map (h : HasTrivialFibrationSpan p q) :
    ∃ (k : E ⟶ F) (hk : k ≫ q = p), ∀ s : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map k hk s) := by
  obtain ⟨T, f, g, w, hf, hg⟩ := h
  have := isSplitEpi_of_rlp_monomorphisms hf
  have hσ : section_ f ≫ g ≫ q = p := by rw [← w, IsSplitEpi.id_assoc]
  refine ⟨section_ f ≫ g, by rw [Category.assoc, hσ], fun s ↦ ?_⟩
  have : IsWeakHomotopyEquivalence (fiber.map f w s) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map f w s) hf)
  rw [fiber.map_comp _ hσ g (q := p) (q' := g ≫ q) rfl]
  refine (isWeakHomotopyEquivalence_section_comp_iff (s := fiber.map f w s) _ _ ?_).2 ?_
  · rw [← fiber.map_comp]
    simp
  · exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback
        (fiber.isPullback_map g (q := g ≫ q) rfl s) hg)

end HasTrivialFibrationSpan

end SSet
