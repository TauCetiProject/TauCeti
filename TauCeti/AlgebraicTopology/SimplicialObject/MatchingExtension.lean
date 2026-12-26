/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.MatchingLifts
import TauCeti.AlgebraicTopology.SimplicialObject.LatchingAgreement
import TauCeti.AlgebraicTopology.SimplicialObject.RelativeLatching
import TauCeti.AlgebraicTopology.SimplicialObject.ExtendByDegree

/-!
# Extending maps of simplicial spaces

The matching lifts of a simplicial space allow maps into it to be extended along
any monomorphism that is a weak homotopy equivalence at each level. This is the
extension step for a family of weakly contractible choices over simplices.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.modelCategoryQuillen

universe u

namespace CategoryTheory.SimplicialObject

variable {X Y Z : SimplicialObject SSet.{u}}

/-- A map into a simplicial space admitting matching lifts extends along every
levelwise weak homotopy equivalence that is a monomorphism. -/
public theorem HasMatchingLifts.exists_extension (hz : HasMatchingLifts Z)
    (f : X ⟶ Y) [Mono f] (h : ∀ a, IsWeakHomotopyEquivalence (f.app a)) (g : X ⟶ Z) :
    ∃ t : Y ⟶ Z, f ≫ t = g := by
  refine exists_extension_of_degreewise f g ?_ ?_
  · have := hz.kan
    have := h (op ⦋0⦌)
    have := SSet.kanComplex_of_isTerminal (terminalIsTerminal (C := SSet.{u}))
    have := hasLiftingProperty_of_weakHomotopyEquivalence
      (f.app (op ⦋0⦌)) (terminal.from (Z _⦋0⦌))
    have sq : CommSq (g.app (op ⦋0⦌)) (f.app (op ⦋0⦌))
        (terminal.from _) (terminal.from _) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro n a ha hn
    refine hz.extend_degree f g (a n le_rfl) (ha n le_rfl) ?_ ?_
      (isWeakHomotopyEquivalence_relativeLatching f h n)
    · intro i j
      have e := hn n n le_rfl le_rfl (SimplexCategory.δ j ≫ SimplexCategory.σ i)
      rw [op_comp, Y.map_comp, Z.map_comp, Category.assoc] at e
      exact e
    · intro k hk s t j l e
      rw [Category.assoc, Category.assoc, ← hn k n hk le_rfl s, ← hn k n hk le_rfl t]
      simp only [δ, ← Category.assoc, ← Functor.map_comp, ← op_comp, e]

end CategoryTheory.SimplicialObject
