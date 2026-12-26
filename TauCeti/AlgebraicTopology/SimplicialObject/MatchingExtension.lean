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
any monomorphism that is a weak homotopy equivalence at each level. Relative
matching lifts give the same extension property over a fixed base.
-/

open CategoryTheory Limits Opposite Simplicial SSet

universe u

namespace CategoryTheory.SimplicialObject

variable {X Y Z W : SimplicialObject SSet.{u}}

/-- Relative matching lifts give extensions over the base along monomorphisms
which are weak homotopy equivalences in each degree. -/
public theorem HasRelativeMatchingLifts.exists_extension {p : Z ⟶ W}
    (hp : HasRelativeMatchingLifts p) (f : X ⟶ Y) [Mono f]
    (h : ∀ a, IsWeakHomotopyEquivalence (f.app a)) (g : X ⟶ Z) (w : Y ⟶ W)
    (e : g ≫ p = f ≫ w) : ∃ t : Y ⟶ Z, f ≫ t = g ∧ t ≫ p = w := by
  have := h (op ⦋0⦌)
  refine (exists_natTrans_of_degreewise (Y := Y) (Z := Z)
    (fun k a ↦ f.app (op ⦋k⦌) ≫ a = g.app (op ⦋k⦌) ∧ a ≫ p.app _ = w.app _)
    (hp.zero (f.app (op ⦋0⦌)) (g.app _) (w.app _) (NatTrans.congr_app e _)) ?_).imp ?_
  · intro n a ha hn
    refine hp.extend_degree f g w e (a n le_rfl) (ha n le_rfl).1 (ha n le_rfl).2
      ?_ ?_ (isWeakHomotopyEquivalence_relativeLatching f h n)
    · intro i j
      have e := hn n n le_rfl le_rfl (SimplexCategory.δ j ≫ SimplexCategory.σ i)
      rw [op_comp, Y.map_comp, Z.map_comp, Category.assoc] at e
      exact e
    · intro k hk s t j l e
      rw [Category.assoc, Category.assoc, ← hn k n hk le_rfl s, ← hn k n hk le_rfl t]
      simp only [δ, ← Category.assoc, ← Functor.map_comp, ← op_comp, e]
  · intro t ht
    exact ⟨hom_ext _ _ fun m ↦ (ht m.unop.len).1, hom_ext _ _ fun m ↦ (ht m.unop.len).2⟩

/-- A map into a simplicial space admitting matching lifts extends along every
levelwise weak homotopy equivalence that is a monomorphism. -/
public theorem HasMatchingLifts.exists_extension (hz : HasMatchingLifts Z)
    (f : X ⟶ Y) [Mono f] (h : ∀ a, IsWeakHomotopyEquivalence (f.app a)) (g : X ⟶ Z) :
    ∃ t : Y ⟶ Z, f ≫ t = g := by
  obtain ⟨t, ht, _⟩ := hz.toRelative.exists_extension f h g (terminal.from Y) (terminal.hom_ext _ _)
  exact ⟨t, ht⟩

end CategoryTheory.SimplicialObject
