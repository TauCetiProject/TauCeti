/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Khovanov.DisjointUnion
public import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Birth and death cancellation at a PD saddle

Identify the circles before a merge with the old circles and one newly born
circle. If the new circle is one of the two that merge, the native saddle
correspondence restricts to a bijection on the old circles. A birth followed by
the merge reindexes by this bijection. Reversing the saddle and deleting the
extra circle reindexes by its inverse. The input equivalence can be composed
from the circle equivalence for adjoining a crossingless component and an
identification of that state with the merge source.

This is the finite state calculation for a cancelling pair of Morse events.
For its geometric context, see Bar-Natan, *Khovanov’s homology for tangles and
cobordisms*, §2.6, and Jacobsson, *An invariant of link cobordisms from Khovanov
homology*, §3.1.
-/

public section

open Finset PiTensorProduct DualNumber

namespace TauCeti.PDCode

variable {m n : ℕ} {D : PDCode m} (E : PDCode n) {r : Fin m → Bool}
  {s t : Fin n → Bool} {c : Fin n}
  (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
  (hs : #(E.circlesAt s c) = 2) (e : D.ResolvedCircle r ⊕ Unit ≃ E.ResolvedCircle s)
  (hborn : e (.inr ()) = .inl ⟦E.crossing c 0⟧ ∨ e (.inr ()) = .inl ⟦E.crossing c 2⟧)

/-- The surviving circles of a merge after a birth. Only the born circle is omitted from
the domain, and the remaining circles map by the native saddle correspondence. -/
noncomputable def birthSaddleCircleEquiv : D.ResolvedCircle r ≃ E.ResolvedCircle t := by
  let ht := E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  let f := E.saddleResolvedCircleMap hst ht
  let g : D.ResolvedCircle r → E.ResolvedCircle t := f ∘ e ∘ Sum.inl
  have hinj : Function.Injective g := by
    intro x y h
    rcases (E.saddleResolvedCircleMap_eq_iff hst ht _ _).1 h with hxy | ⟨hx, hy⟩
    · exact Sum.inl.inj (e.injective hxy)
    · have hxb : e (.inl x) ≠ e (.inr ()) := e.injective.ne Sum.inl_ne_inr
      have hyb : e (.inl y) ≠ e (.inr ()) := e.injective.ne Sum.inl_ne_inr
      rcases hborn with hb | hb
      · rw [hb] at hxb hyb
        exact Sum.inl.inj (e.injective ((hx.resolve_left hxb).trans (hy.resolve_left hyb).symm))
      · rw [hb] at hxb hyb
        exact Sum.inl.inj (e.injective ((hx.resolve_right hxb).trans (hy.resolve_right hyb).symm))
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit,
    E.card_resolvedCircle_source_eq_target_add_one hst ht hs] at hcard
  exact Equiv.ofBijective g ⟨hinj, (Fintype.bijective_iff_injective_and_card g).2
    ⟨hinj, Nat.add_right_cancel hcard⟩ |>.2⟩

/-- The surviving-circle equivalence applies the saddle to the old circle in the merge source. -/
theorem birthSaddleCircleEquiv_apply (x : D.ResolvedCircle r) :
    birthSaddleCircleEquiv (D := D) E hst hc hs e hborn x =
      E.saddleResolvedCircleMap hst
        (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) (e (.inl x)) := by
  unfold birthSaddleCircleEquiv
  rfl

variable (R : Type*) [CommSemiring R]

/-- Giving the new circle the unit label and merging it reindexes the surviving factors. -/
theorem resolutionMergeMap_insertCircle
    (x : Khovanov.CircleTensor R (D.ResolvedCircle r)) :
    E.resolutionMergeMap hst hc hs R
      (reindex R (fun _ ↦ R[ε]) e (Khovanov.insertCircle R false x)) =
        reindex R (fun _ ↦ R[ε]) (birthSaddleCircleEquiv (D := D) E hst hc hs e hborn) x := by
  rw [resolutionMergeMap_def,
    ← fiberwiseMul_equiv_apply (birthSaddleCircleEquiv (D := D) E hst hc hs e hborn) x]
  simpa [birthSaddleCircleEquiv, Function.comp_def] using
    Khovanov.reindex_fiberwiseMul_reindex_insertCircle e
      (E.saddleResolvedCircleMap hst
        (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs))
      (Equiv.refl _) x

/-- Splitting and applying the counit to the extra circle gives the inverse reindexing. -/
theorem deleteCircle_resolutionSplitMap
    (x : Khovanov.CircleTensor R (E.ResolvedCircle t)) :
    Khovanov.deleteCircle R true (reindex R (fun _ ↦ R[ε]) e.symm
      (E.resolutionSplitMap (fun j hj ↦ (hst j hj).symm) hc.symm hs R x)) =
        reindex R (fun _ ↦ R[ε]) (birthSaddleCircleEquiv (D := D) E hst hc hs e hborn).symm x := by
  rw [resolutionSplitMap_def,
    ← Khovanov.fiberwiseSplit_equiv_apply
      (birthSaddleCircleEquiv (D := D) E hst hc hs e hborn) x]
  simpa [birthSaddleCircleEquiv, Function.comp_def] using
    Khovanov.deleteCircle_reindex_fiberwiseSplit_reindex (Equiv.refl _)
      (E.saddleResolvedCircleMap hst
        (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) e x

end TauCeti.PDCode
