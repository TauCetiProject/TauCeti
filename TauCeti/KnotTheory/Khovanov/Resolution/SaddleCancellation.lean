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

These are per-resolution identities needed for KhovanovHomology §7.7, maps of movies:
the birth-then-merge side of Jacobsson's movie move 9 and the time-reversed split-then-death side
agree with the identity after reindexing the surviving circles. Jacobsson, *An invariant of
link cobordisms from Khovanov homology*, §5 (movie move 9), p. 1245 and Figure 35 on p. 1247,
computes these Morse maps; §3.3.2 describes the elementary Morse maps.

The geometric birth disc and band must supply `e` and the condition that the born circle meets
the saddle. The cube compatibility, signs and chain-level assembly remain to be constructed
before these identities give the local comparison `F_L − εF_R = dH + Hd` required by §7.7.
This file supplies neither that chain homotopy nor the geometric movie relation.
-/

public section

open Finset PiTensorProduct DualNumber

namespace TauCeti.PDCode

variable {ι : Type*} {n : ℕ} (E : PDCode n)
  {s t : Fin n → Bool} {c : Fin n}
  (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
  (hs : #(E.circlesAt s c) = 2) (e : ι ⊕ Unit ≃ E.ResolvedCircle s)
  (hborn : e (.inr ()) = .inl ⟦E.crossing c 0⟧ ∨ e (.inr ()) = .inl ⟦E.crossing c 2⟧)

variable (R : Type*) [CommSemiring R]

/-- Giving the new circle the unit label and merging it reindexes the surviving factors. -/
theorem resolutionMergeMap_reindex_insertCircle
    (x : Khovanov.CircleTensor R ι) :
    E.resolutionMergeMap hst hc hs R
      (reindex R (fun _ ↦ R[ε]) e (Khovanov.insertCircle R false x)) =
        reindex R (fun _ ↦ R[ε]) (birthSaddleCircleEquiv E hst hc hs e hborn) x := by
  let := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  rw [resolutionMergeMap_def,
    ← fiberwiseMul_equiv_apply (birthSaddleCircleEquiv E hst hc hs e hborn) x]
  have hf : (fun x ↦ E.saddleResolvedCircleMap hst
      (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) (e (.inl x))) =
      ⇑(E.birthSaddleCircleEquiv hst hc hs e hborn) := by
    funext x
    rw [birthSaddleCircleEquiv_apply]
  simpa [Function.comp_def, hf] using
    Khovanov.reindex_fiberwiseMul_reindex_insertCircle e
      (E.saddleResolvedCircleMap hst
        (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs))
      (Equiv.refl _) x

/-- Splitting and applying the counit to the extra circle gives the inverse reindexing. -/
theorem deleteCircle_reindex_resolutionSplitMap
    (x : Khovanov.CircleTensor R (E.ResolvedCircle t)) :
    Khovanov.deleteCircle R true (reindex R (fun _ ↦ R[ε]) e.symm
      (E.resolutionSplitMap (fun j hj ↦ (hst j hj).symm) hc.symm hs R x)) =
        reindex R (fun _ ↦ R[ε]) (birthSaddleCircleEquiv E hst hc hs e hborn).symm x := by
  let := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  rw [resolutionSplitMap_def,
    ← Khovanov.fiberwiseSplit_equiv_apply
      (birthSaddleCircleEquiv E hst hc hs e hborn) x]
  have hf : (fun x ↦ E.saddleResolvedCircleMap hst
      (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) (e (.inl x))) =
      ⇑(E.birthSaddleCircleEquiv hst hc hs e hborn) := by
    funext x
    rw [birthSaddleCircleEquiv_apply]
  simpa [Function.comp_def, hf] using
    Khovanov.deleteCircle_reindex_fiberwiseSplit_reindex (Equiv.refl _)
      (E.saddleResolvedCircleMap hst
        (E.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) e x

end TauCeti.PDCode
