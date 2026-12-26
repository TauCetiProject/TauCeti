/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.PosetPolytope.Basic
import TauCeti.Combinatorics.PosetPolytope.Volume
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Linear extensions and comparability

The chain polytope of a finite partial order depends only on which pairs of elements are comparable
(`TauCeti.comp_mem_chainPolytope_iff`), and its volume is the number of linear extensions divided
by the factorial of the number of elements (`TauCeti.volume_chainPolytope`,
`TauCeti.volume_Icc_inter_setOf_monotone`). So the number of linear extensions depends only on the
comparability graph.

A linear extension of `P` is a monotone bijection `P ≃ Fin (card P)`, and comparability is the
symmetric relation `Relation.SymmGen (· ≤ ·)`.

## Main results

* `TauCeti.card_subtype_monotone_eq_of_symmGen_iff`: two finite partial orders with the same
  comparability graph have equally many linear extensions.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Section 4.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **The number of linear extensions is a comparability invariant**: two finite partial orders
with the same comparability graph, up to a bijection of their elements, have equally many linear
extensions. -/
theorem card_subtype_monotone_eq_of_symmGen_iff {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y) :
    Nat.card {e : P ≃ Fin (Fintype.card P) // Monotone e} =
      Nat.card {e : Q ≃ Fin (Fintype.card Q) // Monotone e} := by
  -- The two chain polytopes agree up to relabelling, so the two order polytopes have equal volume.
  have hvol : volume (orderPolytope P) = volume (orderPolytope Q) := by
    have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ)) volume volume :=
      volume_preserving_arrowCongr' σ.symm (.refl ℝ) (.id volume)
    rw [← volume_chainPolytope, ← volume_chainPolytope,
      ← hmp.measure_preimage_equiv (chainPolytope P), MeasurableEquiv.coe_arrowCongr'_symm_refl]
    exact congrArg volume (Set.ext fun g ↦ comp_mem_chainPolytope_iff σ hσ)
  have hcard := Fintype.card_congr σ
  rw [orderPolytope_eq_Icc_inter_setOf_monotone, orderPolytope_eq_Icc_inter_setOf_monotone,
    volume_Icc_inter_setOf_monotone, volume_Icc_inter_setOf_monotone,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), hcard,
    div_left_inj₀ (by positivity)] at hvol
  rw [hcard]
  exact_mod_cast hvol

end TauCeti
