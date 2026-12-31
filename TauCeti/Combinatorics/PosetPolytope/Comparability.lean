/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.PPartition.OrderPolynomial
public import TauCeti.Combinatorics.PosetPolytope.Basic
import TauCeti.Combinatorics.PosetPolytope.LatticePoints
import TauCeti.Combinatorics.PosetPolytope.Volume
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Comparability invariants of a finite poset

The chain polytope of a finite partial order depends only on which pairs of elements are comparable
(`TauCeti.comp_mem_chainPolytope_iff`), and so do its dilates
(`TauCeti.comp_mem_smul_chainPolytope_iff`). The same holds for the invariants that they compute:

* the volume is the number of linear extensions divided by the factorial of the number of elements
  (`TauCeti.volume_chainPolytope`, `TauCeti.volume_Icc_inter_setOf_monotone`), so the number of
  linear extensions depends only on the comparability graph;
* the dilate by `m` has as many lattice points as there are monotone maps to a chain with `m + 1`
  elements (`TauCeti.ncard_intCast_mem_smul_chainPolytope`), so the order polynomial depends only on
  the comparability graph, and with it the number of linear extensions with a given number of
  descents, for a natural labelling.

A linear extension of `P` is a monotone bijection `P ≃ Fin (card P)`, and comparability is the
symmetric relation `Relation.SymmGen (· ≤ ·)`.

## Main results

* `TauCeti.card_subtype_monotone_eq_of_symmGen_iff`: two finite partial orders with the same
  comparability graph have equally many linear extensions.
* `TauCeti.orderPolynomial_eq_of_symmGen_iff`, `TauCeti.natCard_orderHom_fin_eq_of_symmGen_iff`:
  they have the same order polynomial, and equally many monotone maps to each finite chain.
* `TauCeti.pPartitionEulerianPolynomial_eq_of_symmGen_iff`: for natural labellings, they have
  equally many linear extensions with each number of descents.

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

section OrderPolynomial

variable {P Q L L' : Type*} [PartialOrder P] [PartialOrder Q]

/-- **The order polynomial is a comparability invariant** (Stanley): two finite partial orders with
the same comparability graph, up to a bijection of their elements, have the same order polynomial,
for any monotone labellings. -/
theorem orderPolynomial_eq_of_symmGen_iff [Fintype P] [Fintype Q] [Preorder L] [Preorder L']
    {γ : P → L} {γ' : Q → L'} (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y)
    (hγ : Monotone γ) (hγ' : Monotone γ') : orderPolynomial γ = orderPolynomial γ' := by
  -- The values at `m + 1` count the lattice points of the dilates by `m` of the chain polytopes.
  refine Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ ((m + 1 : ℕ) : ℚ)) (Nat.cast_injective.comp (add_left_injective 1))
    fun m ↦ ?_
  rw [Set.mem_ofPred_eq, hγ.eval_natCast_orderPolynomial, hγ'.eval_natCast_orderPolynomial,
    ← ncard_intCast_mem_smul_chainPolytope, ← ncard_intCast_mem_smul_chainPolytope]
  refine congrArg _ <| Set.ncard_congr' <| (σ.arrowCongr (.refl ℤ)).subtypeEquiv fun h ↦ ?_
  simpa [Function.comp_def] using
    comp_mem_smul_chainPolytope_iff σ hσ (c := m) (g := fun y ↦ (h (σ.symm y) : ℝ))

/-- **The number of monotone maps to a chain is a comparability invariant** (Stanley): two finite
partial orders with the same comparability graph, up to a bijection of their elements, have equally
many monotone maps to a chain with `m` elements. -/
theorem natCard_orderHom_fin_eq_of_symmGen_iff [Finite P] (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y) (m : ℕ) :
    Nat.card (P →o Fin m) = Nat.card (Q →o Fin m) := by
  have := Finite.of_equiv P σ
  cases nonempty_fintype P
  cases nonempty_fintype Q
  have hP : Monotone fun _ : P ↦ 0 := monotone_const
  have hQ : Monotone fun _ : Q ↦ 0 := monotone_const
  rw [← Nat.cast_inj (R := ℚ), ← hP.eval_natCast_orderPolynomial, ← hQ.eval_natCast_orderPolynomial,
    orderPolynomial_eq_of_symmGen_iff σ hσ hP hQ]

/-- **The descent numbers of a poset are comparability invariants**: two finite partial orders with
the same comparability graph, up to a bijection of their elements, have the same `(P, γ)`-Eulerian
polynomial for any natural labellings, those that are monotone and injective. So they have equally
many linear extensions with each number of descents. -/
theorem pPartitionEulerianPolynomial_eq_of_symmGen_iff [Fintype P] [Fintype Q] [LinearOrder L]
    [LinearOrder L'] {γ : P → L} {γ' : Q → L'} (σ : P ≃ Q)
    (hσ : ∀ x y, Relation.SymmGen (· ≤ ·) (σ x) (σ y) ↔ Relation.SymmGen (· ≤ ·) x y)
    (hγ : Monotone γ) (hγ' : Monotone γ') (hinj : Function.Injective γ)
    (hinj' : Function.Injective γ') :
    pPartitionEulerianPolynomial γ = pPartitionEulerianPolynomial γ' :=
  pPartitionEulerianPolynomial_eq_of_orderPolynomial_eq hinj hinj'
    (orderPolynomial_eq_of_symmGen_iff σ hσ hγ hγ')

end OrderPolynomial

end TauCeti
