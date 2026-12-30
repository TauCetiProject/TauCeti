/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Specialization
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Degree
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum

/-!
# Monomial expansions of plethysms of degree four

The expansions, over `ℤ`, of three plethysms of degree four in the monomial symmetric functions:

* `p₂[h₂] = m_(4) + m_(2,2)` and `p₂[e₂] = m_(2,2)`, the Adams operation `ψ₂` doubling the parts of
  the partitions `(2)` and `(1,1)` in `h₂ = m_(2) + m_(1,1)` and `e₂ = m_(1,1)`;
* `h₂[h₂] = m_(4) + m_(3,1) + 2 m_(2,2) + 2 m_(2,1,1) + 3 m_(1,1,1,1)`, the coefficient of `m_γ`
  counting the pairs of pairs of letters, unordered and with repetition allowed, in which the letter
  `i` occurs `γᵢ` times in total. The coefficient `3` of `m_(1,1,1,1)` counts the pairings of four
  distinct letters, that is the three partitions of four points into two pairs, and the
  coefficient `2` of `m_(2,2)` counts `{{a, a}, {b, b}}` and `{{a, b}, {a, b}}`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

namespace TauCeti.Examples

open _root_.DirectSum TauCeti.SymmetricFunction TauCeti.PreLambdaStructure

/-- Doubling the parts of `(1,1)` gives `(2,2)`. -/
private theorem scale_two_ones_two :
    (Nat.Partition.ones 2).scale 2 = Nat.Partition.ofSums 4 {2, 2} rfl :=
  Nat.Partition.ext <| by
    rw [Nat.Partition.parts_scale two_ne_zero, Nat.Partition.ones_parts]
    decide

/-- `p₂[h₂] = m_(4) + m_(2,2)`. -/
theorem plethysm_hsymm_two_psum_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stablePsum ℤ two_ne_zero)) =
      of _ 4 (stableMsymm ℤ (.indiscrete 4) + stableMsymm ℤ (.ofSums 4 {2, 2} rfl)) := by
  have h4 : (Nat.Partition.indiscrete 2).scale 2 = Nat.Partition.indiscrete 4 :=
    Nat.Partition.ext <| by simp
  rw [plethysm_symmetricFunction_binomial_of_stablePsum,
    adams_of_stableHsymm_eq_sum_of_stableMsymm, Nat.Partition.univ_two,
    Finset.sum_pair (by simp [Nat.Partition.ext_iff]), h4, scale_two_ones_two, ← map_add]

/-- `p₂[e₂] = m_(2,2)`. -/
theorem plethysm_esymm_two_psum_two :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stablePsum ℤ two_ne_zero)) =
      of _ 4 (stableMsymm ℤ (.ofSums 4 {2, 2} rfl)) := by
  rw [plethysm_symmetricFunction_binomial_of_stablePsum, adams_of_stableEsymm,
    scale_two_ones_two]

/-- The monomial coordinate of `h₂[h₂]` at the partition of four with parts `w 0 ≥ w 1 ≥ ⋯` is the
number of unordered pairs of unordered pairs of letters, with repetition allowed, in which the
letter `i` occurs `w i` times in total. -/
private theorem stableMsymmBasis_repr_of_eq_plethysm {y : stableSymmetricSubmodule ℤ 4}
    (hy : of _ 4 y = plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
      (of _ 2 (stableHsymm ℤ 2))) {d : ℕ} (γ : Nat.Partition 4) (w : Fin d → ℕ)
    (hγ : γ.parts = List.ofFn w) (hw : (List.ofFn w).Pairwise (· ≥ ·)) :
    (stableMsymmBasis ℤ 4).repr y γ =
      Fintype.card {t : Sym (Sym (Fin d) 2) 2 //
        ∀ i, ((t : Multiset (Sym (Fin d) 2)).bind (↑)).count i = w i} := by
  have hd : γ.parts.card = d := by rw [hγ, Multiset.coe_card, List.length_ofFn]
  have hsort : γ.parts.sort (· ≥ ·) = List.ofFn w := by
    rw [hγ, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hw
  have h := monomialBasis_repr_plethysm_stableHsymm_of_stableHsymm 2 2 γ hd.le
  rw [← hy, monomialBasis_repr_apply, of_eq_same, Nat.card_eq_fintype_card] at h
  refine h.trans (congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun t => ?_)))
  simp [Finsupp.ext_iff, hsort]

/-- `h₂[h₂] = m_(4) + m_(3,1) + 2 m_(2,2) + 2 m_(2,1,1) + 3 m_(1,1,1,1)`. -/
theorem plethysm_hsymm_two_hsymm_two_eq_msymm :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) =
      of _ 4 (stableMsymm ℤ (.indiscrete 4) + stableMsymm ℤ (.ofSums 4 {3, 1} rfl) +
        2 • stableMsymm ℤ (.ofSums 4 {2, 2} rfl) + 2 • stableMsymm ℤ (.ofSums 4 {2, 1, 1} rfl) +
        3 • stableMsymm ℤ (Nat.Partition.ones 4)) := by
  obtain ⟨y, hy⟩ := mem_summand.1 <|
    plethysm_symmetricFunction_mem_summand (binomial ℤ)
      (of_mem_summand 2 (stableHsymm ℤ 2)) (of_mem_summand 2 (stableHsymm ℤ 2))
  rw [← hy]
  refine congrArg _ ((stableMsymmBasis ℤ 4).ext_elem fun γ => ?_)
  -- Compare the coordinates at the five partitions of four.
  have hγ (l : List ℕ) (h : γ.parts.sort (· ≥ ·) = l) : γ.parts = l := by
    rw [← h, Multiset.sort_eq]
  simp only [map_add, map_nsmul, stableMsymmBasis_repr_stableMsymm, _root_.add_apply,
    _root_.smul_apply, Finsupp.single_apply, Nat.Partition.ext_iff, Nat.Partition.ones_parts]
  rcases γ.sort_parts_four with h | h | h | h | h
  · rw [stableMsymmBasis_repr_of_eq_plethysm hy γ ![4] (hγ _ h) (by decide), hγ _ h]
    decide +kernel
  · rw [stableMsymmBasis_repr_of_eq_plethysm hy γ ![3, 1] (hγ _ h) (by decide), hγ _ h]
    decide +kernel
  · rw [stableMsymmBasis_repr_of_eq_plethysm hy γ ![2, 2] (hγ _ h) (by decide), hγ _ h]
    decide +kernel
  · rw [stableMsymmBasis_repr_of_eq_plethysm hy γ ![2, 1, 1] (hγ _ h) (by decide), hγ _ h]
    decide +kernel
  · rw [stableMsymmBasis_repr_of_eq_plethysm hy γ ![1, 1, 1, 1] (hγ _ h) (by decide), hγ _ h]
    decide +kernel

/-- There are three partitions of four points into two pairs, as many as the coefficient of
`m_(1,1,1,1)` in `h₂[h₂]`. -/
example : Nat.card (Finpartition.partCardSubMulAction (Fin 4) 2) = 3 := by
  have e : PerfectMatching (Fin 4) ≃ Finpartition.partCardSubMulAction (Fin 4) 2 :=
    PerfectMatching.pairingEquiv.trans (Equiv.subtypeEquivRight fun _ =>
      Finpartition.isPairing_iff.trans Finpartition.mem_partCardSubMulAction.symm)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

end TauCeti.Examples
