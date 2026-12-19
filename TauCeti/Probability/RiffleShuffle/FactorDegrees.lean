/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Irreducible.CycleType
public import TauCeti.Probability.RiffleShuffle.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# Riffle shuffles and factor degrees

For a finite field of size `q` and the discrete measurable space on permutations,
`TauCeti.Probability.riffleShuffle_partition_eq_factorDegrees` identifies the distribution
of the cycle lengths of a `q`-shuffle of `n` cards with that of the irreducible factor degrees
of a uniformly random monic polynomial of degree `n`. The bijection from
`TauCeti.exists_equiv_partition_standardize_eq_factorDegrees` matches the shuffle words of
each cycle type with the coefficient tuples of that factorization type.
For a single cycle type, it suffices that the event be null-measurable for the shuffle law.
The word count then gives its mass by `TauCeti.Probability.riffleShuffle_apply₀`.

## References

* P. Diaconis, M. McGrath and J. Pitman, *Riffle shuffles, cycles, and descents*,
  Combinatorica 15 (1995), 11–29.
* J. Fulman, *Affine shuffles, shuffles with cuts, the Whitehouse module, and patience sorting*,
  §1, p. 3, arXiv:math/9910087v3, for the distributional statement.
* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*, Theorem 3.1
  and the subsequent remark, arXiv:math/9912025v4.
-/

open MeasureTheory Polynomial UniqueFactorizationMonoid

namespace TauCeti.Probability

/-- **The Diaconis–McGrath–Pitman theorem.** Over a finite field `F` of size `q`, the probability
that the cycle lengths of a `q`-shuffle of `n` cards, including fixed points, form the multiset
`μ` equals the probability that the irreducible factor degrees of a uniform monic polynomial
of degree `n` over `F`, counted with multiplicity, form `μ`.

The cycle event must be null-measurable for the shuffle law. This holds automatically in
the discrete space. Given a measurability proof `hμ`, pass `hμ.nullMeasurableSet`.

For infinite fields `Nat.card F = 0`, so both sides vanish for positive `n`. At `n = 0`
the empty permutation and the polynomial `1` both have empty type. -/
public theorem riffleShuffle_partition_eq_factorDegrees (F : Type*) [Field F] [DecidableEq F]
    (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] (μ : Multiset ℕ)
    (hμ : NullMeasurableSet {σ : Equiv.Perm (Fin n) | σ.partition.parts = μ}
      (riffleShuffle (Nat.card F) n) := by exact MeasurableSet.of_discrete.nullMeasurableSet) :
    (riffleShuffle (Nat.card F) n).real {σ | σ.partition.parts = μ} =
      (Nat.card {c : Fin n → F //
        (normalizedFactors (Polynomial.monicOfCoeff c)).map natDegree = μ} : ℝ) /
        (Nat.card F : ℝ) ^ n := by
  rw [measureReal_def, riffleShuffle_apply₀ _ hμ]
  simp only [Set.mem_ofPred_eq, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rcases finite_or_infinite F with hF | hF
  · obtain ⟨e, he⟩ := exists_equiv_partition_standardize_eq_factorDegrees F n
    congr 2
    exact Nat.card_congr (e.subtypeEquiv fun i ↦ by rw [he])
  · rcases eq_or_ne n 0 with rfl | hn
    · by_cases h : 0 = μ <;>
        simp [Equiv.Perm.parts_partition_of_isEmpty, Polynomial.monicOfCoeff_fin_zero, h]
    · simp [Nat.card_eq_zero_of_infinite, hn]

end TauCeti.Probability
