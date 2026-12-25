/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.ModularLattice
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Grade
import TauCeti.Order.Interval.Finset.Basic

/-!
# The Möbius function of an upper semimodular lattice

In an upper semimodular locally finite lattice (`a ⊓ b ⋖ a` implies `b ⋖ a ⊔ b`), Weisner's
theorem becomes a recurrence over coatoms: if `s ⋖ a ≤ u`, then `μ(s, u) = -∑ μ(s, t)`, the sum
over the coatoms `t` of `[s, u]` with `a ≰ t`. When the lattice is moreover graded, the rank of
each such coatom is one less than that of `u`, so the recurrence preserves the sign
`(-1) ^ (ρ(t) - ρ(s))`: this is Rota's sign theorem, `(-1) ^ (ρ(t) - ρ(s)) μ(s, t) ≥ 0`. Modular
lattices, such as lattices of submodules, are upper semimodular. By
`TauCeti.isUpperModularLattice_iff_isWeakUpperModularLattice`, a locally finite lattice is upper
semimodular exactly when it is semimodular in Stanley's sense.

## Main results

* `IncidenceAlgebra.mu_eq_neg_sum_filter_covBy`: the coatom recurrence
  `μ(s, u) = -∑_{t ⋖ u, s ≤ t, a ≰ t} μ(s, t)` for `s ⋖ a ≤ u`.
* `IncidenceAlgebra.neg_one_pow_mul_mu_eq_sum_filter_covBy`: for a grading `ρ`, the same recurrence
  without the minus sign for the signed values `(-1) ^ (ρ(t) - ρ(s)) μ(s, t)`.
* `IncidenceAlgebra.neg_one_pow_mul_mu_nonneg`: *Rota's sign theorem*,
  `0 ≤ (-1) ^ (ρ(t) - ρ(s)) μ(s, t)` for a grading `ρ`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, §3.10, equation (3.33) and Proposition 3.10.1.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {α : Type*} [Lattice α] [IsUpperModularLattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- *The coatom recurrence* in an upper semimodular locally finite lattice: if `s ⋖ a ≤ u`, then
`μ(s, u)` is minus the sum of `μ(s, t)` over the coatoms `t` of `[s, u]` that do not lie above
`a`. -/
theorem mu_eq_neg_sum_filter_covBy {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableLE α]
    {s a u : α} [DecidablePred (· ⋖ u)] (hsa : s ⋖ a) (hau : a ≤ u) :
    mu 𝕜 s u = -∑ t ∈ Icc s u with t ⋖ u ∧ ¬a ≤ t, mu 𝕜 s t := by
  -- In Weisner's theorem for `a`, the terms other than `x = u` are the coatoms not above `a`.
  have hW := sum_filter_sup_eq_mu_eq_zero (𝕜 := 𝕜) (c := s) (d := u) hsa.lt.not_ge
  have hset : {x ∈ Icc s u | x ⊔ a = u} = insert u {t ∈ Icc s u | t ⋖ u ∧ ¬a ≤ t} := by
    ext x
    simp only [mem_filter, mem_insert, mem_Icc]
    constructor
    · rintro ⟨⟨hsx, hxu⟩, hxa⟩
      refine or_iff_not_imp_left.2 fun hne => ⟨⟨hsx, hxu⟩, ?_, fun hax => hne ?_⟩
      · -- `x ⊓ a` lies in `[s, a]` and is not `a`, so it is `s ⋖ a`.
        have hax : ¬a ≤ x := fun hax => hne (by rwa [sup_eq_left.2 hax] at hxa)
        have hxa' : a ⊓ x ⋖ a := by
          rwa [((hsa.eq_or_eq (le_inf hsa.le hsx) inf_le_left).resolve_right
            fun h => hax (h ▸ inf_le_right))]
        rw [← hxa, sup_comm]
        exact covBy_sup_of_inf_covBy_left hxa'
      · rwa [sup_eq_left.2 hax] at hxa
    · rintro (rfl | ⟨⟨hsx, hxu⟩, hcov, hax⟩)
      · exact ⟨⟨hsa.le.trans hau, le_rfl⟩, sup_eq_left.2 hau⟩
      · refine ⟨⟨hsx, hxu⟩, (hcov.eq_or_eq le_sup_left (sup_le hxu hau)).resolve_left fun h => ?_⟩
        exact hax (h ▸ le_sup_right)
  rw [hset, sum_insert (by simp), add_eq_zero_iff_eq_neg] at hW
  exact hW

variable [GradeOrder ℕ α]

/-- The coatom recurrence for the signed values of the Möbius function, in a graded upper
semimodular locally finite lattice with rank function `ρ`: if `s ⋖ a ≤ u`, then
`(-1) ^ (ρ(u) - ρ(s)) μ(s, u)` is the sum of `(-1) ^ (ρ(t) - ρ(s)) μ(s, t)` over the coatoms `t` of
`[s, u]` that do not lie above `a`. -/
theorem neg_one_pow_mul_mu_eq_sum_filter_covBy {R : Type*} [Ring R] [DecidableLE α] {s a u : α}
    [DecidablePred (· ⋖ u)] (hsa : s ⋖ a) (hau : a ≤ u) :
    (-1) ^ (grade ℕ u - grade ℕ s) * mu R s u =
      ∑ t ∈ Icc s u with t ⋖ u ∧ ¬a ≤ t, (-1) ^ (grade ℕ t - grade ℕ s) * mu R s t := by
  rw [mu_eq_neg_sum_filter_covBy hsa hau, mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨⟨hst, -⟩, htu, -⟩ := by simpa only [mem_filter, mem_Icc] using ht
  -- The coatom `t` has rank `ρ(u) - 1`, so its sign is opposite to that of `u`.
  rw [htu.grade_eq_add_one, Nat.sub_add_comm (grade_mono hst), pow_succ, mul_neg_one, neg_mul,
    neg_neg]

/-- *Rota's sign theorem*: in a graded upper semimodular locally finite lattice, the Möbius
function alternates in sign with the rank, `0 ≤ (-1) ^ (ρ(t) - ρ(s)) μ(s, t)` for all `s` and `t`.
-/
theorem neg_one_pow_mul_mu_nonneg (s t : α) :
    0 ≤ (-1) ^ (grade ℕ t - grade ℕ s) * mu ℤ s t := by
  classical
  induction hn : #(Icc s t) using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  obtain hst | hst := em (s ≤ t)
  swap
  · simp [apply_eq_zero_of_not_le hst]
  obtain rfl | hst := hst.eq_or_lt
  · simp
  -- Expand by the coatom recurrence for an atom `a` of `[s, t]`.
  obtain ⟨a, hsa, hat⟩ := exists_covBy_le_of_lt hst
  rw [neg_one_pow_mul_mu_eq_sum_filter_covBy hsa hat]
  refine sum_nonneg fun x hx => ih _ (hn ▸ card_Icc_lt_card_Icc_right hst.le le_rfl ?_) x rfl
  exact (mem_filter.1 hx).2.1.lt

end IncidenceAlgebra
