/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Semimodular
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Order.Atoms.Interval
import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Order.ModularLattice.Atomistic

/-!
# The Möbius function of a geometric lattice

A finite lattice is *geometric* when it is atomistic and upper semimodular, as the lattice of flats
of a finite matroid is. Rota's sign theorem `IncidenceAlgebra.neg_one_pow_mul_mu_nonneg` for upper
semimodular lattices is strict in a geometric lattice: `(-1) ^ (ρ(t) - ρ(s)) μ(s, t)` is positive
for all `s ≤ t`, where `ρ` is the rank. In particular `μ(s, t) ≠ 0` for all `s ≤ t`. Upper
semimodularity alone does not give this: in a chain of three elements `μ(⊥, ⊤) = 0`. The theorem is
stated for locally finite lattices with a least element, which need not be finite.

## Main result

* `IncidenceAlgebra.neg_one_pow_mul_mu_pos`: `0 < (-1) ^ (ρ(t) - ρ(s)) μ(s, t)` for `s ≤ t`.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7, Theorem 4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Exercise 3.100.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {α : Type*} [Lattice α] [OrderBot α] [IsUpperModularLattice α] [IsAtomistic α]
  [LocallyFiniteOrder α] [DecidableEq α] [GradeOrder ℕ α]

/-- *Rota's sign theorem for geometric lattices*: in a graded atomistic upper semimodular locally
finite lattice, the Möbius function is nonzero and alternates in sign with the rank,
`0 < (-1) ^ (ρ(t) - ρ(s)) μ(s, t)` for all `s ≤ t`. -/
theorem neg_one_pow_mul_mu_pos {s t : α} (hst : s ≤ t) :
    0 < (-1) ^ (grade ℕ t - grade ℕ s) * mu ℤ s t := by
  classical
  induction hn : #(Icc s t) using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  obtain rfl | hlt := hst.eq_or_lt
  · simp
  obtain ⟨a, hsa, hat⟩ := exists_covBy_le_of_lt hlt
  rw [neg_one_pow_mul_mu_eq_sum_filter_covBy hsa hat]
  refine sum_pos (fun x hx => ?_) ?_
  · obtain ⟨⟨hsx, -⟩, hxt, -⟩ := by simpa only [mem_filter, mem_Icc] using hx
    exact ih _ (hn ▸ card_Icc_lt_card_Icc_right hst le_rfl hxt.lt) hsx rfl
  · -- `[s, t]` is geometric, so `s` is the meet of its coatoms, one of which is not above `a`.
    have : Fact (s ≤ t) := ⟨hst⟩
    have := TauCeti.isCoatomistic_of_isAtomistic (α := Set.Icc s t)
    obtain ⟨C, hC, hcoatom⟩ := isGLB_coatoms (⊥ : Set.Icc s t)
    let a' : Set.Icc s t := ⟨a, hsa.le, hat⟩
    have ha : a' ∉ lowerBounds C := fun h => hsa.lt.not_ge (Subtype.coe_le_coe.2 (hC.2 h))
    obtain ⟨x, hx, hax⟩ : ∃ x ∈ C, ¬a' ≤ x := by
      simpa only [mem_lowerBounds, not_forall, exists_prop] using ha
    exact ⟨x, mem_filter.2 ⟨mem_Icc.2 x.property, Set.Icc.isCoatom_iff.1 (hcoatom x hx), hax⟩⟩

end IncidenceAlgebra
