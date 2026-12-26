/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Partition.Refinement
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Cumulant
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Partition.Coarsen

/-!
# Möbius values of the lattice of partitions of a finite set

For a partition `σ` of a finite set into `k` parts, the Möbius function of the refinement order has
the value `μ(σ, ⊤) = (-1) ^ (k - 1) (k - 1)!`. In particular `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!` on
the partitions of a set with `n` elements.

These values come from exponential generating functions. The partitions coarser than `σ` are the
partitions of its set of parts, so the sum of `(-1) ^ (#ρ - 1) (#ρ - 1)!` over the `ρ` coarser than
`σ` is `k!` times the coefficient of `X ^ k` in `log (1 + (exp X - 1)) = X`. It is `1` for `σ = ⊤`
and `0` otherwise, which characterizes `μ(σ, ⊤)`.

## Main results

* `Finpartition.mu_top`: the value `μ(σ, ⊤)`.
* `Finset.mu_finpartition_bot_top`: the value `μ(⊥, ⊤)`.

The same values on the lattice `Setoid α` of equivalence relations are in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Example 3.10.4.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999, §5.1, for
  the link between the partition lattices and the composition of exponential generating functions.
-/

public section

open Finset IncidenceAlgebra PowerSeries TauCeti
open scoped Nat

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The sum of `(-1) ^ (#P - 1) (#P - 1)!` over the partitions `P` of a nonempty finite set is `1`
if the set has one element, and `0` otherwise. -/
private theorem sum_neg_one_pow_mul_factorial (hs : s.Nonempty) :
    ∑ P : Finpartition s, (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℤ) =
      if #s = 1 then 1 else 0 := by
  -- For `s = Fin n` the sum is the `n`-th cumulant of the constant sequence `1`.
  have hcumulant : cumulantSeq (1 : ℕ → ℚ) #s = if #s = 1 then 1 else 0 := by
    rw [← factorial_mul_coeff_egf (cumulantSeq 1), egf_cumulantSeq 1 rfl, egf_one, logOf_exp,
      coeff_X]
    split_ifs with h <;> simp [h]
  have hrelabel := sum_finpartition_eq_of_card_eq (s := s) (t := (univ : Finset (Fin #s)))
    (by simp) fun m ↦ (-1) ^ (m.card - 1) * ((m.card - 1)! : ℚ)
  rw [← Int.cast_inj (α := ℚ), Int.cast_ite, Int.cast_one, Int.cast_zero, ← hcumulant,
    cumulantSeq_of_ne_zero _ hs.card_ne_zero]
  simpa using hrelabel

/-- The integer-valued form of `Finpartition.mu_top`. -/
private theorem mu_top_int (hs : s.Nonempty) (σ : Finpartition s) :
    mu ℤ σ ⊤ = (-1) ^ (#σ.parts - 1) * ((#σ.parts - 1)! : ℤ) := by
  rw [moebius_inversion_top (fun ρ : Finpartition s ↦ (-1) ^ (#ρ.parts - 1) * ((#ρ.parts - 1)! : ℤ))
    (fun τ ↦ if τ = ⊤ then 1 else 0) (fun τ ↦ ?_) σ]
  · simp
  · -- The partitions coarser than `τ` are the partitions of the set of parts of `τ`.
    have hcoarsen : Ici τ = univ.image τ.coarsen := by
      ext ρ
      simp [exists_coarsen_eq_iff]
    rw [hcoarsen, sum_image τ.coarsen_injective.injOn]
    simp only [card_parts_coarsen]
    rw [sum_neg_one_pow_mul_factorial (τ.parts_nonempty hs.ne_empty)]
    simp only [card_parts_eq_one_iff hs.ne_empty]

/-- **The Möbius value `μ(σ, ⊤)` of the partition lattice.** If the partition `σ` of a finite set
has `k` parts, then `μ(σ, ⊤) = (-1) ^ (k - 1) (k - 1)!`. (For the empty set both sides are `1`.) -/
theorem mu_top {𝕜 : Type*} [Ring 𝕜] (σ : Finpartition s) :
    mu 𝕜 σ ⊤ = (-1) ^ (#σ.parts - 1) * ((#σ.parts - 1)! : 𝕜) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · have hparts (ρ : Finpartition (∅ : Finset α)) : ρ.parts = ∅ := parts_eq_empty_iff.2 rfl
    obtain rfl : σ = ⊤ := Finpartition.ext ((hparts σ).trans (hparts ⊤).symm)
    simp [hparts]
  rw [← map_mu (Int.castAddHom 𝕜) Int.cast_one, mu_top_int hs]
  simp

end Finpartition

/-- **The Möbius value `μ(⊥, ⊤)` of the partition lattice.** On the partitions of a finite set with
`n` elements, `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`. (For `n = 0` both sides are `1`.) -/
theorem Finset.mu_finpartition_bot_top {α 𝕜 : Type*} [DecidableEq α] [Ring 𝕜] (s : Finset α) :
    mu 𝕜 (⊥ : Finpartition s) ⊤ = (-1) ^ (#s - 1) * ((#s - 1)! : 𝕜) := by
  rw [Finpartition.mu_top, Finpartition.card_bot]
