/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Northcott
import TauCeti.Data.Nat.Choose.Bounds

/-!
# Counting tuples of natural numbers with bounded sum

The tuples `c : A → ℕ` over a finite type `A` with `∑ a, c a ≤ N` are finitely many, and there
are exactly `(N + card A).choose (card A)` of them. Adding one coordinate for the slack
`N - ∑ a, c a` identifies them with the tuples on `Option A` that sum to exactly `N`, which
Mathlib counts as `Finset.card_finsuppAntidiag_nat_eq_choose`.

For `0 < N`, these tuples label the cells of side `1 / N` of the unit cube that meet the standard
simplex, which is how the count enters Mahler's reduction in Diophantine approximation.

In addition, `Finset.card_finsuppAntidiag_le_pow` bounds `#(s.finsuppAntidiag n) ≤ (#s) ^ n` via
`Nat.multichoose_le_pow`.

## Main results

* `Finset.card_finsuppAntidiag_le_pow`: `#(s.finsuppAntidiag n) ≤ (#s) ^ n`.
* `TauCeti.finite_setOf_sum_le`: the tuples with `∑ a, c a ≤ N` form a finite set.
* `Filter.tendsto_sum_cofinite_atTop`: the total degree `∑ a, c a` tends to infinity along the
  cofinite filter on the tuples.
* `TauCeti.ncard_setOf_sum_le`: there are `(N + card A).choose (card A)` of them.
-/

public section

namespace Finset

/-- The number of finitely supported `ℕ`-valued functions supported in `s` with sum `n` is at most
`(#s) ^ n`. -/
theorem card_finsuppAntidiag_le_pow {σ : Type*} [DecidableEq σ] (s : Finset σ) (n : ℕ) :
    #(s.finsuppAntidiag n) ≤ (#s) ^ n := by
  rw [card_finsuppAntidiag_nat_eq_multichoose]
  exact Nat.multichoose_le_pow (#s) n

/-- Reindex a finite function antidiagonal by its finitely supported form, preserving any
additive summand on any finite support. -/
theorem sum_piAntidiag_eq_sum_finsuppAntidiag
    {ι μ A : Type*} [Finite ι] [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] [AddCommMonoid A]
    (s : Finset ι) (n : μ) (F : (ι → μ) → A) :
    ∑ f ∈ s.piAntidiag n, F f = ∑ f ∈ s.finsuppAntidiag n, F f := by
  exact Finset.sum_equiv
    (Finsupp.equivFunOnFinite.symm : (ι → μ) ≃ (ι →₀ μ))
    (s := s.piAntidiag n) (t := s.finsuppAntidiag n) (f := F) (g := fun f => F f)
    (by intro f; simp [Finset.mem_piAntidiag, Finset.mem_finsuppAntidiag])
    (by intro f _; simp)


end Finset

open Finset

namespace TauCeti

/-- The tuples `c : A → ℕ` with `∑ a, c a ≤ N` form a finite set. -/
theorem finite_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.Finite := by
  classical
  refine (Fintype.piFinset fun _ : A ↦ Finset.range (N + 1)).finite_toSet.subset fun c hc ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  exact fun a ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hc)

/-- The total degree `∑ a, c a` of the tuples `c : A → ℕ` over a finite type `A` tends to infinity
along the cofinite filter: only finitely many tuples have bounded total degree. -/
theorem _root_.Filter.tendsto_sum_cofinite_atTop {A : Type*} [Fintype A] :
    Filter.Tendsto (fun c : A → ℕ ↦ ∑ a, c a) Filter.cofinite Filter.atTop :=
  (northcott_iff_tendsto _).mp ⟨finite_setOf_sum_le A⟩

/-- There are `(N + card A).choose (card A)` tuples `c : A → ℕ` with `∑ a, c a ≤ N`: the slack
`N - ∑ a, c a` as an extra coordinate makes them the tuples on `Option A` summing to `N`. -/
theorem ncard_setOf_sum_le (A : Type*) [Fintype A] (N : ℕ) :
    {c : A → ℕ | ∑ a, c a ≤ N}.ncard = (N + Fintype.card A).choose (Fintype.card A) := by
  classical
  have hfin := finite_setOf_sum_le A N
  have hbij : hfin.toFinset.card = #((Finset.univ : Finset (Option A)).finsuppAntidiag N) := by
    refine card_nbij' (fun c ↦ Finsupp.equivFunOnFinite.symm fun o ↦ o.elim (N - ∑ a, c a) c)
      (fun F a ↦ F (some a)) (fun c hc ↦ ?_) (fun F hF ↦ ?_) (fun c _ ↦ rfl) fun F hF ↦ ?_
    · have hc' : ∑ a, c a ≤ N := by simpa using hc
      simpa [mem_finsuppAntidiag, Fintype.sum_option] using Nat.sub_add_cancel hc'
    · have hF' : F none + ∑ a, F (some a) = N := by
        simpa [mem_finsuppAntidiag, Fintype.sum_option] using hF
      simpa using hF' ▸ Nat.le_add_left _ _
    · have hF' : F none + ∑ a, F (some a) = N := by
        simpa [mem_finsuppAntidiag, Fintype.sum_option] using hF
      ext (_ | a)
      · simp [← hF']
      · simp
  have hcount : #((Finset.univ : Finset (Option A)).finsuppAntidiag N) =
      (Fintype.card A + 1 + N - 1).choose N := by
    simp [card_finsuppAntidiag_nat_eq_choose]
  have harith : Fintype.card A + 1 + N - 1 = N + Fintype.card A := by omega
  rw [Set.ncard_eq_toFinset_card _ hfin, hbij, hcount, harith, Nat.choose_symm_add]

end TauCeti
