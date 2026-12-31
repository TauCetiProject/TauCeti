/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Field.Defs
public import TauCeti.Algebra.Group.ForwardDiff.List
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Kemperman's identity: mixed differences as combinations of iterated differences

On a vector space over a field of characteristic zero, the mixed difference along `n` steps
`h₀, …, hₙ₋₁` is a signed sum of translates of `n`-fold differences with a single step:

`Δ_{h₀} ⋯ Δ_{hₙ₋₁} f (x) = ∑_J (-1)^{|J|} Δ_{s_J}^n f (x + ∑_{j ∈ J} hⱼ)`,
`s_J = -∑_{j ∈ J} (j + 1)⁻¹ hⱼ`,

the sum being over all subsets `J` of the steps. In any translation-invariant seminorm, mixed
differences are therefore controlled by the differences `Δ_h^n f` along a single step `h`, whose
suprema are the moduli of smoothness.

## Main declarations

* `TauCeti.fwdDiffList_ofFn_eq_sum_fwdDiff_iter`: Kemperman's identity.

## References

* J. H. B. Kemperman, *A general functional equation*, Trans. Amer. Math. Soc. 86 (1957), 28–56.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 5, §4.
-/

public section

open Finset
open scoped fwdDiff

namespace TauCeti

/-- In the expansion of the right side of Kemperman's identity, the terms with `k + 1` copies of
the step cancel in pairs: adding `k` to `J` changes the sign and not the argument. -/
private theorem sum_neg_one_pow_card_smul_eq_zero {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] (i : ι) (F : Finset ι → G) (hF : ∀ J, i ∉ J → F (insert i J) = F J) :
    ∑ J : Finset ι, (-1 : ℤ) ^ #J • F J = 0 := by
  rw [← powerset_univ, ← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i univ),
    ← sum_add_distrib]
  refine sum_eq_zero fun J hJ ↦ ?_
  have hi : i ∉ J := fun h ↦ notMem_erase i univ (mem_powerset.1 hJ h)
  rw [card_insert_of_notMem hi, hF J hi, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- **Kemperman's identity.** The mixed difference along `h₀, …, hₙ₋₁` is the signed sum, over the
subsets `J` of the steps, of the translates by `∑_{j ∈ J} hⱼ` of the `n`-fold differences with the
single step `-∑_{j ∈ J} (j + 1)⁻¹ hⱼ`. -/
theorem fwdDiffList_ofFn_eq_sum_fwdDiff_iter (K : Type*) {M G : Type*} [DivisionRing K]
    [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup G] {n : ℕ} (h : Fin n → M)
    (f : M → G) (x : M) :
    fwdDiffList (List.ofFn h) f x = ∑ J : Finset (Fin n), (-1 : ℤ) ^ #J •
      Δ_[-∑ j ∈ J, ((j : K) + 1)⁻¹ • h j]^[n] f (x + ∑ j ∈ J, h j) := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_sum]
  rw [sum_comm, sum_range_succ', sum_eq_zero, zero_add, fwdDiffList_ofFn_apply]
  · -- the terms without the step form the inclusion–exclusion sum of the mixed difference
    refine sum_congr rfl fun J _ ↦ ?_
    have hJ : #J ≤ n := by simpa using card_le_univ J
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hJ
    rw [zero_smul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, smul_smul]
    congr 1
    rw [show n - #J = m by omega]
    nth_rw 2 [hm]
    rw [pow_add, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · -- the terms with `k + 1` copies of the step do not see `h k`, so they cancel in pairs
    intro k hk
    have hkn : k < n := mem_range.1 hk
    simp only [smul_comm ((-1 : ℤ) ^ _) ((-1 : ℤ) ^ (n - (k + 1)) * _) (_ : G)]
    rw [← smul_sum, sum_neg_one_pow_card_smul_eq_zero ⟨k, hkn⟩, smul_zero]
    intro J hJ
    rw [sum_insert hJ, sum_insert hJ]
    congr 1
    have hk0 : ((k : K) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hcancel : (k + 1) • (((k : K) + 1)⁻¹ • h ⟨k, hkn⟩) = h ⟨k, hkn⟩ := by
      rw [← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.cast_add, Nat.cast_one,
        mul_inv_cancel₀ hk0, one_smul]
    simp only [neg_add, smul_add, smul_neg, hcancel]
    generalize (k + 1) • ∑ j ∈ J, ((j : K) + 1)⁻¹ • h j = T
    abel

end TauCeti
