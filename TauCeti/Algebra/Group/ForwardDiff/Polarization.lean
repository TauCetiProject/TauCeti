/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.List
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Kemperman's identity: mixed differences as combinations of iterated differences

On an additive commutative group, let `h₀, …, hₙ₋₁` be steps with `(j + 1) • eⱼ = hⱼ`. The mixed
difference along the steps is a signed sum of translates of `n`-fold differences with a single
step:

`Δ_{h₀} ⋯ Δ_{hₙ₋₁} f (x) = ∑_J (-1)^{|J|} Δ_{s_J}^n f (x + ∑_{j ∈ J} hⱼ)`,
`s_J = -∑_{j ∈ J} eⱼ`,

the sum being over all subsets `J` of the steps. On a vector space over a field of characteristic
zero one can take `eⱼ = (j + 1)⁻¹ hⱼ`; the identity also applies to divisible groups such as the
torus. In any translation-invariant seminorm, mixed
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

/-- **Kemperman's identity.** If `(j + 1) • eⱼ = hⱼ` for every `j`, the mixed difference along
`h₀, …, hₙ₋₁` is the signed sum, over the subsets `J` of the steps, of the translates by
`∑_{j ∈ J} hⱼ` of the `n`-fold differences with the single step `-∑_{j ∈ J} eⱼ`. -/
theorem fwdDiffList_ofFn_eq_sum_fwdDiff_iter {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    {n : ℕ} {h e : Fin n → M} (he : ∀ j : Fin n, ((j : ℕ) + 1) • e j = h j) (f : M → G) (x : M) :
    fwdDiffList (List.ofFn h) f x = ∑ J : Finset (Fin n), (-1 : ℤ) ^ #J •
      Δ_[-∑ j ∈ J, e j]^[n] f (x + ∑ j ∈ J, h j) := by
  have hsign (J : Finset (Fin n)) : (-1 : ℤ) ^ #J * (-1) ^ n = (-1) ^ (n - #J) := by
    have hJ : #J ≤ n := by simpa using card_le_univ J
    rw [← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_add, Nat.even_sub hJ]; exact iff_comm)
  simp only [fwdDiff_iter_eq_sum_shift, smul_sum]
  rw [sum_comm, sum_range_succ', sum_eq_zero, zero_add, fwdDiffList_ofFn_apply]
  · -- the terms without the step form the inclusion–exclusion sum of the mixed difference
    refine sum_congr rfl fun J _ ↦ ?_
    rw [zero_smul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, smul_smul,
      hsign]
  · -- the terms with `k + 1` copies of the step do not see `h k`, so they cancel in pairs
    intro k hk
    have hkn : k < n := mem_range.1 hk
    simp only [smul_comm ((-1 : ℤ) ^ _) ((-1 : ℤ) ^ (n - (k + 1)) * _) (_ : G)]
    have hpair (F : Finset (Fin n) → G) : ∑ J : Finset (Fin n), (-1 : ℤ) ^ (n - #J) • F J =
        ∑ J ∈ (univ.erase ⟨k, hkn⟩).powerset, (-1 : ℤ) ^ (#(univ.erase (⟨k, hkn⟩ : Fin n)) - #J) •
          (F (insert ⟨k, hkn⟩ J) - F J) := by
      simpa only [insert_erase (mem_univ _), powerset_univ, card_univ, Fintype.card_fin] using
        sum_powerset_insert_neg_one_pow_smul (notMem_erase (⟨k, hkn⟩ : Fin n) univ) F
    have hunit : IsUnit ((-1 : ℤ) ^ n) := isUnit_one.neg.pow n
    rw [← smul_sum]
    refine smul_eq_zero_of_right _ (hunit.smul_left_cancel.1 ?_)
    simp only [smul_zero, smul_sum, smul_smul, mul_comm ((-1 : ℤ) ^ n), hsign]
    rw [hpair]
    refine sum_eq_zero fun J hJ' ↦ ?_
    have hJ : (⟨k, hkn⟩ : Fin n) ∉ J := fun h ↦ notMem_erase _ _ (mem_powerset.1 hJ' h)
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    rw [sum_insert hJ, sum_insert hJ]
    congr 1
    have hcancel : (k + 1) • e ⟨k, hkn⟩ = h ⟨k, hkn⟩ := he ⟨k, hkn⟩
    simp only [neg_add, smul_add, smul_neg, hcancel]
    generalize (k + 1) • ∑ j ∈ J, e j = T
    abel

end TauCeti
