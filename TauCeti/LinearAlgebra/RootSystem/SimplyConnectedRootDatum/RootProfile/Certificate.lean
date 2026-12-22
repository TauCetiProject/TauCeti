/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bitwise
public import TauCeti.Data.Nat.Digits
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A finite certificate for the injectivity of adjoint root profiles

On the diagrams labelled by `0`, `1`, `2`, the adjoint root profile of a large root system takes
too many values to compare them in pairs. This file reduces its injectivity to one pass over the
`3 ^ r` label vectors, which the kernel can evaluate in the large exceptional types.

Weighting degree `m` by `256 ^ m` for `m ≥ 0` and by `1` for `m < 0` turns the profile into a
natural number. Suppose the roots are the rows `c` of a table of nonnegative coefficients and
their negatives. Then this number is a constant plus `∑_c 256 ^ ⟨c, a⟩`, the sum over the rows
(`TauCeti.DynkinType.weight_adjointRootProfile_eq_add_sum`). That sum is evaluated by
`TauCeti.DynkinType.labelPowerSumKey` at the base-`3` code of the labels: the columns of the
table are packed into base-`256` words, the label-weighted sum of the columns is formed, and its
base-`256` digits are the values `⟨c, a⟩`. This needs every row to have entries summing to less
than `128`: then each value `⟨c, a⟩` with labels at most `2` is below `256`, so no digit carries
(`TauCeti.DynkinType.labelPowerSumKey_finFunctionFinEquiv`). If the remainders of these numbers
modulo some `M` are pairwise distinct, which `Nat.setBits?` checks in one pass, then the profile
is injective (`TauCeti.DynkinType.adjointRootProfile_injective_of_setBits?_isSome`).

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9.
-/

public noncomputable section

namespace TauCeti.DynkinType

variable {r p : ℕ}

/-- When every row of the table `P` has entries summing to less than `128`, this is the sum of
`256 ^ ⟨c, a⟩` over the rows `c` of `P`, where `a` is the label vector whose base-`3` code is `n`
(`TauCeti.DynkinType.labelPowerSumKey_finFunctionFinEquiv`). Column `i` of `P` is packed as the
base-`256` word `∑_k P k i * 256 ^ k`; the label-weighted sum of these words is formed, and
`256 ^ d` is summed over its lowest `p` base-`256` digits `d`. Without the row bound, digits carry
and the value has no such meaning. It is computed with `Nat.sumMapDigits`, in a form the kernel
evaluates quickly. -/
@[expose]
def labelPowerSumKey (P : Fin p → Fin r → ℕ) (n : ℕ) : ℕ :=
  Nat.sumMapDigits 256 (fun _ d ↦ 256 ^ d)
    (Nat.sumMapDigits 3 (fun i d ↦
      d * if h : i < r then ∑ k : Fin p, P k ⟨i, h⟩ * 256 ^ (k : ℕ) else 0) n 0 r) 0 p

/-- At the base-`3` code of a label vector `a`, `TauCeti.DynkinType.labelPowerSumKey` is the sum
of `256 ^ ⟨c, a⟩` over the rows `c` of the table, provided every row has entries summing to less
than `128`. -/
theorem labelPowerSumKey_finFunctionFinEquiv (P : Fin p → Fin r → ℕ)
    (hP : ∀ k, 2 * ∑ i, P k i < 256) (a : Fin r → Fin 3) :
    labelPowerSumKey P (finFunctionFinEquiv a) = ∑ k, 256 ^ ∑ i, (a i : ℕ) * P k i := by
  -- The label-weighted sum of the packed columns is the word whose digits are the values `⟨c, a⟩`.
  have hword : Nat.sumMapDigits 3 (fun i d ↦
        d * if h : i < r then ∑ k : Fin p, P k ⟨i, h⟩ * 256 ^ (k : ℕ) else 0)
        (finFunctionFinEquiv a) 0 r = ∑ k : Fin p, (∑ i, (a i : ℕ) * P k i) * 256 ^ (k : ℕ) := by
    rw [finFunctionFinEquiv_apply, Nat.sumMapDigits_sum_mul_pow _ _ fun i ↦ (a i).isLt]
    simp only [zero_add, Fin.is_lt, ↓reduceDIte, Fin.eta, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hlt (k : Fin p) : ∑ i, (a i : ℕ) * P k i < 256 := by
    refine lt_of_le_of_lt ?_ (hP k)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (a i).isLt)
  rw [labelPowerSumKey, hword, Nat.sumMapDigits_sum_mul_pow _ _ hlt]

/-- **A table of positive rows followed by their negatives.** If the first `p` entries of `C` are
the rows of `P` and the last `p` are their negatives, then a sum over `C` splits into a sum over
the rows of `P` and a sum over their negatives. This is the shape of the hypothesis on the roots
in `TauCeti.DynkinType.adjointRootProfile_injective_of_setBits?_isSome`. -/
theorem sum_comp_eq_sum_add_sum_neg {α M : Type*} [Neg α] [AddCommMonoid M] {C : Fin (p + p) → α}
    {P : Fin p → α} (hpos : ∀ k, C (Fin.castAdd p k) = P k)
    (hneg : ∀ k, C (Fin.natAdd p k) = -P k) (f : α → M) :
    ∑ k, f (C k) = ∑ k, f (P k) + ∑ k, f (-P k) := by
  simp only [Fin.sum_univ_add, hpos, hneg]

variable (t : DynkinType) (ht : t.Valid)

/-- **The weighted profile, root by root.** Suppose the roots of `t` are the rows of a table `P`
with nonnegative entries and their negatives. Weighting degree `m` by `256 ^ m` for `m ≥ 0` and
by `1` for `m < 0`, the profile at nonnegative labels `a` is the rank plus the number of rows
plus the sum of `256 ^ ⟨c, a⟩` over the rows `c`. -/
theorem weight_adjointRootProfile_eq_add_sum (P : Fin p → Fin t.rank → ℤ)
    (hP : ∀ k i, 0 ≤ P k i)
    (hroots : ∀ f : (Fin t.rank → ℤ) → ℕ, ∑ k, f (t.simpleRootCoefficients ht k) =
      ∑ k, f (P k) + ∑ k, f (-P k))
    (a : Fin t.rank → ℕ) :
    Finsupp.weight (fun m : ℤ ↦ 256 ^ m.toNat) (t.adjointRootProfile ht fun i ↦ (a i : ℤ)) =
      t.rank + p + ∑ k, 256 ^ ∑ i, a i * (P k i).toNat := by
  rw [weight_adjointRootProfile, hroots fun c ↦ 256 ^ (∑ i, c i * (a i : ℤ)).toNat]
  -- On a negative root the labels take a value at most `0`, which has weight `1`.
  have hneg (k : Fin p) : (∑ i, (-P k) i * (a i : ℤ)).toNat = 0 :=
    Int.toNat_eq_zero.mpr (Finset.sum_nonpos fun i _ ↦ by
      simpa using mul_nonneg (hP k i) (Int.natCast_nonneg (a i)))
  -- On a positive root the value of the labels is a natural number.
  have hpos (k : Fin p) : (∑ i, P k i * (a i : ℤ)).toNat = ∑ i, a i * (P k i).toNat := by
    rw [← Int.toNat_natCast (∑ i, a i * (P k i).toNat)]
    push_cast
    simp only [Int.toNat_of_nonneg (hP k _), mul_comm]
  simp only [hneg, hpos, Int.toNat_zero, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- **Injectivity of the profile from a finite certificate.** Suppose the roots of `t` are the
rows of a table `P` with nonnegative entries, each summing to less than `128`, and their negatives.
If the values of `TauCeti.DynkinType.labelPowerSumKey` modulo `M` at the base-`3` codes of the
label vectors are pairwise distinct, as `Nat.setBits?` certifies, then the adjoint root profile is
injective on the diagrams labelled by `0`, `1`, `2`. -/
theorem adjointRootProfile_injective_of_setBits?_isSome (P : Fin p → Fin t.rank → ℤ)
    (hP : ∀ k i, 0 ≤ P k i)
    (hroots : ∀ f : (Fin t.rank → ℤ) → ℕ, ∑ k, f (t.simpleRootCoefficients ht k) =
      ∑ k, f (P k) + ∑ k, f (-P k))
    (hbound : ∀ k, 2 * ∑ i, (P k i).toNat < 256) {M : ℕ}
    (hcert : (Nat.setBits? 0 ((List.range (3 ^ t.rank)).map fun n ↦
      labelPowerSumKey (fun k i ↦ (P k i).toNat) n % M)).isSome) :
    Function.Injective fun a : Fin t.rank → Fin 3 ↦
      t.adjointRootProfile ht fun i ↦ (a i : ℤ) := by
  intro a b hab
  have hsum : ∑ k, 256 ^ ∑ i, (a i : ℕ) * (P k i).toNat =
      ∑ k, 256 ^ ∑ i, (b i : ℕ) * (P k i).toNat := by
    have h := congrArg (Finsupp.weight fun m : ℤ ↦ 256 ^ m.toNat) hab
    rw [weight_adjointRootProfile_eq_add_sum t ht P hP hroots fun i ↦ (a i : ℕ),
      weight_adjointRootProfile_eq_add_sum t ht P hP hroots fun i ↦ (b i : ℕ)] at h
    omega
  have hcode := Nat.injOn_of_setBits?_isSome hcert (finFunctionFinEquiv a).isLt
    (finFunctionFinEquiv b).isLt (by
      simp only [labelPowerSumKey_finFunctionFinEquiv _ hbound, hsum])
  exact finFunctionFinEquiv.injective (Fin.ext hcode)

end TauCeti.DynkinType
