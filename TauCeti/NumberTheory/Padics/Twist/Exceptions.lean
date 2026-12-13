/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.NumberTheory.Padics.RingHoms
import Mathlib.Order.SuccPred.ENat

/-!
# Exceptional twists for a family of p-adic centres

For `1 ≤ e ≤ Z`, a centre `s` is close enough to make `e` exceptional if
`vₚ(e - s) > ⌊logₚ Z⌋`. The exceptional exponents are exactly the positive truncations of the
centres modulo `p ^ (⌊logₚ Z⌋ + 1)` that are at most `Z`. Thus each centre accounts for at most
one exception. For `1 ≤ e ≤ Z` off the exceptional set, each `vₚ(e - sᵢ)` is at most
`⌊logₚ Z⌋`, so the offset sum `∑ᵢ (c + vₚ(e - sᵢ))` is at most `#ι * (c + ⌊logₚ Z⌋)`.

The residue criterion is `PadicInt.appr_eq_iff_le_addVal_sub`: for `k < p ^ n`, the truncation
of `a` modulo `p ^ n` is `k` exactly when `n ≤ vₚ(k - a)`.

The exceptional-set argument is due to Levent Alpöge, `UpperTheory.V.Win.exc` in
[`Exc.lean`][exceptions].

[exceptions]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/Exc.lean
-/

public section

open Finset IsDiscreteValuationRing

namespace TauCeti

open PadicInt

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- The exceptional positive twist exponents up to `Z`, as the distinct least residues of the
centres modulo `p ^ (Nat.log p Z + 1)`, restricted to `[1, Z]`. -/
noncomputable def twistExceptions (s : ι → ℤ_[p]) (Z : ℕ) : Finset ℕ :=
  (univ.image fun i ↦ (s i).appr (Nat.log p Z + 1)) ∩ Icc 1 Z

/-- The explicit residue computation for the exceptional twists. -/
theorem twistExceptions_def (s : ι → ℤ_[p]) (Z : ℕ) :
    twistExceptions s Z = (univ.image fun i ↦ (s i).appr (Nat.log p Z + 1)) ∩ Icc 1 Z := (rfl)

/-- An exponent in the interval is exceptional exactly when its difference from some centre
has valuation strictly above the logarithmic cutoff. This includes a zero difference. -/
@[simp] theorem mem_twistExceptions_iff {s : ι → ℤ_[p]} {Z e : ℕ} :
    e ∈ twistExceptions s Z ↔
      1 ≤ e ∧ e ≤ Z ∧ ∃ i, (Nat.log p Z : ℕ∞) < addVal ℤ_[p] ((e : ℤ_[p]) - s i) := by
  rw [twistExceptions_def, mem_inter, mem_Icc]
  have hres (i : ι) (he : e ≤ Z) : (s i).appr (Nat.log p Z + 1) = e ↔
      (Nat.log p Z : ℕ∞) < addVal ℤ_[p] ((e : ℤ_[p]) - s i) := by
    rw [appr_eq_iff_le_addVal_sub (s i)
      (he.trans_lt (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt Z)), Nat.cast_succ,
      ENat.natCast_add_one_le_iff]
  constructor
  · rintro ⟨hi, hlo, hhi⟩
    obtain ⟨i, -, h⟩ := mem_image.mp hi
    exact ⟨hlo, hhi, i, (hres i hhi).mp h⟩
  · rintro ⟨hlo, hhi, i, hi⟩
    exact ⟨mem_image.mpr ⟨i, mem_univ i, (hres i hhi).mpr hi⟩,
      hlo, hhi⟩

/-- There is at most one exceptional exponent for each centre. -/
theorem card_twistExceptions_le (s : ι → ℤ_[p]) (Z : ℕ) :
    (twistExceptions s Z).card ≤ Fintype.card ι := by
  rw [twistExceptions_def, ← card_univ]
  exact (card_le_card inter_subset_left).trans card_image_le

/-- Outside the exceptional twists, a sum of valuations with a common offset is at most the
number of centres times the sum of the offset and the logarithmic cutoff. -/
theorem sum_addVal_le_of_notMem_twistExceptions {s : ι → ℤ_[p]} {Z e : ℕ}
    (he₁ : 1 ≤ e) (heZ : e ≤ Z) (h : e ∉ twistExceptions s Z) (c : ℕ) :
    ∑ i, ((c : ℕ∞) + addVal ℤ_[p] ((e : ℤ_[p]) - s i)) ≤
      (Fintype.card ι * (c + Nat.log p Z) : ℕ) := by
  have hi (i : ι) : addVal ℤ_[p] ((e : ℤ_[p]) - s i) ≤ Nat.log p Z :=
    le_of_not_gt fun hv ↦ h (mem_twistExceptions_iff.mpr ⟨he₁, heZ, i, hv⟩)
  calc
    _ ≤ ∑ _i : ι, ((c + Nat.log p Z : ℕ) : ℕ∞) := by
      exact sum_le_sum fun i _ ↦ by simpa only [Nat.cast_add] using add_le_add_right (hi i) c
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end TauCeti
