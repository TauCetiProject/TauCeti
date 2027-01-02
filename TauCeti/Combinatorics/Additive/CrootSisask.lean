/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.Convolution
import TauCeti.Algebra.Group.Subgroup.Countable
import TauCeti.Combinatorics.Additive.InjectiveHom
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Group.Convolution.Comparison
import TauCeti.MeasureTheory.Group.Convolution.CrootSisask

/-!
# The Croot–Sisask lemma for finite subsets of a group

Let `A` and `S` be finite subsets of an arbitrary group, with `A` nonempty, and suppose that
`#(S * A) ≤ K * #A`. Averaging a function `f` over the left translates by elements of `A` gives
`y ↦ 𝔼 a ∈ A, f (a⁻¹ * y)`, the convolution of `f` with the uniform probability on `A`. The
Croot–Sisask lemma says that this average has many almost periods: a subset `T ⊆ S` with
`#S ≤ 2 * K ^ k * #T` such that translating the average by any element of `T⁻¹ * T` changes it
little. In the `ℓ^{2m}` statements the exponent `k` depends only on `m` and the accuracy `ε`; in the
uniform statement, where `f` is built from finite sets `B` and `W`, it depends on `ε` and on
`log (#B / #W)`.

The statements involve only cardinalities, averages over finite sets and sums, with no measure and
no countability assumption on the group. They are deduced from the theorems on groups with an
invariant measure in `TauCeti.MeasureTheory.Group.Convolution.CrootSisask`: the finite sets, and
the support of a function whose `2m`-th powers are summable, lie in a countable subgroup, on which
the counting measure is `σ`-finite and invariant; off that subgroup all the averages vanish.

## Main results

* `Finset.exists_subset_tsum_norm_expect_inv_mul_sub_pow_le`: almost periods in `ℓ^{2m}` of
  `y ↦ 𝔼 a ∈ A, f (a⁻¹ * y)`, with `k = ⌈256 m / ε²⌉₊`, when `#(S * A) ≤ K * #A`.
* `Finset.exists_subset_tsum_norm_expect_mul_inv_sub_pow_le`: the right-handed version, for
  `y ↦ 𝔼 a ∈ A, f (y * a⁻¹)` and right translations, with the same `k`, when `#(A * S) ≤ K * #A`.
* `Finset.exists_subset_abs_expect_convolution_sub_le`: uniform almost periods of the average over
  `w ∈ W` of `A.convolution B (y * w⁻¹) / #A`, which is the convolution of the uniform probability
  on `A`, the indicator of `B` and the uniform probability on `W`, with `k = ⌈256 e² m / ε²⌉₊` for
  `m = ⌈max 1 (log (#B / #W))⌉₊`, when `#(S * A) ≤ K * #A`.

Each has an additive version.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396, Propositions 1.3 and 3.3.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Lemma 4.3.
-/

public section

open Function MeasureTheory Measure
open scoped BigOperators ENNReal Finset Pointwise

namespace Finset

section Group

variable {G 𝕜 : Type*} [Group G] [RCLike 𝕜]

/-! ### Countable groups -/

variable [DecidableEq G]

private theorem count_mul_le [MeasurableSpace G] [MeasurableSingletonClass G] {A S : Finset G}
    {K : ℝ} (h : (#(S * A) : ℝ) ≤ K * #A) :
    (count : Measure G) ((S : Set G) * A) ≤ ENNReal.ofReal K * count (A : Set G) := by
  rw [← coe_mul, count_apply_finset, count_apply_finset]
  simpa [ENNReal.ofReal_mul'] using ENNReal.ofReal_le_ofReal h

private theorem exists_subset_tsum_norm_expect_inv_mul_sub_pow_le_of_countable [Countable G]
    {A S : Finset G} (hA : A.Nonempty) {K : ℝ} (hSA : (#(S * A) : ℝ) ≤ K * #A) {m : ℕ}
    (hm : 1 ≤ m) {f : G → 𝕜} (hf : Summable fun y ↦ ‖f y‖ ^ (2 * m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, (#S : ℝ) / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T⁻¹ * T,
        (Summable fun y ↦
          ‖𝔼 a ∈ A, f (a⁻¹ * (x⁻¹ * y)) - 𝔼 a ∈ A, f (a⁻¹ * y)‖ ^ (2 * m)) ∧
        ∑' y, ‖𝔼 a ∈ A, f (a⁻¹ * (x⁻¹ * y)) - 𝔼 a ∈ A, f (a⁻¹ * y)‖ ^ (2 * m) ≤
          ε ^ (2 * m) * ∑' y, ‖f y‖ ^ (2 * m) := by
  let _ : MeasurableSpace G := ⊤
  have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  -- Read the `2m`-th powers as real powers with exponent `ENNReal.toReal (2 * m)`.
  simp only [← Real.rpow_natCast _ (2 * m), ← ENNReal.toReal_natCast (2 * m)] at hf ⊢
  have hfp : MemLp f ((2 * m : ℕ) : ℝ≥0∞) count :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((eLpNorm_count_lt_top_iff_summable hp0 hp f).2 hf)
  obtain ⟨T, hTS, -, hTcard, hT⟩ := exists_subset_eLpNorm_mconvolution_sub_le (μ := count)
    A.measurableSet.nullMeasurableSet S.measurableSet.nullMeasurableSet
    (by simpa using hA.ne_empty) (by simp) (count_mul_le hSA) hm (f := f)
    (by exact_mod_cast hfp) hε
  lift T to Finset G using S.finite_toSet.subset hTS
  refine ⟨T, mod_cast hTS, ?_, fun x hx ↦ ?_⟩
  · simpa [measureReal_def, count_apply_finset] using hTcard
  · have h := hT x (by exact_mod_cast hx)
    simp only [measureReal_inv_smul_indicator_one_mconvolution_count_apply] at h
    exact summable_and_tsum_rpow_le_of_eLpNorm_count_le hp0 hp hf hε.le (by exact_mod_cast h)

private theorem exists_subset_abs_expect_convolution_sub_le_of_countable [Countable G]
    {A S W : Finset G} (B : Finset G) (hA : A.Nonempty) (hW : W.Nonempty) {K : ℝ}
    (hSA : (#(S * A) : ℝ) ≤ K * #A) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S,
      (#S : ℝ) / (2 * K ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (#B / #W))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T⁻¹ * T, ∀ y,
        |𝔼 w ∈ W, (A.convolution B (x⁻¹ * y * w⁻¹) : ℝ) / #A -
          𝔼 w ∈ W, (A.convolution B (y * w⁻¹) : ℝ) / #A| ≤ ε := by
  let _ : MeasurableSpace G := ⊤
  have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  obtain ⟨T, hTS, -, hTcard, hT⟩ := exists_subset_norm_triple_mconvolution_sub_le (𝕜 := ℝ)
    (μ := count) A.measurableSet.nullMeasurableSet S.measurableSet.nullMeasurableSet
    B.measurableSet.nullMeasurableSet W.measurableSet.nullMeasurableSet
    (by simpa using hA.ne_empty) (by simp) (by simp) (by simpa using hW.ne_empty) (by simp)
    (count_mul_le hSA) hε
  lift T to Finset G using S.finite_toSet.subset hTS
  refine ⟨T, mod_cast hTS, ?_, fun x hx y ↦ ?_⟩
  · simpa [measureReal_def, count_apply_finset] using hTcard
  · have h := hT x (by exact_mod_cast hx) y
    simp only [mconvolution_measureReal_inv_smul_indicator_one_count_apply, smul_mconvolution,
      Pi.smul_apply, mconvolution_indicator_count] at h
    simpa [measureReal_def, count_apply_finset, div_eq_inv_mul] using h

/-! ### Arbitrary groups -/

/-- **The Croot–Sisask lemma for finite sets.** Let `A` and `S` be finite subsets of a group, `A`
nonempty, with `#(S * A) ≤ K * #A`, let `m ≥ 1`, let `∑ y, ‖f y‖ ^ (2m)` converge and let `ε > 0`.
Then there is `T ⊆ S` with `#S / (2 * K ^ ⌈256 m / ε²⌉₊) ≤ #T` such that translating
`g y = 𝔼 a ∈ A, f (a⁻¹ * y)` on the left by any `x ∈ T⁻¹ * T` moves it by at most `ε ‖f‖_{2m}` in
`ℓ^{2m}`: the sum `∑' y, ‖g (x⁻¹ * y) - g y‖ ^ (2m)` converges and is at most
`ε ^ (2m) * ∑' y, ‖f y‖ ^ (2m)`. -/
theorem exists_subset_tsum_norm_expect_inv_mul_sub_pow_le {A S : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hSA : (#(S * A) : ℝ) ≤ K * #A) {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜}
    (hf : Summable fun y ↦ ‖f y‖ ^ (2 * m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, (#S : ℝ) / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T⁻¹ * T,
        (Summable fun y ↦
          ‖𝔼 a ∈ A, f (a⁻¹ * (x⁻¹ * y)) - 𝔼 a ∈ A, f (a⁻¹ * y)‖ ^ (2 * m)) ∧
        ∑' y, ‖𝔼 a ∈ A, f (a⁻¹ * (x⁻¹ * y)) - 𝔼 a ∈ A, f (a⁻¹ * y)‖ ^ (2 * m) ≤
          ε ^ (2 * m) * ∑' y, ‖f y‖ ^ (2 * m) := by
  classical
  have h2m : 2 * m ≠ 0 := by omega
  -- Pass to the countable subgroup generated by `A`, `S` and the support of `f`.
  have hsupp : (support f).Countable :=
    hf.countable_support.mono fun y hy ↦ by simpa [h2m] using hy
  obtain ⟨H, _, hsub⟩ :
      ∃ H : Subgroup G, Countable H ∧ (A : Set G) ∪ S ∪ support f ⊆ Set.range H.subtype :=
    ⟨_, (Subgroup.countable_closure ((A.countable_toSet.union S.countable_toSet).union
      hsupp)).to_subtype, by simp⟩
  have hinj : Injective H.subtype := H.subtype_injective
  obtain ⟨A', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ A) ↦ hsub (.inl (.inl hx))
  obtain ⟨S', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ S) ↦ hsub (.inl (.inr hx))
  have hf0 {y : G} (hy : y ∉ H) : f y = 0 := by
    by_contra h
    exact hy (by simpa using hsub (.inr h))
  have hrange {y : G} (hy : y ∉ Set.range H.subtype) : y ∉ H := by simpa using hy
  rw [← image_mul, card_image_of_injective _ hinj, card_image_of_injective _ hinj] at hSA
  obtain ⟨T, hTS, hTcard, hT⟩ := exists_subset_tsum_norm_expect_inv_mul_sub_pow_le_of_countable
    (image_nonempty.1 hA) hSA hm (f := f ∘ H.subtype)
    ((hinj.summable_iff fun y hy ↦ by simp [hf0 (hrange hy), h2m]).2 hf) hε
  refine ⟨T.image H.subtype, image_subset_image hTS, ?_, ?_⟩
  · rwa [card_image_of_injective _ hinj, card_image_of_injective _ hinj]
  rw [← image_inv, ← image_mul, forall_mem_image]
  intro x hx
  obtain ⟨hsum, hle⟩ := hT x hx
  -- The difference of averages vanishes off the subgroup.
  have h0 (y : G) (hy : y ∉ Set.range H.subtype) :
      ‖𝔼 a ∈ A', f ((H.subtype a)⁻¹ * ((H.subtype x)⁻¹ * y)) -
        𝔼 a ∈ A', f ((H.subtype a)⁻¹ * y)‖ ^ (2 * m) = 0 := by
    have h1 (z : H) : f ((z : G)⁻¹ * y) = 0 :=
      hf0 fun h ↦ hrange hy ((H.mul_mem_cancel_left (H.inv_mem z.property)).1 h)
    have h2 (z : H) : f ((z : G)⁻¹ * ((x : G)⁻¹ * y)) = 0 := by
      simpa [mul_assoc] using h1 (x * z)
    simp [h1, h2, h2m]
  simp only [expect_image hinj.injOn]
  refine ⟨(hinj.summable_iff h0).1 hsum, ?_⟩
  rw [← hinj.tsum_eq (support_subset_iff'.2 h0),
    ← hinj.tsum_eq (f := fun y ↦ ‖f y‖ ^ (2 * m))
      (support_subset_iff'.2 fun y hy ↦ by simp [hf0 (hrange hy), h2m])]
  exact hle

/-- **The right-handed Croot–Sisask lemma for finite sets.** Let `A` and `S` be finite subsets of a
group, `A` nonempty, with `#(A * S) ≤ K * #A`, let `m ≥ 1`, let `∑ y, ‖f y‖ ^ (2m)` converge and
let `ε > 0`. Then there is `T ⊆ S` with `#S / (2 * K ^ ⌈256 m / ε²⌉₊) ≤ #T` such that translating
`g y = 𝔼 a ∈ A, f (y * a⁻¹)` on the right by any `x ∈ T * T⁻¹` moves it by at most `ε ‖f‖_{2m}` in
`ℓ^{2m}`: the sum `∑' y, ‖g (y * x) - g y‖ ^ (2m)` converges and is at most
`ε ^ (2m) * ∑' y, ‖f y‖ ^ (2m)`. -/
theorem exists_subset_tsum_norm_expect_mul_inv_sub_pow_le {A S : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hAS : (#(A * S) : ℝ) ≤ K * #A) {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜}
    (hf : Summable fun y ↦ ‖f y‖ ^ (2 * m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, (#S : ℝ) / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T * T⁻¹,
        (Summable fun y ↦
          ‖𝔼 a ∈ A, f (y * x * a⁻¹) - 𝔼 a ∈ A, f (y * a⁻¹)‖ ^ (2 * m)) ∧
        ∑' y, ‖𝔼 a ∈ A, f (y * x * a⁻¹) - 𝔼 a ∈ A, f (y * a⁻¹)‖ ^ (2 * m) ≤
          ε ^ (2 * m) * ∑' y, ‖f y‖ ^ (2 * m) := by
  -- Apply the left-handed statement to `A⁻¹`, `S⁻¹` and `y ↦ f y⁻¹`.
  obtain ⟨T, hTS, hTcard, hT⟩ := exists_subset_tsum_norm_expect_inv_mul_sub_pow_le
    (A := A⁻¹) (S := S⁻¹) (K := K) hA.inv (by rwa [← mul_inv_rev, card_inv, card_inv]) hm
    (f := fun y ↦ f y⁻¹) ((Equiv.inv G).summable_iff.2 hf) hε
  refine ⟨T⁻¹, by simpa using inv_subset_inv hTS, by rwa [card_inv, ← card_inv S], fun x hx ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hT x (by rwa [inv_inv] at hx)
  simp only [expect_inv_index, mul_inv_rev, inv_inv] at hsum hle
  have hinv := (Equiv.inv G).tsum_eq fun y ↦ ‖f y‖ ^ (2 * m)
  simp only [Equiv.inv_apply] at hinv
  rw [hinv] at hle
  exact ⟨(Equiv.inv G).summable_iff.1 hsum, ((Equiv.inv G).tsum_eq _).symm.trans_le hle⟩

/-- **The uniform Croot–Sisask lemma for finite sets.** Let `A`, `S`, `B` and `W` be finite subsets
of a group, `A` and `W` nonempty, with `#(S * A) ≤ K * #A`, let `ε > 0`, and put
`m = ⌈max 1 (log (#B / #W))⌉₊`. Let `g y = 𝔼 w ∈ W, A.convolution B (y * w⁻¹) / #A`, the proportion
of pairs `(a, w) ∈ A × W` with `a⁻¹ * y * w⁻¹ ∈ B`. Then there is `T ⊆ S` with
`#S / (2 * K ^ ⌈256 e² m / ε²⌉₊) ≤ #T` such that `|g (x⁻¹ * y) - g y| ≤ ε` for every
`x ∈ T⁻¹ * T` and every `y`. -/
theorem exists_subset_abs_expect_convolution_sub_le {A S W : Finset G} (B : Finset G)
    (hA : A.Nonempty) (hW : W.Nonempty) {K : ℝ} (hSA : (#(S * A) : ℝ) ≤ K * #A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T ⊆ S,
      (#S : ℝ) / (2 * K ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (#B / #W))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T⁻¹ * T, ∀ y,
        |𝔼 w ∈ W, (A.convolution B (x⁻¹ * y * w⁻¹) : ℝ) / #A -
          𝔼 w ∈ W, (A.convolution B (y * w⁻¹) : ℝ) / #A| ≤ ε := by
  classical
  -- Pass to the countable subgroup generated by the four sets.
  obtain ⟨H, _, hsub⟩ :
      ∃ H : Subgroup G, Countable H ∧ (A : Set G) ∪ S ∪ (B ∪ W) ⊆ Set.range H.subtype :=
    ⟨_, (Subgroup.countable_closure ((A.countable_toSet.union S.countable_toSet).union
      (B.countable_toSet.union W.countable_toSet))).to_subtype, by simp⟩
  have hinj : Injective H.subtype := H.subtype_injective
  obtain ⟨A', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ A) ↦ hsub (.inl (.inl hx))
  obtain ⟨S', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ S) ↦ hsub (.inl (.inr hx))
  obtain ⟨B', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ B) ↦ hsub (.inr (.inl hx))
  obtain ⟨W', rfl⟩ := subset_range_iff.1 fun x (hx : x ∈ W) ↦ hsub (.inr (.inr hx))
  simp only [← image_mul, card_image_of_injective _ hinj] at hSA ⊢
  obtain ⟨T, hTS, hTcard, hT⟩ := exists_subset_abs_expect_convolution_sub_le_of_countable B'
    (image_nonempty.1 hA) (image_nonempty.1 hW) hSA hε
  refine ⟨T.image H.subtype, image_subset_image hTS, by rwa [card_image_of_injective _ hinj], ?_⟩
  rw [← image_inv, ← image_mul, forall_mem_image]
  intro x hx y
  simp only [expect_image hinj.injOn]
  by_cases hy : y ∈ H
  · lift y to H using hy
    have hconv (z : H) : (A'.image H.subtype).convolution (B'.image H.subtype) z =
      A'.convolution B' z := convolution_image hinj A' B' z
    simpa only [H.subtype_apply, ← H.coe_inv, ← H.coe_mul, hconv] using hT x hx y
  -- Off the subgroup both averages vanish.
  have h0 (z w : H) : (A'.image H.subtype).convolution (B'.image H.subtype) (z * y * w) = 0 := by
    rw [convolution_eq_zero, ← image_mul, mem_image]
    rintro ⟨u, -, hu⟩
    refine hy ((H.mul_mem_cancel_left z.property).1 ((H.mul_mem_cancel_right w.property).1 ?_))
    exact hu ▸ u.property
  have h1 (w : H) : (A'.image H.subtype).convolution (B'.image H.subtype) (y * (w : G)⁻¹) = 0 := by
    simpa only [H.coe_one, one_mul, H.coe_inv] using h0 1 w⁻¹
  have h2 (w : H) : (A'.image H.subtype).convolution (B'.image H.subtype)
      ((x : G)⁻¹ * y * (w : G)⁻¹) = 0 := by
    simpa only [H.coe_inv] using h0 x⁻¹ w⁻¹
  simpa only [H.subtype_apply, h1, h2, Nat.cast_zero, zero_div, expect_const_zero, sub_zero,
    abs_zero] using hε.le

end Group

/-! ### Additive groups

The proofs above pass through the multiplicative convolution `MeasureTheory.mconvolution`, which has
no additive form, so the additive statements are read off on `Multiplicative G`. -/

section Additive

variable {G 𝕜 : Type*} [AddGroup G] [RCLike 𝕜] [DecidableEq G]

/-- **The Croot–Sisask lemma for finite sets.** Let `A` and `S` be finite subsets of an additive
group, `A` nonempty, with `#(S + A) ≤ K * #A`, let `m ≥ 1`, let `∑ y, ‖f y‖ ^ (2m)` converge and
let `ε > 0`. Then there is `T ⊆ S` with `#S / (2 * K ^ ⌈256 m / ε²⌉₊) ≤ #T` such that translating
`g y = 𝔼 a ∈ A, f (-a + y)` on the left by any `x ∈ -T + T` moves it by at most `ε ‖f‖_{2m}` in
`ℓ^{2m}`: the sum `∑' y, ‖g (-x + y) - g y‖ ^ (2m)` converges and is at most
`ε ^ (2m) * ∑' y, ‖f y‖ ^ (2m)`. -/
theorem exists_subset_tsum_norm_expect_neg_add_sub_pow_le {A S : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hSA : (#(S + A) : ℝ) ≤ K * #A) {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜}
    (hf : Summable fun y ↦ ‖f y‖ ^ (2 * m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, (#S : ℝ) / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ -T + T,
        (Summable fun y ↦
          ‖𝔼 a ∈ A, f (-a + (-x + y)) - 𝔼 a ∈ A, f (-a + y)‖ ^ (2 * m)) ∧
        ∑' y, ‖𝔼 a ∈ A, f (-a + (-x + y)) - 𝔼 a ∈ A, f (-a + y)‖ ^ (2 * m) ≤
          ε ^ (2 * m) * ∑' y, ‖f y‖ ^ (2 * m) :=
  exists_subset_tsum_norm_expect_inv_mul_sub_pow_le (G := Multiplicative G) hA hSA hm hf hε

/-- **The right-handed Croot–Sisask lemma for finite sets.** Let `A` and `S` be finite subsets of an
additive group, `A` nonempty, with `#(A + S) ≤ K * #A`, let `m ≥ 1`, let `∑ y, ‖f y‖ ^ (2m)`
converge and let `ε > 0`. Then there is `T ⊆ S` with `#S / (2 * K ^ ⌈256 m / ε²⌉₊) ≤ #T` such that
translating `g y = 𝔼 a ∈ A, f (y + -a)` on the right by any `x ∈ T + -T` moves it by at most
`ε ‖f‖_{2m}` in `ℓ^{2m}`: the sum `∑' y, ‖g (y + x) - g y‖ ^ (2m)` converges and is at most
`ε ^ (2m) * ∑' y, ‖f y‖ ^ (2m)`. -/
theorem exists_subset_tsum_norm_expect_add_neg_sub_pow_le {A S : Finset G} (hA : A.Nonempty)
    {K : ℝ} (hAS : (#(A + S) : ℝ) ≤ K * #A) {m : ℕ} (hm : 1 ≤ m) {f : G → 𝕜}
    (hf : Summable fun y ↦ ‖f y‖ ^ (2 * m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ S, (#S : ℝ) / (2 * K ^ ⌈256 * (m : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ T + -T,
        (Summable fun y ↦
          ‖𝔼 a ∈ A, f (y + x + -a) - 𝔼 a ∈ A, f (y + -a)‖ ^ (2 * m)) ∧
        ∑' y, ‖𝔼 a ∈ A, f (y + x + -a) - 𝔼 a ∈ A, f (y + -a)‖ ^ (2 * m) ≤
          ε ^ (2 * m) * ∑' y, ‖f y‖ ^ (2 * m) :=
  exists_subset_tsum_norm_expect_mul_inv_sub_pow_le (G := Multiplicative G) hA hAS hm hf hε

/-- **The uniform Croot–Sisask lemma for finite sets.** Let `A`, `S`, `B` and `W` be finite subsets
of an additive group, `A` and `W` nonempty, with `#(S + A) ≤ K * #A`, let `ε > 0`, and put
`m = ⌈max 1 (log (#B / #W))⌉₊`. Let `g y = 𝔼 w ∈ W, A.addConvolution B (y + -w) / #A`, the
proportion of pairs `(a, w) ∈ A × W` with `-a + y + -w ∈ B`. Then there is `T ⊆ S` with
`#S / (2 * K ^ ⌈256 e² m / ε²⌉₊) ≤ #T` such that `|g (-x + y) - g y| ≤ ε` for every `x ∈ -T + T`
and every `y`. -/
theorem exists_subset_abs_expect_addConvolution_sub_le {A S W : Finset G} (B : Finset G)
    (hA : A.Nonempty) (hW : W.Nonempty) {K : ℝ} (hSA : (#(S + A) : ℝ) ≤ K * #A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T ⊆ S,
      (#S : ℝ) / (2 * K ^ ⌈256 * Real.exp 1 ^ 2 *
        (⌈max (1 : ℝ) (Real.log (#B / #W))⌉₊ : ℝ) / ε ^ 2⌉₊) ≤ #T ∧
      ∀ x ∈ -T + T, ∀ y,
        |𝔼 w ∈ W, (A.addConvolution B (-x + y + -w) : ℝ) / #A -
          𝔼 w ∈ W, (A.addConvolution B (y + -w) : ℝ) / #A| ≤ ε :=
  exists_subset_abs_expect_convolution_sub_le (G := Multiplicative G) B hA hW hSA hε

end Additive

attribute [to_additive existing exists_subset_tsum_norm_expect_neg_add_sub_pow_le]
  exists_subset_tsum_norm_expect_inv_mul_sub_pow_le
attribute [to_additive existing exists_subset_tsum_norm_expect_add_neg_sub_pow_le]
  exists_subset_tsum_norm_expect_mul_inv_sub_pow_le
attribute [to_additive existing exists_subset_abs_expect_addConvolution_sub_le]
  exists_subset_abs_expect_convolution_sub_le

end Finset
