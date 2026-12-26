/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hölder duality for extended nonnegative series

Bounds on pairings against families with finite `ℓ^q` norm control the `ℓ^p` norm for
conjugate exponents. This transfers bilinear inequalities for nonnegative kernels to
operator bounds, including when the input sequences or the pairing bound take infinite values.

The `ℓ^p` norm of a finite family `f` with `∑ fᵢ ^ p < ∞` is attained by the explicit weights
`gᵢ = fᵢ ^ (p - 1) / (∑ⱼ fⱼ ^ p) ^ (1 / q)`, which lie in the unit ball of `ℓ^q`
(`ENNReal.sum_mul_rpow_sub_one_mul_inv_eq`, `ENNReal.sum_rpow_sub_one_mul_inv_rpow_le_one`).
These weights are explicit functions of `f`, so they remain measurable when `f` depends
measurably on a parameter; this is what norming a mixed norm `Lʳ(ℓ^p)` requires. Scaled by a
power of the norm, they give the test vectors of a mixed-norm duality argument
(`ENNReal.sum_rpow_mul_mul_eq`, `ENNReal.sum_rpow_mul_rpow_le`). Every `ℓ^p` sum
is the supremum of such finite sums with the terms truncated at finite heights
(`ENNReal.tsum_rpow_eq_iSup_sum_min_rpow`). Hölder's inequality for a finite sum whose second factor
carries the power `p - 1` reads `∑ᵢ xᵢ yᵢ ^ (p - 1) ≤ ‖x‖ₚ ‖y‖ₚ ^ (p - 1)`, including `p = 1`
(`ENNReal.sum_mul_rpow_sub_one_le`). For `p = 2` and terms with `rᵢ ^ 2 ≤ fᵢ * gᵢ` it is the
Cauchy–Schwarz inequality `(∑ᵢ rᵢ) ^ 2 ≤ (∑ᵢ fᵢ) * ∑ᵢ gᵢ`
(`ENNReal.sum_sq_le_sum_mul_sum_of_sq_le_mul`).
-/

public section

open scoped ENNReal

namespace ENNReal

/-- A bound on the pairing against every family of finite `ℓ^q` norm bounds the `ℓ^p` norm
of an extended nonnegative family, for conjugate exponents `p` and `q`. In particular, the
conclusion gives finiteness of the `ℓ^p` norm whenever the pairing bound is finite. -/
theorem rpow_tsum_le_of_forall_tsum_mul_le {ι : Type*} {f : ι → ℝ≥0∞} {C : ℝ≥0∞}
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : ∀ g : ι → ℝ≥0∞, (∑' i, g i ^ q) ≠ ∞ →
      ∑' i, f i * g i ≤ C * (∑' i, g i ^ q) ^ q⁻¹) :
    (∑' i, f i ^ p) ^ p⁻¹ ≤ C := by
  classical
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- Testing a single coordinate gives finiteness before testing with powers of `f`.
  have hf (i : ι) : f i ≤ C := by
    let g : ι → ℝ≥0∞ := Pi.single i 1
    have hg : (∑' j, g j ^ q) = 1 := by
      rw [tsum_eq_single i (fun j hj ↦ by simp [g, Pi.single_eq_of_ne hj, hpq.symm.pos])]
      simp [g]
    have hfg : (∑' j, f j * g j) = f i := by
      rw [tsum_eq_single i (fun j hj ↦ by simp [g, Pi.single_eq_of_ne hj])]
      simp [g]
    simpa only [hfg, hg, one_rpow, mul_one] using h g (hg.trans_ne one_ne_top)
  rw [rpow_inv_le_iff hpq.pos, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set S := ∑ i ∈ s, f i ^ p
  have hS : S ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦
    rpow_ne_top_of_nonneg hpq.nonneg (ne_top_of_le_ne_top hC (hf i))
  let g : ι → ℝ≥0∞ := (↑s : Set ι).indicator (fun i ↦ f i ^ (p - 1))
  have hg : (∑' i, g i ^ q) = S := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp [g, hi, hpq.symm.pos])]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [g, hi, ← rpow_mul, hpq.sub_one_mul_conj]
  have hfg : (∑' i, f i * g i) = S := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp [g, hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem hi]
      nth_rw 1 [← rpow_one (f i)]
      rw [← rpow_add_of_nonneg _ _ zero_le_one hpq.sub_one_pos.le, add_comm (1 : ℝ),
        sub_add_cancel]
  have hS' : S ≤ C * S ^ q⁻¹ := by simpa only [hg, hfg] using h g (hg.trans_ne hS)
  rw [← rpow_inv_le_iff hpq.pos, ← hpq.symm.one_sub_inv]
  exact rpow_one_sub_le_of_le_mul_rpow (inv_lt_one_of_one_lt₀ hpq.symm.lt) hS hS'

/-- An `ℓ^p` bound for the image of a family under a nonnegative matrix follows from the
corresponding bilinear bound tested against families of finite `ℓ^q` norm. -/
theorem tsum_rpow_tsum_mul_le_of_forall_tsum_tsum_mul_le {ι κ : Type*} {k : ι → κ → ℝ≥0∞}
    {a : ι → ℝ≥0∞} {C : ℝ≥0∞} {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : ∀ b : κ → ℝ≥0∞, (∑' j, b j ^ q) ≠ ∞ →
      ∑' i, ∑' j, k i j * a i * b j ≤ C * (∑' i, a i ^ p) ^ p⁻¹ * (∑' j, b j ^ q) ^ q⁻¹) :
    ∑' j, (∑' i, k i j * a i) ^ p ≤ C ^ p * ∑' i, a i ^ p := by
  have h' := rpow_tsum_le_of_forall_tsum_mul_le (f := fun j ↦ ∑' i, k i j * a i) hpq
    (C := C * (∑' i, a i ^ p) ^ p⁻¹) (fun b hb ↦ by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      exact h b hb)
  rwa [rpow_inv_le_iff hpq.pos, mul_rpow_of_nonneg _ _ hpq.nonneg,
    rpow_inv_rpow hpq.ne_zero] at h'

/-- The explicit weights `gᵢ = fᵢ ^ (p - 1) / (∑ⱼ fⱼ ^ p) ^ (1 / q)` attain the `ℓ^p` norm of a
finite family `f` with finite `∑ fᵢ ^ p`: `∑ᵢ fᵢ gᵢ = (∑ᵢ fᵢ ^ p) ^ (1 / p)`. They lie in the
unit ball of `ℓ^q` by `ENNReal.sum_rpow_sub_one_mul_inv_rpow_le_one`. -/
theorem sum_mul_rpow_sub_one_mul_inv_eq {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : ∑ i ∈ s, f i ^ p ≠ ∞) :
    ∑ i ∈ s, f i * (f i ^ (p - 1) * ((∑ j ∈ s, f j ^ p) ^ (1 / q))⁻¹) =
      (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hpow (x : ℝ≥0∞) : x * x ^ (p - 1) = x ^ p := by
    have := rpow_add_of_nonneg (x := x) 1 (p - 1) zero_le_one hpq.sub_one_pos.le
    rwa [rpow_one, add_sub_cancel, eq_comm] at this
  simp_rw [← mul_assoc, hpow, ← Finset.sum_mul]
  set S := ∑ j ∈ s, f j ^ p
  rcases eq_or_ne S 0 with h0 | h0
  · simp [h0, zero_rpow_of_pos (inv_pos.2 hpq.pos)]
  -- `S = S ^ (1 / p) S ^ (1 / q)`, since the exponents add up to one.
  have hS : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← rpow_add _ _ h0 hf, hpq.one_div_add_one_div, div_one, rpow_one]
  calc S * (S ^ (1 / q))⁻¹ = S ^ (1 / p) * S ^ (1 / q) * (S ^ (1 / q))⁻¹ :=
        congr($hS * (S ^ (1 / q))⁻¹)
    _ = S ^ (1 / p) := ENNReal.mul_inv_cancel_right (rpow_pos (pos_iff_ne_zero.2 h0) hf).ne'
      (rpow_ne_top_of_nonneg hpq.symm.one_div_nonneg hf)

/-- The weights `fᵢ ^ (p - 1) / (∑ⱼ fⱼ ^ p) ^ (1 / q)` of
`ENNReal.sum_mul_rpow_sub_one_mul_inv_eq` lie in the unit ball of `ℓ^q`. -/
theorem sum_rpow_sub_one_mul_inv_rpow_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞}
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑ i ∈ s, (f i ^ (p - 1) * ((∑ j ∈ s, f j ^ p) ^ (1 / q))⁻¹) ^ q ≤ 1 := by
  simp_rw [mul_rpow_of_nonneg _ _ hpq.symm.nonneg, ← rpow_mul, hpq.sub_one_mul_conj, inv_rpow,
    ← rpow_mul, one_div_mul_cancel hpq.symm.ne_zero, rpow_one, ← Finset.sum_mul]
  exact ENNReal.mul_inv_le_one _

/-- Scaling the norming weights `wₖ = xₖ ^ (q - 1) / X ^ (q - 1)` of
`ENNReal.sum_mul_rpow_sub_one_mul_inv_eq` by `X ^ (p - 1)`, where
`X = (∑ₖ xₖ ^ q) ^ (1 / q)` is finite, gives a test vector `φₖ = X ^ (p - 1) wₖ` that pairs with
`x` to `X ^ p`: `∑ₖ φₖ xₖ = X ^ p`. Its `ℓ^{q'}` norm is bounded by
`ENNReal.sum_rpow_mul_rpow_le`. -/
theorem sum_rpow_mul_mul_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p q : ℝ} (hp : 1 ≤ p)
    (hq : 1 < q) (hx : ∑ i ∈ s, x i ^ q ≠ ∞) :
    ∑ i ∈ s, ((∑ j ∈ s, x j ^ q) ^ q⁻¹) ^ (p - 1) *
        (x i ^ (q - 1) * ((∑ j ∈ s, x j ^ q) ^ (1 / (q / (q - 1))))⁻¹) * x i =
      ((∑ j ∈ s, x j ^ q) ^ q⁻¹) ^ p := by
  have hqq' : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have h := sum_mul_rpow_sub_one_mul_inv_eq (s := s) (f := x) hqq' hx
  rw [one_div q] at h
  set X := (∑ j ∈ s, x j ^ q) ^ q⁻¹
  have hXp := rpow_add_of_nonneg (x := X) 1 (p - 1) zero_le_one (by linarith)
  rw [add_sub_cancel, rpow_one] at hXp
  rw [hXp, mul_comm, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The test vector `φₖ = X ^ (p - 1) wₖ` of `ENNReal.sum_rpow_mul_mul_eq`, with
`X = (∑ₖ xₖ ^ q) ^ (1 / q)`, has `ℓ^{q'}` norm at most `X ^ (p - 1)`, for the conjugate exponents
`q' = q / (q - 1)` and `p' = p / (p - 1)`: `(∑ₖ φₖ ^ q') ^ (p' / q') ≤ X ^ p`. -/
theorem sum_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) :
    (∑ i ∈ s, (((∑ j ∈ s, x j ^ q) ^ q⁻¹) ^ (p - 1) *
        (x i ^ (q - 1) * ((∑ j ∈ s, x j ^ q) ^ (1 / (q / (q - 1))))⁻¹)) ^ (q / (q - 1))) ^
        (p / (p - 1) / (q / (q - 1))) ≤ ((∑ j ∈ s, x j ^ q) ^ q⁻¹) ^ p := by
  have hpp' : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqq' : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  set X := (∑ j ∈ s, x j ^ q) ^ q⁻¹
  rw [Finset.sum_congr rfl fun i _ ↦ mul_rpow_of_nonneg (X ^ (p - 1)) _
    hqq'.symm.nonneg, ← Finset.mul_sum]
  calc ((X ^ (p - 1)) ^ (q / (q - 1)) * ∑ i ∈ s,
        (x i ^ (q - 1) * ((∑ j ∈ s, x j ^ q) ^ (1 / (q / (q - 1))))⁻¹) ^ (q / (q - 1))) ^
          (p / (p - 1) / (q / (q - 1)))
      ≤ ((X ^ (p - 1)) ^ (q / (q - 1)) * 1) ^ (p / (p - 1) / (q / (q - 1))) := by
        gcongr
        exact sum_rpow_sub_one_mul_inv_rpow_le_one hqq'
    _ = X ^ p := by
        rw [mul_one, ← rpow_mul, ← rpow_mul, mul_div_cancel₀ _ hqq'.symm.ne_zero,
          hpp'.sub_one_mul_conj]

/-- **Hölder's inequality against a power.** For `1 ≤ p` and finite families `x`, `y`,
`∑ᵢ xᵢ yᵢ ^ (p - 1) ≤ (∑ᵢ xᵢ ^ p) ^ (1 / p) (∑ᵢ yᵢ ^ p) ^ ((p - 1) / p)`. -/
theorem sum_mul_rpow_sub_one_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ≥0∞) {p : ℝ}
    (hp : 1 ≤ p) :
    ∑ i ∈ s, x i * y i ^ (p - 1) ≤
      (∑ i ∈ s, x i ^ p) ^ p⁻¹ * (∑ i ∈ s, y i ^ p) ^ ((p - 1) / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  refine (inner_le_Lp_mul_Lq s x (fun i ↦ y i ^ (p - 1)) hpq).trans_eq ?_
  simp only [← rpow_mul, hpq.sub_one_mul_conj, one_div, inv_div]

/-- **Cauchy–Schwarz inequality** for finite sums in `ℝ≥0∞`: if `r i ^ 2 ≤ f i * g i` for all
`i ∈ s`, then `(∑ i ∈ s, r i) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i`. This is the analogue of
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, which does not apply to `ℝ≥0∞`. -/
theorem sum_sq_le_sum_mul_sum_of_sq_le_mul {ι : Type*} (s : Finset ι) {r f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, r i ^ 2 ≤ f i * g i) :
    (∑ i ∈ s, r i) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  have hsq (x : ℝ≥0∞) : (x ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) = x := rpow_inv_rpow two_ne_zero x
  rw [sq_le_mul_iff]
  calc ∑ i ∈ s, r i
      ≤ ∑ i ∈ s, f i ^ (2 : ℝ)⁻¹ * g i ^ (2 : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i hi ↦ sq_le_mul_iff.1 (h i hi)
    _ ≤ (∑ i ∈ s, f i) ^ (2 : ℝ)⁻¹ * (∑ i ∈ s, g i) ^ (2 : ℝ)⁻¹ := by
        simpa only [hsq, one_div] using inner_le_Lp_mul_Lq s
          (fun i ↦ f i ^ (2 : ℝ)⁻¹) (fun i ↦ g i ^ (2 : ℝ)⁻¹) Real.HolderConjugate.two_two

/-- An `ℓ^p` sum is the supremum of its finite partial sums with every term truncated at a
finite height. -/
theorem tsum_rpow_eq_iSup_sum_min_rpow {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∑' i, f i ^ p = ⨆ n : Finset ι × ℕ, ∑ i ∈ n.1, min (f i) n.2 ^ p := by
  rw [_root_.tsum_eq_iSup_sum, iSup_prod]
  refine iSup_congr fun s ↦ ?_
  rw [← finsetSum_iSup_of_monotone fun i M N hMN ↦ by dsimp only; gcongr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← iSup_rpow_of_pos hp, ← inf_iSup_eq, iSup_natCast, inf_top_eq]

end ENNReal
