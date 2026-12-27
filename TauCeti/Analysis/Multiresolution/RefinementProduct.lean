/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Data.Int.Factorization.Basic

/-!
# The infinite product of a quadrature mirror filter

A function `φ` that satisfies a refinement equation `φ = ∑ hₙ φ(2 · - n)` has a Fourier transform
with `φ̂(2ξ) = m(ξ) φ̂(ξ)`, where `m(ξ) = ½ ∑ hₙ exp(-2πinξ)`. If `m(0) = 1`, iterating this
suggests to look for `φ̂` as the infinite product `∏_{k ≥ 1} m(ξ / 2ᵏ)`. This file studies the
product.

If `m(ξ) = 1 + O(ξ)` at `0`, the product converges and satisfies `θ(2ξ) = m(ξ) θ(ξ)`, and it is
continuous if `m` is. The filters that belong to orthonormal wavelets are the *quadrature mirror
filters*, for which moreover `|m(ξ)|² + |m(ξ + 1/2)|² = 1`; for these `θ` vanishes at every nonzero
integer.

## Main definitions

* `TauCeti.IsQuadratureMirrorFilter m`: the conditions on the filter `m`.
* `TauCeti.refinementProduct m`: the function `ξ ↦ ∏_{k ≥ 1} m(ξ / 2ᵏ)`.

## Main statements

* `TauCeti.multipliable_refinementProduct`: convergence of the product.
* `TauCeti.refinementProduct_two_mul`: the equation `θ(2ξ) = m(ξ) θ(ξ)`.
* `TauCeti.eq_refinementProduct_smul`: up to a constant, the product is the only solution of this
  equation that is continuous at `0`.
* `TauCeti.continuous_refinementProduct`: the product is continuous.
* `TauCeti.refinementProduct_ne_zero_iff`: the product vanishes only where one of its factors does.
* `TauCeti.isQuadratureMirrorFilter_sum`: the symbol of a finite mask with sum `2` is a quadrature
  mirror filter as soon as it satisfies the quadrature identity.
* `TauCeti.IsQuadratureMirrorFilter.refinementProduct_intCast`: `θ(n) = 0` for integers `n ≠ 0`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, §§2.6–2.7.
* I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992, §6.2.
-/

public section

open Asymptotics Filter Real
open scoped ComplexConjugate FourierTransform Topology

namespace TauCeti

/-- A **quadrature mirror filter**: a continuous function `m : ℝ → ℂ` such that
`|m(ξ)|² + |m(ξ + 1/2)|² = 1` for every `ξ` and `m(ξ) = 1 + O(ξ)` as `ξ → 0`. The last condition
contains the normalization `m(0) = 1`, and it holds if `m(0) = 1` and `m` is differentiable at `0`.
The function `m` itself need not be periodic; `|m|²` has period `1`. -/
structure IsQuadratureMirrorFilter (m : ℝ → ℂ) : Prop where
  /-- The filter is continuous. -/
  continuous : Continuous m
  /-- The quadrature identity. -/
  norm_sq_add_norm_sq : ∀ ξ, ‖m ξ‖ ^ 2 + ‖m (ξ + 1 / 2)‖ ^ 2 = 1
  /-- The filter is `1` at `0`, to first order. -/
  isBigO_sub_one : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ

/-- The infinite product `∏_{k ≥ 1} m(ξ / 2ᵏ)` of the dyadic dilates of a filter `m`. -/
noncomputable def refinementProduct (m : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∏' k : ℕ, m (ξ / 2 ^ (k + 1))

theorem refinementProduct_def (m : ℝ → ℂ) (ξ : ℝ) :
    refinementProduct m ξ = ∏' k : ℕ, m (ξ / 2 ^ (k + 1)) :=
  (rfl)

/-- If `m(-ξ)` is the conjugate of `m(ξ)`, the same holds for the product. -/
theorem refinementProduct_neg {m : ℝ → ℂ} (hm : ∀ ξ, m (-ξ) = conj (m ξ)) (ξ : ℝ) :
    refinementProduct m (-ξ) = conj (refinementProduct m ξ) := by
  simp only [refinementProduct_def, neg_div, hm]
  exact ((Homeomorph.isClosedEmbedding Complex.conjCLE.toHomeomorph).map_tprod _
    (g := starRingEnd ℂ)).symm

variable {m : ℝ → ℂ}

/-- Locally uniformly in `ξ`, the factors of the product differ from `1` by a geometric sequence. -/
private theorem exists_norm_sub_one_le (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) (R : ℝ) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ ξ ∈ Metric.ball (0 : ℝ) R,
      ‖m (ξ / 2 ^ (k + 1)) - 1‖ ≤ C * (1 / 2) ^ k := by
  obtain ⟨C, hC, hb⟩ := hm.exists_nonneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hb.bound
  have hlim : Tendsto (fun k : ℕ ↦ |R| * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul |R|
  refine ⟨C * |R|, (hlim.eventually_lt_const hε).mono fun k hk ξ hξ ↦ ?_⟩
  have hξ' : ‖ξ / 2 ^ (k + 1)‖ ≤ |R| * (1 / 2) ^ k := by
    rw [mem_ball_zero_iff] at hξ
    rw [norm_div, norm_pow, Real.norm_ofNat, div_eq_mul_inv, one_div, inv_pow]
    gcongr
    · exact hξ.le.trans (le_abs_self R)
    · norm_num
    · simp
  refine (hball _ (mem_ball_zero_iff.2 (hξ'.trans_lt hk))).trans ?_
  rw [mul_assoc]
  gcongr

private theorem summable_norm_sub_one (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) (ξ : ℝ) :
    Summable fun k : ℕ ↦ ‖m (ξ / 2 ^ (k + 1)) - 1‖ := by
  obtain ⟨C, hC⟩ := exists_norm_sub_one_le hm (‖ξ‖ + 1)
  refine .of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left C)
    (hC.mono fun k hk ↦ ?_)
  simpa using hk ξ (by simp)

/-- The product `∏_{k ≥ 1} m(ξ / 2ᵏ)` converges if `m(ξ) = 1 + O(ξ)` at `0`. -/
theorem multipliable_refinementProduct (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) (ξ : ℝ) :
    Multipliable fun k : ℕ ↦ m (ξ / 2 ^ (k + 1)) := by
  simpa using multipliable_one_add_of_summable (summable_norm_sub_one hm ξ)

/-- The infinite product is `1` at `0` if `m(0) = 1`. -/
@[simp]
theorem refinementProduct_zero (h : m 0 = 1) : refinementProduct m 0 = 1 := by
  simp [refinementProduct_def, h]

/-- The refinement equation on the Fourier side: if `m(ξ) = 1 + O(ξ)` at `0`, the infinite product
`θ` of `m` satisfies `θ(2ξ) = m(ξ) θ(ξ)`. -/
theorem refinementProduct_two_mul (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) (ξ : ℝ) :
    refinementProduct m (2 * ξ) = m ξ * refinementProduct m ξ := by
  have h (k : ℕ) : 2 * ξ / 2 ^ (k + 1) = ξ / 2 ^ k := by rw [pow_succ']; field_simp
  simp only [refinementProduct_def, h]
  rw [tprod_eq_zero_mul' (multipliable_refinementProduct hm ξ)]
  simp

/-- Iteration of the equation `θ(2ξ) = m(ξ) θ(ξ)`. -/
private theorem eq_prod_smul_div {E : Type*} [MulAction ℂ E] {θ : ℝ → E}
    (h : ∀ ξ, θ (2 * ξ) = m ξ • θ ξ) (J : ℕ) (ξ : ℝ) :
    θ ξ = (∏ k ∈ Finset.range J, m (ξ / 2 ^ (k + 1))) • θ (ξ / 2 ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.prod_range_succ, mul_smul, ← h, ih, pow_succ]
    congr 2
    field_simp

/-- If `m(ξ) = 1 + O(ξ)` at `0`, the infinite product of `m` splits into its first `J` factors and
the product at `ξ / 2ᴶ`. -/
theorem prod_mul_refinementProduct_div (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) (J : ℕ) (ξ : ℝ) :
    (∏ k ∈ Finset.range J, m (ξ / 2 ^ (k + 1))) * refinementProduct m (ξ / 2 ^ J) =
      refinementProduct m ξ :=
  (eq_prod_smul_div (refinementProduct_two_mul hm) J ξ).symm

/-- **Uniqueness of the infinite product.** If `m(ξ) = 1 + O(ξ)` at `0`, a function `θ` that is
continuous at `0` and satisfies `θ(2ξ) = m(ξ) θ(ξ)` is the infinite product of `m` times `θ(0)`. -/
theorem eq_refinementProduct_smul {E : Type*} [TopologicalSpace E] [T2Space E] [MulAction ℂ E]
    [ContinuousSMul ℂ E] (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) {θ : ℝ → E}
    (hθ : ContinuousAt θ 0) (h : ∀ ξ, θ (2 * ξ) = m ξ • θ ξ) (ξ : ℝ) :
    θ ξ = refinementProduct m ξ • θ 0 := by
  have hlim : Tendsto (fun J : ℕ ↦ ξ / 2 ^ J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hprod := (multipliable_refinementProduct hm ξ).hasProd.tendsto_prod_nat.smul
    (hθ.tendsto.comp hlim)
  rw [← refinementProduct_def] at hprod
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun J ↦ eq_prod_smul_div h J ξ) hprod

/-- The infinite product is continuous if `m` is continuous and `m(ξ) = 1 + O(ξ)` at `0`. -/
theorem continuous_refinementProduct (hc : Continuous m)
    (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) :
    Continuous (refinementProduct m) := by
  refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
  obtain ⟨C, hC⟩ := exists_norm_sub_one_le hm (‖ξ‖ + 1)
  have hcont (k : ℕ) : Continuous fun ξ : ℝ ↦ m (ξ / 2 ^ (k + 1)) :=
    hc.comp (continuous_id.div_const _)
  have h := ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left C).hasProdLocallyUniformlyOn_nat_one_add
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := ‖ξ‖ + 1)) hC
      fun k ↦ ((hcont k).sub continuous_const).continuousOn
  simp only [add_sub_cancel] at h
  exact (h.tendstoLocallyUniformlyOn_finsetRange.continuousOn (.of_forall fun N ↦
    (continuous_finsetProd _ fun k _ ↦ hcont k).continuousOn)).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))

/-- If `m(ξ) = 1 + O(ξ)` at `0`, the infinite product vanishes only where one of its factors
does. -/
theorem refinementProduct_ne_zero_iff (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) {ξ : ℝ} :
    refinementProduct m ξ ≠ 0 ↔ ∀ k : ℕ, m (ξ / 2 ^ (k + 1)) ≠ 0 := by
  refine ⟨fun h k hk ↦ h ?_, fun h ↦ ?_⟩
  · rw [← prod_mul_refinementProduct_div hm (k + 1) ξ,
      Finset.prod_eq_zero (Finset.self_mem_range_succ k) hk, zero_mul]
  · simpa [refinementProduct_def] using
      tprod_one_add_ne_zero_of_summable (by simpa using h) (summable_norm_sub_one hm ξ)

/-- If `m(ξ) = 1 + O(ξ)` at `0` and `m` has no zero in `[-r, r]`, its infinite product has no zero
in `[-2r, 2r]`. -/
theorem refinementProduct_ne_zero_of_abs_le
    (hm : (fun ξ ↦ m ξ - 1) =O[𝓝 0] fun ξ ↦ ξ) {r : ℝ} (h : ∀ ξ, |ξ| ≤ r → m ξ ≠ 0) {ξ : ℝ}
    (hξ : |ξ| ≤ 2 * r) : refinementProduct m ξ ≠ 0 := by
  refine (refinementProduct_ne_zero_iff hm).2 fun k ↦ h _ ?_
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1)), div_le_iff₀ (by positivity),
    pow_succ]
  nlinarith [abs_nonneg ξ]

/-- The filter `cos(πξ)` is a quadrature mirror filter. It is, up to the phase `exp(-πiξ)`, the
filter `(1 + exp(-2πiξ)) / 2` of the Haar refinement equation `φ = φ(2 ·) + φ(2 · - 1)`. -/
theorem isQuadratureMirrorFilter_cos : IsQuadratureMirrorFilter fun ξ ↦ (Real.cos (π * ξ) : ℂ) where
  continuous := by fun_prop
  norm_sq_add_norm_sq ξ := by
    rw [mul_add, mul_one_div, Real.cos_add_pi_div_two]
    simp only [Complex.norm_real, norm_eq_abs, sq_abs, abs_neg, Real.cos_sq_add_sin_sq]
  isBigO_sub_one := by
    have h : DifferentiableAt ℝ (fun ξ : ℝ ↦ (Real.cos (π * ξ) : ℂ)) 0 := by fun_prop
    simpa using h.isBigO_sub

/-- The symbol `½ ∑ₙ hₙ exp(-2πinξ)` of a finite mask with sum `2` is a quadrature mirror filter as
soon as it satisfies the quadrature identity. -/
theorem isQuadratureMirrorFilter_sum {s : Finset ℤ} {h : ℤ → ℂ} (hsum : ∑ n ∈ s, h n = 2)
    (hq : ∀ ξ : ℝ, ‖(1 / 2 * ∑ n ∈ s, h n * 𝐞 (-(n * ξ)) : ℂ)‖ ^ 2 +
      ‖(1 / 2 * ∑ n ∈ s, h n * 𝐞 (-(n * (ξ + 1 / 2))) : ℂ)‖ ^ 2 = 1) :
    IsQuadratureMirrorFilter fun ξ ↦ 1 / 2 * ∑ n ∈ s, h n * 𝐞 (-(n * ξ)) where
  continuous := by fun_prop
  norm_sq_add_norm_sq := hq
  isBigO_sub_one := by
    have hd : DifferentiableAt ℝ (fun ξ : ℝ ↦ (1 / 2 * ∑ n ∈ s, h n * 𝐞 (-(n * ξ)) : ℂ)) 0 := by
      simp only [fourierChar_apply]
      fun_prop
    simpa [hsum] using hd.isBigO_sub

namespace IsQuadratureMirrorFilter

/-- A quadrature mirror filter is `1` at `0`. -/
theorem map_zero_eq_one (hm : IsQuadratureMirrorFilter m) : m 0 = 1 := by
  obtain ⟨C, hC⟩ := hm.isBigO_sub_one.bound
  simpa [sub_eq_zero] using hC.self_of_nhds

/-- The square modulus of a quadrature mirror filter has period `1`. -/
theorem periodic_norm_sq (hm : IsQuadratureMirrorFilter m) :
    Function.Periodic (fun ξ ↦ ‖m ξ‖ ^ 2) 1 := fun ξ ↦ by
  have h₁ := hm.norm_sq_add_norm_sq ξ
  have h₂ := hm.norm_sq_add_norm_sq (ξ + 1 / 2)
  rw [add_assoc, add_halves] at h₂
  simp only
  linarith

/-- A quadrature mirror filter vanishes at the half-integers that are not integers. -/
theorem map_intCast_div_two_eq_zero_of_odd (hm : IsQuadratureMirrorFilter m) {n : ℤ}
    (hn : Odd n) : m (n / 2) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  have h₀ : ‖m (0 + 1 / 2)‖ ^ 2 = 0 := by
    have := hm.norm_sq_add_norm_sq 0
    rw [hm.map_zero_eq_one, norm_one] at this
    linarith
  have h := hm.periodic_norm_sq.int_mul k (0 + 1 / 2)
  simp only [h₀, mul_one] at h
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← h]
  congr 3
  push_cast
  ring

/-- The infinite product of a quadrature mirror filter vanishes at every nonzero integer. -/
theorem refinementProduct_intCast (hm : IsQuadratureMirrorFilter m) {n : ℤ} (hn : n ≠ 0) :
    refinementProduct m n = 0 := by
  obtain ⟨j, l, hl, rfl⟩ := Int.exists_eq_two_pow_mul_odd hn
  by_contra h
  refine (refinementProduct_ne_zero_iff hm.isBigO_sub_one).1 h j ?_
  rw [← hm.map_intCast_div_two_eq_zero_of_odd hl]
  congr 1
  push_cast
  field_simp
  ring

end IsQuadratureMirrorFilter

end TauCeti
