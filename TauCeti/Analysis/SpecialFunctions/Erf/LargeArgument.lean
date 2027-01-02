/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Iterated
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RemainderBounds
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Expansions of the complementary error function and its repeated integrals for large argument

As `z → ∞` in `|arg z| ≤ 3π/4 − δ`, for every `δ > 0` and every `n ∈ ℕ` (DLMF 7.18.14),

`iⁿ erfc(z) ∼ (2/√π) e^{−z²} / (2z)^{n+1} ∑ (−1)^m (2m+n)! / (n! m! (2z)^{2m})`.

Up to an elementary factor, `iⁿ erfc(z)` is `U(n + ½, √2 z)`, for Weber's parabolic cylinder
function `U`, and the expansion is the case `a = n + ½` of DLMF 12.9.1. The case `n = 0` is the
expansion of `erfc` (DLMF 7.12.1),

`√π z e^{z²} erfc z ∼ ∑ (−1)^m (½)_m z^{−2m}`,

which on the positive axis gives the corresponding expansion of the real function
`TauCeti.Real.erfc`. In the opposite sector `|arg (−z)| ≤ 3π/4 − δ` the same series represents
`√π z e^{z²} (erfc z − 2)`.

The series diverges for every `z ≠ 0`, so its use depends on a bound for the remainder after `N`
terms. For `erfc` in the open right half-plane, `√π erfc z = Γ(½, z²)`, and the bounds for the
incomplete Gamma function at `a = ½` give (DLMF §7.12(i)) a bound by the first neglected term
`(½)_N |z|^{−2N}` for `|arg z| ≤ π/4`, and by `csc(2 |arg z|)` times that term for
`0 < |arg z| < π/2`. For real `z > 0` the remainder lies between `0` and the first neglected term,
so the partial sums are alternately upper and lower bounds.

## Main results

* `TauCeti.isBigO_iteratedErfc_sub_sum`: the expansion of `iⁿ erfc` in the sector, with its
  remainder.
* `TauCeti.isEquivalent_iteratedErfc`: the leading behaviour of `iⁿ erfc` in the sector.
* `TauCeti.Complex.isBigO_erfc_sub_sum`: the expansion of `erfc` in the sector, with its remainder.
* `TauCeti.Complex.isBigO_mul_faddeeva_I_mul_sub_sum`: the expansion in the closed right half-plane,
  for the Faddeeva function `w(iz) = e^{z²} erfc z`.
* `TauCeti.Complex.isBigO_log_mul_faddeeva_add`: `log (√π z w(iz)) = −1/(2z²) + O(|z|⁻⁴)` there.
* `TauCeti.Complex.isBigO_erfc_sub_two_sub_sum`: the expansion of `erfc` in the opposite sector.
* `TauCeti.Real.isBigO_erfc_sub_sum`: the expansion of `erfc` as `x → +∞` along the real axis.
* `TauCeti.Complex.norm_erfc_sub_sum_le`: the remainder for `erfc`, `|arg z| ≤ π/4`.
* `TauCeti.Complex.norm_erfc_sub_sum_le_mul`: the remainder for `erfc`, `0 < |arg z| < π/2`.
* `TauCeti.Real.erfc_sub_sum_mem_uIcc`: the remainder on the positive axis, with its sign.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.12(i)](https://dlmf.nist.gov/7.12.i),
  equation 7.12.1, and [§7.18(vi)](https://dlmf.nist.gov/7.18.vi), equation 7.18.14.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §2.2, pp. 18–19.
-/

public section

open Asymptotics Bornology Complex Filter Finset

open scoped Nat Real Topology

namespace TauCeti

/-- `(√π/2) (2z)^{n+1} e^{z²} iⁿ erfc(z) = e^{w²/4} w^{n+1} U(n + ½, w)` at `w = √2 z`. -/
private theorem mul_iteratedErfc_eq_parabolicCylinderU (n : ℕ) (z : ℂ) :
    cexp ((√2 * z) ^ 2 / 4) * (√2 * z) ^ ((n + 1 / 2 : ℂ) + 1 / 2) *
        parabolicCylinderU (n + 1 / 2) (√2 * z) =
      √π / 2 * (2 * z) ^ (n + 1) * cexp (z ^ 2) * iteratedErfc n z := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hexp : cexp (z ^ 2) * cexp (-(z ^ 2 / 2)) = cexp (z ^ 2 / 2) := by
    rw [← Complex.exp_add]
    ring_nf
  have hpow : (2 * z) ^ (n + 1) = (√2 : ℂ) ^ (n + 1) * (√2 * z) ^ (n + 1) := by
    rw [← mul_pow, ← mul_assoc, ← sq, sq_ofReal_sqrt_two]
  rw [iteratedErfc_eq_parabolicCylinderU, sq_ofReal_sqrt_two_mul_div_four, add_assoc, add_halves,
    ← Nat.cast_succ, cpow_natCast, ← hexp, hpow]
  field_simp

/-- **The expansion of `iⁿ erfc` for large argument** (DLMF 7.18.14): for every `n`, every
`δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`(√π/2) (2z)^{n+1} e^{z²} iⁿ erfc(z) − ∑_{m<N} (−1)^m (2m+n)! / (n! m! (2z)^{2m})` is
`O(|z|^{−2N})`. -/
theorem isBigO_iteratedErfc_sub_sum (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => √π / 2 * (2 * z) ^ (n + 1) * cexp (z ^ 2) * iteratedErfc n z -
        ∑ m ∈ range N, (-1) ^ m * (2 * m + n)! / (n ! * m ! * (2 * z) ^ (2 * m)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) := by
  have hscale : Tendsto (fun z : ℂ => (√2 : ℂ) * z) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}) :=
    tendsto_const_mul_cobounded_sector (ofReal_sqrt_ne_zero two_pos) fun z hz _ => by
      rwa [arg_ofReal_mul (Real.sqrt_pos.2 two_pos)]
  refine (((isBigO_parabolicCylinderU_sub_sum (n + 1 / 2) hδ N).comp_tendsto hscale).congr_left
    fun z => ?_).trans ?_
  · simp only [Function.comp_apply, mul_iteratedErfc_eq_parabolicCylinderU]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hpow : (2 * (√2 * z) ^ 2) ^ m = (2 * z) ^ (2 * m) := by
      rw [mul_pow (√2 : ℂ), sq_ofReal_sqrt_two, pow_mul]
      ring
    rw [show (1 / 2 + (n + 1 / 2) : ℂ) = n + 1 by ring, hpow, add_comm (2 * m) n,
      ← factorial_mul_ascPochhammer, mul_left_comm, mul_assoc (n ! : ℂ), mul_div_mul_left _ _ hn]
  · exact (isBigO_norm_comp_rpow_norm_rpow_cobounded
      (isBigO_self_const_mul (ofReal_sqrt_ne_zero two_pos) _ _) (by simp)).mono inf_le_left

/-- **The leading behaviour of `iⁿ erfc`** (DLMF 7.18.14): as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`iⁿ erfc(z) ∼ (2/√π) e^{−z²} / (2z)^{n+1}`. -/
theorem isEquivalent_iteratedErfc (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    iteratedErfc n ~[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}]
      fun z => 2 / √π * cexp (-z ^ 2) / (2 * z) ^ (n + 1) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hdecay : Tendsto (fun z : ℂ => ‖z‖ ^ (-(2 * (1 : ℕ) : ℝ)))
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}) (𝓝 0) :=
    (tendsto_norm_rpow_cobounded (by norm_num)).mono_left inf_le_left
  have hlim := ((isBigO_iteratedErfc_sub_sum n hδ 1).trans_tendsto hdecay).add_const 1
  refine isEquivalent_of_tendsto_one (((zero_add (1 : ℂ)) ▸ hlim).congr' ?_)
  filter_upwards [((eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left)] with z hz
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [sum_range_one, pow_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
    mul_one, div_self hn, sub_add_cancel, Pi.div_apply]
  rw [Complex.exp_neg]
  field_simp

/-- **The expansion of `erfc` for large argument** (DLMF 7.12.1): for every `δ > 0` and every `N`,
as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`√π z e^{z²} erfc z − ∑_{m<N} (−1)^m (½)_m z^{−2m} = O(|z|^{−2N})`. -/
theorem Complex.isBigO_erfc_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => √π * z * cexp (z ^ 2) * Complex.erfc z -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) := by
  refine (isBigO_iteratedErfc_sub_sum 0 hδ N).congr_left fun z => ?_
  rw [iteratedErfc_zero, zero_add, pow_one]
  congr 1
  · ring
  · refine sum_congr rfl fun m _ => ?_
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    rw [add_zero, ← ascPochhammer_eval_one_half_mul_four_pow_mul_factorial (K := ℂ), mul_pow,
      pow_mul (2 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
    field_simp

/-- The expansion of `√π z w(iz) = √π z e^{z²} erfc z` as `z → ∞` in the closed right
half-plane (DLMF 7.12.1). -/
theorem Complex.isBigO_mul_faddeeva_I_mul_sub_sum (N : ℕ) :
    (fun z : ℂ => √π * z * faddeeva (I * z) -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m))
      =O[cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}] fun z => (‖z‖ ^ (2 * N))⁻¹ := by
  have hset : {z : ℂ | |arg z| ≤ 3 * π / 4 - π / 4} = {z | 0 ≤ z.re} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← abs_arg_le_pi_div_two_iff]
    ring_nf
  have h := Complex.isBigO_erfc_sub_sum (δ := π / 4) (by positivity) N
  rw [hset] at h
  refine h.congr (fun z => by rw [faddeeva_I_mul, ← mul_assoc]) fun z => ?_
  rw [Real.rpow_neg (norm_nonneg z)]
  norm_cast

/-- `√π z w(iz) → 1` as `z → ∞` in the closed right half-plane. -/
theorem Complex.tendsto_mul_faddeeva_I_mul_cobounded :
    Tendsto (fun z : ℂ => √π * z * faddeeva (I * z)) (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}) (𝓝 1) := by
  have h := (Complex.isBigO_mul_faddeeva_I_mul_sub_sum 1).trans_tendsto (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num)).comp (tendsto_norm_cobounded_atTop.mono_left inf_le_left)))
  simpa using h.add_const 1

/-- `log (√π z e^{z²} erfc z) = −1/(2z²) + O(|z|⁻⁴)` in the closed right half-plane. -/
theorem Complex.isBigO_log_mul_faddeeva_add :
    (fun z : ℂ => Complex.log (√π * z * faddeeva (I * z)) + 1 / (2 * z ^ 2))
      =O[cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}] fun z => (‖z‖ ^ 4)⁻¹ := by
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}
  set u : ℂ → ℂ := fun z => √π * z * faddeeva (I * z) - 1 with hu
  have h2 : (fun z => u z + 1 / (2 * z ^ 2)) =O[l] fun z => (‖z‖ ^ 4)⁻¹ :=
    (Complex.isBigO_mul_faddeeva_I_mul_sub_sum 2).congr_left fun z => by
      simp [hu, sum_range_succ]
      ring
  have h1 : u =O[l] fun z => (‖z‖ ^ 2)⁻¹ := by
    simpa [hu, l] using Complex.isBigO_mul_faddeeva_I_mul_sub_sum 1
  have hlog : (fun z => Complex.log (√π * z * faddeeva (I * z)) - u z) =O[l]
      fun z => (‖z‖ ^ 4)⁻¹ :=
    (Complex.isBigO_log_sub_sub_one_sq Complex.tendsto_mul_faddeeva_I_mul_cobounded
      h1).congr_right fun z => by rw [inv_pow, ← pow_mul]
  exact (hlog.add h2).congr_left fun z => by ring

/-- **The expansion of `erfc` in the left sector** (DLMF 7.12.1 for `erfc (−z)`): for every `δ > 0`
and every `N`, as `z → ∞` in `|arg (−z)| ≤ 3π/4 − δ`,
`√π z e^{z²} (erfc z − 2) − ∑_{m<N} (−1)^m (½)_m z^{−2m} = O(|z|^{−2N})`. -/
theorem Complex.isBigO_erfc_sub_two_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => √π * z * cexp (z ^ 2) * (Complex.erfc z - 2) -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg (-z)| ≤ 3 * π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) := by
  have hneg : Tendsto (fun z : ℂ => -z) (cobounded ℂ ⊓ 𝓟 {z | |arg (-z)| ≤ 3 * π / 4 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}) :=
    tendsto_neg_cobounded.inf (tendsto_principal_principal.2 fun _ hz => hz)
  refine ((Complex.isBigO_erfc_sub_sum hδ N).comp_tendsto hneg).congr (fun z => ?_) fun z => ?_
  · simp only [Function.comp_apply, Complex.erfc_neg, neg_sq, pow_mul]
    ring
  · rw [Function.comp_apply, norm_neg]

/-- **The expansion of the real function `erfc` for large argument** (DLMF 7.12.1): for every `N`,
as `x → +∞`, `√π x e^{x²} erfc x − ∑_{m<N} (−1)^m (½)_m x^{−2m} = O(x^{−2N})`. -/
theorem Real.isBigO_erfc_sub_sum (N : ℕ) :
    (fun x : ℝ => √π * x * Real.exp (x ^ 2) * Real.erfc x -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℝ m).eval (1 / 2) / x ^ (2 * m))
      =O[atTop] fun x => (x ^ (2 * N))⁻¹ := by
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - 3 * π / 4}) := by
    simpa only [sub_self] using tendsto_ofReal_atTop_cobounded_sector le_rfl
  have h := (Complex.isBigO_erfc_sub_sum (δ := 3 * π / 4) (by positivity) N).comp_tendsto hlim
  refine (isBigO_ofReal_left.1 (h.congr_left fun x => ?_)).congr' .rfl ?_
  · push_cast [Complex.erfc_ofReal, ascPochhammer_eval_ofReal, Function.comp_apply]
    rfl
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Function.comp_apply, Complex.norm_of_nonneg hx, Real.rpow_neg hx]
    norm_cast

/-! ### Bounds for the remainder -/

/-- The remainder of the expansion of `erfc z` is that of `s^{1−a} e^s Γ(a, s)` at `a = ½` and
`s = z²`. -/
private theorem mul_erfc_sub_sum_eq {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    √π * z * cexp (z ^ 2) * Complex.erfc z -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m) =
      (z ^ 2) ^ (1 - (1 / 2 : ℝ) : ℂ) * cexp (z ^ 2) *
          Complex.upperIncompleteGamma (1 / 2 : ℝ) (z ^ 2) -
        ∑ m ∈ range N, ((z ^ 2) ^ m)⁻¹ *
          (descPochhammer ℂ m).eval ((1 / 2 : ℝ) - 1 : ℂ) := by
  have hcoe : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [hcoe, Complex.upperIncompleteGamma_half_sq_eq_erfc hz, sub_half, one_div,
    Complex.sq_cpow_two_inv hz]
  congr 1
  · ring
  · refine sum_congr rfl fun m _ => ?_
    rw [show (2⁻¹ - 1 : ℂ) = -2⁻¹ by norm_num, descPochhammer_eval_neg, pow_mul]
    ring

/-- **The remainder for `|arg z| ≤ π/4`** (DLMF §7.12(i)): for `z ≠ 0` with `|Im z| ≤ Re z`, the
remainder of the expansion of `√π z e^{z²} erfc z` after `N` terms is at most the first neglected
term `(½)_N |z|^{−2N}` in modulus. -/
theorem Complex.norm_erfc_sub_sum_le {z : ℂ} (hz : |z.im| ≤ z.re) (hz0 : z ≠ 0) (N : ℕ) :
    ‖√π * z * cexp (z ^ 2) * Complex.erfc z -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m)‖ ≤
      (ascPochhammer ℝ N).eval (1 / 2) / ‖z‖ ^ (2 * N) := by
  have hre : 0 < z.re := re_pos_of_abs_im_le_re hz hz0
  rw [mul_erfc_sub_sum_eq hre, ← abs_descPochhammer_eval_neg (x := (1 / 2 : ℝ)) (by norm_num),
    show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, pow_mul, ← norm_pow]
  exact Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le
    (by linarith [N.cast_nonneg (α := ℝ)]) (pow_ne_zero 2 hz0)
    ((sq_re_nonneg_iff hre.le).2 hz)

/-- **The remainder for `0 < |arg z| < π/2`** (DLMF §7.12(i)): for `Re z > 0` and `Im z ≠ 0`, the
remainder of the expansion of `√π z e^{z²} erfc z` after `N` terms is at most
`|z|² / (2 Re z |Im z|) = csc(2 |arg z|)` times the first neglected term `(½)_N |z|^{−2N}` in
modulus. For `|arg z| ≤ π/4` the bound `TauCeti.Complex.norm_erfc_sub_sum_le` is sharper. -/
theorem Complex.norm_erfc_sub_sum_le_mul {z : ℂ} (hre : 0 < z.re) (him : z.im ≠ 0) (N : ℕ) :
    ‖√π * z * cexp (z ^ 2) * Complex.erfc z -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m)‖ ≤
      ‖z‖ ^ 2 / (2 * z.re * |z.im|) * ((ascPochhammer ℝ N).eval (1 / 2) / ‖z‖ ^ (2 * N)) := by
  have hsq : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, mul_im]; ring
  have habs : |(z ^ 2).im| = 2 * z.re * |z.im| := by
    rw [hsq, abs_mul, abs_of_pos (by positivity)]
  rw [mul_erfc_sub_sum_eq hre, ← abs_descPochhammer_eval_neg (x := (1 / 2 : ℝ)) (by norm_num),
    show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, pow_mul, ← norm_pow, ← habs]
  exact Complex.norm_cpow_mul_exp_mul_upperIncompleteGamma_sub_sum_le_norm_div_abs_im_mul
    (by linarith [N.cast_nonneg (α := ℝ)]) (by rw [hsq]; positivity)

/-- **The remainder on the positive axis** (DLMF §7.12(i)): for `x > 0`, the remainder of the
expansion of `√π x e^{x²} erfc x` after `N` terms lies between `0` and the first neglected term
`(−1)^N (½)_N x^{−2N}`. -/
theorem Real.erfc_sub_sum_mem_uIcc {x : ℝ} (hx : 0 < x) (N : ℕ) :
    √π * x * Real.exp (x ^ 2) * Real.erfc x -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℝ m).eval (1 / 2) / x ^ (2 * m) ∈
      Set.uIcc 0 ((-1) ^ N * (ascPochhammer ℝ N).eval (1 / 2) / x ^ (2 * N)) := by
  have h := Complex.exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_sub_sum_mem_uIcc
    (a := 1 / 2) (sq_pos_of_pos hx) (n := N) (by linarith [N.cast_nonneg (α := ℝ)])
  have hcoe : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [hcoe, Complex.upperIncompleteGamma_half_ofReal_eq_erfc (sq_nonneg x), ofReal_re, sub_half,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num] at h
  simp only [descPochhammer_eval_neg, ← pow_mul] at h
  convert h using 2
  ring

end TauCeti
