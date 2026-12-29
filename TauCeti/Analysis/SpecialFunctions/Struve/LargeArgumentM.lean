/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.KM
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.Binomial

/-!
# The expansion of the modified Struve function `𝐌_ν` for large argument

As `z → ∞` in `|arg z| ≤ π/2 − δ`, for every complex order `ν` and every `δ > 0`,

`𝐌_ν(z) ∼ π⁻¹ ∑ (−1)^{k+1} Γ(k + ½) (z/2)^{ν−2k−1} / Γ(ν + ½ − k)`

(DLMF 11.6.2), with the principal power. The reciprocal of `Γ(ν + ½ − k)` is `0` at the poles; so
for `ν = ½, 3/2, …` the sum is finite.

For `Re ν > −½` the function `𝐌_ν(z)` is a multiple of `(z/2)^ν ∫₀¹ e^{−zt} (1 − t²)^{ν−½} dt`, and
the expansion is Watson's lemma for the binomial series of the weight. The other orders are reached
with the recurrence `𝐌_{ν−1} − 𝐌_{ν+1} = (2ν/z) 𝐌_ν + (z/2)^ν / (√π Γ(ν + 3/2))`
(`Complex.struveM_sub_one_sub_struveM_add_one`), which the terms of the expansion satisfy.

## Main result

* `Complex.isBigO_struveM_sub_sum`: the expansion in the sector, with its remainder.

## References

* *NIST Digital Library of Mathematical Functions*, [§11.6(i)](https://dlmf.nist.gov/11.6.i),
  equation 11.6.2.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, §3.10.3, p. 115.

The two steps of the proof follow `struveM_asymptotic` in `DLMF/Struve/Asymptotics/Watson.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Asymptotics Bornology Filter Finset MeasureTheory TauCeti

open scoped Nat Real Topology

namespace Complex

/-! ### The terms of the expansion -/

/-- The term of index `k` of the expansion of `𝐌_ν`. -/
private noncomputable def struveMTerm (ν z : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ (k + 1) * (π : ℂ)⁻¹ * Gamma (k + 1 / 2) * (Gamma (ν + 1 / 2 - k))⁻¹ *
    (z / 2) ^ (ν - 2 * k - 1)

/-- `(z/2)^ν z^{−(2k+1)}` as a multiple of `(z/2)^{ν−2k−1}`. -/
private theorem div_two_cpow_mul_cpow_neg (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    (z / 2) ^ ν * z ^ (-(2 * k + 1 : ℂ)) = (2 * 4 ^ k)⁻¹ * (z / 2) ^ (ν - 2 * k - 1) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [show ν - 2 * k - 1 = ν - ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_sub _ _ hz2,
    cpow_natCast, show (2 * k + 1 : ℂ) = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg,
    cpow_natCast, div_pow, pow_succ (2 : ℂ), pow_mul (2 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num]
  field_simp

/-- The terms that Watson's lemma gives for the integral of `𝐌_ν`. -/
private theorem struveMTerm_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    struveMTerm ν z k = -2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      (z ^ (-(2 * k + 1 : ℂ)) • (Gamma (2 * k + 1) * ((-1) ^ k * Ring.choose (ν - 1 / 2) k))) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hsq : (π : ℂ) = √π * √π := (mul_self_ofReal_sqrt Real.pi_pos.le).symm
  have hfact : Gamma (2 * k + 1) = (2 * k)! := by exact_mod_cast Gamma_nat_eq_factorial (2 * k)
  have hchoose : (-1) ^ k * Ring.choose (ν - 1 / 2) k * (Gamma (ν + 1 / 2))⁻¹ =
      (-1) ^ k * (k ! : ℂ)⁻¹ * (Gamma (ν + 1 / 2 - k))⁻¹ := by
    have h := ascPochhammer_eval_neg_div_Gamma (ν - 1 / 2) k
    rw [← Ring.factorial_mul_choose_mul_neg_one_pow, show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
      show ν - 1 / 2 - k + 1 = ν + 1 / 2 - k by ring] at h
    rw [mul_right_comm _ (k ! : ℂ)⁻¹, ← div_eq_mul_inv ((-1) ^ k), ← h]
    field_simp
  calc struveMTerm ν z k
      = -2 * (√π : ℂ)⁻¹ * (2 * k)! * ((-1) ^ k * (k ! : ℂ)⁻¹ * (Gamma (ν + 1 / 2 - k))⁻¹) *
          ((2 * 4 ^ k)⁻¹ * (z / 2) ^ (ν - 2 * k - 1)) := by
        rw [struveMTerm, Gamma_natCast_add_half_eq_factorial, hsq]
        field_simp
        ring
    _ = _ := by
        rw [← hchoose, ← div_two_cpow_mul_cpow_neg ν hz, hfact, smul_eq_mul, mul_inv]
        ring

/-- The terms satisfy the recurrence of `𝐌_ν` in the order. -/
private theorem sum_struveMTerm_sub_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    ∑ k ∈ range N, struveMTerm (ν - 1) z k - ∑ k ∈ range (N + 1), struveMTerm (ν + 1) z k =
      2 * ν / z * ∑ k ∈ range N, struveMTerm ν z k + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hsq : (π : ℂ) = √π * √π := (mul_self_ofReal_sqrt Real.pi_pos.le).symm
  have h0 : struveMTerm (ν + 1) z 0 = -((z / 2) ^ ν / (√π * Gamma (ν + 3 / 2))) := by
    simp only [struveMTerm, Nat.cast_zero, zero_add, mul_zero, sub_zero, pow_one,
      add_sub_cancel_right]
    rw [Gamma_one_half_eq_sqrt, hsq, show ν + 1 + 1 / 2 = ν + 3 / 2 by ring]
    field_simp
  have hstep (k : ℕ) : struveMTerm (ν - 1) z k - struveMTerm (ν + 1) z (k + 1) =
      2 * ν / z * struveMTerm ν z k := by
    have hodd : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
    have hhalf : (k : ℂ) + 1 / 2 ≠ 0 := fun h => hodd (by linear_combination 2 * h)
    have hG : Gamma ((k + 1 : ℕ) + 1 / 2) = (k + 1 / 2) * Gamma (k + 1 / 2) := by
      rw [← Gamma_add_one _ hhalf,
        show ((k + 1 : ℕ) + 1 / 2 : ℂ) = k + 1 / 2 + 1 by push_cast; ring]
    have hinv : (Gamma (ν - 1 + 1 / 2 - k))⁻¹ =
        (ν - 1 / 2 - k) * (Gamma (ν + 1 / 2 - k))⁻¹ := by
      rw [show ν - 1 + 1 / 2 - k = ν - 1 / 2 - k by ring,
        one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
        show ν - 1 / 2 - k + 1 = ν + 1 / 2 - k by ring]
    have hp : (z / 2) ^ (ν - 2 * k - 1) = (z / 2) ^ (ν - 2 * k - 2) * (z / 2) := by
      rw [show ν - 2 * k - 1 = ν - 2 * k - 2 + 1 by ring, cpow_add _ _ hz2, cpow_one]
    simp only [struveMTerm]
    rw [hG, hinv, hp, show ν + 1 + 1 / 2 - (k + 1 : ℕ) = ν + 1 / 2 - k by push_cast; ring,
      show ν - 1 - 2 * k - 1 = ν - 2 * k - 2 by ring,
      show ν + 1 - 2 * (k + 1 : ℕ) - 1 = ν - 2 * k - 2 by push_cast; ring]
    field_simp
    ring
  rw [sum_range_succ', h0, ← sub_sub, ← sum_sub_distrib, sum_congr rfl fun k _ => hstep k, mul_sum,
    sub_neg_eq_add]

/-! ### Watson's lemma for `Re ν > −½` -/

/-- The binomial expansion of the weight `(1 − t²)^a` at `t = 0`, in the form of Watson's lemma. -/
private theorem isBigO_indicator_one_sub_sq_cpow (a : ℂ) (N : ℕ) :
    (fun t : ℝ => (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ a) t -
        ∑ k ∈ range N, (-1) ^ k * Ring.choose a k * (t : ℂ) ^ ((2 * k + 1 : ℂ) - 1))
      =O[𝓝[>] 0] fun t => t ^ ((2 * N + 1 : ℂ).re - 1) := by
  have hsq : Tendsto (fun t : ℝ => -(t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ((isBigO_one_add_cpow_sub_sum a N).comp_tendsto hsq).congr' ?_ .rfl |>.trans ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [Function.comp_apply, ← sub_eq_add_neg, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ht)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [add_sub_cancel_right, show (2 * k : ℂ) = (2 * k : ℕ) by push_cast; rfl, cpow_natCast,
      neg_pow, pow_mul]
    ring
  · refine .of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hre : (2 * N + 1 : ℂ).re - 1 = (2 * N : ℕ) := by simp
    rw [Function.comp_apply, hre, Real.rpow_natCast, one_mul, norm_pow, norm_neg, norm_pow,
      norm_real, norm_pow, pow_mul]

/-- **Watson's lemma for the weight `(1 − t²)^a`** on `(0, 1]`, extended by `0`: the expansion of
its Laplace transform. -/
private theorem hasAsymptoticExpansion_laplace_indicator_one_sub_sq_cpow {a : ℂ} (ha : -1 < a.re)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun k z => z ^ (-(2 * k + 1 : ℂ)))
      (fun k => Gamma (2 * k + 1) * ((-1) ^ k * Ring.choose a k))
      fun z => ∫ t in Set.Ioi (0 : ℝ), exp (-(z * t)) *
        (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ a) t := by
  refine hasAsymptoticExpansion_laplace_sector_of_re_pos (α := fun k => 2 * k + 1) (σ := 0)
    (fun k => ?_) hδ ?_ (isBigO_indicator_one_sub_sq_cpow a)
  · simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re]
    positivity
  · simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
    exact ((integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_one_sub_sq_cpow ha))).integrableOn

/-- For `Re ν > −½` the remainder of the expansion of `𝐌_ν` is a multiple of that of the Laplace
transform. -/
private theorem struveM_sub_sum_eq {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    struveM ν z - ∑ k ∈ range N, struveMTerm ν z k =
      -2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
        ((∫ t in Set.Ioi (0 : ℝ), exp (-(z * t)) *
            (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) t) -
          ∑ k ∈ range N, z ^ (-(2 * k + 1 : ℂ)) •
            (Gamma (2 * k + 1) * ((-1) ^ k * Ring.choose (ν - 1 / 2) k))) := by
  have hq (t : ℝ) : exp (-(z * t)) *
      (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) t =
        (Set.Ioc 0 1).indicator (fun t : ℝ => exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) t :=
    (Set.indicator_mul_right _ (fun t : ℝ => exp (-(z * t))) _).symm
  simp_rw [hq]
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, mul_sub, ← struveM_eq_integral hν, mul_sum]
  exact congrArg _ (sum_congr rfl fun k _ => struveMTerm_eq ν hz k)

/-! ### All orders -/

/-- The recurrence in the order for the remainders of the expansion. -/
private theorem struveM_sub_sum_sub_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) (N : ℕ) :
    struveM (ν - 1) z - ∑ k ∈ range N, struveMTerm (ν - 1) z k =
      struveM (ν + 1) z - ∑ k ∈ range (N + 1), struveMTerm (ν + 1) z k +
        2 * ν * z⁻¹ * (struveM ν z - ∑ k ∈ range N, struveMTerm ν z k) := by
  linear_combination struveM_sub_one_sub_struveM_add_one ν hz -
    sum_struveMTerm_sub_one ν (slitPlane_ne_zero hz) N

/-- The expansion for every order, by induction on an integer `m > −½ − Re ν`. -/
private theorem isBigO_struveM_sub_sum_struveMTerm (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z => struveM ν z - ∑ k ∈ range N, struveMTerm ν z k)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}] fun z => z ^ (ν - 2 * N - 1) := by
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}
  have hl : ∀ᶠ z in l, z ∈ slitPlane := by
    filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with z hz0 hz
    exact mem_slitPlane_of_abs_arg_le hδ (hz.trans (by linarith [Real.pi_pos])) hz0
  obtain ⟨m, hm⟩ := exists_nat_gt (-1 / 2 - ν.re)
  induction m generalizing ν N with
  | zero =>
    have hν : -1 / 2 < ν.re := by simpa using hm
    have hE := hasAsymptoticExpansion_laplace_indicator_one_sub_sq_cpow (a := ν - 1 / 2)
      (by simp only [sub_re, div_ofNat_re, one_re]; linarith) hδ
    refine ((isBigO_refl _ l).mul (hE.isBigO N)).congr'
      (hl.mono fun z hz => (struveM_sub_sum_eq hν (slitPlane_ne_zero hz) N).symm) .rfl |>.trans
        (((isBigO_refl (fun z : ℂ => z ^ (ν - 2 * N - 1)) l).const_mul_left
          (-2 * (2 ^ ν)⁻¹ * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹)).congr' ?_ .rfl)
    filter_upwards [hl] with z hz
    have h2 : (z / 2) ^ ν = z ^ ν / 2 ^ ν := by simpa using div_ofReal_cpow zero_le_two z ν
    rw [show ν - 2 * N - 1 = ν + -(2 * N + 1) by ring, cpow_add _ _ (slitPlane_ne_zero hz), h2]
    ring
  | succ m ih =>
    push_cast at hm
    have h₁ := ih (ν + 1 + 1) (N + 1) (by simp only [add_re, one_re]; linarith)
    have h₀ := ih (ν + 1) N (by simp only [add_re, one_re]; linarith)
    have h₀' := ((isBigO_refl (fun z : ℂ => z⁻¹) l).const_mul_left (2 * (ν + 1))).mul h₀
    refine ((h₁.congr_right fun z => ?_).add (h₀'.trans_eventuallyEq ?_)).congr' ?_ .rfl
    · congr 1
      push_cast
      ring
    · filter_upwards [hl] with z hz
      rw [show ν - 2 * N - 1 = ν + 1 - 2 * N - 1 - 1 by ring,
        cpow_sub (ν + 1 - 2 * N - 1) 1 (slitPlane_ne_zero hz), cpow_one, div_eq_inv_mul]
    · filter_upwards [hl] with z hz
      simpa only [add_sub_cancel_right] using (struveM_sub_sum_sub_one (ν + 1) hz N).symm

/-- **The expansion of `𝐌_ν` for large argument** (DLMF 11.6.2): for every complex `ν`, every
`δ > 0` and every `N`, as `z → ∞` in `|arg z| ≤ π/2 − δ`,
`𝐌_ν(z) − π⁻¹ ∑_{k<N} (−1)^{k+1} Γ(k + ½) (z/2)^{ν−2k−1} / Γ(ν + ½ − k) = O(z^{ν−2N−1})`, with the
principal powers. -/
theorem isBigO_struveM_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z => struveM ν z - ∑ k ∈ range N,
        (-1) ^ (k + 1) * (π : ℂ)⁻¹ * Gamma (k + 1 / 2) * (Gamma (ν + 1 / 2 - k))⁻¹ *
          (z / 2) ^ (ν - 2 * k - 1))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}] fun z => z ^ (ν - 2 * N - 1) := by
  simpa only [struveMTerm] using isBigO_struveM_sub_sum_struveMTerm ν hδ N

end Complex
