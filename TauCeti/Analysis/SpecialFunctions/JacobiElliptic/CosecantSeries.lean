/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.Analysis.Contour.Residue.Germ
import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Periods
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Complex
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The expansions of `sn` and `cn` in cosecants

For `0 < τ.im`, with `K = jacobiK τ` and `k = thetaModulus τ`, the Jacobian functions `sn` and
`cn` at `2Kt` are sums over their poles `t = m + (n + 1/2)τ` (DLMF 22.12.2–22.12.3;
Magnus–Oberhettinger–Soni §10.3, p. 380):

* `2Kk sn(2Kt) = ∑_{n ∈ ℤ} π / sin(π(t − (n + 1/2)τ))`,
* `2iKk cn(2Kt) = ∑_{n ∈ ℤ} (−1)ⁿ π / sin(π(t − (n + 1/2)τ))`,

both series converging absolutely (`TauCeti.hasSum_jacobiSnTau_cosec`). At a pole both sides are
`0`: the left side by Lean's convention `x / 0 = 0`, the right side because the series is odd
about each pole.

## Proof

With `s = t − τ/2`, the quarter-period translations `sn(u + iK′) = k⁻¹ ns(u)` and
`cn(u + iK′) = −ik⁻¹ ds(u)` turn the two laws into `∑ₙ εⁿ π / sin(π(s − nτ)) = 2K rs(2Ks)` with
`(ε, r) = (1, n)` and `(−1, d)`. Since `|sin w|` grows like `e^{|Im w|}`, the series converges
absolutely and locally uniformly off the lattice `ℤ + τℤ`, and the series and `2K rs(2K·)` are
meromorphic with simple poles of residue `1` at the points `m + nτ` and pick up the same
factor `(−1)ᵐ εⁿ` under translation by `m + nτ`. Their difference is therefore an elliptic
function for the lattice `2ℤ + 2τℤ` without poles, constant by Liouville's theorem
(`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const`), and the constant is `0` because the
difference changes sign under `s ↦ s + 1`.

The proof is adapted from B. Braams, `lean-DLMF`, `DLMF/JacobiElliptic/EisensteinSinTerms.lean`
(`eq_eisensteinSinSeries_of_quasiPeriodic`), `DLMF/JacobiElliptic/EisensteinSeries.lean`
(`jacobiPQ_s_eq_eisensteinSinSeries`) and `DLMF/JacobiElliptic/PartialFractions.lean`
(`jacobiSn_partialFractions`, `jacobiCn_partialFractions`),
<https://github.com/bjbraams/lean-DLMF>, rewritten for the functions of a complex parameter `τ`.

## References

* NIST *Digital Library of Mathematical Functions*, 22.12.2–22.12.3, <https://dlmf.nist.gov/22>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Grundlehren 52, Springer, 1966, §10.3, p. 380.
-/

public section

open Complex Filter Topology UpperHalfPlane
open scoped Real

namespace TauCeti

/-! ### The cosecant series -/

/-- The term `(−1)^{bn} π / sin(π(t − nτ))` of the cosecant series with sign `ε = (−1)^b`. -/
private noncomputable def cosecTerm (b : ℤ) (τ t : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ (b * n) * π / sin (π * (t - n * τ))

/-- The cosecant series without its term `n = 0`, holomorphic on the strip `|Im t| < 3 Im τ/4`. -/
private noncomputable def cosecRegular (b : ℤ) (τ t : ℂ) : ℂ :=
  ∑' n : ℤ, if n = 0 then 0 else cosecTerm b τ t n

/-- The point `π(t − nτ)` has `|Im| ≥ π(|n| Im τ − |Im t|)`. -/
private lemma le_abs_im_pi_mul_sub (τ : ℍ) (t : ℂ) (n : ℤ) :
    π * (|(n : ℝ)| * τ.im - |t.im|) ≤ |(π * (t - n * τ)).im| := by
  have him : (π * (t - n * τ)).im = π * (t.im - n * τ.im) := by simp
  have h := abs_sub_abs_le_abs_sub (n * τ.im) t.im
  rw [abs_mul, abs_of_pos τ.im_pos, abs_sub_comm] at h
  rw [him, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

/-- For `|Im t| ≤ 3 Im τ/4`, the point `π(t − nτ)` has `|Im| ≥ |n| π Im τ/4`. -/
private lemma le_abs_im_pi_mul_sub_of_abs_im_le (τ : ℍ) (n : ℤ) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) : π * τ.im / 4 * n.natAbs ≤ |(π * (t - n * τ)).im| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using mul_nonneg Real.pi_pos.le (abs_nonneg t.im)
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  refine le_trans ?_ (le_abs_im_pi_mul_sub τ t n)
  rw [Nat.cast_natAbs, Int.cast_abs]
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn1)) τ.im_pos.le,
    mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

/-- The ratio `e^{-π Im τ/4}` of the geometric bound is less than `1`. -/
private lemma exp_neg_pi_mul_im_div_four_lt_one (τ : ℍ) : Real.exp (-(π * τ.im / 4)) < 1 := by
  rw [Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, τ.im_pos]

/-- The constant `2 / (1 − e^{-π Im τ/2})` of the geometric bound is nonnegative. -/
private lemma cosecConst_nonneg (τ : ℍ) : 0 ≤ 2 / (1 - Real.exp (-(2 * (π * τ.im / 4)))) := by
  have h := exp_neg_pi_mul_im_div_four_lt_one τ
  have : Real.exp (-(2 * (π * τ.im / 4))) ≤ Real.exp (-(π * τ.im / 4)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, τ.im_pos])
  exact div_nonneg zero_le_two (by linarith)

/-- Geometric bound on the terms with `n ≠ 0` on the strip `|Im t| ≤ 3 Im τ/4`. -/
private lemma norm_cosecTerm_le (b : ℤ) (τ : ℍ) {n : ℤ} (hn : n ≠ 0) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) :
    ‖cosecTerm b τ t n‖ ≤ π * (2 / (1 - Real.exp (-(2 * (π * τ.im / 4))))) *
      Real.exp (-(π * τ.im / 4)) ^ n.natAbs := by
  have ha : 0 < π * τ.im / 4 := by nlinarith [Real.pi_pos, τ.im_pos]
  have hw := le_abs_im_pi_mul_sub_of_abs_im_le τ n ht
  have hn1 : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.2 hn
  have hs := norm_inv_sin_le_of_le_abs_im ha (le_trans (by nlinarith) hw)
  have he : Real.exp (-|(π * (t - n * τ)).im|) ≤ Real.exp (-(π * τ.im / 4)) ^ n.natAbs := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)
  rw [cosecTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  exact hs.trans (mul_le_mul_of_nonneg_left he (cosecConst_nonneg τ))

/-- Translating `t` by `m + jτ` multiplies the terms by `(−1)^{m + bj}` and shifts the index
by `j`. -/
private lemma cosecTerm_add (b : ℤ) (τ t : ℂ) (m j n : ℤ) :
    cosecTerm b τ (t + (m + j * τ)) n =
      (-1) ^ m * (-1) ^ (b * j) * cosecTerm b τ t (n - j) := by
  have hs : sin (π * (t + (m + j * τ) - n * τ)) =
      (-1) ^ m * sin (π * (t - ((n - j : ℤ) : ℂ) * τ)) := by
    rw [show π * (t + (m + j * τ) - n * τ) = π * (t - ((n - j : ℤ) : ℂ) * τ) + m * π by
      push_cast; ring, sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow]
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_zpow]; norm_num
  rw [cosecTerm, cosecTerm, hs, show b * n = b * j + b * (n - j) by ring,
    zpow_add₀ (by norm_num)]
  field_simp
  linear_combination -(sin (π * (t - ((n - j : ℤ) : ℂ) * τ)))⁻¹ * hm

/-- Translating `t` by `m + jτ` multiplies the sum of the cosecant series by `(−1)^{m + bj}`. -/
private lemma tsum_cosecTerm_add (b : ℤ) (τ t : ℂ) (m j : ℤ) :
    ∑' n, cosecTerm b τ (t + (m + j * τ)) n =
      (-1) ^ m * (-1) ^ (b * j) * ∑' n, cosecTerm b τ t n := by
  simp_rw [cosecTerm_add b τ t m j, tsum_mul_left]
  congr 1
  exact (Equiv.subRight j).tsum_eq (cosecTerm b τ t)

/-- Every point is a translate by a multiple of `τ` of a point with `|Im| ≤ Im τ/2`. -/
private lemma exists_abs_im_sub_intCast_mul_le (τ : ℍ) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have hτ := τ.im_pos
  have e : (t - (round (t.im / τ.im) : ℂ) * τ).im =
      τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp only [sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, coe_im]
    field_simp
  rw [e, abs_mul, abs_of_pos hτ]
  nlinarith

/-- The cosecant series converges absolutely at every point. -/
private lemma summable_cosecTerm (b : ℤ) (τ : ℍ) (t : ℂ) : Summable (cosecTerm b τ t) := by
  obtain ⟨j, hj⟩ := exists_abs_im_sub_intCast_mul_le τ t
  -- on the strip `|Im t| ≤ 3 Im τ/4` the terms with `n ≠ 0` decay geometrically
  have h : Summable (cosecTerm b τ (t - j * τ)) :=
    Summable.of_norm_bounded_eventually ((summable_pow_natAbs (Real.exp_pos _).le
      (exp_neg_pi_mul_im_div_four_lt_one τ)).mul_left _)
      ((eventually_cofinite_ne 0).mono fun _ hn ↦
        norm_cosecTerm_le b τ hn (by linarith [τ.im_pos]))
  have e : cosecTerm b τ t =
      fun n ↦ (-1) ^ (0 : ℤ) * (-1) ^ (b * j) * cosecTerm b τ (t - j * τ) (n - j) := by
    funext n
    rw [← cosecTerm_add]
    push_cast
    ring_nf
  rw [e]
  exact ((Equiv.subRight j).summable_iff.2 h).mul_left _

/-- The cosecant series is its term `π / sin(πt)` plus the regular part. -/
private lemma tsum_cosecTerm_eq (b : ℤ) (τ : ℍ) (t : ℂ) :
    ∑' n, cosecTerm b τ t n = π / sin (π * t) + cosecRegular b τ t := by
  rw [(summable_cosecTerm b τ t).tsum_eq_add_tsum_ite 0, cosecRegular]
  simp [cosecTerm]

/-- The cosecant series, written through its regular part centred at `jτ`. -/
private lemma tsum_cosecTerm_eq_translate (b : ℤ) (τ : ℍ) (t : ℂ) (j : ℤ) :
    ∑' n, cosecTerm b τ t n = (-1) ^ (b * j) *
      (π / sin (π * (t - j * τ)) + cosecRegular b τ (t - j * τ)) := by
  have h := tsum_cosecTerm_add b τ (t - j * τ) 0 j
  rw [show t - j * τ + (((0 : ℤ) : ℂ) + j * τ) = t by push_cast; ring] at h
  rw [h, tsum_cosecTerm_eq, zpow_zero, one_mul]

/-- The strip `|Im t| < 3 Im τ/4` is open. -/
private lemma isOpen_cosecStrip (τ : ℍ) : IsOpen {t : ℂ | |t.im| < 3 / 4 * τ.im} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- The regular part of the cosecant series is holomorphic on the strip `|Im t| < 3 Im τ/4`. -/
private lemma differentiableOn_cosecRegular (b : ℤ) (τ : ℍ) :
    DifferentiableOn ℂ (cosecRegular b τ) {t | |t.im| < 3 / 4 * τ.im} := by
  refine differentiableOn_tsum_of_summable_norm ((summable_pow_natAbs (Real.exp_pos _).le
    (exp_neg_pi_mul_im_div_four_lt_one τ)).mul_left
    (π * (2 / (1 - Real.exp (-(2 * (π * τ.im / 4))))))) (fun n ↦ ?_) (isOpen_cosecStrip τ)
    (fun n w hw ↦ ?_)
  · by_cases hn : n = 0
    · simp only [hn, ite_true]
      exact differentiableOn_const _
    simp only [hn, ite_false, cosecTerm]
    refine (differentiableOn_const _).div (by fun_prop) fun w hw ↦ fun h0 ↦ ?_
    -- the point `π(w − nτ)` is off the real axis, where `sin` does not vanish
    have him : 0 < |(π * (w - n * τ)).im| := lt_of_lt_of_le
      (mul_pos (by nlinarith [Real.pi_pos, τ.im_pos]) (by exact_mod_cast Int.natAbs_pos.2 hn))
      (le_abs_im_pi_mul_sub_of_abs_im_le τ n (le_of_lt hw))
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
    rw [hk] at him
    simp at him
  · split_ifs with hn
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le (cosecConst_nonneg τ)) (by positivity)
    · exact norm_cosecTerm_le b τ hn (le_of_lt hw)

/-- The regular part, recentred at a suitable `jτ`, is analytic at a given point. -/
private lemma exists_analyticAt_cosecRegular (b : ℤ) (τ : ℍ) (t₀ : ℂ) :
    ∃ j : ℤ, AnalyticAt ℂ (fun t ↦ cosecRegular b τ (t - j * τ)) t₀ := by
  obtain ⟨j, hj⟩ := exists_abs_im_sub_intCast_mul_le τ t₀
  have hmem : t₀ - j * τ ∈ {t : ℂ | |t.im| < 3 / 4 * τ.im} := by
    rw [Set.mem_ofPred_eq]
    linarith [τ.im_pos]
  exact ⟨j, ((differentiableOn_cosecRegular b τ).analyticAt
    ((isOpen_cosecStrip τ).mem_nhds hmem)).comp_of_eq (by fun_prop) rfl⟩

/-- The sum of the cosecant series is meromorphic. -/
private lemma meromorphic_tsum_cosecTerm (b : ℤ) (τ : ℍ) :
    Meromorphic fun t ↦ ∑' n, cosecTerm b τ t n := by
  intro t₀
  obtain ⟨j, hj⟩ := exists_analyticAt_cosecRegular b τ t₀
  rw [funext fun t ↦ tsum_cosecTerm_eq_translate b τ t j]
  exact (MeromorphicAt.const _ _).mul (((MeromorphicAt.const _ _).div
    (by fun_prop : AnalyticAt ℂ (fun t ↦ sin (π * (t - j * τ))) t₀).meromorphicAt).add
    hj.meromorphicAt)

/-- The sum of the cosecant series is analytic off the lattice `ℤ + τℤ`. -/
private lemma analyticAt_tsum_cosecTerm (b : ℤ) (τ : ℍ) {t₀ : ℂ}
    (ht : ∀ n : ℤ, sin (π * (t₀ - n * τ)) ≠ 0) :
    AnalyticAt ℂ (fun t ↦ ∑' n, cosecTerm b τ t n) t₀ := by
  obtain ⟨j, hj⟩ := exists_analyticAt_cosecRegular b τ t₀
  rw [funext fun t ↦ tsum_cosecTerm_eq_translate b τ t j]
  have hs : AnalyticAt ℂ (fun t ↦ sin (π * (t - j * τ))) t₀ := by fun_prop
  exact analyticAt_const.mul ((analyticAt_const.div hs (ht j)).add hj)

/-- The residue of the cosecant series at `0` is `1`. -/
private lemma tendsto_mul_tsum_cosecTerm (b : ℤ) (τ : ℍ) :
    Tendsto (fun t ↦ t * ∑' n, cosecTerm b τ t n) (𝓝[≠] 0) (𝓝 1) := by
  -- `t · π / sin(πt) → 1`, from the slope of `sin(π ·)` at `0`
  have hd : HasDerivAt (fun t : ℂ ↦ sin (π * t)) π 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).csin
  have h1 : Tendsto (fun t : ℂ ↦ t * (π / sin (π * t))) (𝓝[≠] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (π : ℂ))).div (hasDerivAt_iff_tendsto_slope.1 hd)
      (ofReal_ne_zero.2 Real.pi_ne_zero)
    rw [div_self (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
    refine h.congr fun t ↦ ?_
    rw [Pi.div_apply, slope_def_field, mul_zero, sin_zero, sub_zero, sub_zero,
      div_div_eq_mul_div]
    ring
  -- the regular part is continuous at `0`
  have h0 : (0 : ℂ) ∈ {t : ℂ | |t.im| < 3 / 4 * τ.im} := by
    rw [Set.mem_ofPred_eq, zero_im, abs_zero]
    nlinarith [τ.im_pos]
  have hR := ((differentiableOn_cosecRegular b τ).differentiableAt
    ((isOpen_cosecStrip τ).mem_nhds h0)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 : Tendsto (fun t : ℂ ↦ t * cosecRegular b τ t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hR
  simpa [tsum_cosecTerm_eq b τ, mul_add] using h1.add h2

/-- The cosecant series vanishes at `0`, since its terms at `n` and `−n` cancel. -/
private lemma tsum_cosecTerm_zero (b : ℤ) (τ : ℂ) : ∑' n, cosecTerm b τ 0 n = 0 := by
  have h : ∀ n : ℤ, cosecTerm b τ 0 (-n) = -cosecTerm b τ 0 n := by
    intro n
    rw [cosecTerm, cosecTerm, show b * -n = -(b * n) by ring, zpow_neg, ← inv_zpow, inv_neg,
      inv_one, show π * (0 - ((-n : ℤ) : ℂ) * τ) = -(π * (0 - n * τ)) by push_cast; ring,
      sin_neg, div_neg]
  have h2 := (Equiv.neg ℤ).tsum_eq (cosecTerm b τ 0)
  simp only [Equiv.neg_apply, h, tsum_neg] at h2
  exact CharZero.eq_neg_self_iff.1 h2.symm

/-! ### The functions `2K ns(2K·)` and `2K ds(2K·)` -/

variable {r : JacobiLetter} {b : ℤ}

/-- Lattice translations of `2K rs(2K·)`, for `(r, b) = (n, 0)` and `(d, 1)`: translation by
`m + jτ` multiplies the function by `(−1)^{m + bj}`. -/
private lemma glaisher_s_add (hr : r = .n ∧ b = 0 ∨ r = .d ∧ b = 1) (τ t : ℂ) (m j : ℤ) :
    2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * (t + (m + j * τ))) =
      (-1) ^ m * (-1) ^ (b * j) *
        (2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t)) := by
  rw [show 2 * jacobiK τ * (t + (m + j * τ)) =
    2 * jacobiK τ * t + (2 * m * jacobiK τ + 2 * j * τ * jacobiK τ) by ring,
    jacobiGlaisherTau_add_lattice]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [JacobiLetter.latticeExponent_n, JacobiLetter.latticeExponent_s, zero_mul,
      zpow_zero, mul_one, show j - (m + j) = -m by ring, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    ring
  · simp only [JacobiLetter.latticeExponent_d, JacobiLetter.latticeExponent_s, one_mul,
      show 0 - (m + j) = -m + -j by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg,
      ← inv_zpow, inv_neg, inv_one]
    ring

/-- `2K rs(2K·)` is meromorphic. -/
private lemma meromorphic_glaisher_s (r : JacobiLetter) (τ : ℂ) :
    Meromorphic fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) := fun t ↦
  (MeromorphicAt.const _ _).mul
    ((meromorphic_jacobiGlaisherTau_of_any r .s τ _).comp_analyticAt (by fun_prop))

/-- `2K rs(2K·)` is analytic off the lattice `ℤ + τℤ`. -/
private lemma analyticAt_glaisher_s (r : JacobiLetter) (τ : ℍ) {t : ℂ}
    (ht : ∀ n : ℤ, sin (π * (t - n * τ)) ≠ 0) :
    AnalyticAt ℂ (fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t)) t := by
  have hs : nevilleTheta .s τ (2 * jacobiK τ * t) ≠ 0 := by
    intro h
    obtain ⟨m, n, hmn⟩ := ((nevilleTheta_eq_zero_iff τ.im_pos _).1).1 h
    apply ht n
    have : t - n * τ = m := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (jacobiK_ne_zero τ.im_pos))
      linear_combination hmn
    rw [this, mul_comm]
    exact sin_int_mul_pi m
  have hg : AnalyticAt ℂ (jacobiGlaisherTau r .s τ) (2 * jacobiK τ * t) := by
    rw [funext (jacobiGlaisherTau_def r .s τ)]
    exact ((differentiable_nevilleTheta r τ).analyticAt _).div
      ((differentiable_nevilleTheta .s τ).analyticAt _) hs
  exact analyticAt_const.mul (hg.comp_of_eq (by fun_prop) rfl)

/-- The residue of `2K rs(2K·)` at `0` is `θ_r(0) = 1`, for `r ≠ s`. -/
private lemma tendsto_mul_glaisher_s (hr : r ≠ .s) (τ : ℍ) :
    Tendsto (fun t ↦ t * (2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t)))
      (𝓝[≠] 0) (𝓝 1) := by
  have hK := mul_ne_zero two_ne_zero (jacobiK_ne_zero τ.im_pos)
  have hg : Tendsto (fun t : ℂ ↦ 2 * jacobiK τ * t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ mul_ne_zero hK ht)
  have h := (tendsto_mul_jacobiGlaisherTau_s τ r).comp hg
  have h1 : nevilleTheta r τ 0 = 1 := by
    obtain ⟨-, -, hc, hd, hn⟩ := nevilleTheta_zero τ.im_pos
    cases r
    · exact absurd rfl hr
    · exact hc
    · exact hd
    · exact hn
  rw [h1] at h
  exact h.congr fun t ↦ by simp only [Function.comp_apply]; ring

/-! ### Liouville's theorem -/

/-- A point at which some `sin(π(z − nτ))` vanishes is a lattice point `m + nτ`. -/
private lemma exists_eq_of_not_forall_sin_ne_zero {τ z : ℂ}
    (hz : ¬ ∀ n : ℤ, sin (π * (z - n * τ)) ≠ 0) : ∃ m n : ℤ, z = m + n * τ := by
  simp only [ne_eq, not_forall, not_not] at hz
  obtain ⟨n, hn⟩ := hz
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 hn
  refine ⟨m, n, ?_⟩
  have := mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (hm.trans (mul_comm _ _))
  linear_combination this

/-- The half-integers `k + 1/2` lie off the lattice `ℤ + τℤ`. -/
private lemma sin_pi_mul_intCast_add_half_sub_ne_zero (τ : ℍ) (k n : ℤ) :
    sin (π * ((k + 1 / 2 : ℂ) - n * τ)) ≠ 0 := by
  intro h
  obtain ⟨j, l, hjl⟩ := exists_eq_of_not_forall_sin_ne_zero (τ := τ) (z := k + 1 / 2)
    (fun h' ↦ h' n h)
  have him := congrArg Complex.im hjl
  have hre := congrArg Complex.re hjl
  simp only [add_im, intCast_im, div_ofNat_im, one_im, zero_div, add_zero, mul_im, intCast_re,
    zero_mul, zero_add, coe_im] at him
  obtain rfl : l = 0 := by exact_mod_cast (mul_eq_zero.1 him.symm).resolve_right τ.im_pos.ne'
  simp only [add_re, intCast_re, div_ofNat_re, one_re, Int.cast_zero, zero_mul, add_zero] at hre
  have : ((2 * (j - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * (j - k) = 1 := by exact_mod_cast this
  omega

/-- The difference of `2K rs(2K·)` and the cosecant series picks up the factor `(−1)^{m + bj}`
under translation by `m + jτ`. -/
private lemma glaisher_s_sub_tsum_add (hr : r = .n ∧ b = 0 ∨ r = .d ∧ b = 1) (τ t : ℂ)
    (m j : ℤ) :
    2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * (t + (m + j * τ))) -
        ∑' n, cosecTerm b τ (t + (m + j * τ)) n =
      (-1) ^ m * (-1) ^ (b * j) * (2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) -
        ∑' n, cosecTerm b τ t n) := by
  rw [glaisher_s_add hr, tsum_cosecTerm_add, mul_sub]

/-- The difference of `2K rs(2K·)` and the cosecant series has no poles. -/
private lemma meromorphicOrderAt_glaisher_s_sub_tsum_nonneg
    (hr : r = .n ∧ b = 0 ∨ r = .d ∧ b = 1) (τ : ℍ) (z : ℂ) :
    0 ≤ meromorphicOrderAt (fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) -
      ∑' n, cosecTerm b τ t n) z := by
  set H := fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) -
    ∑' n, cosecTerm b τ t n with hH
  have hm : MeromorphicAt H 0 :=
    (meromorphic_glaisher_s r τ 0).sub (meromorphic_tsum_cosecTerm b τ 0)
  -- the residues at `0` cancel, so `H` has no pole at `0`
  have h0 : 0 ≤ meromorphicOrderAt H 0 := by
    have hlim : Tendsto (fun t ↦ (t - 0) * H t) (𝓝[≠] 0) (𝓝 0) := by
      have hrs : r ≠ .s := by rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      have := (tendsto_mul_glaisher_s hrs τ).sub (tendsto_mul_tsum_cosecTerm b τ)
      rw [sub_self] at this
      exact this.congr fun t ↦ by simp only [hH]; ring
    exact (Contour.residue_eq_zero_iff_of_neg_one_le hm
      (Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul hlim)).1
      (Contour.residue_eq_of_tendsto_sub_mul hm hlim)
  by_cases hz : ∀ n : ℤ, sin (π * (z - n * τ)) ≠ 0
  · exact ((analyticAt_glaisher_s r τ hz).sub
      (analyticAt_tsum_cosecTerm b τ hz)).meromorphicOrderAt_nonneg
  -- at a lattice point `m + nτ`, translate to `0`
  obtain ⟨m, n, rfl⟩ := exists_eq_of_not_forall_sin_ne_zero hz
  have e : H ∘ (· + (m + n * τ)) = ((-1 : ℂ) ^ m * (-1) ^ (b * n)) • H := by
    funext t
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hH, glaisher_s_sub_tsum_add hr]
  have h := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ))
    (c := (m + n * τ : ℂ)) (f := H)
  rw [zero_add, e, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))] at h
  exact h ▸ h0

/-- **Liouville's theorem** for the difference of `2K rs(2K·)` and the cosecant series: it is an
elliptic function for the lattice `2ℤ + 2τℤ` without poles, hence constant off a discrete set. -/
private lemma exists_glaisher_s_sub_tsum_eventuallyEq_const
    (hr : r = .n ∧ b = 0 ∨ r = .d ∧ b = 1) (τ : ℍ) :
    ∃ c : ℂ, (fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) -
      ∑' n, cosecTerm b τ t n) =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hind : LinearIndependent ℝ ![(2 : ℂ), 2 * τ] := by
    refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
    have hy : y = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
    subst hy
    exact ⟨by simpa using congrArg Complex.re h, rfl⟩
  refine PeriodPair.IsEllipticFunction.exists_eventuallyEq_const (L := ⟨2, 2 * τ, hind⟩)
    ⟨fun z ↦ (meromorphic_glaisher_s r τ z).sub (meromorphic_tsum_cosecTerm b τ z),
      fun l hl z ↦ ?_⟩ (meromorphicOrderAt_glaisher_s_sub_tsum_nonneg hr τ)
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have h := glaisher_s_sub_tsum_add hr τ z (2 * m) (2 * n)
  push_cast at h
  rw [show (m : ℂ) * 2 + n * (2 * τ) = 2 * m + 2 * n * τ by ring, h,
    show b * (2 * n) = 2 * (b * n) by ring, zpow_mul, zpow_mul]
  norm_num

/-- `2K rs(2K·)` is the sum of the cosecant series at every point, for `(r, b) = (n, 0)` and
`(d, 1)`; at the lattice points both are `0`, by Lean's convention `x / 0 = 0` and by the oddness
of the series. -/
private lemma hasSum_cosecTerm_glaisher_s (hr : r = .n ∧ b = 0 ∨ r = .d ∧ b = 1) (τ : ℍ)
    (t : ℂ) :
    HasSum (cosecTerm b τ t) (2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t)) := by
  set H := fun t ↦ 2 * jacobiK τ * jacobiGlaisherTau r .s τ (2 * jacobiK τ * t) -
    ∑' n, cosecTerm b τ t n with hH
  obtain ⟨c, hc⟩ := exists_glaisher_s_sub_tsum_eventuallyEq_const hr τ
  -- `H = c` at every point off the lattice, where `H` is analytic
  have hval : ∀ z, (∀ n : ℤ, sin (π * (z - n * τ)) ≠ 0) → H z = c := fun z hz ↦
    tendsto_nhds_unique (((analyticAt_glaisher_s r τ hz).sub
      (analyticAt_tsum_cosecTerm b τ hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((eventually_codiscrete_iff_forall_eventually_nhdsNE.1 hc z).mono
        fun _ h ↦ h.symm))
  -- `c = 0`, since `H(1/2 + 1) = -H(1/2)`
  have hc0 : c = 0 := by
    have h := glaisher_s_sub_tsum_add hr τ ((0 : ℤ) + 1 / 2) 1 0
    rw [show ((0 : ℤ) : ℂ) + 1 / 2 + ((1 : ℤ) + (0 : ℤ) * τ) = (1 : ℤ) + 1 / 2 by push_cast; ring]
      at h
    have h1 := hval _ (sin_pi_mul_intCast_add_half_sub_ne_zero τ 1)
    have h2 := hval _ (sin_pi_mul_intCast_add_half_sub_ne_zero τ 0)
    simp only [hH] at h1 h2
    rw [h1, h2] at h
    simp only [zpow_one, mul_zero, zpow_zero, mul_one, neg_one_mul] at h
    exact CharZero.eq_neg_self_iff.1 h
  convert (summable_cosecTerm b τ t).hasSum using 1
  by_cases ht : ∀ n : ℤ, sin (π * (t - n * τ)) ≠ 0
  · exact sub_eq_zero.1 ((hval t ht).trans hc0)
  -- at a lattice point `m + nτ` both sides are `0`
  obtain ⟨m, n, rfl⟩ := exists_eq_of_not_forall_sin_ne_zero ht
  have h := tsum_cosecTerm_add b τ 0 m n
  rw [zero_add, tsum_cosecTerm_zero, mul_zero] at h
  rw [h, jacobiGlaisherTau_def, ((nevilleTheta_eq_zero_iff τ.im_pos _).1).2 ⟨m, n, by ring⟩,
    div_zero, mul_zero]

/-! ### The expansions of `sn` and `cn` -/

/-- **The expansions of `sn` and `cn` in cosecants** (DLMF 22.12.2–22.12.3): for `0 < τ.im`, with
`K = jacobiK τ` and `k = thetaModulus τ`,
`2Kk sn(2Kt) = ∑_{n ∈ ℤ} π / sin(π(t − (n + 1/2)τ))` and
`2iKk cn(2Kt) = ∑_{n ∈ ℤ} (−1)ⁿ π / sin(π(t − (n + 1/2)τ))`, both series converging absolutely.
The identities hold for every `t`: at the poles `t = m + (n + 1/2)τ` of `sn(2K·)` and `cn(2K·)`,
where `sin(π(t − (n + 1/2)τ)) = 0`, the left sides are `0` by Lean's convention `x / 0 = 0`, and
so are the sums of the series, whose term at the pole is `0` by the same convention and whose
other terms cancel in pairs. -/
theorem hasSum_jacobiSnTau_cosec {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    let K := jacobiK τ
    let k := thetaModulus τ
    HasSum (fun n : ℤ ↦ π / Complex.sin (π * (t - (n + 1 / 2) * τ)))
        (2 * K * k * jacobiSnTau τ (2 * K * t)) ∧
      HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * π / Complex.sin (π * (t - (n + 1 / 2) * τ)))
        (2 * I * K * k * jacobiCnTau τ (2 * K * t)) := by
  dsimp only
  have hk := thetaModulus_ne_zero hτ
  have ht : 2 * jacobiK τ * t = 2 * jacobiK τ * (t - τ / 2) + τ * jacobiK τ := by ring
  have hterm (b : ℤ) (n : ℤ) : cosecTerm b τ (t - τ / 2) n =
      (-1) ^ (b * n) * π / sin (π * (t - (n + 1 / 2) * τ)) := by
    rw [cosecTerm, show t - τ / 2 - n * τ = t - (n + 1 / 2) * τ by ring]
  constructor
  · have h := hasSum_cosecTerm_glaisher_s (b := 0) (Or.inl ⟨rfl, rfl⟩) ⟨τ, hτ⟩ (t - τ / 2)
    rw [ht, jacobiSnTau_add_tau_mul_jacobiK]
    convert h using 1
    · funext n
      rw [UpperHalfPlane.coe_mk, hterm, zero_mul, zpow_zero, one_mul]
    · generalize jacobiGlaisherTau .n .s τ (2 * jacobiK τ * (t - τ / 2)) = x
      field_simp
  · have h := hasSum_cosecTerm_glaisher_s (b := 1) (Or.inr ⟨rfl, rfl⟩) ⟨τ, hτ⟩ (t - τ / 2)
    rw [ht, jacobiCnTau_add_tau_mul_jacobiK]
    convert h using 1
    · funext n
      rw [UpperHalfPlane.coe_mk, hterm, one_mul]
    · generalize jacobiGlaisherTau .d .s τ (2 * jacobiK τ * (t - τ / 2)) = x
      field_simp
      linear_combination -jacobiK τ * x * I_sq

end TauCeti
