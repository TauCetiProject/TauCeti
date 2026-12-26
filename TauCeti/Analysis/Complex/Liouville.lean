/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, OpenAI Codex
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Liouville's theorem and affine rigidity

An entire function `f` with `f(s) = -g(1 / s) / s²` near infinity, where `g` is continuous at
`0`, vanishes identically (`Differentiable.eq_zero_of_eq_neg_inv_sq_smul`): it tends to `0` at
infinity, so it is zero by Liouville's theorem. This is the transformation law of the coefficient
of a one-form `f(t) dt = g(s) ds` under the change of coordinate `s = 1 / t`, and it shows that a
holomorphic one-form on the Riemann sphere vanishes.

An entire function that is little-o of `z ^ (n + 1)` is a polynomial of degree at most `n`
(`Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow`). In particular, an entire function
that is little-o of `z²` is affine, with its value and derivative at zero as coefficients
(`Differentiable.eq_affine_of_isLittleO_sq`). This strict-growth form of Liouville's theorem
identifies the exponent in an order-one Hadamard factorization.

An entire function with values in a complex normed space that is `O(z)` at infinity and `o(z)` along
some nontrivial filter tending to infinity is constant
(`Differentiable.apply_eq_apply_of_isBigO_id_of_isLittleO_id`). This applies when the function is
bounded for `Re z ≤ a` and at most a constant times `‖z‖` for `a ≤ Re z`
(`Differentiable.apply_eq_apply_of_norm_le_of_re_le`).

An entire function whose iterated derivatives at `0` vanish beyond order `n` is the polynomial of
degree at most `n` given by its Taylor coefficients
(`Differentiable.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero`). Cauchy's estimates then
show that an entire function bounded by `C R ^ s` on the circles `‖z‖ = R` for arbitrarily large
`R` is a polynomial of degree at most `⌊s⌋₊`
(`Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow`); no bound between those
circles is needed.

An entire map `f : E → V` between complex inner product spaces, with `E` finite-dimensional and
nonzero, vanishes when `‖f w‖² (1 + ‖w‖)^(-a)` is integrable for some `a < dim_ℝ E`
(`Differentiable.eq_zero_of_integrable_norm_sq_mul_rpow`). This is Liouville's theorem in weighted
`L²`: by the sub-mean inequality on balls, `‖f x‖²` is bounded by a multiple of `R^(a - dim_ℝ E)`
for every large radius `R`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
* `Growth.lean` and `Order.lean` in
  [PrimeNumberTheoremAnd, revision df0ccba](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/df0ccba486bb86e273ecab565b6ab222c37f8320/PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/HadamardFactorization),
  whose order-rigidity step for the Hadamard quotient is the source of
  `Differentiable.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero` and
  `Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow`; here only an unbounded
  set of circles is assumed.
-/

public section

open Set Filter Topology

namespace Differentiable

/-- **Liouville's theorem for the transformation law of a one-form under `t ↦ 1 / t`.** If an entire
function `f` satisfies `f(s) = -g(1 / s) / s²` near infinity, with `g` continuous at `0`, then
`f` tends to `0` at infinity, so it vanishes. -/
theorem eq_zero_of_eq_neg_inv_sq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : ℂ → F} (hf : Differentiable ℂ f) (hg : ContinuousAt g 0)
    (h : ∀ᶠ s in cocompact ℂ, f s = -(s ^ 2)⁻¹ • g s⁻¹) (t : ℂ) : f t = 0 := by
  have hinv : Tendsto (fun s : ℂ ↦ s⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hlim : Tendsto (fun s : ℂ ↦ -(s⁻¹ ^ 2) • g s⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using (hinv.pow 2).neg.smul (hg.tendsto.comp hinv)
  refine hf.apply_eq_of_tendsto_cocompact t (hlim.congr' ?_)
  filter_upwards [h] with s hs
  rw [hs, inv_pow]

end Differentiable

open Complex Bornology Asymptotics

/-- The case of a complete space of
`Differentiable.apply_eq_apply_of_isBigO_id_of_isLittleO_id`. -/
private theorem apply_eq_apply_of_isBigO_id_of_isLittleO_id_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {l : Filter ℂ}
    [l.NeBot] (hf : Differentiable ℂ f) (hO : f =O[cobounded ℂ] (fun z ↦ z))
    (hl : l ≤ cobounded ℂ) (ho : f =o[l] (fun z ↦ z)) (z w : ℂ) : f z = f w := by
  have hne : ∀ᶠ z in cobounded ℂ, z ≠ 0 := eventually_ne_cobounded 0
  have hslope {z : ℂ} (hz : z ≠ 0) : z⁻¹ • (f z - f 0) = dslope f 0 z := by
    rw [dslope_of_ne f hz, slope_def_module, sub_zero]
  have hconst : (fun _ ↦ f 0) =o[cobounded ℂ] (fun z : ℂ ↦ z) :=
    isLittleO_const_left.2 (.inr tendsto_norm_cobounded_atTop)
  have hinv := isBigO_refl (fun z : ℂ ↦ z⁻¹)
  -- The divided difference at `0` is entire and bounded at infinity, hence constant.
  have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  have hbdd : dslope f 0 =O[cocompact ℂ] (1 : ℂ → ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine ((hinv _).smul (hO.sub hconst.isBigO)).norm_right.congr' (hne.mono fun z ↦ hslope)
      (hne.mono fun z hz ↦ ?_)
    simp [hz]
  obtain ⟨c, hc⟩ := Function.isConst_iff_exists_eq_const.1 (hd.isConst_of_isBigO_one hbdd)
  -- Along `l` it tends to `0`.
  have hlim : Tendsto (dslope f 0) l (𝓝 0) := by
    refine (isLittleO_one_iff ℝ).1 (((hinv _).smul_isLittleO
      (ho.sub (hconst.mono hl))).norm_right.congr' ((hne.filter_mono hl).mono fun z ↦ hslope)
      ((hne.filter_mono hl).mono fun z hz ↦ ?_))
    simp [hz]
  have hc0 : c = 0 := by
    rw [hc] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have key (z : ℂ) : f z = f 0 := by
    have h := sub_smul_dslope f 0 z
    rw [hc, hc0, Function.const_apply, smul_zero] at h
    exact sub_eq_zero.1 h.symm
  rw [key z, key w]

/-- **Liouville's theorem at linear growth.** An entire function `f` with values in a complex normed
space that is `O(z)` at infinity, and `o(z)` along some nontrivial filter `l` tending to infinity,
is constant. -/
theorem Differentiable.apply_eq_apply_of_isBigO_id_of_isLittleO_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {l : Filter ℂ}
    [l.NeBot] (hf : Differentiable ℂ f) (hO : f =O[cobounded ℂ] (fun z ↦ z))
    (hl : l ≤ cobounded ℂ) (ho : f =o[l] (fun z ↦ z)) (z w : ℂ) : f z = f w := by
  let e : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have he (x : E) : ‖e x‖ = ‖x‖ := e.norm_map x
  exact e.injective (apply_eq_apply_of_isBigO_id_of_isLittleO_id_aux (f := fun z ↦ e (f z))
    (e.toContinuousLinearMap.differentiable.comp hf)
    (IsBigO.of_norm_left (by simpa only [he] using hO.norm_left)) hl
    (IsLittleO.of_norm_left (by simpa only [he] using ho.norm_left)) z w)

/-- **Liouville's theorem at linear growth, for a function bounded on a half-plane.** An entire
function `f` with values in a complex normed space such that `‖f z‖ ≤ M` for `Re z ≤ a` and
`‖f z‖ ≤ N * ‖z‖` for `a ≤ Re z` is constant. -/
theorem Differentiable.apply_eq_apply_of_norm_le_of_re_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {a M N : ℝ} (hf : Differentiable ℂ f)
    (hM : ∀ z : ℂ, z.re ≤ a → ‖f z‖ ≤ M) (hN : ∀ z : ℂ, a ≤ z.re → ‖f z‖ ≤ N * ‖z‖) (z w : ℂ) :
    f z = f w := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (Complex.ofReal_re a).le)
  have hneg : Tendsto (fun x : ℝ ↦ (-x : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  refine hf.apply_eq_apply_of_isBigO_id_of_isLittleO_id (l := map (fun x : ℝ ↦ (-x : ℂ)) atTop)
    (.of_bound (max M N) ?_) hneg ?_ z w
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
    rcases le_total z.re a with h | h
    · exact ((hM z h).trans (le_mul_of_one_le_right hM0 hz)).trans
        (mul_le_mul_of_nonneg_right (le_max_left M N) (norm_nonneg z))
    · exact (hN z h).trans (mul_le_mul_of_nonneg_right (le_max_right M N) (norm_nonneg z))
  · -- On the negative real axis `f` is bounded, so it is `o(z)` there.
    have hO : f =O[map (fun x : ℝ ↦ (-x : ℂ)) atTop] (fun _ ↦ (1 : ℝ)) := by
      refine .of_bound M (eventually_map.2 ((eventually_ge_atTop (-a)).mono fun x hx ↦ ?_))
      have hx' : (-x : ℂ).re ≤ a := by
        rw [Complex.neg_re, Complex.ofReal_re]
        linarith
      simpa using hM _ hx'
    exact hO.trans_isLittleO (isLittleO_const_left.2
      (.inr (tendsto_norm_cobounded_atTop.mono_left hneg)))

/-- An entire function that is little-o of `z ^ (n + 1)` is a polynomial of degree at most `n`. -/
theorem Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : f =o[cobounded ℂ] (· ^ (n + 1))) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval := by
  obtain ⟨p, hp, rfl⟩ := hf.exists_eq_polynomial_eval_of_isBigO_pow h.isBigO
  refine ⟨p, Nat.le_of_lt_succ (hp.lt_of_ne fun hpn ↦ ?_), rfl⟩
  -- A polynomial of exact degree `n + 1` is not little-o of `z ^ (n + 1)`.
  have hc : p.leadingCoeff ≠ 0 := by
    rw [Ne, Polynomial.leadingCoeff_eq_zero]
    rintro rfl
    simp at hpn
  have hlead : (· ^ (n + 1)) =O[cobounded ℂ] p.eval := by
    rw [← hpn]
    exact (isBigO_self_const_mul hc _ _).trans
      Polynomial.isEquivalent_cobounded_leading_monomial.symm.isBigO
  refine isLittleO_irrefl ?_ (hlead.trans_isLittleO h)
  exact (eventually_ne_cobounded (0 : ℂ)).frequently.mono fun z hz ↦ pow_ne_zero _ hz

/-- An entire function whose iterated derivatives at `0` vanish beyond order `n` is a polynomial
of degree at most `n`. -/
theorem Differentiable.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : ∀ k, n < k → iteratedDeriv k f 0 = 0) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval := by
  open Polynomial in
  refine ⟨∑ k ∈ Finset.range (n + 1), C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * X ^ k,
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), funext fun z ↦ ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire' 0 z hf, tsum_eq_sum (s := Finset.range (n + 1))]
  · simp [Polynomial.eval_finsetSum]
  · intro k hk
    simp [h k (by simpa using hk)]

/-- **Liouville's theorem along a sequence of circles.** An entire function bounded by `C R ^ s`
on the circles `‖z‖ = R` for arbitrarily large `R` is a polynomial of degree at most `⌊s⌋₊`. -/
theorem Differentiable.exists_eq_polynomial_eval_of_frequently_norm_le_rpow {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C s : ℝ}
    (h : ∃ᶠ R in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ C * R ^ s) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ ⌊s⌋₊ ∧ f = p.eval := by
  refine hf.exists_eq_polynomial_eval_of_iteratedDeriv_eq_zero fun k hk ↦ ?_
  have hks : s < k := (Nat.lt_floor_add_one s).trans_le (by exact_mod_cast hk)
  -- Cauchy's estimate on each such circle bounds the `k`-th derivative by `k! C R ^ (s - k)`.
  have hbound : ∃ᶠ R in atTop, ‖iteratedDeriv k f 0‖ ≤ k.factorial * C * R ^ (s - k) := by
    refine (h.and_eventually (eventually_gt_atTop 0)).mono fun R ⟨hR, hR0⟩ ↦ ?_
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0
      hf.diffContOnCl hR).trans_eq ?_
    rw [Real.rpow_sub hR0, Real.rpow_natCast]
    ring
  -- Since `s < k`, this bound tends to zero.
  have htend : Tendsto (fun R : ℝ ↦ k.factorial * C * R ^ (s - k)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (y := k - s) (by linarith)).const_mul
      ((k.factorial : ℝ) * C)
  refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
  obtain ⟨R, hR, hRε⟩ := (hbound.and_eventually (htend.eventually (gt_mem_nhds hε))).exists
  exact hR.trans hRε.le

/-- An entire function that is little-o of the square is affine, with its value and derivative
at zero as coefficients. -/
theorem Differentiable.eq_affine_of_isLittleO_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : f =o[cobounded ℂ] (fun z ↦ z ^ 2)) :
    ∀ z, f z = f 0 + _root_.deriv f 0 * z := by
  obtain ⟨p, hp, rfl⟩ := hf.exists_eq_polynomial_eval_of_isLittleO_pow (n := 1) h
  have hlin : p.eval = fun z ↦ p.coeff 0 + p.coeff 1 * z := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
    funext z
    simp [add_comm]
  rw [hlin]
  intro z
  simp

open MeasureTheory Metric Module

/-- The sub-mean inequality on the ball `B(x, R)`, where the weight `(1 + ‖w‖)^(-b)` is at least
`(1 + ‖x‖ + R)^(-b)`: `R^d μ(B(0, 1)) ‖f x‖² ≤ (1 + ‖x‖ + R)^b ∫ ‖f‖² (1 + ‖w‖)^(-b)`. -/
private theorem pow_mul_measureReal_ball_mul_norm_sq_le {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f : E → V} (hf : Differentiable ℂ f) {b : ℝ}
    (hb0 : 0 ≤ b) (hbi : Integrable (fun w ↦ ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) μ) (x : E) {R : ℝ}
    (hR : 0 < R) :
    R ^ (finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) * ‖f x‖ ^ 2 ≤
      (1 + ‖x‖ + R) ^ b * ∫ w, ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b) ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hpt (w : E) (hw : w ∈ ball x R) :
      ‖f w‖ ^ 2 ≤ (1 + ‖x‖ + R) ^ b * (‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) := by
    have hw' : ‖w‖ ≤ ‖x‖ + R := (norm_lt_of_mem_ball hw).le
    have h1 : 0 < 1 + ‖w‖ := by positivity
    calc ‖f w‖ ^ 2 = (1 + ‖w‖) ^ b * (‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) := by
          rw [mul_left_comm, ← Real.rpow_add h1, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (1 + ‖x‖ + R) ^ b * (‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1.le (by linarith) hb0)
            (by positivity)
  calc R ^ (finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) * ‖f x‖ ^ 2
      = μ.real (ball x R) * ‖f x‖ ^ 2 := by
        rw [μ.addHaar_real_ball_of_pos x hR, Real.rpow_natCast]
    _ ≤ ∫ w in ball x R, ‖f w‖ ^ 2 ∂μ :=
      TauCeti.mul_norm_sq_le_setIntegral_ball hf.differentiableOn hf.continuous.continuousOn
    _ ≤ ∫ w in ball x R, (1 + ‖x‖ + R) ^ b * (‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) ∂μ :=
      setIntegral_mono_on (((hf.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall)
        ((hbi.const_mul _).integrableOn) measurableSet_ball hpt
    _ = (1 + ‖x‖ + R) ^ b * ∫ w in ball x R, ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b) ∂μ :=
      integral_const_mul _ _
    _ ≤ (1 + ‖x‖ + R) ^ b * ∫ w, ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b) ∂μ :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hbi (ae_of_all _ fun w ↦ by positivity))
        (by positivity)

/-- **Liouville's theorem in weighted `L²`.** Let `E` be a nonzero finite-dimensional complex
inner product space with an additive Haar measure `μ`, and `f : E → V` an entire map to a complex
inner product space. If `‖f w‖² (1 + ‖w‖)^(-a)` is integrable for some `a < dim_ℝ E`, then `f`
vanishes. For `a > dim_ℝ E` the statement fails: on `ℂ` the constant `1` is square integrable for
the weight `(1 + ‖w‖)^(-3)`. -/
theorem Differentiable.eq_zero_of_integrable_norm_sq_mul_rpow {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f : E → V} (hf : Differentiable ℂ f) {a : ℝ}
    (ha : a < finrank ℝ E) (hi : Integrable (fun w ↦ ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-a)) μ) :
    f = 0 := by
  funext x
  set d : ℝ := (finrank ℝ E : ℝ)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hd : 0 < d := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
  have hwc : Continuous fun w : E ↦ (1 + ‖w‖) ^ (-max a 0) :=
    (continuous_const.add continuous_norm).rpow_const fun w ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg w)).ne'
  -- Raising the exponent to `b = max a 0 ≥ 0` keeps the integrability and the bound `b < d`.
  set b := max a 0
  have hb : b < d := max_lt ha hd
  have hb0 : 0 ≤ b := le_max_right a 0
  have hbi : Integrable (fun w ↦ ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b)) μ := by
    refine hi.mono' ((hf.continuous.norm.pow 2).mul hwc).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg w)) (neg_le_neg (le_max_left a 0))) (by positivity)
  set I := ∫ w, ‖f w‖ ^ 2 * (1 + ‖w‖) ^ (-b) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun w ↦ by positivity
  set c₀ := μ.real (ball (0 : E) 1)
  have hc₀ : 0 < c₀ := Metric.measureReal_ball_pos μ 0 one_pos
  have key (R : ℝ) (hR : 0 < R) : R ^ d * c₀ * ‖f x‖ ^ 2 ≤ (1 + ‖x‖ + R) ^ b * I :=
    pow_mul_measureReal_ball_mul_norm_sq_le hf hb0 hbi x hR
  -- For `R ≥ 1 + ‖x‖` this gives `‖f x‖² ≤ 2^b I / c₀ · R^(b - d)`, which tends to `0`.
  have hbound : ∀ᶠ R in atTop, ‖f x‖ ^ 2 ≤ 2 ^ b * I / c₀ * R ^ (b - d) := by
    filter_upwards [eventually_ge_atTop (1 + ‖x‖), eventually_gt_atTop 0] with R hRx hR
    have h2 : (1 + ‖x‖ + R) ^ b ≤ 2 ^ b * R ^ b := by
      rw [← Real.mul_rpow zero_le_two hR.le]
      gcongr
      linarith
    rw [Real.rpow_sub hR, div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith [key R hR, mul_le_mul_of_nonneg_right h2 hI]
  have htend : Tendsto (fun R : ℝ ↦ 2 ^ b * I / c₀ * R ^ (b - d)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (y := d - b) (by linarith)).const_mul
      (2 ^ b * I / c₀)
  have h0 : ‖f x‖ ^ 2 ≤ 0 := ge_of_tendsto htend hbound
  simpa using h0
