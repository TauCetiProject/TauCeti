/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.Order

/-!
# Landau's lemma for moment-generating functions

Landau's lemma states that the moment-generating function `s ↦ ∫ exp (s * X ω) ∂μ` of a real random
variable `X` cannot be analytically continued past a finite endpoint of its
exponential-integrability domain `ProbabilityTheory.integrableExpSet X μ`: if `integrableExpSet X μ`
contains `(a, a + δ)` for some `δ > 0` and `mgf X μ` agrees on `(a, a + δ)` with a function
`g : ℂ → ℂ` analytic at `a`, then `a ∈ interior (integrableExpSet X μ)`.

No sign or measurability assumption on `X` is needed: any interior point of `integrableExpSet X μ`
forces `AEMeasurable X μ` (`ProbabilityTheory.aemeasurable_of_mem_interior_integrableExpSet`), and
passing to the even-indexed Taylor subseries gives nonnegative terms summing to
`Real.cosh ((σ - z) * X ω) * Real.exp (z * X ω)`, which dominates `Real.exp (σ * X ω) / 2`.

More generally, a meromorphic continuation `g` at `a` with at most a simple pole whose residue `c`
satisfies `c.re ≤ 0` (at a left endpoint) or `0 ≤ c.re` (at a right endpoint) cannot obstruct
convergence: nonnegativity of `mgf X μ` forces `c = 0`, removing the singularity.

## Main results

* `TauCeti.mem_integrableExpSet_of_summable_taylor`: if a local representative `g` of
  `complexMGF X μ` near `z ∈ interior (integrableExpSet X μ)` has a Taylor series at `z` converging
  at `σ`, then `σ ∈ integrableExpSet X μ`.
* `TauCeti.mem_interior_integrableExpSet_of_analyticAt_of_nhdsGT` and
  `TauCeti.mem_interior_integrableExpSet_of_analyticAt_of_nhdsLT`: **Landau's lemma** at a left or
  right endpoint `a` of `integrableExpSet X μ`.
* `TauCeti.mem_interior_integrableExpSet_of_meromorphicAt_of_nhdsGT` and
  `TauCeti.mem_interior_integrableExpSet_of_meromorphicAt_of_nhdsLT`: **Landau's lemma** at a
  meromorphic point `a` with at most a simple pole of residue `c` satisfying `c.re ≤ 0` (resp.
  `0 ≤ c.re`).

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  University Press, 2007, Lemma 15.1.
* D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941, Chapter II, Theorem 5b.
* Adapted from `grh/src/Lib/Analytic/Landau.lean` in
  `https://github.com/lsernau/grh-lean`.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology Nat

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The even-indexed exponential series sums to `(exp y + exp (-y)) / 2`. -/
private theorem hasSum_even_expSeries (y : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * (y ^ (2 * m) / ((2 * m)! : ℝ))) (Real.exp y + Real.exp (-y)) := by
  have hadd : HasSum (fun k : ℕ ↦ y ^ k / (k ! : ℝ) + (-y) ^ k / (k ! : ℝ))
      (Real.exp y + Real.exp (-y)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp y).add
      (NormedSpace.expSeries_div_hasSum_exp (-y))
  refine ((Function.Injective.hasSum_iff (g := fun m : ℕ ↦ 2 * m) (mul_right_injective₀ two_ne_zero)
    fun k hk ↦ ?_).mpr hadd).congr_fun fun m ↦ ?_
  · obtain ⟨m, rfl⟩ : Odd k := Nat.not_even_iff_odd.mp fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp; omega⟩
    rw [Odd.neg_pow ⟨m, rfl⟩, neg_div, add_neg_cancel]
  · simp [two_mul]

/-- If `g` agrees near a real point `z ∈ interior (integrableExpSet X μ)` with `complexMGF X μ`,
then convergence at `σ` of the Taylor series of `g` at `z` implies `σ ∈ integrableExpSet X μ`. -/
theorem mem_integrableExpSet_of_summable_taylor {z σ : ℝ}
    (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg_eq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ)
    (hg : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  have hX : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet hz
  let term (m : ℕ) (ω : Ω) : ℝ :=
    2 * (((σ - z) * X ω) ^ (2 * m) / ((2 * m)! : ℝ)) * Real.exp (z * X ω)
  have hterm_meas (m : ℕ) : AEMeasurable (term m) μ := by unfold term; fun_prop
  have hterm_nonneg (m : ℕ) (ω : Ω) : 0 ≤ term m ω := by
    have hpow : 0 ≤ ((σ - z) * X ω) ^ (2 * m) := Even.pow_nonneg (even_two_mul m) _
    positivity
  have htsum_ge (ω : Ω) : Real.exp (σ * X ω) ≤ ∑' m : ℕ, term m ω := by
    have hsum : ∑' m : ℕ, term m ω =
        (Real.exp ((σ - z) * X ω) + Real.exp (-((σ - z) * X ω))) * Real.exp (z * X ω) := by
      simpa only [term, tsum_mul_right] using congrArg (· * Real.exp (z * X ω))
        (hasSum_even_expSeries ((σ - z) * X ω)).tsum_eq
    rw [hsum, add_mul, ← Real.exp_add, sub_mul, sub_add_cancel]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  let taylor (m : ℕ) : ℝ :=
    2 * (((2 * m)! : ℂ)⁻¹ • (σ - z : ℂ) ^ (2 * m) • iteratedDeriv (2 * m) g z).re
  have hlintegral_term (m : ℕ) : ∫⁻ ω, ‖term m ω‖ₑ ∂μ = ENNReal.ofReal (taylor m) := by
    have hterm_eq : term m = fun ω ↦ 2 * (((2 * m)! : ℝ)⁻¹ * ((σ - z) ^ (2 * m) *
        (X ω ^ (2 * m) * Real.exp (z * X ω)))) := by
      ext ω; simp [term, mul_pow, div_eq_inv_mul, mul_assoc]
    have hint : Integrable (term m) μ := by
      simpa only [hterm_eq] using (((integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        hz (2 * m)).const_mul _).const_mul _).const_mul _
    have htaylor_eq : taylor m = ∫ ω, term m ω ∂μ := by
      simp_rw [taylor, hg_eq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz, hterm_eq,
        integral_const_mul, smul_eq_mul, ← ofReal_natCast]
      norm_cast
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint, htaylor_eq]
    exact congrArg ENNReal.ofReal <| integral_congr_ae <|
      ae_of_all _ fun ω ↦ Real.norm_of_nonneg (hterm_nonneg m ω)
  have htaylor_sum : Summable taylor :=
    ((Complex.hasSum_re hg.hasSum).summable.comp_injective
      (mul_right_injective₀ two_ne_zero)).mul_left 2
  refine ⟨by fun_prop, ?_⟩
  calc ∫⁻ ω, ‖Real.exp (σ * X ω)‖ₑ ∂μ
      ≤ ∫⁻ ω, ‖∑' m, term m ω‖ₑ ∂μ := lintegral_mono fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _),
          Real.eNorm_eq_ofReal (tsum_nonneg (hterm_nonneg · ω))]
        exact ENNReal.ofReal_le_ofReal (htsum_ge ω)
    _ ≤ ∫⁻ ω, ∑' m, ‖term m ω‖ₑ ∂μ := lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' m, ENNReal.ofReal (taylor m) := by
        rw [lintegral_tsum fun m ↦ (hterm_meas m).eNorm, tsum_congr hlintegral_term]
    _ < ⊤ := htaylor_sum.tsum_ofReal_lt_top

/-- **Landau's lemma (left endpoint).** If `integrableExpSet X μ` contains `(a, a + δ)` for some
`δ > 0` and `mgf X μ` agrees on `(a, a + δ)` with a function `g : ℂ → ℂ` analytic at `a`, then
`a ∈ interior (integrableExpSet X μ)`. -/
theorem mem_interior_integrableExpSet_of_analyticAt_of_nhdsGT {a : ℝ}
    (ha : ∀ᶠ x : ℝ in 𝓝[>] a, x ∈ integrableExpSet X μ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g x = mgf X μ x) :
    a ∈ interior (integrableExpSet X μ) := by
  obtain ⟨ε, hε, hg_ball⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨c, hac, hsub_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha.and hg_eq)
  set δ : ℝ := min (ε / 2) ((c - a) / 2) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hac))
  have hIoo_int : Ioo a c ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (fun x hx ↦ (hsub_Ioo hx).1) isOpen_Ioo
  set z : ℝ := a + δ / 2 with hz_def
  have hz_mem : z ∈ Ioo a c :=
    ⟨by linarith, by linarith [hδ_def ▸ min_le_right (ε / 2) ((c - a) / 2)]⟩
  have hza : dist (z : ℂ) a < ε / 2 := by
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [hδ_def ▸ min_le_left (ε / 2) ((c - a) / 2)]
  have hU_sub_ball : ball (z : ℂ) (δ / 2) ⊆ ball (a : ℂ) ε := fun w hw ↦
    (dist_triangle w z a).trans_lt
      (by linarith [mem_ball.mp hw, hδ_def ▸ min_le_left (ε / 2) ((c - a) / 2)])
  have hU_sub_strip : ball (z : ℂ) (δ / 2) ⊆ {w : ℂ | w.re ∈ Ioo a c} := fun w hw ↦ by
    have hre : |w.re - z| < δ / 2 :=
      (Complex.abs_re_le_norm (w - z)).trans_lt (by simpa [Complex.dist_eq] using mem_ball.mp hw)
    exact ⟨by linarith [(abs_lt.mp hre).1],
      by linarith [(abs_lt.mp hre).2, hδ_def ▸ min_le_right (ε / 2) ((c - a) / 2)]⟩
  have heq_on : EqOn g (complexMGF X μ) (ball (z : ℂ) (δ / 2)) := by
    refine (hg_ball.mono hU_sub_ball).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun w hw ↦ hIoo_int (hU_sub_strip hw))
      (convex_ball _ _).isPreconnected (mem_ball_self (half_pos hδ)) ?_
    have hreal : ∀ᶠ x : ℝ in 𝓝[≠] z, g x = complexMGF X μ x := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hz_mem)] with x hx
      rw [complexMGF_ofReal, (hsub_Ioo hx).2]
    exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      fun _ hx ↦ by simpa using hx).frequently hreal.frequently
  have hgz : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ :=
    heq_on.eventuallyEq_of_mem (ball_mem_nhds _ (half_pos hδ))
  have hball_sub : ball (z : ℂ) (ε / 2) ⊆ ball (a : ℂ) ε := fun w hw ↦
    (dist_triangle w z a).trans_lt (by linarith [mem_ball.mp hw, hza])
  have hIoo_sub : Ioo (z - ε / 2) (z + ε / 2) ⊆ integrableExpSet X μ := fun σ hσ ↦ by
    have hσz : dist (σ : ℂ) z < ε / 2 := by
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact mem_integrableExpSet_of_summable_taylor (hIoo_int hz_mem) hgz
      (Complex.hasSum_taylorSeries_on_ball (hg_ball.mono hball_sub).differentiableOn
        (mem_ball.mpr hσz)).summable
  exact interior_maximal hIoo_sub isOpen_Ioo
    ⟨by linarith [hδ_def ▸ min_le_left (ε / 2) ((c - a) / 2)], by linarith⟩

/-- **Landau's lemma (right endpoint).** If `integrableExpSet X μ` contains `(a - δ, a)` for some
`δ > 0` and `mgf X μ` agrees on `(a - δ, a)` with a function `g : ℂ → ℂ` analytic at `a`, then
`a ∈ interior (integrableExpSet X μ)`. -/
theorem mem_interior_integrableExpSet_of_analyticAt_of_nhdsLT {a : ℝ}
    (ha : ∀ᶠ x : ℝ in 𝓝[<] a, x ∈ integrableExpSet X μ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[<] a, g x = mgf X μ x) :
    a ∈ interior (integrableExpSet X μ) := by
  have hneg_set : integrableExpSet (-X) μ = (Homeomorph.neg ℝ) ⁻¹' integrableExpSet X μ := by
    ext t; simp [integrableExpSet]
  have htend : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-a)) (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds |>.trans
      (by simp), eventually_nhdsWithin_of_forall fun x hx ↦ neg_lt.mpr hx⟩
  have h_an : AnalyticAt ℂ (fun z : ℂ ↦ g (-z)) ((-a : ℝ) : ℂ) :=
    AnalyticAt.comp (g := g) (f := fun z : ℂ ↦ -z) (by simpa using hg) analyticAt_id.neg
  have h_eq : ∀ᶠ x : ℝ in 𝓝[>] (-a), g (-x) = mgf (-X) μ x := by
    filter_upwards [htend.eventually hg_eq] with x hx; simpa [mgf, mul_neg] using hx
  have hmem := mem_interior_integrableExpSet_of_analyticAt_of_nhdsGT (X := -X) (a := -a)
    (by filter_upwards [htend.eventually ha] with x hx; simpa [hneg_set] using hx) h_an h_eq
  rw [hneg_set, ← (Homeomorph.neg ℝ).preimage_interior] at hmem
  simpa using hmem

/-- **Landau's lemma with a simple pole (left endpoint).** If `integrableExpSet X μ` contains
`(a, a + δ)` for some `δ > 0`, and `g` is meromorphic at `a`, agrees with `mgf X μ` on `(a, a + δ)`,
and satisfies `(z - a) * g z → c` as `z → a` (`z ≠ a`) with `c.re ≤ 0`, then
`a ∈ interior (integrableExpSet X μ)`. -/
theorem mem_interior_integrableExpSet_of_meromorphicAt_of_nhdsGT {a : ℝ}
    (ha : ∀ᶠ x : ℝ in 𝓝[>] a, x ∈ integrableExpSet X μ) {g : ℂ → ℂ} (hg : MeromorphicAt g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g x = mgf X μ x) {c : ℂ} (hc : c.re ≤ 0)
    (hg_res : Tendsto (fun z : ℂ ↦ (z - a) * g z) (𝓝[≠] a) (𝓝 c)) :
    a ∈ interior (integrableExpSet X μ) := by
  have htend_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] a) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have hc_re : 0 ≤ c.re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto c).comp (hg_res.comp htend_real)) ?_
    filter_upwards [hg_eq, self_mem_nhdsWithin] with x hgx (hx : a < x)
    simp only [Function.comp_apply, hgx, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (sub_nonneg.mpr hx.le) mgf_nonneg
  have hc_im : c.im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto c).comp (hg_res.comp htend_real)) <|
      tendsto_const_nhds.congr' ?_
    filter_upwards [hg_eq] with x hgx
    simp [hgx, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  obtain rfl : c = 0 := Complex.ext (le_antisymm hc hc_re) hc_im
  let G (z : ℂ) : ℂ := (z - a) • g z
  obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
    MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
  refine mem_interior_integrableExpSet_of_analyticAt_of_nhdsGT ha hp.dslope_fslope.analyticAt ?_
  filter_upwards [hg_eq, self_mem_nhdsWithin] with x hgx (hx : a < x)
  rw [eqOn_dslope_sub_smul g a (ofReal_injective.ne hx.ne'), hgx]

/-- **Landau's lemma with a simple pole (right endpoint).** If `integrableExpSet X μ` contains
`(a - δ, a)` for some `δ > 0`, and `g` is meromorphic at `a`, agrees with `mgf X μ` on `(a - δ, a)`,
and satisfies `(z - a) * g z → c` as `z → a` (`z ≠ a`) with `0 ≤ c.re`, then
`a ∈ interior (integrableExpSet X μ)`. -/
theorem mem_interior_integrableExpSet_of_meromorphicAt_of_nhdsLT {a : ℝ}
    (ha : ∀ᶠ x : ℝ in 𝓝[<] a, x ∈ integrableExpSet X μ) {g : ℂ → ℂ} (hg : MeromorphicAt g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[<] a, g x = mgf X μ x) {c : ℂ} (hc : 0 ≤ c.re)
    (hg_res : Tendsto (fun z : ℂ ↦ (z - a) * g z) (𝓝[≠] a) (𝓝 c)) :
    a ∈ interior (integrableExpSet X μ) := by
  have hneg_set : integrableExpSet (-X) μ = (Homeomorph.neg ℝ) ⁻¹' integrableExpSet X μ := by
    ext t; simp [integrableExpSet]
  have htend : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-a)) (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds |>.trans
      (by simp), eventually_nhdsWithin_of_forall fun x hx ↦ neg_lt.mpr hx⟩
  have h_mero : MeromorphicAt (fun z : ℂ ↦ g (-z)) ((-a : ℝ) : ℂ) :=
    MeromorphicAt.comp_analyticAt (f := g) (g := fun z : ℂ ↦ -z) (by simpa using hg)
      analyticAt_id.neg
  have h_res : Tendsto (fun z : ℂ ↦ (z - (-a : ℝ)) * g (-z)) (𝓝[≠] ((-a : ℝ) : ℂ)) (𝓝 (-c)) := by
    have hneg_c : Tendsto (fun z : ℂ ↦ -z) (𝓝[≠] ((-a : ℝ) : ℂ)) (𝓝[≠] (a : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds |>.trans
        (by simp), eventually_nhdsWithin_of_forall fun z hz ↦ by
          simpa [neg_eq_iff_eq_neg] using hz⟩
    refine ((hg_res.comp hneg_c).neg).congr fun z ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_neg, sub_neg_eq_add]; ring
  have h_eq : ∀ᶠ x : ℝ in 𝓝[>] (-a), g (-x) = mgf (-X) μ x := by
    filter_upwards [htend.eventually hg_eq] with x hx; simpa [mgf, mul_neg] using hx
  have hmem := mem_interior_integrableExpSet_of_meromorphicAt_of_nhdsGT (X := -X) (a := -a)
    (by filter_upwards [htend.eventually ha] with x hx; simpa [hneg_set] using hx)
    h_mero h_eq (by simpa using hc) h_res
  rw [hneg_set, ← (Homeomorph.neg ℝ).preimage_interior] at hmem
  simpa using hmem

end TauCeti
