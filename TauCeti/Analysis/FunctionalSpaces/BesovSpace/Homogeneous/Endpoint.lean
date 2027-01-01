/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Complete
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Critical
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Schwartz

/-!
# The product estimates in homogeneous Besov spaces fail at the endpoints

Let `n ≥ 1` be the dimension of `E`. For `s₁, s₂ < n / 2` with `0 < s₁ + s₂`, multiplication maps
`\dot B^{s₁}_{2,2} × \dot B^{s₂}_{2,2}` to `\dot B^s_{2,q}`, `s = s₁ + s₂ - n / 2`
(`TauCeti.HomogeneousBesovSpace.smulL`). On `ℝ⁴` this contains the products
`\dot H^1 × \dot H^{σ+1} → \dot H^σ` for `-2 < σ < 1`. This file shows that the estimate fails at
both ends of this range, already for real Schwartz functions.

* **`s₁ + s₂ = 0`, that is `σ = -2`.** The square of a nonzero real Schwartz function `f` has
  nonzero integral, so it does not lie in `\dot B^{-n/2}_{2,q}` for any `q ≠ ∞`
  (`TauCeti.not_memHomogeneousBesov_of_eq_mul_self`). There is such an `f` which lies in every
  space `\dot B^s_{p,q}`
  (`TauCeti.exists_forall_memHomogeneousBesov_and_not_memHomogeneousBesov_mul_self`): it has
  spectrum in an annulus.
* **`s₂ = n / 2`, that is `σ = 1`.** For `q > 1` and `-n/2 < s < n/2` there is no bound
  `‖f g‖_{\dot B^s_{2,r}} ≤ C ‖f‖_{\dot B^s_{2,r}} ‖g‖_{\dot B^{n/p}_{p,q}}`
  (`TauCeti.HomogeneousBesovSpace.not_exists_norm_mul_le`).

## The argument at the upper endpoint

A bound with constant `C` can be iterated: `‖gᵏ f‖ ≤ (C ‖g‖)ᵏ ‖f‖`. The pairing with `f` is
continuous on `\dot B^s_{2,r}` for `s < n/2`, so `∫ g²ᵐ f² ≤ K (C ‖g‖)²ᵐ` for every `m`. Letting
`m → ∞` gives `|g 0| ≤ C ‖g‖` if `f 0 ≠ 0`. So `\dot B^{n/p}_{p,q}` would control the values of
Schwartz functions. For `q > 1` it does not
(`TauCeti.HomogeneousBesovSpace.not_exists_norm_apply_zero_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.6
  (the product estimates).
-/

public section

noncomputable section

open FourierTransform MeasureTheory Metric Module TemperedDistribution Topology Filter
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pairing of scalar Schwartz functions by multiplication is the pointwise product. -/
private theorem pairing_mul_apply (f g : 𝓢(E, ℂ)) (x : E) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g x = f x * g x := by
  rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

/-! ### The lower endpoint -/

/-- **The square of a real Schwartz function is not in `\dot B^{-n/2}_{2,q}`.** Let `f ≠ 0` be a
real Schwartz function on a space of dimension `n ≥ 1`. Then `f² ∉ \dot B^{-n/2}_{2,q}` for every
`q ≠ ∞`, because `∫ f² ≠ 0`. For `q = ∞` every Schwartz function lies in this space
(`SchwartzMap.memHomogeneousBesov_two_top`). -/
theorem not_memHomogeneousBesov_of_eq_mul_self [Nontrivial E] (φ : ContDiffBump (0 : E))
    {f h : 𝓢(E, ℂ)} (hf : ∀ x, (f x).im = 0) (hf₀ : f ≠ 0) (hh : ∀ x, h x = f x * f x) {q : ℝ≥0∞}
    (hq : q ≠ ∞) :
    ¬ (h : 𝓢'(E, ℂ)).MemHomogeneousBesov φ (-((finrank ℝ E : ℝ) / 2)) 2 q := by
  have hre (x : E) : h x = (((f x).re ^ 2 : ℝ) : ℂ) := by
    have hr : ((f x).re : ℂ) = f x := Complex.ext rfl (hf x).symm
    rw [hh, Complex.ofReal_pow, hr, sq]
  have hint : ∫ x, h x ≠ 0 := by
    simp_rw [hre]
    rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hf₀
    refine (integral_pos_of_integrable_nonneg_ne_zero (f := fun y ↦ (f y).re ^ 2) (x := x)
      (by fun_prop) ?_ (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 fun h0 ↦ hx ?_)).ne'
    · exact h.integrable.re.congr <| .of_forall fun y ↦
        (congrArg Complex.re (hre y)).trans (Complex.ofReal_re _)
    · exact Complex.ext h0 (hf x)
  -- The spaces increase with `q`, so it suffices to exclude the exponent `max q 1`.
  intro hmem
  have hmem' := (h.memHomogeneousBesov_two_iff_of_integral_ne_zero φ hint (by simp)).1
    (hmem.mono (le_max_left q 1))
  simp [hq] at hmem'

/-- **The product estimate fails at the lower endpoint.** On a space of dimension `n ≥ 1` there is a
real Schwartz function `f` which lies in every homogeneous Besov space `\dot B^s_{p,q}`,
`1 ≤ p, q ≤ ∞`, and whose square does not lie in `\dot B^{-n/2}_{2,q}` for any `q ≠ ∞`. So for
`s₁ + s₂ = 0` multiplication does not map `\dot H^{s₁} × \dot H^{s₂}` to `\dot H^{-n/2}`. -/
theorem exists_forall_memHomogeneousBesov_and_not_memHomogeneousBesov_mul_self [Nontrivial E]
    (φ : ContDiffBump (0 : E)) :
    ∃ f h : 𝓢(E, ℂ), (∀ x, (f x).im = 0) ∧ (∀ x, h x = f x * f x) ∧
      (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        (f : 𝓢'(E, ℂ)).MemHomogeneousBesov φ s p q) ∧
      ∀ q : ℝ≥0∞, q ≠ ∞ →
        ¬ (h : 𝓢'(E, ℂ)).MemHomogeneousBesov φ (-((finrank ℝ E : ℝ) / 2)) 2 q := by
  obtain ⟨f, hf, hf₀, hmem⟩ := exists_forall_memHomogeneousBesov_and_apply_zero_ne_zero φ
  have hf₁ : f ≠ 0 := fun h ↦ hf₀ (by rw [h, zero_apply])
  exact ⟨f, SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f f, hf, pairing_mul_apply f f, hmem,
    fun q hq ↦ not_memHomogeneousBesov_of_eq_mul_self φ hf hf₁ (pairing_mul_apply f f) hq⟩

namespace HomogeneousBesovSpace

variable (φ : ContDiffBump (0 : E))

/-! ### The upper endpoint -/

/-- If `∫ a²ᵐ b² ≤ K M²ᵐ` for every `m` and `b 0 ≠ 0`, then `|a 0| ≤ M`. -/
private theorem abs_apply_zero_le_of_forall_integral_le {a b : E → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hb₀ : b 0 ≠ 0)
    (hi : ∀ m : ℕ, Integrable fun x ↦ a x ^ (2 * m) * b x ^ 2) {K M : ℝ} (hM : 0 ≤ M)
    (h : ∀ m : ℕ, ∫ x, a x ^ (2 * m) * b x ^ 2 ≤ K * M ^ (2 * m)) : |a 0| ≤ M := by
  by_contra! hlt
  obtain ⟨c, hMc, hca⟩ := exists_between hlt
  have hc : 0 < c := hM.trans_lt hMc
  have hb₁ : 0 < b 0 ^ 2 := by positivity
  -- On a ball around the origin `|a| ≥ c` and `b² ≥ b(0)² / 2`.
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((ha.abs.tendsto 0 |>.eventually_const_lt hca).and
      ((hb.pow 2).tendsto 0 |>.eventually_const_lt (half_lt_self hb₁)))
  set V := (volume : Measure E).real (ball 0 ρ)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 hρ).ne' measure_ball_lt_top.ne
  have hm (m : ℕ) : V * (b 0 ^ 2 / 2) ≤ K * ((M / c) ^ 2) ^ m := by
    have h1 : V * (c ^ (2 * m) * (b 0 ^ 2 / 2)) ≤ K * M ^ (2 * m) := calc
      V * (c ^ (2 * m) * (b 0 ^ 2 / 2)) = ∫ _ in ball (0 : E) ρ, c ^ (2 * m) * (b 0 ^ 2 / 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in ball (0 : E) ρ, a x ^ (2 * m) * b x ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hi m).integrableOn measurableSet_ball fun x hx ↦ ?_
          rw [← (even_two_mul m).pow_abs (a x)]
          gcongr
          · exact (hball x hx).1.le
          · exact (hball x hx).2.le
      _ ≤ ∫ x, a x ^ (2 * m) * b x ^ 2 := setIntegral_le_integral (hi m) <| .of_forall fun x ↦
          mul_nonneg ((even_two_mul m).pow_nonneg _) (sq_nonneg _)
      _ ≤ _ := h m
    rw [← pow_mul, div_pow, ← mul_div_assoc K, le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (M / c) ^ 2) (by positivity)
    (pow_lt_one₀ (by positivity) ((div_lt_one hc).2 hMc) two_ne_zero)).const_mul K
  rw [mul_zero] at hlim
  exact (ge_of_tendsto' hlim hm).not_gt (by positivity)

/-- The pairing `u ↦ ∫ f u` with a Schwartz function `f` is bounded on the Schwartz functions of
`\dot B^s_{2,r}` for `s < n / 2`. -/
private theorem exists_norm_integral_mul_le [Nontrivial E] {s : ℝ} (hs : s < (finrank ℝ E : ℝ) / 2)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : 𝓢(E, ℂ)) :
    ∃ K : ℝ, ∀ (u : 𝓢(E, ℂ)) (w : HomogeneousBesovSpace ℂ φ s 2 r), w.toDistr = u →
      ‖∫ x, f x * u x‖ ≤ K * ‖w‖ := by
  have hs' : RealizationCondition E s 2 r := .inl (by simpa [div_eq_mul_inv] using hs)
  let L : HomogeneousBesovSpace ℂ φ s 2 r →L[ℂ] ℂ :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ f).comp
      ⟨realization hs', continuous_realization hs'⟩
  refine ⟨‖L‖, fun u w hw ↦ ?_⟩
  have hmem : w.toDistr ∈ vanishingAtLowFrequencies ℂ φ := by
    rw [hw, ← Lp.toTemperedDistribution_toLp_eq (p := 2), ← mem_vanishingAtLowFrequenciesLp,
      vanishingAtLowFrequenciesLp_eq_top φ ENNReal.ofNat_ne_top]
    exact Submodule.mem_top
  have hL : L w = ∫ x, f x * u x := by
    have h : L w = realization hs' w f :=
      (ContinuousLinearMap.comp_apply _ _ _).trans (PointwiseConvergenceCLM.evalCLM_apply _ _ _ _)
    rw [h, realization_eq_toDistr hs' w hmem, hw,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume u f]
    simp only [smul_eq_mul]
  exact hL ▸ L.le_opNorm w

/-- **Iterating a product bound.** If multiplication by the Schwartz function `g` satisfies
`‖g f‖ ≤ M ‖f‖` in `\dot B^s_{2,r}` on real Schwartz functions, then `‖gᵏ f‖ ≤ Mᵏ ‖f‖`. -/
private theorem exists_pow_mul_and_norm_le {s : ℝ} (hs : -((finrank ℝ E : ℝ) / 2) < s) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] {g : 𝓢(E, ℂ)} (hg : ∀ x, (g x).im = 0) {M : ℝ} (hM : 0 ≤ M)
    (hmul : ∀ (f h : 𝓢(E, ℂ)) (u w : HomogeneousBesovSpace ℂ φ s 2 r), (∀ x, (f x).im = 0) →
      (∀ x, h x = f x * g x) → u.toDistr = f → w.toDistr = h → ‖w‖ ≤ M * ‖u‖)
    {f : 𝓢(E, ℂ)} (hf : ∀ x, (f x).im = 0) {u : HomogeneousBesovSpace ℂ φ s 2 r}
    (hu : u.toDistr = f) (k : ℕ) :
    ∃ (h : 𝓢(E, ℂ)) (w : HomogeneousBesovSpace ℂ φ s 2 r), (∀ x, h x = f x * g x ^ k) ∧
      (∀ x, (h x).im = 0) ∧ w.toDistr = h ∧ ‖w‖ ≤ M ^ k * ‖u‖ := by
  induction k with
  | zero => exact ⟨f, u, fun x ↦ by simp, hf, hu, by simp⟩
  | succ k ih =>
    obtain ⟨h, w, hh, him, hw, hwn⟩ := ih
    set h' : 𝓢(E, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) h g
    have hh' : ∀ x, h' x = h x * g x := pairing_mul_apply h g
    have hmem := h'.memHomogeneousBesov_two φ hs (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    refine ⟨h', hmem.toHomogeneousBesovSpace, fun x ↦ by rw [hh', hh, pow_succ, mul_assoc],
      fun x ↦ by rw [hh', Complex.mul_im, him, hg, mul_zero, zero_mul, add_zero],
      hmem.toDistr_toHomogeneousBesovSpace, ?_⟩
    calc _ ≤ M * ‖w‖ := hmul h h' w _ him hh' hw hmem.toDistr_toHomogeneousBesovSpace
      _ ≤ M * (M ^ k * ‖u‖) := by gcongr
      _ = M ^ (k + 1) * ‖u‖ := by ring

/-- **The product estimate fails at the upper endpoint.** Let `n` be the dimension of `E`, let
`-n/2 < s < n/2`, `1 ≤ p, r ≤ ∞` and `1 < q ≤ ∞`. No constant `C` satisfies
`‖f g‖_{\dot B^s_{2,r}} ≤ C ‖f‖_{\dot B^s_{2,r}} ‖g‖_{\dot B^{n/p}_{p,q}}` for all real Schwartz
functions `f` and `g`. Every Schwartz function, in particular `f g`, lies in `\dot B^s_{2,r}`
(`SchwartzMap.memHomogeneousBesov_two`). -/
theorem not_exists_norm_mul_le {s : ℝ} (hs : -((finrank ℝ E : ℝ) / 2) < s)
    (hs' : s < (finrank ℝ E : ℝ) / 2) (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) :
    ¬ ∃ C : ℝ, ∀ (f g h : 𝓢(E, ℂ)) (u : HomogeneousBesovSpace ℂ φ s 2 r)
      (v : HomogeneousBesovSpace ℂ φ (finrank ℝ E * p.toReal⁻¹) p q)
      (w : HomogeneousBesovSpace ℂ φ s 2 r),
      (∀ x, (f x).im = 0) → (∀ x, (g x).im = 0) → (∀ x, h x = f x * g x) →
      u.toDistr = f → v.toDistr = g → w.toDistr = h → ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (Nat.cast_pos.1 (by linarith : (0 : ℝ) < finrank ℝ E))
  rintro ⟨C, hC⟩
  refine not_exists_norm_apply_zero_le φ p hq ⟨max C 0, fun g v hg hv ↦ ?_⟩
  set M := max C 0 * ‖v‖
  have hM : 0 ≤ M := by positivity
  -- Test against a real `f` with `f 0 ≠ 0`.
  obtain ⟨f, hf, hf₀, hmem'⟩ := exists_forall_memHomogeneousBesov_and_apply_zero_ne_zero φ
  have hmem := hmem' s 2 r
  obtain ⟨K, hK⟩ := exists_norm_integral_mul_le φ hs' r f
  have hre {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz
  have hpow (m : ℕ) : ∃ h : 𝓢(E, ℂ),
      (∀ x, f x * h x = (((g x).re ^ (2 * m) * (f x).re ^ 2 : ℝ) : ℂ)) ∧
        ‖∫ x, f x * h x‖ ≤ max K 0 * ‖hmem.toHomogeneousBesovSpace‖ * M ^ (2 * m) := by
    obtain ⟨h, w, hh, -, hw, hwn⟩ := exists_pow_mul_and_norm_le φ hs r hg hM
      (fun f h u w hf hh hu hw ↦ (hC f g h u v w hf hg hh hu hv hw).trans <| by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg v)) (norm_nonneg u)) hf hmem.toDistr_toHomogeneousBesovSpace (2 * m)
    refine ⟨h, fun x ↦ ?_, (hK h w hw).trans ?_⟩
    · rw [hh, hre (hf x), hre (hg x)]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    · calc K * ‖w‖ ≤ max K 0 * (M ^ (2 * m) * ‖hmem.toHomogeneousBesovSpace‖) :=
            mul_le_mul (le_max_left _ _) hwn (norm_nonneg _) (le_max_right _ _)
        _ = _ := by ring
  rw [hre (hg 0), Complex.norm_real, Real.norm_eq_abs]
  refine abs_apply_zero_le_of_forall_integral_le (a := fun x ↦ (g x).re) (b := fun x ↦ (f x).re)
    (K := max K 0 * ‖hmem.toHomogeneousBesovSpace‖) (by fun_prop) (by fun_prop) ?_
    (fun m ↦ ?_) hM fun m ↦ ?_
  · exact fun h ↦ hf₀ (Complex.ext h (hf 0))
  · obtain ⟨h, hh, -⟩ := hpow m
    have hi := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f h).integrable (μ := volume)
    refine hi.re.congr (.of_forall fun x ↦ ?_)
    simp only [pairing_mul_apply, hh, RCLike.re_eq_complex_re, Complex.ofReal_re]
  · obtain ⟨h, hh, hle⟩ := hpow m
    simp_rw [hh] at hle
    rw [integral_complex_ofReal, Complex.norm_real] at hle
    exact (le_abs_self _).trans hle

/-- **Dimension four, `σ = 1`.** On a four-dimensional space no constant `C` satisfies
`‖f g‖_{\dot H^1} ≤ C ‖f‖_{\dot H^1} ‖g‖_{\dot H^2}` for all real Schwartz functions `f` and `g`. -/
theorem not_exists_norm_mul_le_of_finrank_eq_four (hE : finrank ℝ E = 4) :
    ¬ ∃ C : ℝ, ∀ (f g h : 𝓢(E, ℂ)) (u : HomogeneousBesovSpace ℂ φ 1 2 2)
      (v : HomogeneousBesovSpace ℂ φ 2 2 2) (w : HomogeneousBesovSpace ℂ φ 1 2 2),
      (∀ x, (f x).im = 0) → (∀ x, (g x).im = 0) → (∀ x, h x = f x * g x) →
      u.toDistr = f → v.toDistr = g → w.toDistr = h → ‖w‖ ≤ C * ‖u‖ * ‖v‖ := by
  have h := not_exists_norm_mul_le φ (s := 1) (by rw [hE]; norm_num) (by rw [hE]; norm_num) 2 2
    (q := 2) ENNReal.one_lt_two
  have h2 : (finrank ℝ E : ℝ) * (2 : ℝ≥0∞).toReal⁻¹ = 2 := by rw [hE]; norm_num
  rwa [h2] at h

end HomogeneousBesovSpace

end TauCeti
