/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth approximation with uniform control of derivatives

A compactly supported `C^N` function can be approximated by compactly supported smooth
functions, uniformly in every derivative of order at most `N`. The supports of all the
approximants lie in one compact subset of any prescribed open neighborhood of the original
support. On a compact subset of an open domain the same conclusion holds for `C^N` data
without a global support assumption.

In particular, for `N = 2` this supplies smooth approximations of a twice continuously
differentiable function with simultaneous control of its value, gradient and Hessian on a
localized state region. No third derivative of the original function is required.

A `C¹` map whose derivative is bounded is, together with its derivative, the pointwise limit of
smooth compactly supported maps whose values are bounded by `‖f x‖ + 1` and whose derivatives are
bounded uniformly (`ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv`). Such
approximants have temperate growth, so this is how a statement proved for smooth functions of
temperate growth passes, by dominated convergence, to `C¹` functions with bounded derivative.

The construction combines normalized-bump uniform approximation with
`ContDiffBump.iteratedFDeriv_normed_convolution` and the compactly supported extension
`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.4 (mollifiers).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Filter Metric Set
open scoped Convolution Topology Pointwise ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F} {N : ℕ∞}

section Measure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Shrinking normalized-bump mollifications of compactly supported `C^N` data converge
uniformly in each derivative of order at most `N`. -/
theorem HasCompactSupport.tendstoUniformly_iteratedFDeriv_normed_convolution
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ N f)
    {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) {k : ℕ} (hk : k ≤ N) :
    TendstoUniformly (fun i ↦ iteratedFDeriv ℝ k ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] f))
      (iteratedFDeriv ℝ k f) l := by
  have hD (i : ι) : iteratedFDeriv ℝ k ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) =
      (ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ k f :=
    (ρ i).iteratedFDeriv_normed_convolution hf (by exact_mod_cast hk)
  simp_rw [hD]
  exact ContDiffBump.tendstoUniformly_normed_convolution hρ
    ((hfc.iteratedFDeriv k).uniformContinuous_of_continuous
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hk)))

end Measure

/-- Compactly supported `C^N` data admit smooth approximants converging uniformly in all
available derivatives, with a common compact support inside any prescribed open neighborhood
of their support. -/
theorem ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
    (hf : ContDiff ℝ N f) (hfc : HasCompactSupport f) {U : Set E}
    (hU : IsOpen U) (hfU : tsupport f ⊆ U) :
    ∃ (g : ℕ → E → F) (K : Set E), IsCompact K ∧ K ⊆ U ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ K) ∧
      ∀ k : ℕ, k ≤ N → TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (g n))
        (iteratedFDeriv ℝ k f) atTop := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨δ, hδ, K, hK, hKU, -, hgK⟩ :=
    hfc.exists_shrinking_normed_convolution_tsupport_subset (μ := μ) (hU.mem_nhdsSet.2 hfU)
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  refine ⟨fun n ↦ (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f, K, hK, hKU, fun n ↦ ?_, ?_⟩
  · exact ⟨(ρ n).contDiff_normed_convolution hf.continuous.locallyIntegrable, hgK n⟩
  · intro k hk
    exact hfc.tendstoUniformly_iteratedFDeriv_normed_convolution hf
      (ContDiffBump.tendsto_rOut_shrinking hδ) hk

/-- On a compact subset of an open domain, `C^N` data have smooth approximants converging
uniformly in every derivative through order `N`. All approximants have support in one compact
subset of the domain. The derivatives of the datum are ordinary, not within derivatives,
since the datum is `C^N` on an open neighborhood. -/
theorem ContDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv
    {U K : Set E} (hf : ContDiffOn ℝ N f U) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ (g : ℕ → E → F) (L : Set E), IsCompact L ∧ L ⊆ U ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ L) ∧
      ∀ k : ℕ, k ≤ N → TendstoUniformlyOn (fun n ↦ iteratedFDeriv ℝ k (g n))
        (iteratedFDeriv ℝ k f) atTop K := by
  obtain ⟨f₀, hf₀, hfc, hfU, -, heq⟩ :=
    hf.exists_contDiff_eventuallyEq_on_isCompact hK hU hKU
  obtain ⟨g, L, hL, hLU, hg, hlim⟩ :=
    hf₀.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hfc hU hfU
  refine ⟨g, L, hL, hLU, hg, fun k hk ↦ ?_⟩
  exact (hlim k hk).tendstoUniformlyOn.congr_right fun x hx ↦
    ((heq x hx).iteratedFDeriv ℝ k).eq_of_nhds

/-- **`C¹` smoothing on a compact set.** On a compact subset of an open domain, a map which is `C¹`
on the domain is within `ε` of a smooth map, both in value and in first derivative. -/
theorem ContDiffOn.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt {U K : Set E}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε := by
  obtain ⟨g, _, -, -, hg, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  -- The derivatives of orders `0` and `1` are the value and the first derivative, up to the
  -- isometries `continuousMultilinearCurryFin0` and `continuousMultilinearCurryFin1`.
  have h0 (u : E → F) (x : E) :
      iteratedFDeriv ℝ 0 u x = (continuousMultilinearCurryFin0 ℝ E F).symm (u x) := by
    ext; simp
  have h1 (u : E → F) (x : E) :
      iteratedFDeriv ℝ 1 u x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ u x) := by
    ext m; simp
  obtain ⟨n, hn0, hn1⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hlim 0 (by simp)) ε hε).and
    (Metric.tendstoUniformlyOn_iff.1 (hlim 1 (by simp)) ε hε)).exists
  refine ⟨g n, (hg n).1, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have := hn0 x hx
    rwa [h0, h0, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at this
  · have := hn1 x hx
    rwa [h1, h1, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at this

/-- Dilated cutoffs: smooth compactly supported `cut n` with values in `[0, 1]`, equal to `1` on
the closed ball of radius `n + 1`, vanishing off the open ball of radius `2 (n + 1)`, and with
derivative at most `c / (n + 1)`. -/
private theorem exists_seq_dilated_cutoff :
    ∃ (c : ℝ) (cut : ℕ → E → ℝ), 0 ≤ c ∧
      (∀ n, ContDiff ℝ ∞ (cut n) ∧ HasCompactSupport (cut n)) ∧
      (∀ n x, 0 ≤ cut n x ∧ cut n x ≤ 1) ∧ (∀ (n : ℕ) x, ‖x‖ ≤ n + 1 → cut n x = 1) ∧
      (∀ (n : ℕ) x, 2 * (n + 1) ≤ ‖x‖ → cut n x = 0) ∧
      ∀ n x, ‖fderiv ℝ (cut n) x‖ ≤ c * ((n : ℝ) + 1)⁻¹ := by
  -- A bump `χ` equal to `1` on the unit ball and to `0` off the ball of radius `2`, rescaled.
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, ‖fderiv ℝ χ x‖ ≤ c :=
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hR (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  refine ⟨c, fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x), hc0, fun n ↦ ⟨?_, ?_⟩,
    fun n x ↦ ⟨χ.nonneg, χ.le_one⟩, fun n x hx ↦ ?_, fun n x hx ↦ ?_, fun n x ↦ ?_⟩
  · exact χ.contDiff.comp (contDiff_const_smul _)
  · exact χ.hasCompactSupport.comp_smul (inv_ne_zero (hR n).ne')
  · refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hR n).le]
    exact inv_mul_le_one_of_le₀ hx (hR n).le
  · refine χ.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hR n).le]
    exact (le_inv_mul_iff₀ (hR n)).2 (by simpa [mul_comm] using hx)
  · have hd : HasFDerivAt (fun x ↦ χ (((n : ℝ) + 1)⁻¹ • x))
        ((fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      (((χ.contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul _)
    rw [hd.fderiv]
    refine (opNorm_comp_le _ _).trans (mul_le_mul (hc _) ?_ (norm_nonneg _) hc0)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR n).le]
    exact mul_le_of_le_one_right (by positivity) norm_id_le

/-- Smooth maps `1 / (n + 1)`-close to a `C¹` map `f` with `‖f′‖ ≤ C`, in value and derivative, on
the closed ball of radius `2 (n + 1)`, together with the resulting bounds there. -/
private theorem ContDiff.exists_seq_contDiff_close_on_closedBall (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ∃ h : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (h n)) ∧ ∀ (n : ℕ) x, ‖x‖ ≤ 2 * (n + 1) →
      (‖h n x - f x‖ < 1 / (n + 1) ∧ ‖fderiv ℝ (h n) x - fderiv ℝ f x‖ < 1 / (n + 1)) ∧
        ‖h n x‖ ≤ ‖f x‖ + 1 ∧ ‖h n x‖ ≤ ‖f 0‖ + 1 + 2 * C * (n + 1) ∧
          ‖fderiv ℝ (h n) x‖ ≤ C + 1 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgrowth (x : E) : ‖f x‖ ≤ ‖f 0‖ + C * ‖x‖ := by
    have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hfd y)
      (fun y _ ↦ hC y) (mem_univ 0) (mem_univ x)
    rw [sub_zero] at this
    linarith [norm_sub_norm_le (f x) (f 0)]
  choose h hh hclose using fun n : ℕ ↦
    hf.contDiffOn.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt isOpen_univ
      (isCompact_closedBall (0 : E) (2 * (n + 1))) (subset_univ _)
      (ε := 1 / (n + 1)) (by positivity)
  refine ⟨h, hh, fun n x hx ↦ ?_⟩
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨h₁, h₂⟩ := hclose n x (mem_closedBall_zero_iff.2 hx)
  have := hgrowth x
  refine ⟨⟨h₁, h₂⟩, by linarith [norm_sub_norm_le (h n x) (f x)], ?_, ?_⟩
  · nlinarith [norm_sub_norm_le (h n x) (f x)]
  · linarith [norm_sub_norm_le (fderiv ℝ (h n) x) (fderiv ℝ f x), hC x]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The product rule as a bound, for a scalar factor with values in `[0, 1]`. -/
private theorem norm_fderiv_smul_le_of_mem_unitInterval {χ : E → ℝ} {h : E → F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hh : DifferentiableAt ℝ h x) (h0 : 0 ≤ χ x) (h1 : χ x ≤ 1) :
    ‖fderiv ℝ (fun y ↦ χ y • h y) x‖ ≤ ‖fderiv ℝ h x‖ + ‖fderiv ℝ χ x‖ * ‖h x‖ := by
  have hd : HasFDerivAt (fun y ↦ χ y • h y) _ x := hχ.hasFDerivAt.smul hh.hasFDerivAt
  rw [hd.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_smulRight_apply _ _).le)
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- **Smooth compactly supported approximation of a `C¹` map with bounded derivative.** A `C¹`
map `f` on a finite-dimensional space with `‖f′‖ ≤ C` is the pointwise limit, together with its
derivative, of smooth compactly supported maps `g n` with `‖g n x‖ ≤ ‖f x‖ + 1` and derivatives
bounded by a constant `C'` independent of `n`. -/
theorem ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ∃ (g : ℕ → E → F) (C' : ℝ), (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f x‖ + 1) ∧ (∀ n x, ‖fderiv ℝ (g n) x‖ ≤ C') ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) ∧
        Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  -- `g n` is the smoothing `h n` of `f` on the ball of radius `2 (n + 1)`, cut off by `cut n`.
  obtain ⟨c, cut, hc0, hcut, hcut01, hcut1, hcut0, hcutd⟩ := exists_seq_dilated_cutoff (E := E)
  obtain ⟨h, hh, hbd⟩ := hf.exists_seq_contDiff_close_on_closedBall hC
  have hg_near (n : ℕ) {x : E} (hx : ‖x‖ < n + 1) : (fun y ↦ cut n y • h n y) =ᶠ[𝓝 x] h n := by
    filter_upwards [IsOpen.mem_nhds (s := {y : E | ‖y‖ < (n : ℝ) + 1})
      (isOpen_lt continuous_norm continuous_const) hx] with y hy
    simp [hcut1 n y hy.le]
  refine ⟨fun n x ↦ cut n x • h n x, C + 1 + c * (‖f 0‖ + 1 + 2 * C),
    fun n ↦ ⟨(hcut n).1.smul (hh n), (hcut n).2.smul_right⟩, fun n x ↦ ?_, fun n x ↦ ?_,
    fun x ↦ ?_⟩
  · rcases le_or_gt ‖x‖ (2 * (n + 1)) with hx | hx
    · rw [norm_smul, Real.norm_of_nonneg (hcut01 n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcut01 n x).2).trans (hbd n x hx).2.1
    · simp [hcut0 n x hx.le, add_nonneg (norm_nonneg (f x)) zero_le_one]
  · rcases le_or_gt ‖x‖ (2 * (n + 1)) with hx | hx
    · obtain ⟨-, -, hhx, hdx⟩ := hbd n x hx
      refine (norm_fderiv_smul_le_of_mem_unitInterval (((hcut n).1.differentiable (by simp)) x)
        (((hh n).differentiable (by simp)) x) (hcut01 n x).1 (hcut01 n x).2).trans ?_
      have h₁ : c * ((n : ℝ) + 1)⁻¹ * ‖h n x‖ ≤ c * (‖f 0‖ + 1 + 2 * C) := by
        calc c * ((n : ℝ) + 1)⁻¹ * ‖h n x‖
            ≤ c * ((n : ℝ) + 1)⁻¹ * (‖f 0‖ + 1 + 2 * C * (n + 1)) := by gcongr
          _ = c * ((‖f 0‖ + 1) / ((n : ℝ) + 1) + 2 * C) := by field_simp
          _ ≤ c * ((‖f 0‖ + 1) + 2 * C) := by
            gcongr
            exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      nlinarith [mul_le_mul_of_nonneg_right (hcutd n x) (norm_nonneg (h n x)), norm_nonneg (f 0)]
    · have hfar : (fun y ↦ cut n y • h n y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [IsOpen.mem_nhds (s := {y : E | 2 * ((n : ℝ) + 1) < ‖y‖})
          (isOpen_lt continuous_const continuous_norm) hx] with y hy
        simp [hcut0 n y hy.le]
      rw [hfar.fderiv_eq]
      simp only [fderiv_zero, Pi.zero_apply, norm_zero]
      exact add_nonneg (by linarith [(norm_nonneg _).trans (hC 0)]) (mul_nonneg hc0
        (by linarith [norm_nonneg (f 0), (norm_nonneg _).trans (hC 0)]))
  · have hev : ∀ᶠ n : ℕ in atTop, ‖x‖ < n + 1 :=
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun n hn ↦ by linarith
    have hball : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ 2 * (n + 1) :=
      hev.mono fun n hn ↦ by linarith [norm_nonneg x]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    constructor <;> refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h0) <;>
      filter_upwards [hev, hball] with n hn hb
    · rw [(hg_near n hn).eq_of_nhds]
      exact (hbd n x hb).1.1.le
    · rw [(hg_near n hn).fderiv_eq]
      exact (hbd n x hb).1.2.le
