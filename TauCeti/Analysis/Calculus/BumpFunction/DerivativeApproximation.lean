/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz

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
For `N = 1`, `ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv` states the
conclusion with the map and its derivative in place of iterated derivatives.

A map which is `C¹` only on a compact convex set `K` with nonempty interior, up to the boundary, is
approximated in the same way on `K`, with its derivative taken within `K`
(`ContDiffOn.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_fderivWithin_lt`,
`ContDiffOn.exists_seq_contDiff_tendsto_fderivWithin`).

A `C¹` map whose derivative is bounded is, together with its derivative, the pointwise limit of
smooth compactly supported maps whose values are bounded by `‖f x‖ + 1` and whose derivatives are
bounded uniformly (`ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv`). Such
approximants have temperate growth, so this is how a statement proved for smooth functions of
temperate growth passes, by dominated convergence, to `C¹` functions with bounded derivative.

A map which is only continuous is still the pointwise limit of smooth compactly supported maps whose
values are bounded by `‖f x‖ + 1` (`Continuous.exists_seq_contDiff_hasCompactSupport_tendsto`).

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

omit [FiniteDimensional ℝ E] in
/-- Compactly supported `C¹` data are the uniform limit of smooth maps whose derivatives converge
uniformly, all supported in one compact subset of any prescribed open neighborhood of the
support. The space `E` need not be finite-dimensional: if it is not, the data are zero. -/
theorem ContDiff.exists_contDiff_hasCompactSupport_tendstoUniformly_fderiv
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {U : Set E}
    (hU : IsOpen U) (hfU : tsupport f ⊆ U) :
    ∃ (g : ℕ → E → F) (K : Set E), IsCompact K ∧ K ⊆ U ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ K) ∧ TendstoUniformly g f atTop ∧
      TendstoUniformly (fun n ↦ fderiv ℝ (g n)) (fderiv ℝ f) atTop := by
  obtain rfl | _ := hfc.eq_zero_or_finiteDimensional ℝ hf.continuous
  · exact ⟨0, ∅, isCompact_empty, empty_subset _, fun _ ↦ ⟨contDiff_const, by simp⟩,
      fun _ hu ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hu,
      fun _ hu ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hu⟩
  obtain ⟨g, K, hK, hKU, hg, hconv⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hfc hU hfU
  refine ⟨g, K, hK, hKU, hg, ?_, ?_⟩
  · have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) F
      (fun _ ↦ 0)).uniformContinuous.comp_tendstoUniformly (hconv 0 (by norm_num))
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  · have := (continuousMultilinearCurryFin1 ℝ E F).isometry.uniformContinuous.comp_tendstoUniformly
      (hconv 1 le_rfl)
    simpa only [← TauCeti.fderiv_eq_continuousMultilinearCurryFin1_comp] using this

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
      iteratedFDeriv ℝ 1 u x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ u x) :=
    (TauCeti.continuousMultilinearCurryFin1_symm_fderiv u x).symm
  obtain ⟨n, hn0, hn1⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hlim 0 (by simp)) ε hε).and
    (Metric.tendstoUniformlyOn_iff.1 (hlim 1 (by simp)) ε hε)).exists
  refine ⟨g n, (hg n).1, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have := hn0 x hx
    rwa [h0, h0, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at this
  · have := hn1 x hx
    rwa [h1, h1, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at this

/-- A small positive factor below `1`, making two given products small. -/
private theorem exists_mem_Ioo_mul_lt (A B : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) 1, s * A < δ ∧ s * B < ε := by
  have hlim (A : ℝ) : Tendsto (fun s : ℝ ↦ s * A) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_mul_const A).tendsto' 0 0 (zero_mul A)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hA, hB⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos)
    (((hlim A).eventually_lt_const hδ).and ((hlim B).eventually_lt_const hε))).exists
  exact ⟨s, hs, hA, hB⟩

omit [CompleteSpace F] in
private theorem norm_sub_lt_of_norm_sub_one_sub_smul_lt {a b d : F} {s ε : ℝ}
    (h₁ : ‖a - (1 - s) • b‖ < ε / 2) (h₂ : ‖b - d‖ < ε / 4) (h₃ : ‖s • b‖ < ε / 4) :
    ‖a - d‖ < ε := by
  have h := norm_sub_le (b - d) (s • b)
  rw [show b - d - s • b = (1 - s) • b - d by module] at h
  linarith [norm_sub_le_norm_sub_add_norm_sub a ((1 - s) • b) d]

/-- **`C¹` smoothing up to the boundary of a convex body.** On a compact convex set `K` with
nonempty interior, a map which is `C¹` on `K` only, with derivative taken within `K`, is within `ε`
of a map which is smooth on the whole space, both in value and in first derivative. No extension of
the map to a neighbourhood of `K` is assumed: a contraction towards an interior point of `K`
supplies one. -/
theorem ContDiffOn.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_fderivWithin_lt {K : Set E}
    (hf : ContDiffOn ℝ 1 f K) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderivWithin ℝ f K x‖ < ε := by
  have hD : ContinuousOn (fderivWithin ℝ f K) K :=
    hf.continuousOn_fderivWithin (uniqueDiffOn_convex hKc hKi) le_rfl
  obtain ⟨c, hc⟩ := hKi
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall c
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hD) (ε / 4) (by positivity)
  -- A ratio `1 - s` for which the contraction towards `c` moves the points of `K` very little.
  obtain ⟨s, ⟨hs, hs1⟩, hsR, hsM⟩ :=
    exists_mem_Ioo_mul_lt R M (lt_min hδ₀ hδ₁) (by positivity : 0 < ε / 4)
  let σ : E → E := fun x ↦ c + (1 - s) • (x - c)
  have hσ {x : E} (hx : x ∈ K) : σ x ∈ interior K := by
    have := hKc.combo_interior_self_mem_interior hc hx hs (sub_nonneg.2 hs1.le) (by ring)
    rwa [show s • c + (1 - s) • x = σ x by simp only [σ]; module] at this
  have hσd {x : E} (hx : x ∈ K) : ‖σ x - x‖ ≤ s * R := by
    rw [show σ x - x = -(s • (x - c)) by simp only [σ]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 (hR hx)) hs.le
  have hσc : ContDiff ℝ 1 σ := by fun_prop
  -- The contracted map is `C¹` near `K`, so it can be smoothed there.
  obtain ⟨g, hg, hgK⟩ := ((hf.mono interior_subset).comp hσc.contDiffOn
    (mapsTo_preimage σ _)).exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt
    (isOpen_interior.preimage hσc.continuous) hK (fun x hx ↦ hσ hx) (half_pos hε)
  refine ⟨g, hg, fun x hx ↦ ⟨?_, ?_⟩⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (f (σ x)) _).trans_lt ?_
    have h := h₀ _ (interior_subset (hσ hx)) _ hx
      ((dist_eq_norm _ _).trans_lt ((hσd hx).trans_lt (hsR.trans_le (min_le_left _ _))))
    rw [dist_eq_norm] at h
    have h' : ‖g x - f (σ x)‖ < ε / 2 := (hgK x hx).1
    linarith
  · have hd : fderiv ℝ (f ∘ σ) x = (1 - s) • fderivWithin ℝ f K (σ x) := by
      have hσ' : HasFDerivAt σ ((1 - s) • ContinuousLinearMap.id ℝ E) x :=
        (((hasFDerivAt_id x).sub_const c).const_smul (1 - s)).const_add c
      have hf' := (hf.differentiableOn one_ne_zero _ (interior_subset (hσ hx))).hasFDerivWithinAt
        |>.hasFDerivAt (mem_interior_iff_mem_nhds.1 (hσ hx))
      rw [(hf'.comp x hσ').fderiv]
      ext; simp
    have h := h₁ _ (interior_subset (hσ hx)) _ hx
      ((dist_eq_norm _ _).trans_lt ((hσd hx).trans_lt (hsR.trans_le (min_le_right _ _))))
    have h' := (hgK x hx).2
    rw [dist_eq_norm] at h
    rw [hd] at h'
    refine norm_sub_lt_of_norm_sub_one_sub_smul_lt h' h ?_
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left (hM _ (interior_subset (hσ hx))) hs.le).trans_lt hsM

/-- A map which is `C¹` on a compact convex set `K` with nonempty interior is on `K`, together with
its derivative within `K`, the limit of maps which are smooth on the whole space and whose values
and derivatives are uniformly bounded on `K`. This is the form suited to dominated convergence. -/
theorem ContDiffOn.exists_seq_contDiff_tendsto_fderivWithin {K : Set E}
    (hf : ContDiffOn ℝ 1 f K) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) :
    ∃ (g : ℕ → E → F) (C : ℝ), (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, ∀ x ∈ K, ‖g n x‖ ≤ C ∧ ‖fderiv ℝ (g n) x‖ ≤ C) ∧
      ∀ x ∈ K, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) ∧
        Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderivWithin ℝ f K x)) := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_convex hKc hKi) le_rfl)
  choose g hg hgK using fun n : ℕ ↦
    hf.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_fderivWithin_lt hK hKc hKi
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have h1 (n : ℕ) : (1 : ℝ) / (n + 1) ≤ 1 := by
    simpa using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  refine ⟨g, max A M + 1, hg, fun n x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · linarith [norm_le_norm_add_norm_sub' (g n x) (f x), (hgK n x hx).1, h1 n, hA x hx,
      le_max_left A M]
  · linarith [norm_le_norm_add_norm_sub' (fderiv ℝ (g n) x) (fderivWithin ℝ f K x),
      (hgK n x hx).2, h1 n, hM x hx, le_max_right A M]
  · exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hgK n x hx).1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hgK n x hx).2.le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Smooth maps `1 / (n + 1)`-close to a `C¹` map `f` with `‖f′‖ ≤ C`, in value and derivative, on
the closed ball of radius `2 (n + 1)`, together with the resulting bounds there. -/
private theorem ContDiff.exists_seq_contDiff_close_on_closedBall (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    ∃ h : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (h n)) ∧ ∀ (n : ℕ) x, ‖x‖ ≤ 2 * (n + 1) →
      (‖h n x - f x‖ < 1 / (n + 1) ∧ ‖fderiv ℝ (h n) x - fderiv ℝ f x‖ < 1 / (n + 1)) ∧
        ‖h n x‖ ≤ ‖f x‖ + 1 ∧ ‖h n x‖ ≤ ‖f 0‖ + 1 + 2 * C * (n + 1) ∧
          ‖fderiv ℝ (h n) x‖ ≤ C + 1 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlip := TauCeti.lipschitzWith_of_norm_fderiv_le (hf.differentiable one_ne_zero) hC
  have hgrowth (x : E) : ‖f x‖ ≤ ‖f 0‖ + C * ‖x‖ := by
    have := hlip.norm_sub_le x 0
    rw [sub_zero, Real.coe_toNNReal _ hC0] at this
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
/-- The derivative bound, uniform in `n`, for the cut-off smoothings of
`ContDiff.exists_seq_contDiff_hasCompactSupport_tendsto_fderiv`. The cutoff `χ` takes values in
`[0, 1]`, vanishes off the ball of radius `2 (n + 1)` and has derivative at most `c / (n + 1)`,
while on that ball `‖h x‖ ≤ B + A (n + 1)` and `‖h′ x‖ ≤ D`. The growth of `h` is then offset by
the decay of `χ′`, so `‖(χ • h)′‖ ≤ D + c (B + A)`. -/
private theorem norm_fderiv_cutoff_smul_le {χ : E → ℝ} {χ' : E → E →L[ℝ] ℝ} {h : E → F} {n : ℕ}
    {c A B D : ℝ} (hB : 0 ≤ B) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ0 : ∀ x, 2 * ((n : ℝ) + 1) < ‖x‖ → χ x = 0) (hχd : ∀ x, HasFDerivAt χ (χ' x) x)
    (hχ' : ∀ x, ‖χ' x‖ ≤ c * ((n : ℝ) + 1)⁻¹) (hh : Differentiable ℝ h)
    (hbd : ∀ x, ‖x‖ ≤ 2 * ((n : ℝ) + 1) →
      ‖h x‖ ≤ B + A * ((n : ℝ) + 1) ∧ ‖fderiv ℝ h x‖ ≤ D) (x : E) :
    ‖fderiv ℝ (fun y ↦ χ y • h y) x‖ ≤ D + c * (B + A) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hχ' 0)
    exact nonneg_of_mul_nonneg_left this (inv_pos.2 hn)
  rcases le_or_gt ‖x‖ (2 * (n + 1)) with hx | hx
  · obtain ⟨hhx, hdx⟩ := hbd x hx
    refine (TauCeti.norm_fderiv_fun_smul_le (hχd x).differentiableAt (hh x)).trans ?_
    rw [Real.norm_of_nonneg (hχ01 x).1, (hχd x).fderiv]
    have h₀ : χ x * ‖fderiv ℝ h x‖ ≤ ‖fderiv ℝ h x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
    -- the factor `(n + 1)⁻¹` of `χ′` absorbs the linear growth of `h`
    have h₁ : c * ((n : ℝ) + 1)⁻¹ * ‖h x‖ ≤ c * (B + A) := by
      calc c * ((n : ℝ) + 1)⁻¹ * ‖h x‖
          ≤ c * ((n : ℝ) + 1)⁻¹ * (B + A * ((n : ℝ) + 1)) := by gcongr
        _ = c * (B / ((n : ℝ) + 1) + A) := by field_simp
        _ ≤ c * (B + A) := by
          gcongr
          exact div_le_self hB (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith [mul_le_mul_of_nonneg_right (hχ' x) (norm_nonneg (h x))]
  · have hfar : (fun y ↦ χ y • h y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [IsOpen.mem_nhds (s := {y : E | 2 * ((n : ℝ) + 1) < ‖y‖})
        (isOpen_lt continuous_const continuous_norm) hx] with y hy
      simp [hχ0 y hy]
    rw [hfar.fderiv_eq]
    simp only [fderiv_zero, Pi.zero_apply, norm_zero]
    obtain ⟨hh0, hD⟩ := hbd 0 (by rw [norm_zero]; positivity)
    -- `B + A ≥ 0` since `(B + A) (n + 1) = (B + A (n + 1)) + B n` and `‖h 0‖ ≤ B + A (n + 1)`
    have hBA : 0 ≤ B + A := nonneg_of_mul_nonneg_left (by nlinarith [norm_nonneg (h 0),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : 0 ≤ (B + A) * ((n : ℝ) + 1)) hn
    exact add_nonneg ((norm_nonneg _).trans hD) (mul_nonneg hc hBA)

omit [CompleteSpace F] in
/-- **Smooth compactly supported approximation of a continuous map.** A continuous map `f` on a
finite-dimensional space is the pointwise limit of smooth compactly supported maps `g n` with
`‖g n x‖ ≤ ‖f x‖ + 1`. -/
theorem Continuous.exists_seq_contDiff_hasCompactSupport_tendsto (hf : Continuous f) :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f x‖ + 1) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  choose h hh hfh _ using fun n : ℕ ↦ hf.exists_contDiff_approx (n := ⊤)
    (ε := fun _ ↦ 1 / ((n : ℝ) + 1)) continuous_const fun _ ↦ by positivity
  obtain ⟨χ, _, -, hχ, hχ1⟩ := TauCeti.exists_expanding_cutoff (E := E)
  refine ⟨fun n x ↦ χ n x • h n x, fun n ↦ ⟨(hχ n).1.smul (hh n), (hχ n).2.1.smul_right⟩,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ‖h n x‖ ≤ ‖f x‖ + 1 := by
      refine (norm_le_norm_add_norm_sub' (h n x) (f x)).trans (add_le_add_right ?_ _)
      rw [← dist_eq_norm]
      exact (hfh n x).le.trans
        ((div_le_one (by positivity)).2 (le_add_of_nonneg_left n.cast_nonneg))
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2 x).1).trans h1
  · have hlim : Tendsto (fun n ↦ h n x) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (hfh n x).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa using (hχ1 x).smul hlim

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
  -- `g n` is the smoothing `h n` of `f` on the ball of radius `2 (n + 1)`, cut off by `cut n`,
  -- which is `1` on the ball of radius `n + 1` and `0` off the ball of radius `2 (n + 1)`.
  obtain ⟨c, -, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  choose cut cut' hcut hcut01 hcut1 hcut0 hcutd hcutdc _ _ using
    fun n : ℕ ↦ hcut 0 ((n : ℝ) + 1) (by positivity)
  have hcut0' (n : ℕ) {x : E} (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : cut n x = 0 :=
    hcut0 n x (by rwa [dist_zero_right])
  obtain ⟨h, hh, hbd⟩ := hf.exists_seq_contDiff_close_on_closedBall hC
  have hg_near (n : ℕ) {x : E} (hx : ‖x‖ < n + 1) : (fun y ↦ cut n y • h n y) =ᶠ[𝓝 x] h n := by
    filter_upwards [IsOpen.mem_nhds (s := {y : E | ‖y‖ < (n : ℝ) + 1})
      (isOpen_lt continuous_norm continuous_const) hx] with y hy
    simp [hcut1 n y (mem_closedBall_zero_iff.2 hy.le)]
  refine ⟨fun n x ↦ cut n x • h n x, C + 1 + c * (‖f 0‖ + 1 + 2 * C),
    fun n ↦ ⟨(hcut n ⊤).smul (hh n), HasCompactSupport.smul_right
      (.intro (isCompact_closedBall 0 (2 * ((n : ℝ) + 1))) fun x hx ↦ hcut0 n x (not_le.1 hx))⟩,
    fun n x ↦ ?_, fun n x ↦ ?_, fun x ↦ ?_⟩
  · rcases le_or_gt ‖x‖ (2 * (n + 1)) with hx | hx
    · rw [norm_smul, Real.norm_of_nonneg (hcut01 n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hcut01 n x).2).trans (hbd n x hx).2.1
    · simp [hcut0' n hx, add_nonneg (norm_nonneg (f x)) zero_le_one]
  · exact norm_fderiv_cutoff_smul_le (by positivity) (hcut01 n) (fun x hx ↦ hcut0' n hx)
      (hcutd n) (hcutdc n) ((hh n).differentiable (by simp)) (fun x hx ↦ (hbd n x hx).2.2) x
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
