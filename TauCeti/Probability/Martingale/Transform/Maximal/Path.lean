/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Passing finite-test maximal bounds to transformed paths

A uniform maximal `Lᵖ` bound on finite martingale tests bounds every transformed path generated
by an `Lᵖ` input, with the same constant, for `1 < p < ∞`. Likewise, for `1 ≤ p < ∞`, a uniform
bound by the `Lᵖ` norm of the running maximum of the test (a Hardy bound) passes to every
transformed path whose input has maximal function in `Lᵖ`; this includes the endpoint
`H¹ → L¹`. The filtration need not generate the ambient σ-algebra, and the ambient measure may be
infinite. Existence of the transformed path is a separate hypothesis.

The cutoffs keep the backward value and retain the differences in `(-n, n]`. For an `Lᵖ` input
their terminal values converge in `Lᵖ` to the input's relative conditional expectation on the
terminal σ-algebra. For a Hardy input their running maxima are bounded by the maximal function of
the input plus the error at the lower endpoint, which tends to zero in `Lᵖ` by dominated
convergence. At every fixed time the transforms of the cutoffs converge to the transformed path,
so Fatou's inequality transfers the maximal bound without requiring convergence of the truncated
maximal functions.

## Main results

* `TauCeti.IsTransformPath.eLpNorm_iSup_le_liminf`: Fatou's inequality for transformed paths.
* `TauCeti.IsTransformPath.eLpNorm_iSup_le_of_finiteTest_bound`: finite-test bounds by the
  terminal `Lᵖ` norm pass to transformed paths, for `1 < p < ∞`.
* `TauCeti.IsTransformPath.eLpNorm_iSup_le_of_finiteTest_hardy_bound`: finite-test bounds by the
  `Lᵖ` norm of the running maximum pass to transformed paths, for `1 ≤ p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a, pp. 223–226.
* The Hardy transfer is adapted from elorist's closed Tau Ceti pull request
  [#61553](https://github.com/TauCetiProject/TauCeti/pull/61553).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
  {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {t : Ω → Y} {c : Ω → E} {p : ℝ≥0∞}

/-- **Fatou bound for a transformed path.** The `Lᵖ` seminorm (any `p`, including `∞`) of the
maximal function of a transformed path is at most the lower limit of the `Lᵖ` seminorms of the
maximal functions of its truncations to `(-n, n]`, where the backward value is the almost
everywhere limit `c` of `f` at `-∞`. The truncated maximal functions must be almost everywhere
measurable. -/
theorem IsTransformPath.eLpNorm_iSup_le_liminf (h : IsTransformPath μ z v f g t)
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)))
    (hM : ∀ n : ℕ, AEMeasurable (fun ω ↦ ⨆ j ≤ (n : ℤ),
      ‖z ω (c ω) + ∑ k ∈ Ioc (-(n : ℤ)) j, v k ω (f k ω - f (k - 1) ω)‖ₑ) μ) :
    eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ ≤ liminf (fun n : ℕ ↦
      eLpNorm (fun ω ↦ ⨆ j ≤ (n : ℤ),
        ‖z ω (c ω) + ∑ k ∈ Ioc (-(n : ℤ)) j, v k ω (f k ω - f (k - 1) ω)‖ₑ) p μ) atTop := by
  refine eLpNorm_le_liminf_of_ae_le_liminf hM
    (.iSup fun j ↦ (h.aestronglyMeasurable_path j).eNorm) ?_
  filter_upwards [h.ae_tendsto, hc] with ω ⟨c', hc', hlow, _⟩ hcω
  obtain rfl := tendsto_nhds_unique hc' hcω
  refine iSup_le fun j ↦ ?_
  have hj := (continuous_eNorm.tendsto _).comp
    ((hlow j).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [← hj.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop j)] with n hn
  exact le_iSup_of_le j (le_iSup_of_le hn le_rfl)

section Martingale

variable [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]

/-- A finite test is obtained from a martingale on a cover `F` by keeping a tail-measurable
backward value `c` and the differences in `(a, b]`. A maximal transform bound on all finite tests,
measured by any functional `input` of the test, therefore bounds the maximal transform of this
cutoff. -/
private theorem eLpNorm_iSup_cutoff_le {F : ℤ → Ω → E} (hF : MartingaleOnCover F ℱ μ)
    (hp : 1 ≤ p) (hc : StronglyMeasurable[⨅ j, ℱ j] c) (hcp : MemLp c p μ)
    (hFp : ∀ j, MemLp (F j) p μ) {K : ℝ≥0} {input : (ℤ → Ω → E) → ℤ → ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃G : ℤ → Ω → E⦄, MartingaleOnCover G ℱ μ →
      (∀ j ≤ a, G j = G a) → (∀ j, b ≤ j → G j = G b) → MemLp (G b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a G j ω‖ₑ) p μ ≤ K * input G b)
    {a b : ℤ} (hab : a ≤ b) :
    eLpNorm (fun ω ↦ ⨆ j ≤ b,
      ‖z ω (c ω) + ∑ k ∈ Ioc a j, v k ω (F k ω - F (k - 1) ω)‖ₑ) p μ ≤
        K * input (fun j ↦ c + (F (min j b) - F (min j a))) b := by
  have htest := hK hab (hF.add_sub_min hab hc fun j ↦ hcp.sigmaIntegrable (ℱ.le j) hp)
    (fun j hj ↦ (add_sub_min_eq_of_le hab hj).trans (add_sub_min_eq_of_le hab le_rfl).symm)
    (fun j hj ↦ (add_sub_min_eq_of_ge hab hj).trans (add_sub_min_eq_of_ge hab le_rfl).symm)
    (by simpa only [min_self, min_eq_right hab] using hcp.add ((hFp b).sub (hFp a)))
  have heq : (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a
      (fun k ↦ c + (F (min k b) - F (min k a))) j ω‖ₑ) =
      fun ω ↦ ⨆ j ≤ b, ‖z ω (c ω) + ∑ k ∈ Ioc a j, v k ω (F k ω - F (k - 1) ω)‖ₑ := by
    funext ω
    exact iSup_congr fun j ↦ iSup_congr fun hj ↦ congrArg (‖·‖ₑ)
      (martingaleTransform_add_sub_min z v c hab hj ω)
  rwa [heq] at htest

/-- **Finite-test maximal bounds pass to transformed paths.** Suppose `1 < p < ∞` and the
maximal transform of every finite test has `Lᵖ` norm at most `K` times its terminal `Lᵖ` norm.
If `f` is generated by a terminal-measurable input `u ∈ Lᵖ`, then every transformed path `g` of
`f` satisfies `‖sup_j ‖g j‖‖_p ≤ K ‖u‖_p`. -/
private theorem eLpNorm_iSup_le_of_terminal_finiteTest_bound (h : IsTransformPath μ z v f g t)
    {u : Ω → E} (hu : MemLp u p μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hum : AEStronglyMeasurable[⨆ j, ℱ j] u μ)
    (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a F j ω‖ₑ) p μ ≤
        K * eLpNorm (F b) p μ) :
    eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ ≤ K * eLpNorm u p μ := by
  obtain ⟨F, c, hF, hcm, hcp, hFp, hfc, hlim⟩ :=
    hu.exists_martingaleOnCover_tendsto_eLpNorm_add_sub_sub hp hp_top hum hf
  have hfF (j : ℤ) : f j =ᵐ[μ] F j := hfc.mono fun _ hω ↦ hω.2 j
  have hpath := h.congr hfF (fun _ ↦ .rfl) .rfl
  have hc : ∀ᵐ ω ∂μ, Tendsto (F · ω) atBot (𝓝 (c ω)) := by
    filter_upwards [hfc] with ω hω
    simpa only [hω.2] using hω.1
  let W (n : ℕ) : ℤ → Ω → E := fun k ↦ c + (F (min k n) - F (min k (-(n : ℤ))))
  let M (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ j ≤ (n : ℤ),
    ‖z ω (c ω) + ∑ k ∈ Ioc (-(n : ℤ)) j, v k ω (F k ω - F (k - 1) ω)‖ₑ
  have hWn (n : ℕ) : W n n = c + (F n - F (-(n : ℤ))) := by
    simp only [W, min_self, min_eq_right (by omega : -(n : ℤ) ≤ n)]
  have hWp (n : ℕ) : MemLp (W n n) p μ := by
    rw [hWn]
    exact hcp.add ((hFp n).sub (hFp (-(n : ℤ))))
  have hbound (n : ℕ) : eLpNorm (M n) p μ ≤ K * eLpNorm (W n n) p μ :=
    eLpNorm_iSup_cutoff_le (input := fun G b ↦ eLpNorm (G b) p μ) hF hp.le hcm hcp hFp hK
      (by omega)
  have hMm (n : ℕ) : AEMeasurable (M n) μ :=
    (aestronglyMeasurable_of_eLpNorm_ne_top
      ((hbound n).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (hWp n).eLpNorm_lt_top)).ne).aemeasurable
  refine (hpath.eLpNorm_iSup_le_liminf hc hMm).trans ?_
  have hdiag : Tendsto (fun n : ℕ ↦ (-(n : ℤ), (n : ℤ))) atTop (atBot ×ˢ atTop) :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).prodMk tendsto_natCast_atTop_atTop
  have herr := hlim.comp hdiag
  have hnorm (n : ℕ) : eLpNorm (W n n) p μ ≤
      eLpNorm (c + (F n - F (-(n : ℤ))) - u) p μ + eLpNorm u p μ := by
    rw [hWn]
    have := eLpNorm_add_le (μ := μ) (f := c + (F n - F (-(n : ℤ))) - u) (g := u) hp.le
    rwa [sub_add_cancel] at this
  have hupper := liminf_le_liminf (f := atTop) (.of_forall fun n ↦
    (hbound n).trans (mul_le_mul_right (hnorm n) (K : ℝ≥0∞)))
  exact hupper.trans_eq ((ENNReal.Tendsto.const_mul
    (herr.add_const (eLpNorm u p μ)) (Or.inr ENNReal.coe_ne_top)).liminf_eq.trans (by simp))

/-- **Finite-test maximal bounds pass to transformed paths.** Suppose `1 < p < ∞` and the
maximal transform of every finite test has `Lᵖ` norm at most `K` times its terminal `Lᵖ` norm.
If `f` is generated by `u ∈ Lᵖ`, then every transformed path `g` of `f` satisfies
`‖sup_j ‖g j‖‖_p ≤ K ‖u‖_p`. The filtration need not generate the ambient σ-algebra. No
coefficient bounds or measurability assumptions are needed beyond the finite-test inequality
and the given transformed path. -/
theorem IsTransformPath.eLpNorm_iSup_le_of_finiteTest_bound (h : IsTransformPath μ z v f g t)
    {u : Ω → E} (hu : MemLp u p μ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a F j ω‖ₑ) p μ ≤
        K * eLpNorm (F b) p μ) :
    eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ ≤ K * eLpNorm u p μ := by
  -- Condition first onto the terminal σ-algebra, where the finite cutoffs approximate the input.
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  obtain ⟨w, hw⟩ :=
    (hu.sigmaIntegrable (iSup_le ℱ.le) hp.le).exists_isRelativeCondExp (iSup_le ℱ.le)
  have hwf (j : ℤ) : IsRelativeCondExp (ℱ.le j) μ w (f j) :=
    hw.isRelativeCondExp_of_le (hf j) (le_iSup ℱ j) (hu.sigmaIntegrable (ℱ.le j) hp.le)
  exact (eLpNorm_iSup_le_of_terminal_finiteTest_bound h (hw.memLp hp.le hu) hp hp_top
    hw.aestronglyMeasurable hwf hK).trans (mul_le_mul_right (hw.eLpNorm_le hp.le) (K : ℝ≥0∞))

/-- The running maximum of the cutoff of `F` with backward value `c` and differences in `(a, b]`
is at most the maximal function of `F` plus the error `‖c - F a‖` at the lower endpoint, in `Lᵖ`
norm. -/
private theorem eLpNorm_runningMax_cutoff_le {F : ℤ → Ω → E} (hF : MartingaleOnCover F ℱ μ)
    (hp : 1 ≤ p) (hc : StronglyMeasurable[⨅ j, ℱ j] c) (hcp : MemLp c p μ)
    (hFp : ∀ j, MemLp (F j) p μ) {a b : ℤ} (hab : a ≤ b) :
    eLpNorm (runningMax (fun j ↦ c + (F (min j b) - F (min j a))) b) p μ ≤
      eLpNorm (fun ω ↦ ⨆ j, ‖F j ω‖ₑ) p μ + eLpNorm (c - F a) p μ := by
  have hW := hF.add_sub_min hab hc fun j ↦ hcp.sigmaIntegrable (ℱ.le j) hp
  -- Up to time `b` the cutoff is `F (max j a) + (c - F a)`.
  have hmax (ω : Ω) : runningMax (fun j ↦ c + (F (min j b) - F (min j a))) b ω ≤
      (⨆ j, ‖F j ω‖ₑ) + ‖c ω - F a ω‖ₑ := by
    refine runningMax_le_iff.2 fun j hj ↦ ?_
    have heq : c ω + (F (min j b) ω - F (min j a) ω) = F (max j a) ω + (c ω - F a ω) := by
      rcases le_total j a with hja | haj
      · rw [min_eq_left (hja.trans hab), min_eq_left hja, max_eq_right hja]
        abel
      · rw [min_eq_left hj, min_eq_right haj, max_eq_left haj]
        abel
    simp only [Pi.add_apply, Pi.sub_apply, heq]
    exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun j ↦ ‖F j ω‖ₑ) _) le_rfl)
  refine (eLpNorm_mono_eNorm (g := fun ω ↦ (⨆ j, ‖F j ω‖ₑ) + ‖c ω - F a ω‖ₑ)
    ((measurable_runningMax hW.stronglyAdapted b).mono (ℱ.le b) le_rfl).aestronglyMeasurable
    fun ω ↦ by simpa only [eNorm_eq_self] using hmax ω).trans ?_
  refine (eLpNorm_add_le (μ := μ) (f := fun ω ↦ ⨆ j, ‖F j ω‖ₑ)
    (g := fun ω ↦ ‖c ω - F a ω‖ₑ) hp).trans_eq ?_
  rw [← eLpNorm_eNorm (c - F a) (hcp.sub (hFp a)).aestronglyMeasurable]
  simp only [Pi.sub_apply]

/-- **Finite-test Hardy bounds pass to transformed paths.** Let `1 ≤ p < ∞`. Suppose the maximal
transform of every finite test has `Lᵖ` norm at most `K` times the `Lᵖ` norm of the running
maximum of the test. Then every transformed path `g` of a martingale on a cover `f` whose maximal
function lies in `Lᵖ` satisfies `‖sup_j ‖g j‖‖_p ≤ K ‖sup_j ‖f j‖‖_p`. This includes the
endpoint `H¹ → L¹`. The measure may be infinite, the filtration need not generate the ambient
σ-algebra, and `f` need not converge at `+∞`. The argument is adapted from elorist's closed Tau
Ceti pull request #61553. -/
theorem IsTransformPath.eLpNorm_iSup_le_of_finiteTest_hardy_bound
    (h : IsTransformPath μ z v f g t) (hf : MartingaleOnCover f ℱ μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hM : MemLp (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a F j ω‖ₑ) p μ ≤
        K * eLpNorm (runningMax F b) p μ) :
    eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ ≤ K * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ := by
  -- The backward value supplied by the path has a tail-measurable version, dominated by `f★`.
  let c : Ω → E := fun ω ↦ limUnder atBot (f · ω)
  have hcm := hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot
  have hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)) := by
    filter_upwards [h.ae_tendsto] with ω ⟨c', hc', _⟩
    simpa only [c, hc'.limUnder_eq] using hc'
  have hcM : ∀ᵐ ω ∂μ, ‖c ω‖ₑ ≤ ⨆ j, ‖f j ω‖ₑ := hc.mono fun ω hω ↦
    le_of_tendsto' ((continuous_eNorm.tendsto _).comp hω) fun j ↦ le_iSup (‖f · ω‖ₑ) j
  have hcp : MemLp c p μ :=
    hM.mono'_eNorm (hcm.mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable hcM
  have hfp (j : ℤ) : MemLp (f j) p μ := hM.mono'_eNorm
    ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
    (.of_forall fun ω ↦ by simpa using le_iSup (‖f · ω‖ₑ) j)
  -- The maximal function dominates the errors `f j - c`, so they vanish in `Lᵖ` at `-∞`.
  have herr : Tendsto (fun n : ℕ ↦ eLpNorm (c - f (-(n : ℤ))) p μ) atTop (𝓝 0) := by
    refine ((tendsto_eLpNorm_sub_of_ae_tendsto hp_top
      (.of_forall fun j ↦ (hfp j).aestronglyMeasurable) hM (C := 2)
      (.of_forall fun j ↦ hcM.mono fun ω hω ↦ (eNorm_sub_le (a := f j ω) (b := c ω)).trans
        (by simpa only [ENNReal.coe_ofNat, two_mul, eNorm_eq_self] using
          add_le_add (le_iSup (‖f · ω‖ₑ) j) hω)) hc).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
    exact eLpNorm_sub_comm _ _ p μ
  let M (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ j ≤ (n : ℤ),
    ‖z ω (c ω) + ∑ k ∈ Ioc (-(n : ℤ)) j, v k ω (f k ω - f (k - 1) ω)‖ₑ
  have hbound (n : ℕ) : eLpNorm (M n) p μ ≤
      K * (eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ + eLpNorm (c - f (-(n : ℤ))) p μ) :=
    (eLpNorm_iSup_cutoff_le (input := fun G b ↦ eLpNorm (runningMax G b) p μ) hf hp hcm hcp hfp
      hK (by omega)).trans
      (mul_le_mul_right (eLpNorm_runningMax_cutoff_le hf hp hcm hcp hfp (by omega)) _)
  have hMm (n : ℕ) : AEMeasurable (M n) μ :=
    (aestronglyMeasurable_of_eLpNorm_ne_top ((hbound n).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
        ⟨hM.eLpNorm_lt_top, (hcp.sub (hfp _)).eLpNorm_lt_top⟩))).ne).aemeasurable
  -- Fatou transfers the cutoff estimates; the endpoint error costs nothing in the limit.
  refine (h.eLpNorm_iSup_le_liminf hc hMm).trans ?_
  exact (liminf_le_liminf (f := atTop) (.of_forall hbound)).trans_eq
    ((ENNReal.Tendsto.const_mul (herr.const_add _) (Or.inr ENNReal.coe_ne_top)).liminf_eq.trans
      (by simp))

end Martingale

end TauCeti
