/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.MarginalTangency
public import TauCeti.Analysis.Normed.Module.UMD.Predictable.TwoSided
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.Cauchy
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.Convergence.Relative

/-!
# Two-sided transforms of tangent martingales

Let the first path consist of arbitrary versions of the conditional expectations of an Lᵖ
function. If a martingale on a cover has the same backward limit and tangent increments,
this second path has a predictable scalar transform for every
contractive choice of coefficients, including the coefficient on the backward limit.
At each integer time, the Lᵖ norm of the transform is bounded by the norm of the first
path at that time times the square of the UMD bound. The terminal estimate uses the
norm of the generator, which need not be the forward limit. Conditional exchangeability
of the pairs of increments reduces the factor to the UMD bound itself.

There is no assumption of forward convergence or Lᵖ boundedness on the second martingale.
At a finite lower cutoff the two values need not agree. Restarting both paths from the
first value preserves the finite comparison constant in the backward limit. Restarting
both from zero transfers the Lᵖ Cauchy property to the second path, so the transform
domain theorem applies.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5.a and 4.4, especially Theorems 4.4.9–4.4.14.
* T. R. McConnell, *Decoupling and stochastic integration in UMD Banach spaces*,
  Probab. Math. Statist. 10 (1989), 283–295, Theorem 2.2.
-/

public noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {m : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ℤ m} {f g : ℤ → Ω → E} {p : ℝ≥0∞} {C K : ℝ≥0}

-- A common start taken from a third martingale allows either f a or zero.
private def WindowComparison (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure Ω) (F : Filtration ℤ m) (f g : ℤ → Ω → E) (p : ℝ≥0∞) (K : ℝ≥0) : Prop :=
  ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃r : ℤ → Ω → E⦄, MartingaleOnCover r F μ →
    ∀ (z : Ω → 𝕜) (v : ℤ → Ω → 𝕜), AEStronglyMeasurable[F a] z μ → eLpNorm z ∞ μ ≤ 1 →
      (∀ j, AEStronglyMeasurable[F (j - 1)] (v j) μ) → (∀ j, eLpNorm (v j) ∞ μ ≤ 1) →
      eLpNorm (fun ω ↦ z ω • r a ω + ∑ j ∈ Ioc a b, v j ω • (g j ω - g (j - 1) ω)) p μ ≤
        K * eLpNorm (r a + (f b - f a)) p μ

variable [SigmaFiniteFiltration μ F]

-- Only the increments enter the relation P, so replacing both starts preserves it.
private theorem windowComparison_of_nat (hf : MartingaleOnCover f F μ)
    (hg : MartingaleOnCover g F μ) (P : MeasurableSpace Ω → (Ω → E) → (Ω → E) → Prop)
    (hP : ∀ j, P (F j) (f (j + 1) - f j) (g (j + 1) - g j))
    (hfin : ∀ {G : Filtration ℕ m} [SigmaFinite (μ.trim (G.le 0))] {u w : ℕ → Ω → E},
      MartingaleOnCover u G μ → MartingaleOnCover w G μ → ∀ n : ℕ,
      (∀ j < n, P (G j) (u (j + 1) - u j) (w (j + 1) - w j)) → u 0 =ᵐ[μ] w 0 →
      ∀ d : ℕ → Ω → 𝕜, (∀ j ≤ n, AEStronglyMeasurable[G (j - 1)] (d j) μ) →
        (∀ j ≤ n, eLpNorm (d j) ∞ μ ≤ 1) →
        eLpNorm (scalarTransform d w n) p μ ≤ K * eLpNorm (u n) p μ) :
    WindowComparison 𝕜 μ F f g p K := by
  intro a b hab r hr z v hz hzB hv hB
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  let G := F.comp (Nat.mono_cast.const_add a)
  let restart (h : ℤ → Ω → E) := fun j ↦ r (min j a) + (h j - h (min j a))
  have hrestart {h : ℤ → Ω → E} (hh : MartingaleOnCover h F μ) :
      MartingaleOnCover (fun j : ℕ ↦ restart h (a + j)) G μ :=
    ((hr.min_const a).add (hh.sub (hh.min_const a))).comp (Nat.mono_cast.const_add a)
  have hdiff (h : ℤ → Ω → E) (j : ℤ) (hj : a ≤ j) :
      restart h (j + 1) - restart h j = h (j + 1) - h j := by
    simp [restart, min_eq_right hj, min_eq_right (by omega : a ≤ j + 1)]
  obtain ⟨d, hd, hdB, he⟩ := F.exists_scalarTransform_eq_add_sum_Ioc E a n z v hz hzB
    (fun j _ ↦ hv j) (fun j _ ↦ hB j)
  have ht := hfin (hrestart hf) (hrestart hg) n (fun j _ ↦ by
    simp only [G, Filtration.comp_apply, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rw [hdiff f _ (by omega), hdiff g _ (by omega)]
    exact hP _) (by simp [restart]) d hd hdB
  rw [he (restart g)] at ht
  have heq (j : ℤ) (hj : j ∈ Ioc a (a + n)) (ω : Ω) :
      restart g j ω - restart g (j - 1) ω = g j ω - g (j - 1) ω := by
    simpa using congrFun (hdiff g (j - 1) (by have := (mem_Ioc.mp hj).1; omega)) ω
  have hsum (ω : Ω) :
      ∑ j ∈ Ioc a (a + n), v j ω • (restart g j ω - restart g (j - 1) ω) =
        ∑ j ∈ Ioc a (a + n), v j ω • (g j ω - g (j - 1) ω) :=
    sum_congr rfl fun j hj ↦ by rw [heq j hj]
  simp only [hsum] at ht
  simpa [restart] using ht

variable {u : Ω → E}

omit [CompleteSpace E] [SigmaFiniteFiltration μ F] in
private theorem WindowComparison.plain (h : WindowComparison 𝕜 μ F f g p K)
    {r : ℤ → Ω → E} (hr : MartingaleOnCover r F μ) {a b : ℤ} (hab : a ≤ b) :
    eLpNorm (r a + (g b - g a)) p μ ≤ K * eLpNorm (r a + (f b - f a)) p μ := by
  have h1 : eLpNorm (fun _ : Ω ↦ (1 : 𝕜)) ∞ μ ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (by simp)
  have ht := h hab hr (fun _ ↦ 1) (fun _ _ ↦ 1)
    aestronglyMeasurable_const h1 (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ h1)
  have hs (ω : Ω) : ∑ j ∈ Ioc a b, (g j ω - g (j - 1) ω) = g b ω - g a ω :=
    sum_Ioc_sub_sub_one (fun j ↦ g j ω) hab
  simpa only [one_smul, hs] using! ht

omit [CompleteSpace E] [SigmaFiniteFiltration μ F] in
private theorem WindowComparison.level (h : WindowComparison 𝕜 μ F f g p K)
    (hf : MartingaleOnCover f F μ)
    (hstart : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω - g j ω) atBot (𝓝 0)) (b : ℤ) :
    eLpNorm (g b) p μ ≤ K * eLpNorm (f b) p μ := by
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le
    (Φ := fun a ↦ f a + (g b - g a)) (u := atBot) ?_ ?_
  · filter_upwards [hstart] with ω hω
    simpa [add_comm, sub_eq_add_neg, add_left_comm, add_assoc] using (hω.add_const (g b ω))
  · refine ((eventually_le_atBot b).mono fun a hab ↦ ?_).frequently
    simpa only [add_sub_cancel] using h.plain hf hab

private theorem WindowComparison.exists_generator (h : WindowComparison 𝕜 μ F f g p K)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hstart : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω - g j ω) atBot (𝓝 0))
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (hu : MemLp u p μ)
    (hfu : ∀ j, IsRelativeCondExp (F.le j) μ u (f j)) :
    ∃ w, MemLp w p μ ∧ ∀ j, IsRelativeCondExp (F.le j) μ w (g j) := by
  have hgm (j : ℤ) : MemLp (g j) p μ := by
    have hfm := (hfu j).memLp hp hu
    exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
      ((h.level hf hstart j).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfm.eLpNorm_lt_top))
  let : Fact (1 ≤ p) := ⟨hp⟩
  let G (j : ℤ) := (hgm j).toLp (g j)
  have hc : CauchySeq G := by
    have : SigmaFinite (μ.trim (iSup_le F.le)) := sigmaFiniteTrim_mono _ (le_iSup F 0)
    obtain ⟨x, hx⟩ := (hu.sigmaIntegrable (iSup_le F.le) hp).exists_isRelativeCondExp (iSup_le F.le)
    have hl := hu.tendsto_eLpNorm_of_isRelativeCondExp_int (k := 0) hp hptop (fun j _ ↦ hfu j) hx
    have hlim := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞))
      (tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub hl) (.inr ENNReal.coe_ne_top)
    rw [mul_zero, prod_atTop_atTop_eq] at hlim
    refine EMetric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨N, fun j hj ↦ ?_⟩
    simp only [G, Lp.edist_toLp_toLp]
    have hi := h.plain (martingaleOnCover_zero E F μ) hj
    simp only [Pi.zero_apply, zero_add] at hi
    exact hi.trans_lt (hN j N hj le_rfl)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, Lp.memLp w, fun j ↦ hg.isRelativeCondExp_of_tendsto_eLpNorm hp ?_ j⟩
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G w).mp hw).congr fun j ↦
    eLpNorm_congr_ae ((hgm j).coeFn_toLp.sub .rfl)

private theorem WindowComparison.exists_path
    (h : ∀ {f' : ℤ → Ω → E}, MartingaleOnCover f' F μ →
      (∀ j, f (j + 1) - f j =ᵐ[μ] f' (j + 1) - f' j) → WindowComparison 𝕜 μ F f' g p K)
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hg : MartingaleOnCover g F μ)
    (hstart : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω - g j ω) atBot (𝓝 0))
    (hu : MemLp u p μ) (hfu : ∀ j, IsRelativeCondExp (F.le j) μ u (f j))
    {z : Ω → 𝕜} {v : ℤ → Ω → 𝕜} (hz : AEStronglyMeasurable[⨅ j, F j] z μ)
    (hzB : eLpNorm z ∞ μ ≤ 1) (hv : ∀ j, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j, eLpNorm (v j) ∞ μ ≤ 1) :
    ∃ y t, IsTransformPath μ (fun ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (z ω))
      (fun j ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (v j ω)) g y t ∧
      (∀ j, eLpNorm (y j) p μ ≤ K * eLpNorm (f j) p μ) ∧
      eLpNorm t p μ ≤ K * eLpNorm u p μ := by
  obtain ⟨f', hf', hfu', heq⟩ := hu.exists_martingaleOnCover_ae_eq hp hfu
  have hstart' : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f' j ω - g j ω) atBot (𝓝 0) := by
    filter_upwards [hstart, ae_all_iff.2 heq] with ω hω hω'
    simpa only [hω'] using hω
  specialize h hf' (fun j ↦ (heq (j + 1)).sub (heq j))
  obtain ⟨w, hw, hgw⟩ := h.exists_generator hf' hg hstart' hp hptop hu hfu'
  obtain ⟨y, t, ht⟩ := hC.exists_isTransformPath_smul hp hptop hp hptop hw hgw hz hzB hv hB
  have hy (b : ℤ) : eLpNorm (y b) p μ ≤ K * eLpNorm (f b) p μ := by
    rw [eLpNorm_congr_ae (heq b)]
    refine eLpNorm_le_of_ae_tendsto_of_frequently_le (u := atBot)
      (Φ := fun a ω ↦ z ω • f' a ω + ∑ j ∈ Ioc a b, v j ω • (g j ω - g (j - 1) ω)) ?_ ?_
    · filter_upwards [ht.ae_tendsto, hstart'] with ω ⟨c, hc, hlim, _⟩ hω
      have hd := (hω.add hc).const_smul (z ω)
      simp only [sub_add_cancel, zero_add] at hd
      have hsum := (hlim b).sub_const (z ω • c)
      simp only [ContinuousLinearMap.lsmulReal_apply, add_sub_cancel_left] at hsum
      simpa only [add_sub_cancel] using hd.add hsum
    · refine ((eventually_le_atBot b).mono fun a hab ↦ ?_).frequently
      simpa only [add_sub_cancel] using h hab hf' z v (hz.mono (iInf_le _ a)) hzB hv hB
  refine ⟨y, t, ht, hy, eLpNorm_le_of_ae_tendsto_of_frequently_le
    (Φ := y) (u := atTop) (ht.ae_tendsto.mono fun _ hω ↦ ?_) ?_⟩
  · obtain ⟨_, -, -, htω⟩ := hω
    exact htω
  · exact (Eventually.of_forall fun j ↦ (hy j).trans (mul_le_mul_right
      ((hfu j).eLpNorm_le hp) _)).frequently

variable [MeasurableSpace E] [BorelSpace E]

/-- **Two-sided comparison for conditionally exchangeable jumps.** For paths with a
common backward limit, a predictable scalar contraction of the second path costs at most
one UMD factor relative to the first at each time. The same factor bounds the terminal
transform in terms of the Lᵖ norm of the first path's generator. -/
theorem CubeBound.exists_isTransformPath_smul_of_exchangeable
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hg : MartingaleOnCover g F μ)
    (hswap : ∀ j, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ)
    (hstart : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω - g j ω) atBot (𝓝 0))
    (hu : MemLp u p μ) (hfu : ∀ j, IsRelativeCondExp (F.le j) μ u (f j))
    {z : Ω → 𝕜} {v : ℤ → Ω → 𝕜} (hz : AEStronglyMeasurable[⨅ j, F j] z μ)
    (hzB : eLpNorm z ∞ μ ≤ 1) (hv : ∀ j, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j, eLpNorm (v j) ∞ μ ≤ 1) :
    ∃ y t, IsTransformPath μ (fun ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (z ω))
      (fun j ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (v j ω)) g y t ∧
      (∀ j, eLpNorm (y j) p μ ≤ C * eLpNorm (f j) p μ) ∧
      eLpNorm t p μ ≤ C * eLpNorm u p μ := by
  refine WindowComparison.exists_path (K := C) ?_ hC hp hptop hg hstart hu hfu hz hzB hv hB
  intro f' hf' hd
  refine windowComparison_of_nat hf' hg
    (fun M d e ↦ CondIdentDistrib M (fun ω ↦ (d ω, e ω)) (fun ω ↦ (e ω, d ω)) μ)
    (fun j ↦ (hswap j).congr ((hd j).prodMk .rfl) (.prodMk .rfl (hd j))) ?_
  intro G _ x y hx hy n hxy h0
  exact hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
    hx hy n hxy h0 hp hptop

/-- **Two-sided comparison for tangent jumps.** Equality of conditional marginal laws
and a common backward limit suffice for the comparison with two UMD factors. The transform
includes the tail coefficient on the backward limit. The terminal bound uses the Lᵖ norm
of the first path's generator. -/
theorem CubeBound.exists_isTransformPath_smul_of_tangent
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω - g j ω) atBot (𝓝 0))
    (hu : MemLp u p μ) (hfu : ∀ j, IsRelativeCondExp (F.le j) μ u (f j))
    {z : Ω → 𝕜} {v : ℤ → Ω → 𝕜} (hz : AEStronglyMeasurable[⨅ j, F j] z μ)
    (hzB : eLpNorm z ∞ μ ≤ 1) (hv : ∀ j, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j, eLpNorm (v j) ∞ μ ≤ 1) :
    ∃ y t, IsTransformPath μ (fun ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (z ω))
      (fun j ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (v j ω)) g y t ∧
      (∀ j, eLpNorm (y j) p μ ≤ C ^ 2 * eLpNorm (f j) p μ) ∧
      eLpNorm t p μ ≤ C ^ 2 * eLpNorm u p μ := by
  refine WindowComparison.exists_path (K := C ^ 2) ?_ hC hp hptop hg hstart hu hfu hz hzB hv hB
  intro f' hf' hd
  refine windowComparison_of_nat hf' hg
    (fun M d e ↦ CondIdentDistrib M d e μ) (fun j ↦ (htan j).congr (hd j) .rfl) ?_
  intro G _ x y hx hy n hxy h0
  exact hC.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover
    hx hy n hxy h0 hp hptop

end TauCeti.UMD
