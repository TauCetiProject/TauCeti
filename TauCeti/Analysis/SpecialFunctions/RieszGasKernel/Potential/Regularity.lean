/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Continuity of Riesz gas potentials with `Lᵖ` densities

A compactly supported finite measure with a real density in `Lᵖ` has a continuous Riesz gas
potential when `p > d / (d - s)`. This is the supercritical range in which the kernel belongs
locally to the conjugate space `L^q`. The result includes the logarithmic kernel and allows
`p = ∞`. For negative `s`, only integrability of the density is needed, since the real kernel is
continuous and locally bounded.

The proof separates the large values of the density from a bounded remainder. The remainder has a
continuous potential by dominated convergence. Hölder's inequality bounds the potential of the
removed part uniformly on each bounded set. The same argument gives integrability at every point,
so the extended-real potential defined by lower truncation is continuous as well.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, §1.1.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure] [Nontrivial E]
  {s : ℝ} {p q : ℝ≥0∞}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
private theorem continuousAt_toReal_gasKernel {x : E} (hx : x ≠ 0) :
    ContinuousAt (fun y : E ↦ (gasKernel s y).toReal) x := by
  by_cases hs : s = 0
  · subst s
    simp_rw [toReal_gasKernel_zero]
    exact continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx) |>.neg
  · simp_rw [toReal_gasKernel_of_ne_zero hs]
    exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx))).div_const s

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
private theorem continuous_toReal_gasKernel_of_neg (hs : s < 0) :
    Continuous (fun x : E ↦ (gasKernel s x).toReal) := by
  simp_rw [toReal_gasKernel_of_ne_zero hs.ne]
  exact (continuous_norm.rpow_const (fun _ ↦ Or.inr (neg_nonneg.2 hs.le))).div_const s

omit [Nontrivial E] in
/-- The real gas kernel lies in `Lᵖ` on compact sets below the singularity threshold. -/
private theorem memLp_toReal_gasKernel_restrict_of_nonneg (hs : 0 ≤ s)
    (hsq : s * q.toReal < (finrank ℝ E : ℝ)) (hqtop : q ≠ ∞)
    {K : Set E} (hK : IsCompact K) :
    MemLp (fun x : E ↦ (gasKernel s x).toReal) q (ρ.restrict K) := by
  by_cases hs0 : s = 0
  · subst s
    simp_rw [toReal_gasKernel_zero]
    exact memLp_congr_ae (.of_forall fun x ↦ by simp) |>.mpr
      (hK.isBounded.memLp_log_norm_restrict (E := E) (μ := ρ) (q := q) hqtop).neg
  · simp_rw [toReal_gasKernel_of_ne_zero hs0]
    have hpow := Bornology.IsBounded.memLp_norm_rpow_restrict hK.isBounded
      (mu := ρ) (s := -s) hqtop (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using hpow.mul_const s⁻¹

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
/-- Rewrite a potential using a truncated kernel on an observation ball. -/
private theorem toReal_gasKernel_sub_mul_eq_truncated_apply {f : E → ℝ}
    {c x y : E} {r R : ℝ} (hfs : support f ⊆ closedBall c r) (hx : x ∈ closedBall c R) :
    (gasKernel s (x - y)).toReal * f y =
      (closedBall (0 : E) (r + R)).indicator
        (fun z ↦ (gasKernel s z).toReal) (x - y) • f y := by
  by_cases hy : f y = 0
  · simp [hy]
  · have hyr : dist y c ≤ r := mem_closedBall.1 (hfs hy)
    have hxR : dist x c ≤ R := mem_closedBall.1 hx
    have hxy : x - y ∈ closedBall (0 : E) (r + R) := by
      rw [mem_closedBall_zero_iff]
      calc
        ‖x - y‖ = dist x y := (dist_eq_norm _ _).symm
        _ ≤ dist x c + dist c y := dist_triangle _ _ _
        _ = dist x c + dist y c := by rw [dist_comm c y]
        _ ≤ R + r := add_le_add hxR hyr
        _ = r + R := add_comm _ _
    simp [hxy, smul_eq_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  [ρ.IsAddHaarMeasure] in
private theorem integral_toReal_gasKernel_sub_mul_eq_truncated {f : E → ℝ}
    {c x : E} {r R : ℝ} (hfs : support f ⊆ closedBall c r) (hx : x ∈ closedBall c R) :
    (∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) =
      ∫ y, (closedBall (0 : E) (r + R)).indicator
        (fun z ↦ (gasKernel s z).toReal) (x - y) • f y ∂ρ :=
  integral_congr_ae (.of_forall fun _ ↦ toReal_gasKernel_sub_mul_eq_truncated_apply hfs hx)

omit [Nontrivial E] in
private theorem integrable_toReal_gasKernel_sub_mul_of_memLp [q.HolderConjugate p]
    {f : E → ℝ} {c x : E} {r R : ℝ}
    (hk : MemLp ((closedBall (0 : E) (r + R)).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    (hf : MemLp f p ρ) (hfs : support f ⊆ closedBall c r) (hx : x ∈ closedBall c R) :
    Integrable (fun y ↦ (gasKernel s (x - y)).toReal * f y) ρ := by
  have ha := hk.comp_measurePreserving (ρ.measurePreserving_sub_left x)
  exact (ha.integrable_mul hf).congr
    (.of_forall fun y ↦ (toReal_gasKernel_sub_mul_eq_truncated_apply hfs hx).symm)

omit [Nontrivial E] in
private theorem norm_integral_toReal_gasKernel_sub_mul_le [q.HolderConjugate p]
    {f : E → ℝ} {c x : E} {r R : ℝ}
    (hk : MemLp ((closedBall (0 : E) (r + R)).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    (hf : MemLp f p ρ) (hfs : support f ⊆ closedBall c r) (hx : x ∈ closedBall c R) :
    ‖∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ‖ ≤
      (eLpNorm ((closedBall (0 : E) (r + R)).indicator
        (fun z ↦ (gasKernel s z).toReal)) q ρ).toReal * (eLpNorm f p ρ).toReal := by
  rw [integral_toReal_gasKernel_sub_mul_eq_truncated hfs hx]
  have hb := TauCeti.enorm_integral_smul_le (μ := ρ) (p := q) (q := p)
    (a := fun y ↦ (closedBall (0 : E) (r + R)).indicator
      (fun z ↦ (gasKernel s z).toReal) (x - y)) (f := f)
  have ha := eLpNorm_comp_measurePreserving (p := q) hk.aestronglyMeasurable
    (ρ.measurePreserving_sub_left x)
  simp only [Function.comp_def] at ha
  rw [ha] at hb
  have hfin : eLpNorm ((closedBall (0 : E) (r + R)).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ * eLpNorm f p ρ ≠ ∞ :=
    ENNReal.mul_ne_top hk.eLpNorm_ne_top hf.eLpNorm_ne_top
  simpa [toReal_eNorm, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hb

/-- Potentials of bounded data are continuous on bounded sets. -/
private theorem continuousOn_integral_toReal_gasKernel_sub_mul_of_norm_le
    (hs : s < (finrank ℝ E : ℝ)) {f : E → ℝ} {c w : E} {r R M : ℝ}
    (hfm : AEStronglyMeasurable f ρ) (hfs : support f ⊆ closedBall c r)
    (hM : ∀ y, ‖f y‖ ≤ M) :
    ContinuousOn (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) (closedBall w R) := by
  have hmeas (x : E) : AEStronglyMeasurable (fun y ↦ (gasKernel s (x - y)).toReal)
      (ρ.restrict (closedBall c r)) :=
    ((measurable_gasKernel s).ereal_toReal.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbound (y : E) (x : E) (_hyx : y ≠ x) :
      |(gasKernel s (x - y)).toReal| ≤ |(gasKernel s (y - x)).toReal| + 0 := by
    rw [← neg_sub, gasKernel_neg]
    simp
  have hcont (y : E) (x : E) (hyx : y ≠ x) :
      ContinuousWithinAt (fun x' ↦ (gasKernel s (x' - y)).toReal) (closedBall w R) x := by
    have hsub : ContinuousAt (fun x' : E ↦ x' - y) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hc : ContinuousAt (fun x' : E ↦ (gasKernel s (x' - y)).toReal) x :=
      (continuousAt_toReal_gasKernel (s := s) (x := x - y)
        (sub_ne_zero.2 (Ne.symm hyx))).comp_of_eq hsub rfl
    exact hc.continuousWithinAt
  refine ContinuousOn.congr (LocallyIntegrable.continuousOn_setIntegral_mul_of_abs_le
    (locallyIntegrable_toReal_gasKernel (ρ := ρ) hs) measurableSet_closedBall
    isBounded_closedBall isBounded_closedBall
    (G := fun y x ↦ (gasKernel s (x - y)).toReal) (g := f) (C := 0) (B := M)
    (fun x _ ↦ hmeas x) (fun y _ x _ hyx ↦ hbound y x hyx) (fun y _ x _ hyx ↦ hcont y x hyx)
    hfm.restrict (fun y _ ↦ hM y)) ?_
  intro x _
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [notMem_support.1 fun hyf ↦ hy (hfs hyf), mul_zero]

omit [Nontrivial E] in
private theorem dist_integral_toReal_gasKernel_sub_mul_sub_le [q.HolderConjugate p]
    {f fb : E → ℝ} {c y : E} {r R : ℝ}
    (hk : MemLp ((closedBall (0 : E) (r + R)).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    (hf : MemLp f p ρ) (hfg : MemLp (f - fb) p ρ) (hfb : MemLp fb p ρ)
    (hfs : support f ⊆ closedBall c r) (hfgs : support (f - fb) ⊆ closedBall c r)
    (hfbs : support fb ⊆ closedBall c r) (hyR : y ∈ closedBall c R) :
    dist (∫ z, (gasKernel s (y - z)).toReal * f z ∂ρ)
        (∫ z, (gasKernel s (y - z)).toReal * (f - fb) z ∂ρ) ≤
      (eLpNorm ((closedBall (0 : E) (r + R)).indicator
        (fun z ↦ (gasKernel s z).toReal)) q ρ).toReal * (eLpNorm fb p ρ).toReal := by
  have hdiff : (∫ z, (gasKernel s (y - z)).toReal * f z ∂ρ) -
      (∫ z, (gasKernel s (y - z)).toReal * (f - fb) z ∂ρ) =
        ∫ z, (gasKernel s (y - z)).toReal * fb z ∂ρ := by
    rw [← integral_sub
      (integrable_toReal_gasKernel_sub_mul_of_memLp hk hf hfs hyR)
      (integrable_toReal_gasKernel_sub_mul_of_memLp hk hfg hfgs hyR)]
    congr 1
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [dist_eq_norm, hdiff]
  exact norm_integral_toReal_gasKernel_sub_mul_le hk hfb hfbs hyR

/-- Continuity for data supported in a disc, given local membership of the kernel in the
conjugate space. -/
private theorem continuous_integral_toReal_gasKernel_sub_mul_of_memLp
    (hs : s < (finrank ℝ E : ℝ)) [q.HolderConjugate p]
    (hk : ∀ R : ℝ, MemLp ((closedBall (0 : E) R).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    {f : E → ℝ} (hf : MemLp f p ρ) {c : E} {r : ℝ} (hfs : support f ⊆ closedBall c r) :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) := by
  refine continuous_iff_continuousAt.2 fun w ↦
    continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set R := dist w c + 1
  set C := (eLpNorm ((closedBall (0 : E) (r + R)).indicator
    (fun z ↦ (gasKernel s z).toReal)) q ρ).toReal
  have hC : 0 ≤ C := by positivity
  obtain ⟨M, hM⟩ := hf.eLpNorm_indicator_norm_ge_le
    (ENNReal.ofReal_pos.2 (show 0 < ε / 2 / (C + 1) by positivity))
  set fb := {x | M ≤ ‖f x‖₊}.indicator f
  have hfbm : AEStronglyMeasurable fb ρ := hf.aestronglyMeasurable.indicator₀
    (nullMeasurableSet_le aemeasurable_const
      (measurable_coe_nnreal_real.comp_aemeasurable hf.aestronglyMeasurable.nnNorm.aemeasurable))
  have hfb : MemLp fb p ρ := hf.of_le hfbm (ae_of_all _ fun x ↦ norm_indicator_le_norm_self f x)
  have hfbs : support fb ⊆ closedBall c r := by
    rw [support_indicator]
    exact inter_subset_right.trans hfs
  have hfg : MemLp (f - fb) p ρ := hf.sub hfb
  have hfgs : support (f - fb) ⊆ closedBall c r :=
    (support_sub _ _).trans (union_subset hfs hfbs)
  have hbd (x : E) : ‖(f - fb) x‖ ≤ max M 0 := by
    simp only [fb, Pi.sub_apply]
    by_cases hx : M ≤ ‖f x‖₊
    · rw [indicator_of_mem (show x ∈ {x | M ≤ ‖f x‖₊} from hx), sub_self, norm_zero]
      exact le_max_right _ _
    · rw [indicator_of_notMem (show x ∉ {x | M ≤ ‖f x‖₊} from hx), sub_zero]
      exact (le_of_lt (not_le.1 hx)).trans (le_max_left _ _)
  have hcont : Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * (f - fb) y ∂ρ) := by
    refine continuous_iff_continuousAt.2 fun z ↦
      (continuousOn_integral_toReal_gasKernel_sub_mul_of_norm_le hs hfg.aestronglyMeasurable hfgs
        (R := 1) hbd).continuousAt (closedBall_mem_nhds z one_pos)
  refine ⟨closedBall w 1, closedBall_mem_nhds w one_pos,
    (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * (f - fb) y ∂ρ), hcont.continuousAt,
    fun y hy ↦ hεu ?_⟩
  have hyR : y ∈ closedBall c R := by
    rw [mem_closedBall] at hy ⊢
    dsimp [R]
    linarith [dist_triangle y w c]
  have hfbε : (eLpNorm fb p ρ).toReal ≤ ε / 2 / (C + 1) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hM
  refine (dist_integral_toReal_gasKernel_sub_mul_sub_le
    (hk _) hf hfg hfb hfs hfgs hfbs hyR).trans_lt ?_
  change C * (eLpNorm fb p ρ).toReal < ε
  calc
    C * (eLpNorm fb p ρ).toReal ≤ C * (ε / 2 / (C + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hC]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem supercritical_exponent (hs : 0 ≤ s) (hsd : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p) :
    1 < p ∧ (ENNReal.conjExponent p ≠ ∞) ∧
      s * (ENNReal.conjExponent p).toReal < (finrank ℝ E : ℝ) := by
  have ha : 0 < (finrank ℝ E : ℝ) - s := sub_pos.2 hsd
  have hp1 : 1 < p := (ENNReal.one_le_ofReal.2 ((one_le_div ha).2 (by linarith))).trans_lt hp
  have : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  refine ⟨hp1, ?_, ?_⟩
  · exact ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).2 hp1).ne
  · by_cases hpt : p = ∞
    · have hq : ENNReal.conjExponent p = 1 :=
        (ENNReal.HolderConjugate.eq_top_iff_eq_one p (ENNReal.conjExponent p)).1 hpt
      simpa [hq] using hsd
    · have hpR : (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s) < p.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hpt).1 hp
      have hreal : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hpt
          ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).2 hp1).ne
      rw [hreal.conjugate_eq, ← mul_div_assoc]
      apply (div_lt_iff₀ hreal.sub_one_pos).2
      have hmul := (div_lt_iff₀ ha).1 hpR
      nlinarith

private theorem continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_nonneg
    (hs : 0 ≤ s) (hsd : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) {c : E} {r : ℝ} (hfs : support f ⊆ closedBall c r) :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) := by
  obtain ⟨hp1, hqtop, hsq⟩ := supercritical_exponent hs hsd hp
  have : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  exact continuous_integral_toReal_gasKernel_sub_mul_of_memLp
    (p := p) (q := ENNReal.conjExponent p) hsd
    (fun R ↦ (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      (memLp_toReal_gasKernel_restrict_of_nonneg hs hsq hqtop
        (isCompact_closedBall 0 R))) hf hfs

omit [ρ.IsAddHaarMeasure] [Nontrivial E] in
private theorem memLp_indicator_toReal_gasKernel_of_neg (hs : s < 0) (R : ℝ) :
    MemLp ((closedBall (0 : E) R).indicator (fun z ↦ (gasKernel s z).toReal)) ∞ ρ := by
  apply (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
  exact ContinuousOn.memLp_top_restrict_of_subset_isCompact
    (K := closedBall (0 : E) R) (s := closedBall (0 : E) R) (μ := ρ)
    (continuous_toReal_gasKernel_of_neg hs).continuousOn
    (isCompact_closedBall 0 R) measurableSet_closedBall (Subset.rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [ρ.IsAddHaarMeasure] [Nontrivial E] in
private theorem integrable_positivePart_of_finite {f : E → ℝ} (hf : MemLp f p ρ)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Integrable (fun x ↦ max (f x) 0) ρ := by
  have hOne : Integrable (fun _ : E ↦ (1 : ℝ)) (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    integrable_const _
  rw [integrable_withDensity_iff_integrable_smul₀'
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hOne
  simpa [ENNReal.toReal_ofReal'] using hOne

/-- The real potential of a compactly supported `Lᵖ` density is continuous in the supercritical
range `p > d / (d - s)`. The source measure is finite, as it is for a compactly supported finite
measure; negative values of `f` are discarded by `ENNReal.ofReal`, as in the definition of the
source measure. -/
theorem continuous_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasKernelPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  let u := fun x ↦ max (f x) 0
  have hu : MemLp u p ρ := hf.pos_part
  have huc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hfc.isCompact
    (fun x hx ↦ subset_tsupport f (fun hf0 ↦ hx (by simp [u, hf0])))
  obtain ⟨r, hr⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  have hus : support u ⊆ closedBall 0 r := (subset_tsupport _).trans hr
  have hcont : Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * u y ∂ρ) := by
    by_cases hneg : s < 0
    · have : (1 : ℝ≥0∞).HolderConjugate ∞ := inferInstance
      exact continuous_integral_toReal_gasKernel_sub_mul_of_memLp hs
        (memLp_indicator_toReal_gasKernel_of_neg hneg)
        (memLp_one_iff_integrable.2 (integrable_positivePart_of_finite hf)) hus
    · exact continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_nonneg
        (le_of_not_gt hneg) hs hp hu hus
  have heq (x : E) : gasKernelPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x =
      ∫ y, (gasKernel s (x - y)).toReal * u y ∂ρ := by
    rw [gasKernelPotential_apply, integral_withDensity_eq_integral_toReal_smul₀
      hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    simp [u, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]
  exact hcont.congr (fun x ↦ (heq x).symm)

omit [Nontrivial E] in
private theorem integrable_toReal_gasKernel_sub_withDensity_of_memLp
    (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    Integrable (fun y ↦ (gasKernel s (x - y)).toReal)
      (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  let u := fun y ↦ max (f y) 0
  have hu : MemLp u p ρ := hf.pos_part
  have huc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hfc.isCompact
    (fun y hy ↦ subset_tsupport f (fun hf0 ↦ hy (by simp [u, hf0])))
  obtain ⟨r, hr⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  have hus : support u ⊆ closedBall 0 r := (subset_tsupport _).trans hr
  rw [integrable_withDensity_iff_integrable_smul₀'
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hx : x ∈ closedBall (0 : E) (dist x 0) := mem_closedBall.2 le_rfl
  have hint : Integrable (fun y ↦ (gasKernel s (x - y)).toReal * u y) ρ := by
    by_cases hneg : s < 0
    · have : (1 : ℝ≥0∞).HolderConjugate ∞ := inferInstance
      exact integrable_toReal_gasKernel_sub_mul_of_memLp
        (memLp_indicator_toReal_gasKernel_of_neg hneg _)
        (memLp_one_iff_integrable.2 (integrable_positivePart_of_finite hf)) hus hx
    · obtain ⟨hp1, hqtop, hsq⟩ := supercritical_exponent (le_of_not_gt hneg) hs hp
      have : p.HolderConjugate (ENNReal.conjExponent p) :=
        ENNReal.HolderConjugate.conjExponent hp1.le
      exact integrable_toReal_gasKernel_sub_mul_of_memLp
        (p := p) (q := ENNReal.conjExponent p)
        ((memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
          (memLp_toReal_gasKernel_restrict_of_nonneg (le_of_not_gt hneg) hsq hqtop
            (isCompact_closedBall 0 _))) hu hus hx
  simpa [u, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm] using hint

/-- The extended-real potential of a compactly supported `Lᵖ` density is continuous in the
supercritical range `p > d / (d - s)`. It is finite everywhere and agrees with the real Bochner
potential. -/
theorem continuous_gasPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  have heq (x : E) : gasPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x =
      (gasKernelPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x : EReal) :=
    gasPotential_eq_coe_gasKernelPotential s _ x
      (integrable_toReal_gasKernel_sub_withDensity_of_memLp hs hp hf hfc x)
      (fun _ ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x))
  exact (continuous_coe_real_ereal.comp (continuous_gasKernelPotential_of_memLp hs hp hf hfc)).congr
    (fun x ↦ (heq x).symm)

end TauCeti
