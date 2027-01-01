/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import TauCeti.Analysis.Convolution.Convergence
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Continuity of Riesz gas potentials with `Lᵖ` densities

A compactly supported finite measure with a real density in `Lᵖ` has a continuous Riesz gas
potential when `p > d / (d - s)`. This is the supercritical range in which the kernel belongs
locally to the conjugate space `L^q`. The result includes the logarithmic kernel and allows
`p = ∞`. For negative `s`, only integrability of the density is needed, since the real kernel is
continuous and locally bounded.

For a finite conjugate exponent, continuity follows by moving the truncated kernel continuously
in `Lᵖ` and pairing it with the fixed density. At the infinite endpoint, the truncated kernel is
bounded, so continuity follows from the bounded-integrable convolution theorem. The same
truncation gives integrability at every point, so the extended-real potential defined by lower
truncation is continuous as well. This argument adapts the truncation used in
`TauCeti.continuous_cauchyTransform_of_memLp` from
`TauCeti.Analysis.Complex.Pompeiu.Pointwise`, replacing its uniform-approximation step by
continuity of the `Lᵖ` pairing.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, §1.1.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure] [Nontrivial E]
  {s : ℝ} {p q : ℝ≥0∞}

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
/-- Continuity for data supported in a disc when the conjugate exponent is finite. -/
private theorem continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_ne_top
    (hqtop : q ≠ ∞) [q.HolderConjugate p]
    (hk : ∀ R : ℝ, MemLp ((closedBall (0 : E) R).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    {f : E → ℝ} (hf : MemLp f p ρ) {c : E} {r : ℝ} (hfs : support f ⊆ closedBall c r) :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) := by
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let _ : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  set R := dist w c + 1
  let k := (closedBall (0 : E) (r + R)).indicator (fun z ↦ (gasKernel s z).toReal)
  have hkR : MemLp k q ρ := by simpa only [k] using hk (r + R)
  let T : E → C(E, E) := fun x ↦ ⟨(x - ·), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  have htrans : Continuous (fun x : E ↦ Lp.compMeasurePreserving (T x)
      (ρ.measurePreserving_sub_left x) (hkR.toLp k)) :=
    continuous_const.compMeasurePreservingLp hT
      (fun x ↦ ρ.measurePreserving_sub_left x) hqtop
  let P := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ρ q p).flip (hf.toLp f)
  have hcont : Continuous (fun x : E ↦ P (Lp.compMeasurePreserving (T x)
      (ρ.measurePreserving_sub_left x) (hkR.toLp k))) := P.continuous.comp htrans
  refine (hcont.continuousOn.congr fun x hx ↦ ?_).continuousAt
    (closedBall_mem_nhds w one_pos)
  have hxR : x ∈ closedBall c R := by
    rw [mem_closedBall] at hx ⊢
    dsimp [R]
    linarith [dist_triangle x w c]
  rw [integral_toReal_gasKernel_sub_mul_eq_truncated hfs hxR]
  simpa only [P, T, k, ContinuousLinearMap.flip_apply, Lp.toLp_compMeasurePreserving,
    Function.comp_def, ContinuousMap.coe_mk, smul_eq_mul] using
    (ContinuousLinearMap.lpPairing_mul_toLp_toLp_eq_integral
      (hkR.comp_measurePreserving (ρ.measurePreserving_sub_left x)) hf).symm

omit [Nontrivial E] in
/-- Continuity for integrable data when the truncated kernels are essentially bounded. -/
private theorem continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_eq_top
    [q.HolderConjugate p] (hqtop : q = ∞)
    (hk : ∀ R : ℝ, MemLp ((closedBall (0 : E) R).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    {f : E → ℝ} (hf : MemLp f p ρ) {c : E} {r : ℝ} (hfs : support f ⊆ closedBall c r) :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) := by
  subst q
  obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  set R := dist w c + 1
  let k := (closedBall (0 : E) (r + R)).indicator (fun z ↦ (gasKernel s z).toReal)
  have hkR : MemLp k ∞ ρ := by simpa only [k] using hk (r + R)
  let M := (eLpNormEssSup k ρ).toReal
  have hM : ∀ᵐ z ∂ρ, ‖k z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := k) (μ := ρ)] with z hz
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono ((memLp_exponent_top hkR.aestronglyMeasurable).1 hkR).ne hz
  have hcont : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ, ρ] k) :=
    continuous_convolution_of_integrable_of_ae_norm_le _ (memLp_one_iff_integrable.1 hf)
      hkR.aestronglyMeasurable hM
  refine (hcont.continuousOn.congr fun x hx ↦ ?_).continuousAt
    (closedBall_mem_nhds w one_pos)
  have hxR : x ∈ closedBall c R := by
    rw [mem_closedBall] at hx ⊢
    dsimp [R]
    linarith [dist_triangle x w c]
  rw [integral_toReal_gasKernel_sub_mul_eq_truncated hfs hxR]
  simp [convolution_def, k, mul_comm]

omit [Nontrivial E] in
/-- Continuity for data supported in a disc, given local membership of the kernel in the
conjugate space. -/
private theorem continuous_integral_toReal_gasKernel_sub_mul_of_memLp
    [q.HolderConjugate p]
    (hk : ∀ R : ℝ, MemLp ((closedBall (0 : E) R).indicator
      (fun z ↦ (gasKernel s z).toReal)) q ρ)
    {f : E → ℝ} (hf : MemLp f p ρ) {c : E} {r : ℝ} (hfs : support f ⊆ closedBall c r) :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * f y ∂ρ) := by
  by_cases hqtop : q = ∞
  · exact continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_eq_top hqtop hk hf hfs
  · exact continuous_integral_toReal_gasKernel_sub_mul_of_memLp_of_ne_top hqtop hk hf hfs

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
  have h := mem_L1_toReal_of_lintegral_ne_top
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (isFiniteMeasure_withDensity_iff.mp inferInstance)
  simpa [ENNReal.toReal_ofReal'] using memLp_one_iff_integrable.1 h

omit [Nontrivial E] in
/-- The positive part has a continuous pointwise-integrable potential, with one common
choice of support ball and conjugate kernel bounds. -/
private theorem continuous_and_integrable_integral_toReal_gasKernel_sub_mul_posPart
    (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (fun x ↦ ∫ y, (gasKernel s (x - y)).toReal * max (f y) 0 ∂ρ) ∧
      ∀ x, Integrable (fun y ↦ (gasKernel s (x - y)).toReal * max (f y) 0) ρ := by
  let u := fun x ↦ max (f x) 0
  have hu : MemLp u p ρ := hf.pos_part
  have huc : HasCompactSupport u := by
    simpa only [u, Function.comp_def] using hfc.comp_left (g := fun t ↦ max t 0) (by simp)
  obtain ⟨r, hr⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  have hus : support u ⊆ closedBall 0 r := (subset_tsupport _).trans hr
  by_cases hneg : s < 0
  · have : (1 : ℝ≥0∞).HolderConjugate ∞ := inferInstance
    have hu1 := memLp_one_iff_integrable.2 (integrable_positivePart_of_finite hf)
    refine ⟨continuous_integral_toReal_gasKernel_sub_mul_of_memLp
      (memLp_indicator_toReal_gasKernel_of_neg hneg) hu1 hus, fun x ↦ ?_⟩
    exact integrable_toReal_gasKernel_sub_mul_of_memLp
      (memLp_indicator_toReal_gasKernel_of_neg hneg _) hu1 hus (mem_closedBall.2 le_rfl)
  · obtain ⟨hp1, hqtop, hsq⟩ := supercritical_exponent (le_of_not_gt hneg) hs hp
    have : p.HolderConjugate (ENNReal.conjExponent p) :=
      ENNReal.HolderConjugate.conjExponent hp1.le
    have hk (R : ℝ) : MemLp ((closedBall (0 : E) R).indicator
        (fun z ↦ (gasKernel s z).toReal)) (ENNReal.conjExponent p) ρ :=
      (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
        (memLp_toReal_gasKernel_restrict_of_nonneg (le_of_not_gt hneg) hsq hqtop
          (isCompact_closedBall 0 R))
    refine ⟨continuous_integral_toReal_gasKernel_sub_mul_of_memLp hk hu hus, fun x ↦ ?_⟩
    exact integrable_toReal_gasKernel_sub_mul_of_memLp (hk _) hu hus (mem_closedBall.2 le_rfl)

omit [Nontrivial E] in
/-- The real potential of a compactly supported `Lᵖ` density is continuous in the supercritical
range `p > d / (d - s)`. The source measure is finite, as it is for a compactly supported finite
measure; negative values of `f` are discarded by `ENNReal.ofReal`, as in the definition of the
source measure. -/
theorem continuous_gasKernelPotential_of_memLp (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Continuous (gasKernelPotential s (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  have hcont := (continuous_and_integrable_integral_toReal_gasKernel_sub_mul_posPart
    hs hp hf hfc).1
  have heq (x : E) : gasKernelPotential s (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) x =
      ∫ y, (gasKernel s (x - y)).toReal * max (f y) 0 ∂ρ := by
    rw [gasKernelPotential_apply,
      TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hf.aemeasurable]
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  exact hcont.congr (fun x ↦ (heq x).symm)

omit [Nontrivial E] in
private theorem integrable_toReal_gasKernel_sub_withDensity_of_memLp
    (hs : s < (finrank ℝ E : ℝ))
    (hp : ENNReal.ofReal ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - s)) < p)
    {f : E → ℝ} (hf : MemLp f p ρ) (hfc : HasCompactSupport f)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] (x : E) :
    Integrable (fun y ↦ (gasKernel s (x - y)).toReal)
      (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  rw [integrable_withDensity_iff_integrable_smul₀'
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint := (continuous_and_integrable_integral_toReal_gasKernel_sub_mul_posPart
    hs hp hf hfc).2 x
  simpa [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm] using hint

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
