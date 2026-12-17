/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Averaging.Continuous
public import TauCeti.Analysis.Fourier.Torus.Projection
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Periodic averaging with compact windows

Compactly supported continuous windows average arbitrary integrable torus inputs to their
Haar mean multiplied by the integral of the window. A bound uniform in the dilation follows by
covering the window support with unit lattice cells. This bound permits approximation in the
torus integral norm, without a bounded or continuous representative of the periodic input.
Applying the scalar result to powers of norms gives the corresponding Bochner `Lᵖ` limit used
in Fourier multiplier transference.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

private theorem lintegral_scaled_window_mul_comp_proj_le
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    (B M : ℝ≥0) (hk : ∀ x, ‖k x‖ ≤ B)
    (hs : ∀ x, (∃ i, (M : ℝ) < |x i|) → k x = 0)
    (H : UnitAddTorus d → ℝ≥0∞) {R : ℝ} (hRp : 0 < R)
    (N : ℕ) (hN : R * (M : ℝ) < N) :
    ∫⁻ y, ‖k (R⁻¹ • y)‖ₑ * H (proj y) ≤
      (B : ℝ≥0∞) * (2 * N : ℝ≥0∞) ^ Fintype.card d * ∫⁻ t, H t := by
  let box := {v : EuclideanSpace ℝ d | ∀ i, v i ∈ Ioc (-(N : ℝ)) N}
  calc
    _ ≤ ∫⁻ y, box.indicator (fun y ↦ (B : ℝ≥0∞) * H (proj y)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ box
      · rw [indicator_of_mem hy]
        exact mul_le_mul_left (by simpa only [← ofReal_norm] using
          ENNReal.ofReal_le_coe.mpr (hk (R⁻¹ • y))) _
      · have hz : k (R⁻¹ • y) = 0 := by
          apply hs
          simp only [box, mem_ofPred_eq, not_forall, mem_Ioc, not_and_or, not_lt, not_le] at hy
          obtain ⟨i, hi⟩ := hy
          refine ⟨i, ?_⟩
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hRp)]
          rw [lt_inv_mul_iff₀ hRp]
          exact hN.trans_le (hi.elim (fun h ↦ le_abs.mpr (Or.inr (by linarith)))
            (fun h ↦ (le_abs_self _).trans' h.le))
        simp [hz, indicator_of_notMem hy]
    _ = (B : ℝ≥0∞) * ∫⁻ y in box, H (proj y) := by
      rw [lintegral_indicator (PiLp.measurableSet_setOf_forall_mem fun _ ↦ measurableSet_Ioc),
        lintegral_const_mul']
      exact ENNReal.coe_ne_top
    _ ≤ _ := by
      rw [mul_assoc]
      have hlen : ((N : ℤ) - -(N : ℤ)).toNat = 2 * N := by omega
      simpa only [hlen, Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_natCast] using
        mul_le_mul_right (setLIntegral_box_comp_proj_le H (-(N : ℤ)) N) (B : ℝ≥0∞)

/-- A bounded window supported in a fixed box gives a uniform integral bound for rapidly
oscillating nonnegative periodic functions. No measurability of the periodic function is needed
for this lower-integral estimate. -/
theorem lintegral_window_mul_comp_proj_smul_le
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    (B M : ℝ≥0) (hk : ∀ x, ‖k x‖ ≤ B)
    (hs : ∀ x, (∃ i, (M : ℝ) < |x i|) → k x = 0)
    (H : UnitAddTorus d → ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x, ‖k x‖ₑ * H (proj (R • x)) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (2 * ((M : ℝ) + 2)) ^ Fintype.card d * ∫⁻ t, H t := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let N := ⌈R * (M : ℝ)⌉₊ + 1
  have hN : R * (M : ℝ) < N := by
    dsimp [N]
    push_cast
    linarith [Nat.le_ceil (R * (M : ℝ))]
  have hN' : (N : ℝ) ≤ R * ((M : ℝ) + 2) := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ R * (M : ℝ))
    dsimp [N]
    push_cast
    nlinarith
  let F : EuclideanSpace ℝ d → ℝ≥0∞ :=
    fun y ↦ ‖k (R⁻¹ • y)‖ₑ * H (proj y)
  have hF := lintegral_scaled_window_mul_comp_proj_le B M hk hs H hRp N hN
  have hscale : (∫⁻ x, ‖k x‖ₑ * H (proj (R • x))) =
      ENNReal.ofReal (R⁻¹ ^ Fintype.card d) * ∫⁻ y, F y := by
    have heq : (fun x ↦ F (R • x)) = fun x ↦ ‖k x‖ₑ * H (proj (R • x)) := by
      ext x
      simp only [F, inv_smul_smul₀ hRp.ne']
    rw [← heq, Measure.lintegral_comp_smul volume F hRp.ne', finrank_euclideanSpace,
      abs_of_pos (inv_pos.mpr (pow_pos hRp _)), inv_pow]
  have hpow : ENNReal.ofReal (R⁻¹ ^ Fintype.card d) * (2 * N : ℝ≥0∞) ^ Fintype.card d ≤
      ENNReal.ofReal (2 * ((M : ℝ) + 2)) ^ Fintype.card d := by
    rw [ENNReal.ofReal_pow (by positivity), ← mul_pow]
    apply pow_le_pow_left
    have heq : (2 * N : ℝ≥0∞) = ENNReal.ofReal (2 * (N : ℝ)) := by simp
    rw [heq, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hRp]
    nlinarith
  rw [hscale]
  calc
    _ ≤ ENNReal.ofReal (R⁻¹ ^ Fintype.card d) *
        ((B : ℝ≥0∞) * (2 * N : ℝ≥0∞) ^ Fintype.card d * ∫⁻ t, H t) :=
      mul_le_mul_right hF _
    _ = (B * (ENNReal.ofReal (R⁻¹ ^ Fintype.card d) *
        (2 * N : ℝ≥0∞) ^ Fintype.card d)) * ∫⁻ t, H t := by ring
    _ ≤ _ := by gcongr

private theorem integrable_window_mul_and_integral_norm_le
    {k : EuclideanSpace ℝ d → ℝ} (hk : Continuous k) (B M : ℝ≥0)
    (hb : ∀ x, ‖k x‖ ≤ B)
    (hs : ∀ x, (∃ i, (M : ℝ) < |x i|) → k x = 0)
    {g : UnitAddTorus d → ℝ} (hg : Integrable g) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x ↦ k x * g (proj (R • x))) ∧
      (∫ x, ‖k x * g (proj (R • x))‖) ≤
        (B : ℝ) * (2 * ((M : ℝ) + 2)) ^ Fintype.card d * ∫ z, ‖g z‖ := by
  have hRp : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  have hq := (quasiMeasurePreserving_proj (d := d)).comp
    (Measure.quasiMeasurePreserving_smul volume hRp)
  have hm : AEStronglyMeasurable (fun x ↦ k x * g (proj (R • x))) volume :=
    hk.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  have he := lintegral_window_mul_comp_proj_smul_le B M hb hs (fun z ↦ ‖g z‖ₑ) hR
  simp only [← eNorm_mul] at he
  have hright : (B : ℝ≥0∞) * ENNReal.ofReal (2 * ((M : ℝ) + 2)) ^ Fintype.card d *
      (∫⁻ t, ‖g t‖ₑ) < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (by finiteness)) hg.hasFiniteIntegral
  have hfin : HasFiniteIntegral (fun x ↦ k x * g (proj (R • x))) := he.trans_lt hright
  refine ⟨⟨hm, hfin⟩, ?_⟩
  have ht := ENNReal.toReal_mono hright.ne he
  rw [integral_norm_eq_lintegral_eNorm hm,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht

omit [Fintype d] in
private theorem exists_window_bounds [Finite d] {k : EuclideanSpace ℝ d → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k) :
    ∃ B M : ℝ≥0, (∀ x, ‖k x‖ ≤ B) ∧
      ∀ x, (∃ i, (M : ℝ) < |x i|) → k x = 0 := by
  let := Fintype.ofFinite d
  obtain ⟨B, hB, hb⟩ := (hc.isCompact_range hk).isBounded.exists_pos_norm_le
  obtain ⟨M, hM, hm⟩ := hc.exists_pos_eq_zero_of_lt_abs_apply
  refine ⟨⟨B, hB.le⟩, ⟨M, hM.le⟩, fun x ↦ hb _ ⟨x, rfl⟩, ?_⟩
  exact hm

/-- A uniform integral bound for multiplying periodic functions by a real window extends
continuous periodic averaging to all integrable periodic inputs. -/
theorem tendsto_integral_window_mul_comp_proj_smul_of_bound
    {k : EuclideanSpace ℝ d → ℝ} {K : ℝ≥0}
    (hK : ∀ {g : UnitAddTorus d → ℝ}, Integrable g → ∀ {R : ℝ}, 1 ≤ R →
      Integrable (fun x ↦ k x * g (proj (R • x))) ∧
        (∫ x, ‖k x * g (proj (R • x))‖) ≤ K * ∫ z, ‖g z‖)
    {g : UnitAddTorus d → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (proj (R • x))) atTop
      (𝓝 ((∫ z, g z) * ∫ x, k x)) := by
  have hi : Integrable k volume := by
    simpa only [mul_one] using (hK (integrable_const (1 : ℝ)) (R := 1) le_rfl).1
  let J := ∫ x, ‖k x‖
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ norm_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := ε / (3 * ((K : ℝ) + J + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, -, hga, ha, hai⟩ := hg.exists_hasCompactSupport_integral_sub_le hδ
  have hlim := tendsto_integral_periodic_mul hi (⟨a, ha⟩ : C(UnitAddTorus d, ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp hlim (ε / 3)
    (by positivity)] with R hR hmid
  have hdiff : (∫ x, k x * g (proj (R • x))) - (∫ x, k x * a (proj (R • x))) =
      ∫ x, k x * (g - a) (proj (R • x)) := by
    rw [← integral_sub (hK hg hR).1 (hK hai hR).1]
    congr 1
    ext x
    simp only [Pi.sub_apply, mul_sub]
  have he : ‖(∫ x, k x * g (proj (R • x))) - (∫ x, k x * a (proj (R • x)))‖ ≤ K * δ := by
    rw [hdiff]
    exact (norm_integral_le_integral_norm _).trans
      ((hK (hg.sub hai) hR).2.trans (mul_le_mul_of_nonneg_left hga K.val_nonneg))
  have hm : ‖(∫ z, a z) * (∫ x, k x) - (∫ z, g z) * (∫ x, k x)‖ ≤ δ * J := by
    rw [← sub_mul, norm_mul, norm_sub_rev, ← integral_sub hg hai]
    exact mul_le_mul ((norm_integral_le_integral_norm _).trans hga)
      (norm_integral_le_integral_norm _) (norm_nonneg _) hδ.le
  have ht := dist_triangle4
    (∫ x, k x * g (proj (R • x))) (∫ x, k x * a (proj (R • x)))
    ((∫ z, a z) * ∫ x, k x) ((∫ z, g z) * ∫ x, k x)
  rw [← dist_eq_norm] at he hm
  have hmid' : dist (∫ x, k x * a (proj (R • x))) ((∫ z, a z) * ∫ x, k x) < ε / 3 := by
    simpa only [ContinuousMap.coe_mk, proj_eq_coe, mul_comm] using hmid
  have hδε : δ * (3 * ((K : ℝ) + J + 1)) = ε := by dsimp [δ]; field_simp
  have hsmall : (K : ℝ) * δ + δ * J < ε / 3 := by
    nlinarith only [hδε, hδ]
  exact ht.trans_lt (by linarith only [he, hm, hmid', hsmall, hε])

/-- A compactly supported continuous real window averages every integrable periodic function
to its Haar mean multiplied by the window integral as the dilation tends to infinity. -/
theorem tendsto_integral_window_mul_comp_proj_smul_of_hasCompactSupport
    {k : EuclideanSpace ℝ d → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    {g : UnitAddTorus d → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (proj (R • x))) atTop
      (𝓝 ((∫ z, g z) * ∫ x, k x)) := by
  obtain ⟨B, M, hb, hs⟩ := exists_window_bounds hk hc
  exact tendsto_integral_window_mul_comp_proj_smul_of_bound
    (K := B * (2 * (M + 2)) ^ Fintype.card d)
    (fun {u} hu {R} hR ↦ by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_ofNat] using
        integrable_window_mul_and_integral_norm_le hk B M hb hs hu hR) hg

/-- For a finite positive exponent, a compact continuous window makes the lift of any Bochner
`Lᵖ` torus function belong to Euclidean `Lᵖ`, after any nonzero real dilation. -/
theorem memLp_window_smul_comp_proj_of_hasCompactSupport
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : Continuous w) (hc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) {R : ℝ} (hR : R ≠ 0) :
    MemLp (fun x ↦ w x • f (proj (R • x))) p volume := by
  have hq := (quasiMeasurePreserving_proj (d := d)).comp
    (Measure.quasiMeasurePreserving_smul volume hR)
  have hm : AEStronglyMeasurable (fun x ↦ w x • f (proj (R • x))) volume :=
    hw.aestronglyMeasurable.smul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  let k : EuclideanSpace ℝ d → ℝ := fun x ↦ ‖w (R⁻¹ • x)‖ ^ p.toReal
  have hk : Continuous k := by fun_prop
  have hkc : HasCompactSupport k :=
    (hc.comp_smul (inv_ne_zero hR)).norm.rpow_const (ENNReal.toReal_pos hp0 hp).ne'
  obtain ⟨B, M, hb, hs⟩ := exists_window_bounds hk hkc
  have hi := (integrable_window_mul_and_integral_norm_le hk B M hb hs
    (hf.integrable_norm_rpow hp0 hp) (R := 1) le_rfl).1.comp_smul hR
  apply (integrable_norm_rpow_iff hm hp0 hp).mp
  exact hi.congr (.of_forall fun x ↦ by
    simp only [k, one_smul, inv_smul_smul₀ hR, norm_smul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

/-- A compactly supported continuous window times a rapidly oscillating Bochner `Lᵖ` input
has asymptotic norm equal to the product of the window norm and the torus norm. The exponent
may be any finite positive value, and the fibre need not be complete. -/
theorem tendsto_lpNorm_window_smul_comp_proj_of_hasCompactSupport
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : Continuous w) (hc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm (fun x ↦ w x • f (proj (R • x))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have hpc : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hkc : HasCompactSupport (fun x ↦ ‖w x‖ ^ p.toReal) := hc.norm.rpow_const hpc
  have hlim := tendsto_integral_window_mul_comp_proj_smul_of_hasCompactSupport
    (by fun_prop : Continuous (fun x ↦ ‖w x‖ ^ p.toReal)) hkc
    (hf.integrable_norm_rpow hp0 hp)
  apply tendsto_lpNorm_smul_comp_of_tendsto_integral hp0 hp hw.aestronglyMeasurable
    hf.aestronglyMeasurable _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (memLp_window_smul_comp_proj_of_hasCompactSupport hp0 hp hw hc hf
    (zero_lt_one.trans_le hR).ne').aestronglyMeasurable

/-- The normalized periodic averaging limit for arbitrary Bochner `Lᵖ` torus inputs and
compactly supported continuous windows. The dilation parameter tends to zero through positive
reals, so the spatial window expands. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_of_hasCompactSupport
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : Continuous w) (hc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (proj x)) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have hav := tendsto_lpNorm_window_smul_comp_proj_of_hasCompactSupport hp0 hp hw hc hf
  simp only [proj_eq_coe] at hav ⊢
  exact tendsto_rpow_mul_lpNorm_window_smul_of_tendsto hav

end TauCeti.UnitAddTorus
