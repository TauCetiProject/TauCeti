/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.Restrict.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.LocallyUniform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Square-integrable Dirac transmission

Let the potential be square-integrable on the positive half-line and let the spectral parameter
lie in the open upper half-plane. Then the primitive of the potential times the Riccati variable
converges absolutely, with a common majorant above every positive imaginary height. On the
half-plane `{Im z ≥ η}`, `η > 0`, the transmission coefficients are bounded uniformly in time
by `exp (‖q‖² / η)` (`TauCeti.norm_diracScatteringA_le_exp`), and they converge uniformly there
to the exponential of the full Riccati primitive, which obeys the same bound
(`TauCeti.norm_diracScatteringALimit_le_exp`). The limit is holomorphic in the open upper
half-plane and tends to `1` as the imaginary part of the spectral parameter tends to infinity
(`TauCeti.tendsto_diracScatteringALimit_of_tendsto_im`), or as the potential tends to `0` in
`L²(0, ∞)` (`TauCeti.tendsto_diracScatteringALimit_of_tendsto_lpNorm`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
* S. A. Denisov, *Continuous analogs of polynomials orthogonal on the unit circle and Krein
  systems*, Int. Math. Res. Surv. IMRS (2006), Art. ID 54517, Theorem 11.1 and §13: the
  corresponding convergence for Krein systems.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Interval Topology

namespace TauCeti

variable {q : ℝ → ℂ} {z : ℂ}

/-- The exponential of the full Riccati primitive `∫₀^∞ q(s) r(s, z) ds`. For a potential
square-integrable on the positive half-line and `Im z > 0`, it is the limit of the finite
transmission coefficients (`tendstoUniformlyOn_diracScatteringA`). -/
def diracScatteringALimit (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  exp (∫ s in Ioi 0, q s * diracScatteringRiccati q s z)

/-- The infinite-time transmission coefficient is the exponential of the full Riccati primitive. -/
theorem diracScatteringALimit_def (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringALimit q z = exp (∫ s in Ioi 0, q s * diracScatteringRiccati q s z) :=
  (rfl)

/-- The infinite-time transmission coefficient of the zero potential is `1`. -/
@[simp] theorem diracScatteringALimit_zero_potential (z : ℂ) : diracScatteringALimit 0 z = 1 := by
  simp [diracScatteringALimit_def]

/-- The infinite-time transmission coefficient never vanishes. -/
@[simp] theorem diracScatteringALimit_ne_zero (q : ℝ → ℂ) (z : ℂ) :
    diracScatteringALimit q z ≠ 0 :=
  exp_ne_zero _

/-- For a potential square-integrable on the positive half-line, the Riccati primitives converge
uniformly on the half-plane `Im z ≥ η` for every `η > 0`. -/
theorem tendstoUniformlyOn_intervalIntegral_mul_diracScatteringRiccati
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn
      (fun t z ↦ ∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z)
      (fun z ↦ ∫ s in Ioi 0, q s * diracScatteringRiccati q s z) atTop {z | η ≤ z.im} := by
  obtain ⟨H, hH, hmajor⟩ := exists_integrableOn_majorant_mul_diracScatteringRiccati hq hη
  refine tendstoUniformlyOn_of_dist_le
    (tendsto_integral_Ioi_zero (μ := volume) (f := H) tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht z hz
  obtain ⟨hI, hdom⟩ := hmajor z (mem_ofPred.mp hz)
  rw [dist_comm, dist_eq_norm_sub,
    ← intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi ht)),
    add_sub_cancel_left]
  refine norm_integral_le_of_norm_le (hH.mono_set (Ioi_subset_Ioi ht)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi t) measurableSet_Ioi] with s hs
  exact hdom s (Ioi_subset_Ioi ht hs)

/-- For a potential square-integrable on the positive half-line, `t ≥ 0` and `Im z ≥ η > 0`, the
real part of the Riccati primitive `∫₀ᵗ q(s) r(s, z) ds` is at most `‖q‖² / η`, where `‖q‖` is the
`L²` norm on the positive half-line. -/
theorem re_intervalIntegral_mul_diracScatteringRiccati_le_of_le_im
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η)
    (hz : η ≤ z.im) :
    (∫ s in (0 : ℝ)..t, q s * diracScatteringRiccati q s z).re ≤
      lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η := by
  have hz' := hη.trans_le hz
  refine (re_intervalIntegral_mul_diracScatteringRiccati_le
    (hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) ht hz').trans ?_
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg
    (lpNorm_mono_measure hq (Measure.restrict_mono Icc_subset_Ici_self le_rfl)) 2)
      hz'.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hη hz)

/-- **A uniform bound on the transmission coefficients.** For a potential square-integrable on the
positive half-line, `t ≥ 0` and `Im z ≥ η > 0`, `|a(t, z)| ≤ exp (‖q‖² / η)`. -/
theorem norm_diracScatteringA_le_exp (hq : MemLp q 2 (volume.restrict (Ici 0))) {t η : ℝ}
    (ht : 0 ≤ t) (hη : 0 < η) (hz : η ≤ z.im) :
    ‖diracScatteringA q t z‖ ≤ Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η) := by
  rw [diracScatteringA_eq_exp_integral_mul_riccati (hq.integrableOn_Icc_of_Ici one_le_two) ht
    (hη.le.trans hz), norm_exp]
  exact Real.exp_le_exp.2 (re_intervalIntegral_mul_diracScatteringRiccati_le_of_le_im hq ht hη hz)

/-- For a potential square-integrable on the positive half-line, the finite transmission
coefficients converge to `diracScatteringALimit q` uniformly on the half-plane `Im z ≥ η` for
every `η > 0`. -/
theorem tendstoUniformlyOn_diracScatteringA (hq : MemLp q 2 (volume.restrict (Ici 0)))
    {η : ℝ} (hη : 0 < η) :
    TendstoUniformlyOn (fun t z ↦ diracScatteringA q t z) (diracScatteringALimit q)
      atTop {z | η ≤ z.im} := by
  let C := lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η
  have hqi (t : ℝ) : IntegrableOn q (Icc 0 t) := hq.integrableOn_Icc_of_Ici one_le_two
  have hp := tendstoUniformlyOn_intervalIntegral_mul_diracScatteringRiccati hq hη
  have hbdd : BddAbove ((fun z ↦ (∫ s in Ioi 0, q s * diracScatteringRiccati q s z).re) ''
      {z | η ≤ z.im}) := by
    refine ⟨C, forall_mem_image.mpr fun z hz ↦ le_of_tendsto
      (continuous_re.continuousAt.tendsto.comp (hp.tendsto_at hz)) ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact re_intervalIntegral_mul_diracScatteringRiccati_le_of_le_im hq ht hη (mem_ofPred.mp hz)
  refine (hp.comp_cexp hbdd).congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht z hz
  exact (diracScatteringA_eq_exp_integral_mul_riccati (hqi t) ht
    (hη.le.trans (mem_ofPred.mp hz))).symm

/-- For a potential square-integrable on the positive half-line, the finite transmission
coefficients converge locally uniformly on the open upper half-plane. -/
theorem tendstoLocallyUniformlyOn_diracScatteringA (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    TendstoLocallyUniformlyOn (fun t z ↦ diracScatteringA q t z) (diracScatteringALimit q)
      atTop {z | 0 < z.im} :=
  tendstoLocallyUniformlyOn_of_forall_tendstoUniformlyOn_le_im fun _ hη ↦
    tendstoUniformlyOn_diracScatteringA hq hη

/-- For a potential square-integrable on the positive half-line, the infinite-time transmission
coefficient is holomorphic in the open upper half-plane. -/
theorem differentiableOn_diracScatteringALimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (diracScatteringALimit q) {z | 0 < z.im} := by
  refine (tendstoLocallyUniformlyOn_diracScatteringA hq).differentiableOn ?_
    (isOpen_lt continuous_const continuous_im)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (differentiable_diracScatteringA ?_).differentiableOn
  rw [uIcc_of_le ht]
  exact hq.integrableOn_Icc_of_Ici one_le_two

/-- Finite transmission coefficients converge pointwise to the infinite transmission at each
point of the open upper half-plane for a square-integrable right-half-line potential. -/
theorem tendsto_diracScatteringA (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) :
    Tendsto (fun t ↦ diracScatteringA q t z) atTop (𝓝 (diracScatteringALimit q z)) :=
  (tendstoUniformlyOn_diracScatteringA hq hz).tendsto_at (by simp)

/-- For a potential square-integrable on the positive half-line and `Im z > 0`, any limit of the
finite transmission coefficients at `z` is `diracScatteringALimit q z`. When `q` is also
integrable on the positive half-line, this identifies the first component of the limit from
`exists_tendstoUniformlyOn_diracScattering` on the open upper half-plane. -/
theorem diracScatteringALimit_eq_of_tendsto (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (hz : 0 < z.im) {w : ℂ} (h : Tendsto (fun t ↦ diracScatteringA q t z) atTop (𝓝 w)) :
    diracScatteringALimit q z = w :=
  tendsto_nhds_unique (tendsto_diracScatteringA hq hz) h

/-- For a potential square-integrable on the positive half-line and `Im z ≥ η > 0`,
`|a(∞, z)| ≤ exp (‖q‖² / η)`. -/
theorem norm_diracScatteringALimit_le_exp (hq : MemLp q 2 (volume.restrict (Ici 0))) {η : ℝ}
    (hη : 0 < η) (hz : η ≤ z.im) :
    ‖diracScatteringALimit q z‖ ≤ Real.exp (lpNorm q 2 (volume.restrict (Ici 0)) ^ 2 / η) := by
  refine le_of_tendsto (tendsto_diracScatteringA hq (hη.trans_le hz)).norm ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_diracScatteringA_le_exp hq ht hη hz

/-- The infinite scattering function at every spectral point depends only on the
almost-everywhere class of the potential on the positive half-line. -/
theorem diracScatteringALimit_congr_ae {p : ℝ → ℂ}
    (he : q =ᵐ[volume.restrict (Ici 0)] p) (z : ℂ) :
    diracScatteringALimit q z = diracScatteringALimit p z := by
  rw [diracScatteringALimit_def, diracScatteringALimit_def]
  apply congrArg Complex.exp
  apply setIntegral_congr_ae measurableSet_Ioi
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp he] with t ht htpos
  rw [ht (mem_Ici.mpr htpos.le),
    diracScatteringRiccati_congr_ae (ae_uIoc_of_ae_restrict_Ici he htpos.le) z]

/-- If the potential vanishes almost everywhere after time `T ≥ 0`, then in the closed upper
half-plane the infinite-time transmission coefficient is the transmission coefficient at
time `T`. -/
theorem diracScatteringALimit_eq_diracScatteringA_of_ae_eq_zero {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) (hz : 0 ≤ z.im)
    (h0 : ∀ᵐ s ∂volume.restrict (Ioi T), q s = 0) :
    diracScatteringALimit q z = diracScatteringA q T z := by
  have hzero : (fun s ↦ q s * diracScatteringRiccati q s z) =ᵐ[volume.restrict (Ioi T)] 0 := by
    filter_upwards [h0] with s hs
    simp [hs]
  have hIoi : IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi T) :=
    (integrable_zero _ _ _).congr hzero.symm
  have hIoc : IntervalIntegrable (fun s ↦ q s * diracScatteringRiccati q s z) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hq).mul_continuousOn
      ((continuousOn_diracScatteringRiccati_Icc hq hT hz).mono (uIcc_of_le hT).subset)
  rw [diracScatteringALimit_def, ← intervalIntegral.integral_interval_add_Ioi' hIoc hIoi,
    integral_eq_zero_of_ae hzero, add_zero,
    diracScatteringA_eq_exp_integral_mul_riccati hq hT hz]

/-- If the potential is locally integrable on the positive half-line, `Im z ≥ 0`, and the
potential times the Riccati variable is integrable on the positive half-line, then the
infinite-time transmission coefficient has norm at least one. -/
theorem one_le_norm_diracScatteringALimit (hq : LocallyIntegrableOn q (Ici 0))
    (hI : IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0)) (hz : 0 ≤ z.im) :
    1 ≤ ‖diracScatteringALimit q z‖ := by
  rw [diracScatteringALimit_def, Complex.norm_exp, Real.one_le_exp_iff]
  refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp
    (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact re_intervalIntegral_mul_diracScatteringRiccati_nonneg
    (hq.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc) ht hz

/-- For a potential square-integrable on the positive half-line, reciprocal transmission is
holomorphic on the upper half-plane. -/
theorem differentiableOn_inv_diracScatteringALimit (hq : MemLp q 2 (volume.restrict (Ici 0))) :
    DifferentiableOn ℂ (fun z ↦ (diracScatteringALimit q z)⁻¹) {z | 0 < z.im} :=
  (differentiableOn_diracScatteringALimit hq).inv fun z _ ↦ diracScatteringALimit_ne_zero q z

/-- If the potential is locally integrable on the positive half-line, `Im z ≥ 0`, and the
potential times the Riccati variable is integrable on the positive half-line, then reciprocal
transmission has norm at most one. -/
theorem norm_inv_diracScatteringALimit_le_one (hq : LocallyIntegrableOn q (Ici 0))
    (hI : IntegrableOn (fun s ↦ q s * diracScatteringRiccati q s z) (Ioi 0)) (hz : 0 ≤ z.im) :
    ‖(diracScatteringALimit q z)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (one_le_norm_diracScatteringALimit hq hI hz)

/-- For a potential square-integrable on the positive half-line, reciprocal transmission has norm
at most one on the upper half-plane. -/
theorem norm_inv_diracScatteringALimit_le_one_of_memLp (hq : MemLp q 2 (volume.restrict (Ici 0)))
    (z : ℂ) (hz : z ∈ {z : ℂ | 0 < z.im}) : ‖(diracScatteringALimit q z)⁻¹‖ ≤ 1 :=
  norm_inv_diracScatteringALimit_le_one (hq.locallyIntegrableOn one_le_two)
    (integrableOn_mul_diracScatteringRiccati hq hz) (le_of_lt hz)

/-- **Cauchy–Schwarz for the Riccati primitive.** For a potential square-integrable on the positive
half-line, `Im z > 0` and a part `s` of the positive half-line,
`‖∫_s q(u) r(u, z) du‖ ≤ ‖q‖_{L²(s)} ‖q‖_{L²(0, ∞)} / Im z`. -/
theorem norm_setIntegral_mul_diracScatteringRiccati_le
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {s : Set ℝ} (hs : s ⊆ Ici 0) (hz : 0 < z.im) :
    ‖∫ u in s, q u * diracScatteringRiccati q u z‖ ≤
      lpNorm q 2 (volume.restrict s) * (lpNorm q 2 (volume.restrict (Ici 0)) / z.im) := by
  have hle : volume.restrict s ≤ volume.restrict (Ici 0) := Measure.restrict_mono hs le_rfl
  have hr := memLp_diracScatteringRiccati hq hz
  calc ‖∫ u in s, q u * diracScatteringRiccati q u z‖
      ≤ ∫ u in s, ‖q u‖ * ‖diracScatteringRiccati q u z‖ := by
        simpa only [norm_mul] using
          norm_integral_le_integral_norm (fun u ↦ q u * diracScatteringRiccati q u z)
    _ ≤ lpNorm q 2 (volume.restrict s) *
          lpNorm (fun u ↦ diracScatteringRiccati q u z) 2 (volume.restrict s) :=
        (hq.mono_measure hle).integral_norm_mul_norm_le_lpNorm_mul_lpNorm (hr.mono_measure hle)
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((lpNorm_mono_measure hr hle).trans (lpNorm_diracScatteringRiccati_le hq hz)) lpNorm_nonneg

/-- For families of potentials `p i` and spectral parameters `z i`, eventually square-integrable on
the positive half-line and in the open upper half-plane respectively, the infinite-time
transmission coefficients tend to `1` as soon as `‖p i‖²_{L²(0, ∞)} / Im (z i) → 0`. -/
private theorem tendsto_diracScatteringALimit_of_tendsto_lpNorm_mul_div {ι : Type*} {l : Filter ι}
    {p : ι → ℝ → ℂ} {z : ι → ℂ} (hp : ∀ᶠ i in l, MemLp (p i) 2 (volume.restrict (Ici 0)))
    (hz : ∀ᶠ i in l, 0 < (z i).im)
    (h : Tendsto (fun i ↦ lpNorm (p i) 2 (volume.restrict (Ici 0)) *
      (lpNorm (p i) 2 (volume.restrict (Ici 0)) / (z i).im)) l (𝓝 0)) :
    Tendsto (fun i ↦ diracScatteringALimit (p i) (z i)) l (𝓝 1) := by
  have hP : Tendsto (fun i ↦ ∫ s in Ioi 0, p i s * diracScatteringRiccati (p i) s (z i)) l
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hp, hz] with i hpi hzi
    rw [← integral_Ici_eq_integral_Ioi]
    exact norm_setIntegral_mul_diracScatteringRiccati_le hpi subset_rfl hzi
  simpa only [Function.comp_def, exp_zero, diracScatteringALimit_def] using
    continuous_exp.continuousAt.tendsto.comp hP

/-- For a potential square-integrable on the positive half-line, the infinite-time transmission
coefficient tends to `1` along any path whose imaginary part tends to infinity. -/
theorem tendsto_diracScatteringALimit_of_tendsto_im {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ici 0))) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i ↦ (z i).im) l atTop) :
    Tendsto (fun i ↦ diracScatteringALimit q (z i)) l (𝓝 1) := by
  refine tendsto_diracScatteringALimit_of_tendsto_lpNorm_mul_div (.of_forall fun _ ↦ hq)
    (hz.eventually_gt_atTop 0) ?_
  simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hz).const_mul _

/-- For a family of potentials tending to `0` in `L²(0, ∞)`, the infinite-time transmission
coefficients tend to `1` at every point of the open upper half-plane. -/
theorem tendsto_diracScatteringALimit_of_tendsto_lpNorm {ι : Type*} {l : Filter ι}
    {p : ι → ℝ → ℂ} (hp : ∀ᶠ i in l, MemLp (p i) 2 (volume.restrict (Ici 0)))
    (h : Tendsto (fun i ↦ lpNorm (p i) 2 (volume.restrict (Ici 0))) l (𝓝 0)) (hz : 0 < z.im) :
    Tendsto (fun i ↦ diracScatteringALimit (p i) z) l (𝓝 1) :=
  tendsto_diracScatteringALimit_of_tendsto_lpNorm_mul_div hp (.of_forall fun _ ↦ hz)
    (by simpa using h.mul (h.div_const z.im))

end TauCeti
