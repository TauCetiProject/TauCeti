/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Rescale
public import TauCeti.Geometry.RicciFlow.ParabolicRescale
import Mathlib.Analysis.Real.Sqrt

/-!
# Parabolic noncollapse

Noncollapse tests the volume of a ball at its terminal time against curvature bounds on the
corresponding backward parabolic cylinder. A cylinder is tested when its time interval lies
in the given flow domain. Restricting the domain or scale and decreasing the noncollapse
constant preserve the estimate. Under parabolic rescaling by a positive metric factor `c²`,
the domain undergoes affine
time transport and the noncollapse scale is multiplied by `c`.
A positive lower bound for the terminal curvature norm bounds the radius of the test.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

/-- The terminal time belongs to the backward parabolic time interval of nonzero radius. -/
theorem mem_parabolicTime_Ioc {t r : ℝ} (hr : r ≠ 0) : t ∈ Ioc (t - r ^ 2) t :=
  right_mem_Ioc.mpr (sub_lt_self _ (sq_pos_of_ne_zero hr))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)}

section Curvature

variable [T2Space M]

/-- The full curvature norm is at most `r⁻²` on the terminal metric ball of radius `r`
throughout the preceding time interval of length `r²`. -/
def ParabolicCurvatureBound (g : ℝ → ContMDiffRiemannianMetric I ∞ E
    (fun y : M ↦ TangentSpace I y)) (t : ℝ) (x : M) (r : ℝ) : Prop :=
  ∀ s ∈ Ioc (t - r ^ 2) t, ∀ y : M,
    riemannianEDist I (toWithMetric (g t) y) (toWithMetric (g t) x) < ENNReal.ofReal r →
      (g s).riemannCurvatureNorm y ≤ r⁻¹ ^ 2

/-- The curvature condition tests the full curvature norm on every point of the cylinder. -/
theorem parabolicCurvatureBound_iff (t : ℝ) (x : M) (r : ℝ) :
    ParabolicCurvatureBound g t x r ↔
      ∀ s ∈ Ioc (t - r ^ 2) t, ∀ y : M,
        riemannianEDist I (toWithMetric (g t) y) (toWithMetric (g t) x) < ENNReal.ofReal r →
          (g s).riemannCurvatureNorm y ≤ r⁻¹ ^ 2 :=
  Iff.rfl

/-- If the terminal curvature norm is at least `K / a` for positive `K` and `a`,
the radius of a curvature-tested cylinder is at most `√(a / K)`. -/
theorem ParabolicCurvatureBound.radius_le_sqrt_div {t r a K : ℝ} {x : M}
    (h : ParabolicCurvatureBound g t x r) (ha : 0 < a) (hK : 0 < K)
    (hcurv : a⁻¹ * K ≤ (g t).riemannCurvatureNorm x) : r ≤ Real.sqrt (a / K) := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (Real.sqrt_nonneg _)
  have hself : riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) x) <
      ENNReal.ofReal r := by
    rw [riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have htest : a⁻¹ * K ≤ r⁻¹ ^ 2 := hcurv.trans
    (h t ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl⟩ x hself)
  apply (Real.le_sqrt' hr).2
  apply (le_div_iff₀ hK).2
  field_simp at htest
  nlinarith only [htest]

/-- The curvature test depends only on the metrics at the test times and at the terminal
time, which fixes the ball. -/
theorem ParabolicCurvatureBound.congr {t r : ℝ} {x : M}
    {g' : ℝ → ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)}
    (hg : ParabolicCurvatureBound g t x r) (ht : g t = g' t)
    (h : EqOn g g' (Ioc (t - r ^ 2) t)) :
    ParabolicCurvatureBound g' t x r := by
  intro s hs y hy
  have hy' :
      riemannianEDist I (toWithMetric (g t) y) (toWithMetric (g t) x) < ENNReal.ofReal r :=
    ht.symm ▸ hy
  rw [← h hs]
  exact hg s hs y hy'

/-- The affine time map sends the scaled backward interval onto the original one. -/
private theorem parabolicTime_image_Ioc {c : ℝ} (hc : c ≠ 0) (b t r : ℝ) :
    (fun s : ℝ ↦ b + s / c ^ 2) '' Ioc (t - (c * r) ^ 2) t =
      Ioc (b + t / c ^ 2 - r ^ 2) (b + t / c ^ 2) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let e := (OrderIso.divRight₀ (c ^ 2) hc2).trans (OrderIso.addLeft b)
  have htime : b + (t - (c * r) ^ 2) / c ^ 2 = b + t / c ^ 2 - r ^ 2 := by
    rw [mul_pow, sub_div, mul_div_cancel_left₀ _ hc2.ne']
    ring
  have he (s : ℝ) : e s = b + s / c ^ 2 := by
    simp only [e, OrderIso.trans_apply, OrderIso.divRight₀_apply, OrderIso.addLeft_apply]
  exact (e.image_Ioc _ _).trans (congrArg₂ Ioc ((he _).trans htime) (he _))

/-- The parabolic curvature condition is unchanged under dilation of space and affine
transport of time. -/
theorem parabolicCurvatureBound_rescale_const_sq_iff {c : ℝ} (hc : 0 < c)
    (b t : ℝ) (x : M) (r : ℝ) :
    ParabolicCurvatureBound
        (fun s ↦ (g (b + s / c ^ 2)).rescale (fun _ ↦ c ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_pos hc)) t x (c * r) ↔
      ParabolicCurvatureBound g (b + t / c ^ 2) x r := by
  have hc2 := sq_pos_of_pos hc
  have hball (y : M) :
      ENNReal.ofReal c *
          riemannianEDist I (toWithMetric (g (b + t / c ^ 2)) y)
            (toWithMetric (g (b + t / c ^ 2)) x) < ENNReal.ofReal (c * r) ↔
        riemannianEDist I (toWithMetric (g (b + t / c ^ 2)) y)
          (toWithMetric (g (b + t / c ^ 2)) x) < ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul hc.le, ENNReal.mul_lt_mul_iff_right
      (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  have hnorm (a : ℝ) : (c ^ 2)⁻¹ * a ≤ (c * r)⁻¹ ^ 2 ↔ a ≤ r⁻¹ ^ 2 := by
    rw [mul_inv, mul_pow, ← inv_pow, mul_le_mul_iff_right₀ (sq_pos_of_pos (inv_pos.mpr hc))]
  simp only [ParabolicCurvatureBound,
    ContMDiffRiemannianMetric.riemannianEDist_rescale_const_sq _ hc,
    ContMDiffRiemannianMetric.riemannCurvatureNorm_rescale_const _ hc2, hball, hnorm]
  rw [← parabolicTime_image_Ioc hc.ne' b t r]
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    exact h s hs
  · intro h s hs
    exact h _ (mem_image_of_mem _ hs)

end Curvature

variable [T3Space M] [LindelofSpace M]

/-- At scales up to `R`, each ball with a curvature-controlled backward cylinder in `J`
has volume at least `κ r^dim`, where `dim` is `Module.finrank ℝ E`. Use `R = ∞` for
all-scale noncollapse. -/
def IsKappaNoncollapsedOn (g : ℝ → ContMDiffRiemannianMetric I ∞ E
    (fun y : M ↦ TangentSpace I y)) (J : Set ℝ) (κ R : ℝ≥0∞) : Prop :=
  ∀ (t : ℝ) (x : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ R →
    Ioc (t - r ^ 2) t ⊆ J → ParabolicCurvatureBound g t x r →
    letI : EMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I _
    κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolume I _ (Metric.eball (toWithMetric (g t) x) (ENNReal.ofReal r))

/-- Noncollapse is equivalent to the intrinsic volume estimate on each tested cylinder. -/
theorem isKappaNoncollapsedOn_iff (J : Set ℝ) (κ R : ℝ≥0∞) :
    IsKappaNoncollapsedOn g J κ R ↔
      ∀ (t : ℝ) (x : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ R →
        Ioc (t - r ^ 2) t ⊆ J → ParabolicCurvatureBound g t x r →
        letI : EMetricSpace (WithMetric (g t)) := .ofRiemannianMetric I _
        κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolume I _ (Metric.eball (toWithMetric (g t) x) (ENNReal.ofReal r)) :=
  Iff.rfl

/-- Narrowing the time domain preserves noncollapse at the original scale. -/
theorem IsKappaNoncollapsedOn.mono_domain {J K : Set ℝ} {κ R : ℝ≥0∞}
    (hg : IsKappaNoncollapsedOn g J κ R) (hK : K ⊆ J) :
    IsKappaNoncollapsedOn g K κ R :=
  fun t x r hr hR ht hcurv ↦ hg t x r hr hR (ht.trans hK) hcurv

/-- Noncollapse at a given scale implies noncollapse at every smaller scale. -/
theorem IsKappaNoncollapsedOn.mono_scale {J : Set ℝ} {κ R S : ℝ≥0∞}
    (hg : IsKappaNoncollapsedOn g J κ R) (hS : S ≤ R) :
    IsKappaNoncollapsedOn g J κ S :=
  fun t x r hr hS' ht hcurv ↦ hg t x r hr (hS'.trans hS) ht hcurv

/-- Decreasing the noncollapse constant preserves the estimate on the same domain and scale. -/
theorem IsKappaNoncollapsedOn.mono_kappa {J : Set ℝ} {κ κ' R : ℝ≥0∞}
    (hg : IsKappaNoncollapsedOn g J κ R) (hκ : κ' ≤ κ) :
    IsKappaNoncollapsedOn g J κ' R :=
  fun t x r hr hR ht hcurv ↦ (mul_le_mul_left hκ _).trans (hg t x r hr hR ht hcurv)

/-- Replacing the metric family by one agreeing on the stated time domain preserves
noncollapse on that domain. -/
theorem IsKappaNoncollapsedOn.congr {J : Set ℝ} {κ R : ℝ≥0∞}
    {g' : ℝ → ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)}
    (hg : IsKappaNoncollapsedOn g J κ R) (h : EqOn g g' J) :
    IsKappaNoncollapsedOn g' J κ R := by
  intro t x r hr hR ht hcurv
  have hterminal : t ∈ J := ht (mem_parabolicTime_Ioc hr.ne')
  -- The terminal metric indexes WithMetric and its manifold instance.
  -- The predicate supplies a motive for transport across the metric equality.
  let VolumeBound (k : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) : Prop :=
    letI : EMetricSpace (WithMetric k) := .ofRiemannianMetric I _
    κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolume I _ (Metric.eball (toWithMetric k x) (ENNReal.ofReal r))
  have hcurv' : ParabolicCurvatureBound g t x r :=
    hcurv.congr (h hterminal).symm fun _ hs ↦ (h (ht hs)).symm
  exact (congrArg VolumeBound (h hterminal)).mp (hg t x r hr hR ht hcurv')

/-- Positive parabolic rescaling preserves the noncollapse constant and dilates its scale. -/
theorem IsKappaNoncollapsedOn.rescale_const_sq {J : Set ℝ} {κ R : ℝ≥0∞}
    (hg : IsKappaNoncollapsedOn g J κ R) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    IsKappaNoncollapsedOn
      (fun s ↦ (g (b + s / c ^ 2)).rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos hc))
      ((fun s : ℝ ↦ b + s / c ^ 2) ⁻¹' J) κ (ENNReal.ofReal c * R) := by
  intro t x ρ hρ hR ht hcurv
  let r := ρ / c
  have hr : 0 < r := div_pos hρ hc
  have hρr : c * r = ρ := mul_div_cancel₀ _ hc.ne'
  have hcen : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hR' : ENNReal.ofReal r ≤ R := by
    refine (ENNReal.mul_le_mul_iff_right hcen ENNReal.ofReal_ne_top).1 ?_
    rwa [← ENNReal.ofReal_mul hc.le, hρr]
  have ht' : Ioc (b + t / c ^ 2 - r ^ 2) (b + t / c ^ 2) ⊆ J := by
    rw [← parabolicTime_image_Ioc hc.ne' b t r, image_subset_iff, hρr]
    exact ht
  have hcurv' := (parabolicCurvatureBound_rescale_const_sq_iff (g := g) hc b t x r).1
    (by simpa only [hρr] using hcurv)
  have hvol := hg (b + t / c ^ 2) x r hr hR' ht' hcurv'
  rw [ContMDiffRiemannianMetric.riemannianVolume_eball_rescale_const_sq _ hc,
    ← ENNReal.ofReal_div_of_pos hc]
  have hpower : ENNReal.ofReal (c ^ Module.finrank ℝ E) *
      ENNReal.ofReal r ^ Module.finrank ℝ E = ENNReal.ofReal ρ ^ Module.finrank ℝ E := by
    rw [ENNReal.ofReal_pow hc.le, ← mul_pow, ← ENNReal.ofReal_mul hc.le, hρr]
  calc
    _ = ENNReal.ofReal (c ^ Module.finrank ℝ E) *
        (κ * ENNReal.ofReal r ^ Module.finrank ℝ E) := by
      rw [mul_left_comm (ENNReal.ofReal (c ^ Module.finrank ℝ E)) κ, hpower]
    _ ≤ _ := mul_le_mul_right hvol _

/-- Parabolic rescaling about the terminal time preserves the noncollapse constant on the
rescaled past time interval and multiplies the scale bound by the spatial factor `√Q`. -/
theorem IsKappaNoncollapsedOn.parabolicRescale {κ R : ℝ≥0∞} {b : ℝ}
    (hg : IsKappaNoncollapsedOn g (Iic b) κ R) {Q : ℝ} (hQ : 0 < Q) :
    IsKappaNoncollapsedOn (TauCeti.Manifold.parabolicRescale g b hQ) (Iic 0) κ
      (ENNReal.ofReal (Real.sqrt Q) * R) := by
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, Q = c ^ 2 :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQ, (Real.sq_sqrt hQ.le).symm⟩
  have hJ : Iic (0 : ℝ) ⊆ (fun s : ℝ ↦ b + s / c ^ 2) ⁻¹' Iic b :=
    fun s hs ↦ add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg c))
  rw [funext (parabolicRescale_def (g := g) b hQ), Real.sqrt_sq hc.le]
  exact (hg.rescale_const_sq hc b).mono_domain hJ

/-- Parabolic rescaling preserves the all-scale noncollapse constant on the rescaled past. -/
theorem IsKappaNoncollapsedOn.parabolicRescale_top {κ : ℝ≥0∞} {b : ℝ}
    (hg : IsKappaNoncollapsedOn g (Iic b) κ ⊤) {Q : ℝ} (hQ : 0 < Q) :
    IsKappaNoncollapsedOn (TauCeti.Manifold.parabolicRescale g b hQ) (Iic 0) κ ⊤ := by
  simpa only [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hQ))]
    using hg.parabolicRescale hQ

/-- An all-scale noncollapsed family on `Iic b` can be rescaled around a nonflat point at
time `b` to give full curvature norm one at time zero. The rescaled family has the same
noncollapse constant on `Iic 0`. -/
theorem IsKappaNoncollapsedOn.exists_rescale_const_sq_riemannCurvatureNorm_eq_one
    {κ : ℝ≥0∞} {b : ℝ} (hg : IsKappaNoncollapsedOn g (Iic b) κ ∞)
    (x : M) (hx : (g b).riemannCurvatureNorm x ≠ 0) :
    ∃ (c : ℝ) (hc : 0 < c),
      IsKappaNoncollapsedOn
        (fun s ↦ (g (b + s / c ^ 2)).rescale (fun _ ↦ c ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_pos hc)) (Iic 0) κ ∞ ∧
        ((g b).rescale (fun _ ↦ c ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_pos hc)).riemannCurvatureNorm x = 1 := by
  have hpos := lt_of_le_of_ne ((g b).riemannCurvatureNorm_nonneg x) hx.symm
  let c := Real.sqrt ((g b).riemannCurvatureNorm x)
  have hc := Real.sqrt_pos.2 hpos
  have hc2 : c ^ 2 = (g b).riemannCurvatureNorm x := Real.sq_sqrt hpos.le
  refine ⟨c, hc, ?_, ?_⟩
  · simpa only [funext (parabolicRescale_def (g := g) b (sq_pos_of_pos hc))] using
      hg.parabolicRescale_top (sq_pos_of_pos hc)
  · rw [(g b).riemannCurvatureNorm_rescale_const (sq_pos_of_pos hc), hc2, inv_mul_cancel₀ hx]

end TauCeti.Manifold
