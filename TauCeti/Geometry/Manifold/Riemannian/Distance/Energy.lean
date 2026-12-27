/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Riemannian.EDistComparison
import TauCeti.Geometry.Manifold.Riemannian.Distance.Length
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Distance controlled by curve energy

The distance between the endpoints of a `C¹` curve is at most the square root of twice its
energy times the length of the parameter interval. This combines the distance–length comparison
with the Cauchy–Schwarz bound for length and energy, and applies on every compact interval
contained in the curve's smoothness domain, and to piecewise `C¹` curves. A continuous curve on
a closed interval which is `C¹` only in its interior also has a square-root modulus controlled by
its total kinetic energy.
For a weight `w` positive almost everywhere, if the weighted squared speed and `w⁻¹`
are interval integrable, the squared distance is bounded by the product of their integrals.

## Main results

* `TauCeti.IsRiemannianManifold.edist_le_ofReal_sqrt_two_mul_energy`: the endpoint
  distance is bounded by `√(2 * (b - a) * energy I γ a b)` when `a ≤ b`.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.dist_le_sqrt_two_mul_energy`: the distance bound for a
  piecewise `C¹` curve on `[a, b]`.
* `TauCeti.IsRiemannianManifold.holderOnWith_of_two_mul_energy_le`: a
  square-root modulus on the closed interval for curves continuous there and `C¹` in its interior.
* `edist_toReal_sq_le_integral_mul_sq_norm_curveVelocity_mul_integral_inv`: for a weight
  positive almost everywhere, if `w * ‖γ'‖²` and `w⁻¹` are interval integrable, then the squared
  real distance is at most `(∫ w * ‖γ'‖²) * (∫ w⁻¹)`.
* `TauCeti.Manifold.energy_eq_of_norm_curveVelocity_eq_one`: a unit-speed curve has energy
  equal to half the parameter interval length.
* `TauCeti.IsRiemannianManifold.dist_le_of_norm_curveVelocity_eq_one`: its endpoint distance
  is at most the parameter interval length.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §12.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter MeasureTheory Set
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A unit-speed curve has energy equal to half the parameter interval length. -/
theorem energy_eq_of_norm_curveVelocity_eq_one {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = 1) : energy I γ a b = (b - a) / 2 := by
  have hnorm : EqOn (fun t ↦ ‖curveVelocity I γ t‖ ^ 2) (fun _ ↦ (1 : ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    simp [hspeed t ht]
  rw [energy_def, intervalIntegral.integral_congr hnorm]
  simp [intervalIntegral.integral_const]

end TauCeti.Manifold

namespace TauCeti.IsRiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The endpoint distance of a `C¹` curve is at most the square root of twice its energy
times the length of the parameter interval. -/
theorem edist_le_ofReal_sqrt_two_mul_energy {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    edist (γ a) (γ b) ≤ ENNReal.ofReal (Real.sqrt (2 * (b - a) * Manifold.energy I γ a b)) :=
  (edist_le_pathELength (hγ.mono hsub) hab).trans
    (hγ.pathELength_le_ofReal_sqrt_energy hsub)

open _root_.TauCeti.Manifold in
/-- Squared endpoint distance is bounded by the weighted kinetic integral times the integral of
the reciprocal weight. The curve is continuous up to the endpoints and C¹ in the interior, the
weight is positive almost everywhere, and both integrands must be interval integrable. -/
theorem edist_toReal_sq_le_integral_mul_sq_norm_curveVelocity_mul_integral_inv
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hreg : ContMDiffOn 𝓘(ℝ) I 1 γ (Ioo a b))
    {w : ℝ → ℝ} (hpos : ∀ᵐ s ∂(volume.restrict (Ioo a b)), 0 < w s)
    (hinv : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume a b)
    (hE : IntervalIntegrable (fun s ↦ w s * ‖curveVelocity I γ s‖ ^ 2) volume a b) :
    (edist (γ a) (γ b)).toReal ^ 2 ≤
      (∫ s in a..b, w s * ‖curveVelocity I γ s‖ ^ 2) * (∫ s in a..b, (w s)⁻¹) := by
  obtain ⟨hV, hcs⟩ := TauCeti.intervalIntegrable_and_sq_integral_le_weighted hab
    ((hreg.continuousOn_norm_curveVelocity isOpen_Ioo).aestronglyMeasurable measurableSet_Ioo)
    hpos hE hinv
  have hlen := edist_le_ofReal_integral_norm_curveVelocity hab hγ hreg hV
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun s _ ↦ norm_nonneg (curveVelocity I γ s))
  have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  rw [ENNReal.toReal_ofReal hnonneg] at hdist
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2).trans hcs


section Metric

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The real endpoint distance of a `C¹` curve is controlled by its energy. -/
theorem dist_le_sqrt_two_mul_energy {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    dist (γ a) (γ b) ≤ Real.sqrt (2 * (b - a) * Manifold.energy I γ a b) :=
  (edist_le_ofReal (Real.sqrt_nonneg _)).mp (edist_le_ofReal_sqrt_two_mul_energy hγ hab hsub)

/-- The distance between the endpoints of a unit-speed `C¹` curve is at most the
parameter interval length. -/
theorem dist_le_of_norm_curveVelocity_eq_one {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s)
    (hspeed : ∀ t ∈ Icc a b, ‖Manifold.curveVelocity I γ t‖ = 1) :
    dist (γ a) (γ b) ≤ b - a := by
  have hE : 2 * (b - a) * Manifold.energy I γ a b = (b - a) ^ 2 := by
    rw [Manifold.energy_eq_of_norm_curveVelocity_eq_one hab hspeed]
    ring
  simpa only [hE, Real.sqrt_sq (sub_nonneg.mpr hab)] using
    dist_le_sqrt_two_mul_energy hγ hab hsub

end Metric

/-- Finite kinetic energy controls every increment of a continuous curve which is `C¹` only in
its open parameter interval. Endpoint derivatives are unnecessary. -/
theorem holderOnWith_of_two_mul_energy_le {γ : ℝ → M} {a b C : ℝ}
    (hγ : ContinuousOn γ (Icc a b))
    (hreg : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    (hE : IntervalIntegrable (fun r ↦ ‖Manifold.curveVelocity I γ r‖ ^ 2) volume a b)
    (hbound : 2 * Manifold.energy I γ a b ≤ C) :
    HolderOnWith (Real.sqrt C).toNNReal (1 / 2) γ (Icc a b) := by
  by_cases hab : a < b
  swap
  · intro s hs t ht
    have : s = t := by grind
    simp [this]
  have hordered (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      edist (γ s) (γ t) ≤ ENNReal.ofReal (Real.sqrt C * Real.sqrt (t - s)) := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have hpart := (mul_le_mul_of_nonneg_left
      (Manifold.energy_mono_interval (I := I) γ hs.1.le hst ht.2.le hE)
      (by norm_num : (0 : ℝ) ≤ 2)).trans hbound
    calc
      edist (γ s) (γ t) ≤ ENNReal.ofReal (Real.sqrt (2 * (t - s) * Manifold.energy I γ s t)) :=
        edist_le_ofReal_sqrt_two_mul_energy hreg hst hsub
      _ ≤ ENNReal.ofReal (Real.sqrt ((t - s) * C)) :=
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by nlinarith [sub_nonneg.mpr hst]))
      _ = ENNReal.ofReal (Real.sqrt C * Real.sqrt (t - s)) := by
        rw [Real.sqrt_mul (sub_nonneg.mpr hst), mul_comm]
  have hopen (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      edist (γ s) (γ t) ≤ ENNReal.ofReal (Real.sqrt C * Real.sqrt |s - t|) := by
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hordered s t hs ht hst
    · simpa only [edist_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using
        hordered t s ht hs hts
  have hholder : HolderOnWith (Real.sqrt C).toNNReal (1 / 2) γ (Ioo a b) := by
    intro s hs t ht
    refine (hopen s hs t ht).trans_eq ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_mul (Real.sqrt_nonneg C)]
    simp [ENNReal.ofNNReal_toNNReal, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg, abs_nonneg]
  exact hholder.of_subset_closure (by rw [closure_Ioo hab.ne])
    (fun s hs ↦ (hγ s hs).mono Ioo_subset_Icc_self)

end TauCeti.IsRiemannianManifold

namespace TauCeti.Manifold.IsPiecewiseContMDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The endpoint distance of a piecewise `C¹` curve on `[a, b]` is at most the square root of
twice its energy times `b - a`. -/
theorem dist_le_sqrt_two_mul_energy {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I 1 γ a b) :
    dist (γ a) (γ b) ≤ Real.sqrt (2 * (b - a) * Manifold.energy I γ a b) := by
  apply (edist_le_ofReal (Real.sqrt_nonneg _)).mp
  exact (hγ.edist_le_pathELength_of_subset le_rfl hγ.lt.le le_rfl).trans
    hγ.pathELength_le_ofReal_sqrt_energy

end TauCeti.Manifold.IsPiecewiseContMDiffOn
