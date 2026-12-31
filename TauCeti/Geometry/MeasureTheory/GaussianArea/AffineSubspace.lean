/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.MeasureTheory.GaussianArea.Basic
import Mathlib.Geometry.Euclidean.Projection
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Gaussian area and entropy of affine subspaces

Let `P` be a nonempty affine subspace of dimension `m` of a Euclidean space, with its Hausdorff
measure `μHE[m]⌞P`. Read in dimension `k`, it has the Gaussian areas

`F_{y,t}(μHE[m]⌞P) = exp (-d(y, P)² / (4t)) (4πt)^((m - k)/2)`.

For `k = m` they are at most `1`, with equality for the centres on `P`, so that `P` has entropy `1`.
For `k ≠ m` they are unbounded, as `t → ∞` or as `t → 0`, and the entropy is infinite. The case
`P = ⊤` is Lebesgue measure.

## Main results

* `MeasureTheory.Measure.gaussianArea_volume`: the Gaussian areas of Lebesgue measure.
* `AffineSubspace.gaussianArea_euclideanHausdorffMeasure_restrict`: the Gaussian areas of an affine
  subspace.
* `AffineSubspace.coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict`: an affine subspace
  has entropy `1` in its own dimension.
* `AffineSubspace.coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict_eq_top`: it has
  infinite entropy in every other dimension.

## References

* T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  Annals of Mathematics, equations (0.5)–(0.6).
-/

public section

open MeasureTheory Metric Module Real
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure on a Euclidean space of dimension `m`, read in dimension `k`, has the Gaussian
area `(4πt)^((m - k)/2)` about every point, for `t > 0`; for `k = m` this is `1`. -/
theorem gaussianArea_volume (k : ℕ) (y : E) {t : ℝ} (ht : 0 < t) :
    (volume : Measure E).gaussianArea k y t =
      ENNReal.ofReal ((4 * π * t) ^ (((finrank ℝ E : ℝ) - k) / 2)) := by
  have h4πt : 0 < 4 * π * t := by positivity
  -- The Gaussian weight is the heat kernel, of mass one, times `(4πt)^(m/2)`.
  have hexp (x : E) : ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * t))) =
      ENNReal.ofReal ((4 * π * t) ^ ((finrank ℝ E : ℝ) / 2)) *
        ENNReal.ofReal (TauCeti.heatKernel t (x - y)) := by
    rw [← ENNReal.ofReal_mul (by positivity), TauCeti.heatKernel_apply, ← mul_assoc,
      ← rpow_add h4πt, neg_div _ (finrank ℝ E : ℝ), add_neg_cancel, rpow_zero, one_mul,
      dist_eq_norm]
  simp_rw [gaussianArea_def, hexp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self fun v : E ↦ ENNReal.ofReal (TauCeti.heatKernel t v),
    ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht)
      (.of_forall fun x ↦ (TauCeti.heatKernel_pos ht x).le),
    TauCeti.integral_heatKernel ht, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (by positivity), ← rpow_add h4πt]
  congr 2
  ring

end MeasureTheory.Measure

namespace AffineSubspace

open MeasureTheory.Measure

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Q]
  [NormedAddTorsor V Q] [MeasurableSpace Q] [BorelSpace Q]

/-- **The Gaussian area of an affine subspace.** For a nonempty affine subspace `P` of dimension `m`
and `t > 0`, the measure `μHE[m]⌞P` read in dimension `k` has about every point `y` the Gaussian
area `exp (-d(y, P)² / (4t)) (4πt)^((m - k)/2)`. For `k = m` the second factor is `1`. -/
theorem gaussianArea_euclideanHausdorffMeasure_restrict (P : AffineSubspace ℝ Q) [Nonempty P]
    [FiniteDimensional ℝ P.direction] (k : ℕ) (y : Q) {t : ℝ} (ht : 0 < t) :
    (μHE[finrank ℝ P.direction].restrict (P : Set Q)).gaussianArea k y t =
      ENNReal.ofReal (exp (-(infDist y P ^ 2) / (4 * t))) *
        ENNReal.ofReal ((4 * π * t) ^ (((finrank ℝ P.direction : ℝ) - k) / 2)) := by
  borelize V
  -- Parametrize `P` by its direction, with origin at the orthogonal projection of `y`.
  let q : P := EuclideanGeometry.orthogonalProjection P y
  have hiso := P.isometry_coe_vadd q
  have hmap : μHE[finrank ℝ P.direction].restrict (P : Set Q) =
      (volume : Measure P.direction).map fun v ↦ ((v +ᵥ q : P) : Q) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hiso.map_euclideanHausdorffMeasure,
      P.range_coe_vadd q]
  have hdist (v : P.direction) :
      dist ((v +ᵥ q : P) : Q) y ^ 2 = dist v 0 ^ 2 + infDist y P ^ 2 := by
    have hv : dist ((v +ᵥ q : P) : Q) (q : Q) = dist v 0 := by simp
    rw [← EuclideanGeometry.dist_orthogonalProjection_eq_infDist P y, ← hv, pow_two, pow_two,
      pow_two]
    exact EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      y (v +ᵥ q : P).property
  have hexp (v : P.direction) :
      ENNReal.ofReal (exp (-(dist ((v +ᵥ q : P) : Q) y ^ 2) / (4 * t))) =
        ENNReal.ofReal (exp (-(infDist y P ^ 2) / (4 * t))) *
          ENNReal.ofReal (exp (-(dist v 0 ^ 2) / (4 * t))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, hdist]
    congr 2
    ring
  rw [← gaussianArea_volume k (0 : P.direction) ht, gaussianArea_def, gaussianArea_def, hmap,
    lintegral_map (by fun_prop) hiso.continuous.measurable]
  simp_rw [hexp]
  rw [lintegral_const_mul _ (by fun_prop), mul_left_comm]

/-- **The entropy of an affine subspace is `1`.** For a nonempty affine subspace `P` of
dimension `k`, the measure `μHE[k]⌞P` has entropy `1` in dimension `k`. -/
@[simp]
theorem coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict (P : AffineSubspace ℝ Q)
    [Nonempty P] [FiniteDimensional ℝ P.direction] {k : ℕ} (hk : finrank ℝ P.direction = k) :
    ((μHE[k] : Measure Q).restrict (P : Set Q)).coldingMinicozziEntropy k = 1 := by
  subst hk
  refine le_antisymm ((coldingMinicozziEntropy_le_iff _ _).2 fun y t ht ↦ ?_) ?_
  · rw [gaussianArea_euclideanHausdorffMeasure_restrict P _ y ht]
    simpa using ENNReal.ofReal_exp_neg_sq_div_le_one (infDist y P) (s := 4 * t) (by positivity)
  · obtain ⟨q⟩ := ‹Nonempty P›
    have h := gaussianArea_le_coldingMinicozziEntropy
      (μHE[finrank ℝ P.direction].restrict (P : Set Q)) (finrank ℝ P.direction) (q : Q) one_pos
    rw [gaussianArea_euclideanHausdorffMeasure_restrict P _ _ one_pos,
      infDist_zero_of_mem q.property] at h
    simpa using h

/-- A nonempty affine subspace `P` of dimension `m` has infinite entropy in every dimension
`k ≠ m`: about a point of `P` its Gaussian areas are the powers `(4πt)^((m - k)/2)`, `t > 0`. -/
@[simp]
theorem coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict_eq_top (P : AffineSubspace ℝ Q)
    [Nonempty P] [FiniteDimensional ℝ P.direction] {k : ℕ} (hk : k ≠ finrank ℝ P.direction) :
    (μHE[finrank ℝ P.direction].restrict (P : Set Q)).coldingMinicozziEntropy k = ∞ := by
  obtain ⟨q⟩ := id ‹Nonempty P›
  set a : ℝ := ((finrank ℝ P.direction : ℝ) - k) / 2
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hk.symm)) two_ne_zero
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  -- At the time `t` with `4πt = (r + 1)^(1/a)` the Gaussian area about `q` is `r + 1`.
  have ht : 0 < ((r : ℝ) + 1) ^ a⁻¹ / (4 * π) := by positivity
  have h := gaussianArea_le_coldingMinicozziEntropy
    (μHE[finrank ℝ P.direction].restrict (P : Set Q)) k (q : Q) ht
  rw [gaussianArea_euclideanHausdorffMeasure_restrict P _ _ ht, infDist_zero_of_mem q.property,
    mul_div_cancel₀ _ (by positivity), rpow_inv_rpow (by positivity) ha] at h
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by simp)
    _ ≤ _ := by simpa using h

end AffineSubspace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure has entropy `1` in the dimension `k` of the space. -/
@[simp]
theorem coldingMinicozziEntropy_volume {k : ℕ} (hk : finrank ℝ E = k) :
    (volume : Measure E).coldingMinicozziEntropy k = 1 := by
  subst hk
  have h := (⊤ : AffineSubspace ℝ E).coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict
    (k := finrank ℝ E) (by rw [AffineSubspace.direction_top, finrank_top])
  rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, AffineSubspace.top_coe,
    restrict_univ] at h

/-- Lebesgue measure has infinite entropy in every dimension other than that of the space. -/
@[simp]
theorem coldingMinicozziEntropy_volume_eq_top {k : ℕ} (hk : k ≠ finrank ℝ E) :
    (volume : Measure E).coldingMinicozziEntropy k = ∞ := by
  have h := AffineSubspace.coldingMinicozziEntropy_euclideanHausdorffMeasure_restrict_eq_top
    (⊤ : AffineSubspace ℝ E) (k := k) (by rwa [AffineSubspace.direction_top, finrank_top])
  rwa [AffineSubspace.direction_top, finrank_top,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume, AffineSubspace.top_coe,
    restrict_univ] at h

end MeasureTheory.Measure
