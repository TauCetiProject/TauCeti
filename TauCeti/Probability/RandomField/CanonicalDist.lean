/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.RandomField.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# The canonical pseudometric of a random field

The canonical pseudometric of a real random field `f : T → Ω → ℝ` under a measure `P` is
`d(s, t) = (E (f s − f t)²)^{1/2}`. For a second-order field it is the `L²(P)` distance between
`f s` and `f t` (`TauCeti.IsSecondOrderField.canonicalDist_eq_dist`). It is the metric for which
the sample-path regularity of a Gaussian field is measured: covering numbers, metric entropy and
moduli of continuity of a field are all taken with respect to `d`.

The definition uses the Bochner integral, so when `(f s − f t)²` is not integrable it gives the
junk value `d(s, t) = 0` rather than `∞`. The intended meaning of `d` and of everything built
from it is therefore the one for second-order fields.

## Main definitions

* `TauCeti.canonicalDist f P s t`: the canonical distance `√(∫ (f s − f t)² dP)`.
* `TauCeti.IsSecondOrderField.canonicalPseudoMetricSpace`: for a second-order field, the
  pseudometric space structure on `T` whose distance is `canonicalDist f P`.

## Main results

* `TauCeti.canonicalDist_sub_const`: subtracting the same random variable from every value of
  a field does not change its canonical distance.

* `TauCeti.IsSecondOrderField.canonicalDist_eq_dist`: for a second-order field, `d(s, t)` is the
  distance in `L²(P)` between `f s` and `f t`.
* `TauCeti.IsSecondOrderField.eLpNorm_sub_eq_ofReal_canonicalDist`: the same in `ℝ≥0∞`, as the
  `L²(P)` seminorm of the increment `f s − f t`.
* `TauCeti.IsSecondOrderField.ae_eq_of_tendsto_canonicalDist`: if `d(a n, t) → 0` and the values
  `f (a n)` converge almost surely to `y`, then `y = f t` almost surely.
* `TauCeti.canonicalDist_triangle_of_memLp`: the triangle inequality assuming only `L²(P)`
  increments.
* `TauCeti.IsSecondOrderField.canonicalDist_triangle`: the triangle inequality for a second-order
  field.
* `TauCeti.IsSecondOrderField.canonicalDist_sq_eq_variance_add`: under a probability measure,
  `d(s, t)² = Var(f s − f t) + (E f s − E f t)²`.
* `TauCeti.IsSecondOrderField.canonicalDist_sq_eq_covariance_add`: under a probability measure,
  `d(s, t)² = C(s, s) + C(t, t) − 2 C(s, t) + (E f s − E f t)²` with `C` the covariance kernel,
  and `TauCeti.IsSecondOrderField.canonicalDist_sq_of_integral_eq`, its form for equal means.
* `TauCeti.IsSecondOrderField.abs_integral_sub_integral_le_canonicalDist`: under a probability
  measure, `|E f s − E f t| ≤ d(s, t)`.

## References

* R. J. Adler, J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, (1.3.1), p. 12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {f : T → Ω → ℝ} {P : Measure Ω}

/-- The **canonical pseudometric** `d(s, t) = (E (f s − f t)²)^{1/2}` of a real random field
`f` under `P`. It is a pseudometric on `T` when `f` is a second-order field
(`TauCeti.IsSecondOrderField.canonicalPseudoMetricSpace`), and then it is the `L²(P)` distance
between `f s` and `f t` (`TauCeti.IsSecondOrderField.canonicalDist_eq_dist`). When
`(f s − f t)²` is not integrable, `canonicalDist f P s t` takes the junk value `0`. -/
def canonicalDist (f : T → Ω → ℝ) (P : Measure Ω) (s t : T) : ℝ :=
  √(∫ ω, (f s ω - f t ω) ^ 2 ∂P)

theorem canonicalDist_def (f : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    canonicalDist f P s t = √(∫ ω, (f s ω - f t ω) ^ 2 ∂P) :=
  (rfl)

theorem canonicalDist_nonneg (f : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    0 ≤ canonicalDist f P s t :=
  Real.sqrt_nonneg _

@[simp]
theorem canonicalDist_self (f : T → Ω → ℝ) (P : Measure Ω) (t : T) :
    canonicalDist f P t t = 0 := by
  simp [canonicalDist_def]

theorem canonicalDist_comm (f : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    canonicalDist f P s t = canonicalDist f P t s := by
  simp only [canonicalDist_def, ← neg_sub (f t _), neg_sq]

/-- Reindexing a field along a map `g : S → T` reindexes its canonical distance; for instance,
the canonical distance of the field restricted to a subset is that of the field. -/
@[simp]
theorem canonicalDist_comp {S : Type*} (f : T → Ω → ℝ) (P : Measure Ω) (g : S → T) (s t : S) :
    canonicalDist (fun x ↦ f (g x)) P s t = canonicalDist f P (g s) (g t) :=
  (rfl)

/-- Subtracting the same random variable `c` from every value of a field does not change its
canonical distance. -/
@[simp]
theorem canonicalDist_sub_const (f : T → Ω → ℝ) (P : Measure Ω) (c : Ω → ℝ) (s t : T) :
    canonicalDist (fun x ω ↦ f x ω - c ω) P s t = canonicalDist f P s t := by
  simp only [canonicalDist_def, sub_sub_sub_cancel_right]

/-- The square of the canonical distance is the mean square increment. -/
theorem canonicalDist_sq (f : T → Ω → ℝ) (P : Measure Ω) (s t : T) :
    canonicalDist f P s t ^ 2 = ∫ ω, (f s ω - f t ω) ^ 2 ∂P :=
  Real.sq_sqrt <| integral_nonneg fun _ ↦ sq_nonneg _

/-- **Triangle inequality for the canonical distance** when the increments `f r - f s` and
`f s - f t` lie in `L²(P)`. -/
theorem canonicalDist_triangle_of_memLp {r s t : T}
    (hrs : MemLp (fun ω ↦ f r ω - f s ω) 2 P) (hst : MemLp (fun ω ↦ f s ω - f t ω) 2 P) :
    canonicalDist f P r t ≤ canonicalDist f P r s + canonicalDist f P s t := by
  simpa only [canonicalDist_def, Pi.add_apply, sub_add_sub_cancel, Real.norm_eq_abs, sq_abs] using
    hrs.sqrt_integral_norm_add_sq_le hst

namespace IsSecondOrderField

/-- For a second-order field, the canonical distance `d(s, t)` is the distance in `L²(P)`
between `f s` and `f t`. -/
theorem canonicalDist_eq_dist (hf : IsSecondOrderField f P) (s t : T) :
    canonicalDist f P s t = dist ((hf.memLp s).toLp (f s)) ((hf.memLp t).toLp (f t)) := by
  rw [canonicalDist_def, dist_eq_norm, ← MemLp.toLp_sub]
  simp (disch := positivity) [Lp.norm_toLp, ENNReal.toReal_ofReal, Real.sqrt_eq_rpow,
    ((hf.memLp s).sub (hf.memLp t)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]

/-- For a second-order field, the `L²(P)` seminorm of an increment `f s − f t` is the canonical
distance `d(s, t)`. -/
theorem eLpNorm_sub_eq_ofReal_canonicalDist (hf : IsSecondOrderField f P) (s t : T) :
    eLpNorm (f s - f t) 2 P = ENNReal.ofReal (canonicalDist f P s t) := by
  rw [hf.canonicalDist_eq_dist, ← edist_dist, Lp.edist_toLp_toLp]

open Filter Topology in
/-- If points `a n` converge to `t` for the canonical distance of a second-order field and the
values `f (a n)` converge almost surely to `y`, then `y = f t` almost surely: convergence in
`L²(P)` passes to an almost surely convergent subsequence. -/
theorem ae_eq_of_tendsto_canonicalDist (hf : IsSecondOrderField f P) {a : ℕ → T} {t : T}
    (ha : Tendsto (fun n ↦ canonicalDist f P (a n) t) atTop (𝓝 0)) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f (a n) ω) atTop (𝓝 (y ω))) :
    y =ᵐ[P] f t := by
  have hL2 : Tendsto (fun n ↦ eLpNorm (f (a n) - f t) 2 P) atTop (𝓝 0) := by
    simp only [hf.eLpNorm_sub_eq_ofReal_canonicalDist]
    simpa using ENNReal.tendsto_ofReal ha
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2).exists_seq_tendsto_ae
  filter_upwards [hae, hy] with ω hω hyω
  exact tendsto_nhds_unique (hyω.comp hns.tendsto_atTop) hω

/-- The **triangle inequality** for the canonical distance of a second-order field. -/
theorem canonicalDist_triangle (hf : IsSecondOrderField f P) (r s t : T) :
    canonicalDist f P r t ≤ canonicalDist f P r s + canonicalDist f P s t :=
  canonicalDist_triangle_of_memLp ((hf.memLp r).sub (hf.memLp s)) ((hf.memLp s).sub (hf.memLp t))

/-- The pseudometric space structure on the index set of a second-order field given by its
canonical distance. This is a `def` rather than an instance, since it depends on `f` and `P`. -/
abbrev canonicalPseudoMetricSpace (hf : IsSecondOrderField f P) : PseudoMetricSpace T where
  dist := canonicalDist f P
  dist_self := canonicalDist_self f P
  dist_comm := canonicalDist_comm f P
  dist_triangle := hf.canonicalDist_triangle

/-- The distance of `TauCeti.IsSecondOrderField.canonicalPseudoMetricSpace` is the canonical
distance. -/
theorem dist_eq_canonicalDist (hf : IsSecondOrderField f P) (s t : T) :
    letI := hf.canonicalPseudoMetricSpace
    dist s t = canonicalDist f P s t :=
  rfl

/-- Under a probability measure, the squared canonical distance of a second-order field is the
variance of the increment plus the squared difference of the means:
`d(s, t)² = Var(f s − f t) + (E f s − E f t)²`. -/
theorem canonicalDist_sq_eq_variance_add [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    (s t : T) :
    canonicalDist f P s t ^ 2 = Var[f s - f t; P] + (P[f s] - P[f t]) ^ 2 := by
  have hst := (hf.memLp s).sub (hf.memLp t)
  rw [variance_eq_sub hst, canonicalDist_sq]
  simp only [Pi.sub_apply, Pi.pow_apply]
  rw [integral_sub ((hf.memLp s).integrable one_le_two) ((hf.memLp t).integrable one_le_two)]
  ring

/-- Under a probability measure, the squared canonical distance of a second-order field is
`d(s, t)² = C(s, s) + C(t, t) − 2 C(s, t) + (E f s − E f t)²`, with `C` the covariance kernel. -/
theorem canonicalDist_sq_eq_covariance_add [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    (s t : T) :
    canonicalDist f P s t ^ 2 =
      cov[f s, f s; P] + cov[f t, f t; P] - 2 * cov[f s, f t; P] + (P[f s] - P[f t]) ^ 2 := by
  rw [hf.canonicalDist_sq_eq_variance_add, variance_sub (hf.memLp s) (hf.memLp t),
    covariance_self (hf.memLp s).aemeasurable, covariance_self (hf.memLp t).aemeasurable]
  ring

/-- For a second-order field under a probability measure and two indices with equal means, in
particular for a centred field, the squared canonical distance is
`d(s, t)² = C(s, s) + C(t, t) − 2 C(s, t)`, with `C` the covariance kernel. -/
theorem canonicalDist_sq_of_integral_eq [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    {s t : T} (hst : P[f s] = P[f t]) :
    canonicalDist f P s t ^ 2 = cov[f s, f s; P] + cov[f t, f t; P] - 2 * cov[f s, f t; P] := by
  rw [hf.canonicalDist_sq_eq_covariance_add, hst, sub_self]
  ring

/-- Under a probability measure, the means of a second-order field are `1`-Lipschitz for the
canonical distance: `|E f s − E f t| ≤ d(s, t)`. -/
theorem abs_integral_sub_integral_le_canonicalDist [IsProbabilityMeasure P]
    (hf : IsSecondOrderField f P) (s t : T) :
    |P[f s] - P[f t]| ≤ canonicalDist f P s t := by
  rw [canonicalDist_def, ← canonicalDist_sq, hf.canonicalDist_sq_eq_variance_add]
  exact Real.abs_le_sqrt <| le_add_of_nonneg_left <| variance_nonneg _ _

end IsSecondOrderField

end TauCeti
