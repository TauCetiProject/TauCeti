/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.BoyerLindquist
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# The time orientation of the Kerr–Newman–(anti-)de Sitter blocks

Assume `Ξ > 0`. The Kerr-star metric `g_*` is time oriented by the field
`X = (r² + a²) ∂_v + a ∂_{φ_*} - Ξ⁻¹(1 + Δ_r²) ∂_r`, whatever the sign of `Δ_r`
(`TauCeti.Manifold.kerrStarTimeOrientation`). In Boyer–Lindquist coordinates, where `Δ_r ≠ 0`, the
same field is

`(1 + Δ_r + Δ_r²)/Δ_r ((r² + a²) ∂_t + a ∂_φ) - Ξ⁻¹(1 + Δ_r²) ∂_r`,

and it time-orients the metric `g` on both sides of each horizon. Where `Δ_r > 0` the
field `(r² + a²) ∂_t + a ∂_φ` is future-directed. Where `Δ_r < 0`, as between the horizons of a
subextremal Kerr black hole, `-∂_r` is future-directed timelike, and `r` strictly decreases along
future-directed causal vectors: `dr(v) < 0` for each such vector `v`.

## Main definitions

* `TauCeti.Manifold.knadsTimeVector`: the timelike field above.
* `TauCeti.Manifold.knadsTimeOrientation`: the time orientation of the Boyer–Lindquist metric.

## Main results

* `TauCeti.Manifold.knadsMetricIsometryEquiv_knadsTimeVector`: the change of coordinates carries
  `knadsTimeVector` to `kerrStarTimeVector`.
* `TauCeti.Manifold.isFutureTimelike_knadsTimeOrientation_knadsCarterVector_iff` and
  `TauCeti.Manifold.isFutureTimelike_knadsTimeOrientation_neg_single_one_iff`: the
  future-directed fields where `Δ_r > 0` and where `Δ_r < 0`.
* `TauCeti.Manifold.apply_one_neg_of_isFutureCausal_knadsTimeOrientation`: a future-directed causal
  vector `v` has `dr(v) < 0` where `Δ_r < 0`.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), Ch. 2.
-/

public section

noncomputable section

open Real TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {M a e Λ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}

/-! ### The time orientation in Boyer–Lindquist coordinates -/

variable (M a e Λ x) in
/-- The timelike vector `(1 + Δ_r + Δ_r²)/Δ_r ((r² + a²) ∂_t + a ∂_φ) - Ξ⁻¹(1 + Δ_r²) ∂_r` of the
Boyer–Lindquist metric, for either sign of `Δ_r`. The change to Kerr-star coordinates carries it to
`kerrStarTimeVector`. -/
def knadsTimeVector : EuclideanSpace ℝ (Fin 4) :=
  ((1 + knadsDeltaR M a e Λ (x 1) + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsDeltaR M a e Λ (x 1)) •
      knadsCarterVector a x -
    ((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) • EuclideanSpace.single 1 1

variable (M a e Λ x) in
/-- The defining formula of `knadsTimeVector`. -/
theorem knadsTimeVector_def : knadsTimeVector M a e Λ x =
    ((1 + knadsDeltaR M a e Λ (x 1) + knadsDeltaR M a e Λ (x 1) ^ 2) /
      knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x -
    ((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) • EuclideanSpace.single 1 1 :=
  (rfl)

@[simp]
theorem knadsTimeVector_one : knadsTimeVector M a e Λ x 1 =
    -((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) := by
  simp [knadsTimeVector_def]

/-- The change of coordinates carries `knadsTimeVector` to `kerrStarTimeVector`. -/
theorem knadsTimeVector_add_smul_knadsCarterVector (hΞ : knadsXi a Λ ≠ 0)
    (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) :
    knadsTimeVector M a e Λ x + knadsTimeVector M a e Λ x 1 •
      (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x =
        kerrStarTimeVector M a e Λ x := by
  rw [knadsTimeVector_one, knadsTimeVector_def, kerrStarTimeVector_def, smul_smul,
    sub_add_eq_add_sub, ← add_smul]
  congr 1
  convert one_smul ℝ _ using 2
  field

/-- The isometry from the Boyer–Lindquist form to the Kerr-star form carries `knadsTimeVector` to
`kerrStarTimeVector`. -/
theorem knadsMetricIsometryEquiv_knadsTimeVector (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) :
    knadsMetricIsometryEquiv hΞ hρ hΔ (knadsTimeVector M a e Λ x) =
      kerrStarTimeVector M a e Λ x := by
  rw [knadsMetricIsometryEquiv_apply, knadsTimeVector_add_smul_knadsCarterVector hΞ hΔ]

/-- The vector `knadsTimeVector` is timelike for the Boyer–Lindquist metric where `Ξ`, `ρ²` and
`Δ_r` do not vanish. -/
theorem isTimelike_knadsTimeVector (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) :
    (knadsMetric M a e Λ x).toBilinForm.IsTimelike (knadsTimeVector M a e Λ x) := by
  have h := isTimelike_kerrStarTimeVector (M := M) (e := e) hΞ hρ
  rw [LinearMap.BilinForm.isTimelike_iff] at h ⊢
  rwa [ContinuousLinearMap.toBilinForm_apply,
    ← kerrStarMetric_add_smul_knadsCarterVector hΞ hρ hΔ,
    knadsTimeVector_add_smul_knadsCarterVector hΞ hΔ]

/-- Pairing with `knadsTimeVector` is `-(ρ²(1 + Δ_r²)/(ΞΔ_r)) dr - ((1 + Δ_r + Δ_r²)/Ξ²) α`, where
`ρ²` and `Δ_r` do not vanish. -/
theorem knadsMetric_knadsTimeVector_apply (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0)
    (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) (w : EuclideanSpace ℝ (Fin 4)) :
    knadsMetric M a e Λ x (knadsTimeVector M a e Λ x) w =
      -(knadsRhoSq a (x 1) (x 2) * (1 + knadsDeltaR M a e Λ (x 1) ^ 2) /
          (knadsXi a Λ * knadsDeltaR M a e Λ (x 1))) * w 1 -
        (1 + knadsDeltaR M a e Λ (x 1) + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ ^ 2 *
          knadsAlpha a x w := by
  have h2 : knadsTimeVector M a e Λ x 2 = 0 := by simp [knadsTimeVector_def]
  have hα : knadsAlpha a x (knadsTimeVector M a e Λ x) =
      (1 + knadsDeltaR M a e Λ (x 1) + knadsDeltaR M a e Λ (x 1) ^ 2) /
        knadsDeltaR M a e Λ (x 1) * knadsRhoSq a (x 1) (x 2) := by
    rw [knadsTimeVector_def, map_sub, map_smul, map_smul, knadsAlpha_knadsCarterVector]
    simp
  have hβ : knadsBeta a x (knadsTimeVector M a e Λ x) = 0 := by
    rw [knadsTimeVector_def, map_sub, map_smul, map_smul, knadsBeta_knadsCarterVector]
    simp
  rw [knadsMetric_apply, hα, hβ, h2, knadsTimeVector_one]
  field

variable {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}

/-- The timelike vector field of the Boyer–Lindquist metric with components `knadsTimeVector`. -/
def knadsTimeField (U : Opens (EuclideanSpace ℝ (Fin 4))) (M a e Λ : ℝ) (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (k : ℕ∞ω := ∞) : (knadsLorentzianMetric U M a e Λ hΞ hU k).TimelikeVectorField where
  toFun x := (tangentSpaceOpenEquiv x).symm (knadsTimeVector M a e Λ x)
  continuous_toFun := by
    refine ContMDiff.continuous (n := 0) fun x ↦ contMDiffAt_restrictOpen_vectorField
      (contMDiffAt_vectorSpace_iff_contDiffAt.mpr ?_)
    have h1 : ContDiffAt ℝ 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (1 + knadsDeltaR M a e Λ (y 1) + knadsDeltaR M a e Λ (y 1) ^ 2) /
          knadsDeltaR M a e Λ (y 1)) x :=
      ContDiffAt.div (by fun_prop) (by fun_prop) (hU x x.property).2.1
    simp only [funext (knadsTimeVector_def M a e Λ)]
    exact (h1.smul (by fun_prop)).sub (by fun_prop)
  isTimelike_toFun x := by
    have h := hU x x.property
    have hX := isTimelike_knadsTimeVector hΞ.ne' h.1 h.2.1
    rw [knadsLorentzianMetric_eq_knadsMetric, tangentSpaceOpenEquiv_symm_apply
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x (knadsTimeVector M a e Λ x)]
    -- The tangent space at a point of `U` is the model space by definition.
    exact hX

/-- The **time orientation of the Boyer–Lindquist metric**, on both sides of each horizon: it is
the one of the Kerr-star metric. For it `(r² + a²) ∂_t + a ∂_φ` is future-directed where `Δ_r > 0`,
and `-∂_r` is future-directed where `Δ_r < 0`. -/
def knadsTimeOrientation (U : Opens (EuclideanSpace ℝ (Fin 4))) (M a e Λ : ℝ)
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (k : ℕ∞ω := ∞) : (knadsLorentzianMetric U M a e Λ hΞ hU k).TimeOrientation :=
  .mk (knadsTimeField U M a e Λ hΞ hU k)

variable (hΞ : 0 < knadsXi a Λ)
  (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)

/-- The field `knadsTimeField` has the components `knadsTimeVector`. -/
@[simp]
theorem knadsTimeField_apply (x : U) :
    knadsTimeField U M a e Λ hΞ hU k x = knadsTimeVector M a e Λ x :=
  tangentSpaceOpenEquiv_symm_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x _

/-- The time orientation is the class of `knadsTimeField`. -/
theorem knadsTimeOrientation_eq_mk :
    knadsTimeOrientation U M a e Λ hΞ hU k = .mk (knadsTimeField U M a e Λ hΞ hU k) :=
  (rfl)

/-- A vector is future-directed causal when it is causal for the bilinear form `knadsMetric` and
pairs negatively with `knadsTimeVector`. -/
theorem isFutureCausal_knadsTimeOrientation_iff {x : U} {v : EuclideanSpace ℝ (Fin 4)} :
    (knadsTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x) v ↔
      (knadsMetric M a e Λ x).toBilinForm.IsCausal v ∧
        knadsMetric M a e Λ x (knadsTimeVector M a e Λ x) v < 0 := by
  rw [knadsTimeOrientation_eq_mk]
  refine LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff.trans ?_
  rw [(knadsLorentzianMetric U M a e Λ hΞ hU k).apply_comm x v
      (knadsTimeField U M a e Λ hΞ hU k x), knadsTimeField_apply,
    knadsLorentzianMetric_eq_knadsMetric]
  -- The tangent space at a point of `U` is the model space by definition.
  exact Iff.rfl

/-- A vector is future-directed timelike when it is timelike for the bilinear form `knadsMetric` and
pairs negatively with `knadsTimeVector`. -/
theorem isFutureTimelike_knadsTimeOrientation_iff {x : U} {v : EuclideanSpace ℝ (Fin 4)} :
    (knadsTimeOrientation U M a e Λ hΞ hU k).IsFutureTimelike (x := x) v ↔
      (knadsMetric M a e Λ x).toBilinForm.IsTimelike v ∧
        knadsMetric M a e Λ x (knadsTimeVector M a e Λ x) v < 0 := by
  refine LorentzianMetric.TimeOrientation.isFutureTimelike_iff.trans <|
    (and_congr_right fun _ ↦ isFutureCausal_knadsTimeOrientation_iff hΞ hU).trans ?_
  rw [knadsLorentzianMetric_eq_knadsMetric]
  -- The tangent space at a point of `U` is the model space by definition.
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.isCausal, h.2⟩⟩

/-- **The future direction where `Δ_r > 0`.** The vector `(r² + a²) ∂_t + a ∂_φ` is future-directed
timelike exactly where `Δ_r > 0`. -/
theorem isFutureTimelike_knadsTimeOrientation_knadsCarterVector_iff (x : U) :
    (knadsTimeOrientation U M a e Λ hΞ hU k).IsFutureTimelike (x := x) (knadsCarterVector a x) ↔
      0 < knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨hρ, hΔ, -⟩ := hU x x.property
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  rw [isFutureTimelike_knadsTimeOrientation_iff, LinearMap.BilinForm.isTimelike_iff,
    ContinuousLinearMap.toBilinForm_apply, knadsMetric_knadsTimeVector_apply hρ hΔ,
    knadsMetric_apply]
  simp only [knadsAlpha_knadsCarterVector, knadsBeta_knadsCarterVector, knadsCarterVector_one,
    knadsCarterVector_two, mul_zero, add_zero, zero_sub, neg_mul, neg_lt_zero]
  have hpair : 0 < 1 + knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) +
      knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ^ 2 := by nlinarith
  rw [and_iff_left (by positivity), mul_pos_iff_of_pos_right (by positivity),
    div_pos_iff_of_pos_right (by positivity)]

/-- **The future direction where `Δ_r < 0`.** The vector `-∂_r` is future-directed timelike exactly
where `Δ_r < 0`. -/
theorem isFutureTimelike_knadsTimeOrientation_neg_single_one_iff (x : U) :
    (knadsTimeOrientation U M a e Λ hΞ hU k).IsFutureTimelike (x := x)
      (-EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) ↔
        knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) < 0 := by
  obtain ⟨hρ, hΔ, -⟩ := hU x x.property
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  have hself : knadsMetric M a e Λ x (-EuclideanSpace.single 1 1) (-EuclideanSpace.single 1 1) =
      knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1) ((x : EuclideanSpace ℝ (Fin 4)) 2) /
        knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [map_neg, map_neg, neg_apply, neg_neg, knadsMetric_single_one_apply]
    simp
  have hpair : knadsMetric M a e Λ x (knadsTimeVector M a e Λ x) (-EuclideanSpace.single 1 1) =
      knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1) ((x : EuclideanSpace ℝ (Fin 4)) 2) /
        knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) *
          ((1 + knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ^ 2) / knadsXi a Λ) := by
    have h := (isSymm_toBilinForm_knadsMetric (M := M) (a := a) (e := e) (Λ := Λ) (x := x)).eq
      (knadsTimeVector M a e Λ x) (EuclideanSpace.single 1 1)
    simp only [ContinuousLinearMap.toBilinForm_apply] at h
    rw [map_neg, h, knadsMetric_single_one_apply, knadsTimeVector_one]
    ring
  rw [isFutureTimelike_knadsTimeOrientation_iff, LinearMap.BilinForm.isTimelike_iff,
    ContinuousLinearMap.toBilinForm_apply, hself, hpair,
    and_iff_left_of_imp fun h ↦ mul_neg_of_neg_of_pos h (by positivity)]
  simp [div_neg_iff, hρ', hρ'.not_gt]

/-- **The radius strictly decreases along future-directed causal vectors where `Δ_r < 0`**:
each such vector `v` of the Boyer–Lindquist metric has `dr(v) < 0` there. -/
theorem apply_one_neg_of_isFutureCausal_knadsTimeOrientation {x : U}
    {v : EuclideanSpace ℝ (Fin 4)}
    (hv : (knadsTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x) v)
    (hΔ : knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) < 0) : v 1 < 0 := by
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' (hU x x.property).1
  have h := ((knadsLorentzianMetric U M a e Λ hΞ hU k).apply_comm x _ _).trans_lt <|
    hv.apply_neg ((isFutureTimelike_knadsTimeOrientation_neg_single_one_iff hΞ hU x).mpr hΔ)
  rw [knadsLorentzianMetric_eq_knadsMetric] at h
  -- The tangent space at a point of `U` is the model space by definition.
  have h' : knadsMetric M a e Λ x (-EuclideanSpace.single 1 1) v < 0 := h
  rw [map_neg, neg_apply, knadsMetric_single_one_apply, neg_lt_zero] at h'
  exact neg_of_mul_pos_right h' (div_nonpos_of_nonneg_of_nonpos hρ'.le hΔ.le)

end TauCeti.Manifold
