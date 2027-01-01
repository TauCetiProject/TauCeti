/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Static
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The Schwarzschild exterior

For a mass `m ≥ 0`, the *Schwarzschild exterior* is `ℝ × (2m, ∞) × S²` with the Lorentzian metric

`-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² g_{S²}`,

`g_{S²}` being the round metric of the unit sphere. It is the warped product `B ×_r S²` whose base
`B` is `ℝ × (2m, ∞)` with `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`, a static spacetime with lapse
`√(1 - 2m/r)`. It has signature `(3, 1)` and is time oriented by `∂_t`. A tangent vector is
future-directed causal exactly when it is causal and its `t`-component is positive.

The sphere is the unit sphere of any three-dimensional real inner product space `V`. The mass `0`
is allowed, and gives Minkowski space without the time axis, in polar coordinates.

## Main definitions

* `TauCeti.Manifold.schwarzschildRadii`: the open set `(2m, ∞)` of radii.
* `TauCeti.Manifold.schwarzschildBaseMetric`: the metric of the base `B`.
* `TauCeti.Manifold.schwarzschildExteriorMetric`: the metric of the Schwarzschild exterior.
* `TauCeti.Manifold.schwarzschildTimeOrientation`: its time orientation `[∂_t]`.

## Main results

* `TauCeti.Manifold.deriv_one_sub_two_mul_div` and
  `TauCeti.Manifold.deriv_deriv_one_sub_two_mul_div`: the first two derivatives `2m / r²` and
  `-4m / r³` of the factor `1 - 2m/r`.
* `TauCeti.Manifold.schwarzschildBaseMetric_eq`, `TauCeti.Manifold.schwarzschildExteriorMetric_eq`
  and `TauCeti.Manifold.schwarzschildTimeOrientation_eq`: the base is a static spacetime, and the
  exterior is its warped product with the sphere.
* `TauCeti.Manifold.schwarzschildBaseMetric_apply` and
  `TauCeti.Manifold.schwarzschildExteriorMetric_apply`: the metrics in the form above.
* `TauCeti.Manifold.signature_schwarzschildExteriorMetric`: the signature is `(3, 1)`.
* `TauCeti.Manifold.isFutureCausal_schwarzschildTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureTimelike_schwarzschildTimeOrientation_iff`: the future-directed
  vectors.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Definition 33 (warped products), and Chapter 13 (the Schwarzschild plane and the
  exterior as a warped product over it).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- The radii `r > 2m` of the Schwarzschild exterior of mass `m`, an open subset of `ℝ`. -/
def schwarzschildRadii (m : ℝ) : Opens ℝ :=
  ⟨Ioi (2 * m), isOpen_Ioi⟩

/-- The radii of the Schwarzschild exterior are the real numbers above `2m`. -/
@[simp]
theorem mem_schwarzschildRadii {m r : ℝ} : r ∈ schwarzschildRadii m ↔ 2 * m < r :=
  Iff.rfl

variable {m : ℝ}

/-- The radii of the Schwarzschild exterior are positive. -/
theorem schwarzschildRadii_pos (hm : 0 ≤ m) (r : schwarzschildRadii m) : 0 < (r : ℝ) := by
  linarith [mem_schwarzschildRadii.mp r.property]

/-- The factor `1 - 2m/r` is positive outside the Schwarzschild radius `2m`. -/
theorem schwarzschildRadii_one_sub_div_pos (hm : 0 ≤ m) (r : schwarzschildRadii m) :
    0 < 1 - 2 * m / (r : ℝ) := by
  rw [sub_pos, div_lt_one (schwarzschildRadii_pos hm r)]
  exact mem_schwarzschildRadii.mp r.property

/-- The factor `1 - 2m/r` is smooth on the exterior. -/
theorem contDiffOn_one_sub_div_schwarzschildRadii (hm : 0 ≤ m) (k : ℕ∞ω) :
    ContDiffOn ℝ k (fun r : ℝ ↦ 1 - 2 * m / r) (schwarzschildRadii m) :=
  contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun r hr ↦
    (schwarzschildRadii_pos hm ⟨r, hr⟩).ne')

/-- The derivative of the factor `1 - 2m/r` is `2m / r²`. At `r = 0` both sides are `0`. -/
theorem deriv_one_sub_two_mul_div (m : ℝ) :
    deriv (fun r : ℝ ↦ 1 - 2 * m / r) = fun r ↦ 2 * (m / r ^ 2) := by
  ext r
  simp only [div_eq_mul_inv, deriv_const_sub, deriv_const_mul_field, deriv_inv]
  ring

/-- The second derivative of the factor `1 - 2m/r` at `r ≠ 0` is `-4m / r³`. -/
theorem deriv_deriv_one_sub_two_mul_div (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun r : ℝ ↦ 1 - 2 * m / r) r = -(4 * m / r ^ 3) := by
  have h := (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul m).const_mul 2
  rw [deriv_one_sub_two_mul_div]
  simp only [div_eq_mul_inv]
  refine h.deriv.trans ?_
  field_simp
  norm_num
  ring

private theorem contMDiff_factor (hm : 0 ≤ m) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) k (fun r : schwarzschildRadii m ↦ 1 - 2 * m / (r : ℝ)) :=
  (contDiffOn_one_sub_div_schwarzschildRadii hm k).contMDiff_comp_subtypeVal

private theorem contMDiff_lapse (hm : 0 ≤ m) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) k (fun r : schwarzschildRadii m ↦ √(1 - 2 * m / (r : ℝ))) :=
  ((contDiffOn_one_sub_div_schwarzschildRadii hm k).sqrt fun r hr ↦
    (schwarzschildRadii_one_sub_div_pos hm ⟨r, hr⟩).ne').contMDiff_comp_subtypeVal

/-- The **base of the Schwarzschild exterior**: the static metric
`-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²` on `ℝ × (2m, ∞)`, for `m ≥ 0`. It has every class `C^k`. -/
@[expose]
def schwarzschildBaseMetric (hm : 0 ≤ m) (k : ℕ∞ω := ∞) :
    LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × schwarzschildRadii m) k :=
  staticMetric (fun r ↦ √(1 - 2 * m / (r : ℝ))) (by exact contMDiff_lapse hm k)
    (fun r ↦ (Real.sqrt_pos.mpr (schwarzschildRadii_one_sub_div_pos hm r)).ne')
    ((((riemannianMetricVectorSpace ℝ).ofLE (m := k) le_top).restrictOpenTangentSpace
      (schwarzschildRadii m)).rescale (fun r ↦ (1 - 2 * m / (r : ℝ))⁻¹)
        (by exact (contMDiff_factor hm k).inv₀ fun r ↦
          (schwarzschildRadii_one_sub_div_pos hm r).ne')
        fun r ↦ inv_pos.mpr (schwarzschildRadii_one_sub_div_pos hm r))

variable {k : ℕ∞ω}

/-- The base of the Schwarzschild exterior is the static metric with lapse `√(1 - 2m/r)` and
spatial metric `(1 - 2m/r)⁻¹ dr²`. -/
theorem schwarzschildBaseMetric_eq (hm : 0 ≤ m) :
    schwarzschildBaseMetric hm k =
      staticMetric (fun r : schwarzschildRadii m ↦ √(1 - 2 * m / (r : ℝ)))
        (by exact contMDiff_lapse hm k)
        (fun r ↦ (Real.sqrt_pos.mpr (schwarzschildRadii_one_sub_div_pos hm r)).ne')
        ((((riemannianMetricVectorSpace ℝ).ofLE (m := k) le_top).restrictOpenTangentSpace
          (schwarzschildRadii m)).rescale (fun r : schwarzschildRadii m ↦ (1 - 2 * m / (r : ℝ))⁻¹)
            (by exact (contMDiff_factor hm k).inv₀ fun r ↦
              (schwarzschildRadii_one_sub_div_pos hm r).ne')
            fun r ↦ inv_pos.mpr (schwarzschildRadii_one_sub_div_pos hm r)) :=
  (rfl)

/-- The base metric is `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`. -/
@[simp]
theorem schwarzschildBaseMetric_apply (hm : 0 ≤ m) (p : ℝ × schwarzschildRadii m)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p) :
    schwarzschildBaseMetric hm k p v w =
      -((1 - 2 * m / (p.2 : ℝ)) *
          (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        (1 - 2 * m / (p.2 : ℝ))⁻¹ *
          (NormedSpace.fromTangentSpace (p.2 : ℝ)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) *
            NormedSpace.fromTangentSpace (p.2 : ℝ)
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p w).2)) := by
  rw [schwarzschildBaseMetric_eq, staticMetric_apply,
    Real.sq_sqrt (schwarzschildRadii_one_sub_div_pos hm p.2).le,
    ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner, Real.inner_apply]

/-- The base of the Schwarzschild exterior has signature `(1, 1)`. -/
@[simp]
theorem signature_schwarzschildBaseMetric (hm : 0 ≤ m) (p : ℝ × schwarzschildRadii m) :
    (schwarzschildBaseMetric hm k).val.signature p = (1, 1) := by
  rw [schwarzschildBaseMetric_eq, signature_staticMetric, Module.finrank_self]

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2 + 1)]

/-- The **Schwarzschild exterior** of mass `m ≥ 0`: the Lorentzian metric
`-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² g_{S²}` on `ℝ × (2m, ∞) × S²`, the warped product of the
base `schwarzschildBaseMetric` with the round unit sphere of the three-dimensional space `V` and
warping function `r`. It has every class `C^k`. -/
@[expose]
def schwarzschildExteriorMetric (hm : 0 ≤ m) (k : ℕ∞ω := ∞) :
    LorentzianMetric ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2))
      ((ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1) k :=
  (schwarzschildBaseMetric hm k).warpedProdTangentSpace (fun p ↦ (p.2 : ℝ))
    (by exact contMDiff_subtypeVal.comp contMDiff_snd)
    (fun p ↦ (schwarzschildRadii_pos hm p.2).ne') (sphereRoundMetric.ofLE le_top)

variable {V}

/-- The Schwarzschild exterior is the warped product of its base with the round unit sphere, with
warping function `r`. -/
theorem schwarzschildExteriorMetric_eq (hm : 0 ≤ m) :
    schwarzschildExteriorMetric V hm k =
      (schwarzschildBaseMetric hm k).warpedProdTangentSpace (fun p ↦ (p.2 : ℝ))
        (by exact contMDiff_subtypeVal.comp contMDiff_snd)
        (fun p ↦ (schwarzschildRadii_pos hm p.2).ne') (sphereRoundMetric.ofLE le_top) :=
  (rfl)

/-- The metric of the Schwarzschild exterior is
`-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² g_{S²}`. -/
@[simp]
theorem schwarzschildExteriorMetric_apply (hm : 0 ≤ m)
    (p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1)
    (v w : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p) :
    schwarzschildExteriorMetric V hm k p v w =
      schwarzschildBaseMetric hm k p.1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1 +
        (p.1.2 : ℝ) ^ 2 * sphereRoundMetric.inner p.2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2 := by
  rw [schwarzschildExteriorMetric_eq, LorentzianMetric.warpedProdTangentSpace_apply,
    ContMDiffRiemannianMetric.ofLE_inner]

/-- The Schwarzschild exterior has signature `(3, 1)`. -/
@[simp]
theorem signature_schwarzschildExteriorMetric (hm : 0 ≤ m)
    (p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1) :
    (schwarzschildExteriorMetric V hm k).val.signature p = (3, 1) := by
  rw [schwarzschildExteriorMetric_eq, LorentzianMetric.val_warpedProdTangentSpace,
    ContMDiffNondegenerateMetric.signature_warpedProdTangentSpace,
    signature_schwarzschildBaseMetric, ContMDiffRiemannianMetric.signature_toNondegenerateMetric,
    finrank_euclideanSpace_fin]
  rfl

variable (V) in
/-- The time orientation `[∂_t]` of the Schwarzschild exterior. -/
def schwarzschildTimeOrientation (hm : 0 ≤ m) (k : ℕ∞ω := ∞) :
    (schwarzschildExteriorMetric V hm k).TimeOrientation :=
  (staticTimeOrientation _ _ _).warpedProd _ _ _

/-- The time orientation `[∂_t]` of the Schwarzschild exterior is the lift of the time orientation
`[∂_t]` of its base, a static spacetime. -/
theorem schwarzschildTimeOrientation_eq (hm : 0 ≤ m) :
    schwarzschildTimeOrientation V hm k =
      (staticTimeOrientation (L := fun r : schwarzschildRadii m ↦ √(1 - 2 * m / (r : ℝ))) _ _
        _).warpedProd (f := fun p ↦ (p.2 : ℝ)) _ _ (sphereRoundMetric.ofLE le_top) :=
  (rfl)

/-- The Schwarzschild exterior is time-orientable. -/
instance (hm : 0 ≤ m) : Nonempty (schwarzschildExteriorMetric V hm k).TimeOrientation :=
  ⟨schwarzschildTimeOrientation V hm k⟩

/-- **Future-directed causal vectors of the Schwarzschild exterior.** A tangent vector is
future-directed causal for `[∂_t]` exactly when it is causal and its `t`-component is positive. -/
theorem isFutureCausal_schwarzschildTimeOrientation_iff (hm : 0 ≤ m)
    {p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1}
    {v : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p} :
    (schwarzschildTimeOrientation V hm k).IsFutureCausal v ↔
      (schwarzschildExteriorMetric V hm k p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceProdEquiv p.1 (tangentSpaceProdEquiv p v).1).1 := by
  refine (LorentzianMetric.TimeOrientation.isFutureCausal_warpedProd_iff ..).trans ?_
  refine and_congr_right fun hv ↦ (isFutureCausal_staticTimeOrientation_iff ..).trans ?_
  exact and_iff_right (LorentzianMetric.isCausal_fst_of_isCausal_warpedProdTangentSpace _ _ _ _ hv)

/-- **Future-directed timelike vectors of the Schwarzschild exterior.** A tangent vector is
future-directed timelike for `[∂_t]` exactly when it is timelike and its `t`-component is
positive. -/
theorem isFutureTimelike_schwarzschildTimeOrientation_iff (hm : 0 ≤ m)
    {p : (ℝ × schwarzschildRadii m) × Metric.sphere (0 : V) 1}
    {v : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 2)) p} :
    (schwarzschildTimeOrientation V hm k).IsFutureTimelike v ↔
      (schwarzschildExteriorMetric V hm k p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceProdEquiv p.1 (tangentSpaceProdEquiv p v).1).1 := by
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    isFutureCausal_schwarzschildTimeOrientation_iff]
  exact ⟨fun hv ↦ ⟨hv.1, hv.2.2⟩, fun hv ↦ ⟨hv.1, hv.1.isCausal, hv.2⟩⟩

/-- **Radial light rays.** On the base of the Schwarzschild exterior the outgoing and ingoing
radial vectors `∂_t ± (1 - 2m/r) ∂_r` are null. -/
example (hm : 0 ≤ m) (p : ℝ × schwarzschildRadii m) {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) p}
    (h1 : NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 = 1)
    (h2 : NormedSpace.fromTangentSpace (p.2 : ℝ)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) =
        1 - 2 * m / (p.2 : ℝ) ∨
      NormedSpace.fromTangentSpace (p.2 : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.2 (tangentSpaceProdEquiv p v).2) =
          -(1 - 2 * m / (p.2 : ℝ))) :
    schwarzschildBaseMetric hm k p v v = 0 := by
  rw [schwarzschildBaseMetric_apply, h1]
  rcases h2 with h2 | h2 <;> rw [h2] <;> field_simp <;> ring

end TauCeti.Manifold
