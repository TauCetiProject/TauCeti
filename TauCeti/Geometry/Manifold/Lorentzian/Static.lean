/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal

/-!
# Static spacetimes

Let `(N, h)` be a Riemannian manifold and `L : N → ℝ` a nowhere vanishing function, both of class
`C^k`. The *static spacetime* with spatial metric `h` and lapse `L` is `ℝ × N` with the Lorentzian
metric

`-L(y)² dt² + h`.

It is the warped product of `(N, h)` with the time line `(ℝ, -dt²)` and warping function `L`, with
the time factor written first, and it is constructed here as the conformal rescaling by `L²` of the
orthogonal product of the time line with `(N, L⁻² h)`. The vector field `∂_t` is timelike and
defines a time orientation, for which a tangent vector is future-directed causal exactly when it is
causal and its time component is positive. The slices `{t} × N` are isometric copies of `(N, h)`.

The metric is that of an orthogonal product of the time line when `L = 1`. Other examples are the
Schwarzschild exterior and anti-de Sitter space
(`TauCeti.Geometry.Manifold.Lorentzian.Model.Schwarzschild`,
`TauCeti.Geometry.Manifold.Lorentzian.Model.AntiDeSitter`).

## Main definitions

* `TauCeti.Manifold.staticMetric`: the static Lorentzian metric `-L² dt² + h` on `ℝ × N`.
* `TauCeti.Manifold.staticTimeField`: the timelike vector field `∂_t`.
* `TauCeti.Manifold.staticTimeOrientation`: its time orientation `[∂_t]`.

## Main results

* `TauCeti.Manifold.staticMetric_apply` and `TauCeti.Manifold.signature_staticMetric`: the pairing
  and the signature `(dim N, 1)`.
* `TauCeti.Manifold.isFutureCausal_staticTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureTimelike_staticTimeOrientation_iff`: the future-directed vectors.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 7, Definition 33 (warped products).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}

/-- The conformally rescaled product metric underlying `staticMetric`. -/
private def staticNondegenerateMetric (L : N → ℝ) (hL : ContMDiff J 𝓘(ℝ) k L) (hL₀ : ∀ y, L y ≠ 0)
    (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod J) (M := ℝ × N) k :=
  ((timeLineMetric k).val.prodTangentSpace (h.rescale (fun y ↦ (L y ^ 2)⁻¹)
    ((hL.pow 2).inv₀ fun y ↦ pow_ne_zero 2 (hL₀ y))
    fun y ↦ inv_pos.mpr (sq_pos_of_ne_zero (hL₀ y))).toNondegenerateMetric).rescale
      (fun p ↦ L p.2 ^ 2) ((hL.comp contMDiff_snd).pow 2) fun p ↦ pow_ne_zero 2 (hL₀ p.2)

private theorem signature_staticNondegenerateMetric (L : N → ℝ) (hL : ContMDiff J 𝓘(ℝ) k L)
    (hL₀ : ∀ y, L y ≠ 0) (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))
    (p : ℝ × N) :
    (staticNondegenerateMetric L hL hL₀ h).signature p = (Module.finrank ℝ F, 1) := by
  rw [staticNondegenerateMetric,
    ContMDiffNondegenerateMetric.signature_rescale_of_pos (f := fun p : ℝ × N ↦ L p.2 ^ 2) _ _
      fun p ↦ sq_pos_of_ne_zero (hL₀ p.2), ContMDiffNondegenerateMetric.signature_prodTangentSpace,
    ContMDiffRiemannianMetric.signature_toNondegenerateMetric, signature_timeLineMetric]
  simp

/-- The **static spacetime** with lapse `L` and spatial metric `h`: the Lorentzian metric
`-L(y)² dt² + h` of class `C^k` on `ℝ × N`, for a nowhere vanishing function `L : N → ℝ` and a
Riemannian metric `h` on `N` of class `C^k`. -/
def staticMetric (L : N → ℝ) (hL : ContMDiff J 𝓘(ℝ) k L) (hL₀ : ∀ y, L y ≠ 0)
    (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) :
    LorentzianMetric (𝓘(ℝ).prod J) (ℝ × N) k :=
  ⟨staticNondegenerateMetric L hL hL₀ h,
    (ContMDiffNondegenerateMetric.isLorentzian_iff_signature _).mpr fun p ↦ by
      rw [signature_staticNondegenerateMetric]⟩

variable {L : N → ℝ} (hL : ContMDiff J 𝓘(ℝ) k L) (hL₀ : ∀ y, L y ≠ 0)
  (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))

/-- The underlying nondegenerate metric of `staticMetric` is `staticNondegenerateMetric`. -/
private theorem val_staticMetric :
    (staticMetric L hL hL₀ h).val = staticNondegenerateMetric L hL hL₀ h :=
  (rfl)

/-- The static metric pairs tangent vectors `(s, v)` and `(t, w)` at `(τ, y)` to
`-L(y)² s t + h(v, w)`. -/
@[simp]
theorem staticMetric_apply (p : ℝ × N) (v w : TangentSpace (𝓘(ℝ).prod J) p) :
    staticMetric L hL hL₀ h p v w =
      -(L p.2 ^ 2 * (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        h.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [← LorentzianMetric.val_apply, val_staticMetric, staticNondegenerateMetric,
    ContMDiffNondegenerateMetric.rescale_apply, ContMDiffNondegenerateMetric.prodTangentSpace_apply,
    LorentzianMetric.val_apply, timeLineMetric_apply,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply, ContMDiffRiemannianMetric.rescale_inner]
  field_simp [hL₀ p.2]

/-- The static metric has signature `(dim N, 1)` at every point. -/
@[simp]
theorem signature_staticMetric (p : ℝ × N) :
    (staticMetric L hL hL₀ h).val.signature p = (Module.finrank ℝ F, 1) :=
  signature_staticNondegenerateMetric L hL hL₀ h p

/-- With lapse `1`, the static metric is the Robertson–Walker metric with scale factor `1`, the
orthogonal product of the time line and the spatial metric. -/
theorem staticMetric_one :
    staticMetric (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) h =
      robertsonWalkerMetric (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero) h :=
  Subtype.ext <| ContMDiffNondegenerateMetric.ext fun p v w ↦ by
    rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply, staticMetric_apply,
      robertsonWalkerMetric_apply]
    simp

/-! ### The time orientation -/

/-- The timelike vector field `∂_t` of a static spacetime: the field `(∂_t, 0)` on `ℝ × N`. -/
def staticTimeField : (staticMetric L hL hL₀ h).TimelikeVectorField where
  toFun := prodVectorField
    (LorentzianMetric.TimelikeVectorField.const (timeLineMetric k) 1 isTimelike_timeLineMetric_one)
    0
  -- The same field `(∂_t, 0)` is the lift of `∂_t` to the Robertson–Walker spacetime.
  continuous_toFun := by
    simpa only [LorentzianMetric.TimelikeVectorField.warpedProd_apply] using
      ((LorentzianMetric.TimelikeVectorField.const (timeLineMetric k) 1
        isTimelike_timeLineMetric_one).warpedProd contMDiff_const (fun _ ↦ one_ne_zero)
          h).continuous
  isTimelike_toFun p := by
    rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
      staticMetric_apply, tangentSpaceProdEquiv_prodVectorField,
      LorentzianMetric.TimelikeVectorField.const_apply, NormedSpace.fromTangentSpace_apply]
    simpa using sq_pos_of_ne_zero (hL₀ p.2)

/-- The field `∂_t` of a static spacetime is `(∂_t, 0)`, with `∂_t = 1` on the time line. -/
@[simp]
theorem staticTimeField_apply (p : ℝ × N) :
    staticTimeField hL hL₀ h p =
      prodVectorField (LorentzianMetric.TimelikeVectorField.const (timeLineMetric k) 1
        isTimelike_timeLineMetric_one) 0 p :=
  (rfl)

/-- Pairing with `∂_t` is `-L²` times the time component. -/
theorem staticMetric_apply_staticTimeField (p : ℝ × N)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    staticMetric L hL hL₀ h p v (staticTimeField hL hL₀ h p) =
      -(L p.2 ^ 2 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) := by
  rw [staticMetric_apply, staticTimeField_apply, tangentSpaceProdEquiv_prodVectorField,
    LorentzianMetric.TimelikeVectorField.const_apply,
    NormedSpace.fromTangentSpace_apply (p.1) (1 : ℝ)]
  simp

/-- The time orientation `[∂_t]` of a static spacetime. -/
def staticTimeOrientation : (staticMetric L hL hL₀ h).TimeOrientation :=
  .mk (staticTimeField hL hL₀ h)

/-- The time orientation `[∂_t]` of a static spacetime is the class of the field `∂_t`. -/
theorem staticTimeOrientation_eq_mk :
    staticTimeOrientation hL hL₀ h = .mk (staticTimeField hL hL₀ h) :=
  (rfl)

instance : Nonempty (staticMetric L hL hL₀ h).TimeOrientation :=
  ⟨staticTimeOrientation hL hL₀ h⟩

/-- **Future-directed causal vectors of a static spacetime.** A tangent vector is future-directed
causal for `[∂_t]` exactly when it is causal and its time component is positive. -/
theorem isFutureCausal_staticTimeOrientation_iff {p : ℝ × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (staticTimeOrientation hL hL₀ h).IsFutureCausal v ↔
      (staticMetric L hL hL₀ h p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := by
  rw [staticTimeOrientation_eq_mk, LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff,
    staticMetric_apply_staticTimeField, neg_lt_zero, mul_pos_iff_of_pos_left
      (sq_pos_of_ne_zero (hL₀ p.2))]

/-- **Future-directed timelike vectors of a static spacetime.** A tangent vector is future-directed
timelike for `[∂_t]` exactly when it is timelike and its time component is positive. -/
theorem isFutureTimelike_staticTimeOrientation_iff {p : ℝ × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (staticTimeOrientation hL hL₀ h).IsFutureTimelike v ↔
      (staticMetric L hL hL₀ h p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := by
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    isFutureCausal_staticTimeOrientation_iff]
  exact ⟨fun hv ↦ ⟨hv.1, hv.2.2⟩, fun hv ↦ ⟨hv.1, hv.1.isCausal, hv.2⟩⟩

end TauCeti.Manifold
