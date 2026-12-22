/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.Lorentzian.WarpedProd

/-!
# Robertson–Walker spacetimes over an open set of times

For an open set `U ⊆ ℝ` of times, in most cases an interval, a nowhere vanishing scale factor
`a : U → ℝ` and a Riemannian manifold `(N, h)`, the *Robertson–Walker spacetime* `U ×_a N` is
`U × N` with the Lorentzian metric `-dt² + a(t)² h`: the warped product of the restricted time line
`(U, -dt²)` with `(N, h)`. The scale factor need not extend to `ℝ`, nor be bounded or bounded away
from zero near the ends of `U`, as for models with a big bang. The spacetime is time oriented by
`∂_t`, and a tangent vector is future-directed causal exactly when it is causal and its time
component is positive. For `U = ℝ` see `TauCeti.Manifold.robertsonWalkerMetric`.

## Main definitions

* `TauCeti.Manifold.robertsonWalkerMetricOn`: the metric `-dt² + a(t)² h` on `U × N`.
* `TauCeti.Manifold.robertsonWalkerTimeOrientationOn`: its time orientation `[∂_t]`.

## Main results

* `TauCeti.Manifold.robertsonWalkerMetricOn_apply` and
  `TauCeti.Manifold.signature_robertsonWalkerMetricOn`: the pairing and the signature `(dim N, 1)`.
* `TauCeti.Manifold.isFutureCausal_robertsonWalkerTimeOrientationOn_iff` and
  `TauCeti.Manifold.isFutureTimelike_robertsonWalkerTimeOrientationOn_iff`: the future-directed
  causal and timelike vectors.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 12 (there with a connected three-dimensional fibre of constant curvature).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}
  {U : Opens ℝ}

/-- The **Robertson–Walker spacetime** `U ×_a N` over an open set `U` of times, with nowhere
vanishing scale factor `a : U → ℝ` and Riemannian fibre `(N, h)`, all of class `C^k`: the
Lorentzian metric `-dt² + a(t)² h` on `U × N`. -/
@[expose]
def robertsonWalkerMetricOn (a : U → ℝ) (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) k a) (ha₀ : ∀ t, a t ≠ 0)
    (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) :
    LorentzianMetric (𝓘(ℝ).prod J) (U × N) k :=
  ((timeLineMetric k).restrictOpenTangentSpace U).warpedProdTangentSpace a ha ha₀ h

variable {a : U → ℝ} (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) k a) (ha₀ : ∀ t, a t ≠ 0)
  (h : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))

/-- The Robertson–Walker spacetime over `U` is the Lorentzian warped product of the restricted
time line with the fibre. -/
theorem robertsonWalkerMetricOn_eq :
    robertsonWalkerMetricOn a ha ha₀ h =
      ((timeLineMetric k).restrictOpenTangentSpace U).warpedProdTangentSpace a ha ha₀ h :=
  (rfl)

/-- The Robertson–Walker metric pairs tangent vectors `(s, v)` and `(t, w)` at `(τ, y)` to
`-st + a(τ)² h(v, w)`. -/
@[simp]
theorem robertsonWalkerMetricOn_apply (p : U × N) (v w : TangentSpace (𝓘(ℝ).prod J) p) :
    robertsonWalkerMetricOn a ha ha₀ h p v w =
      -(NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
          NormedSpace.fromTangentSpace (p.1 : ℝ)
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        a p.1 ^ 2 * h.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [robertsonWalkerMetricOn_eq, LorentzianMetric.warpedProdTangentSpace_apply,
    LorentzianMetric.restrictOpenTangentSpace_apply, timeLineMetric_apply]

/-- A Robertson–Walker spacetime with `n`-dimensional fibre has signature `(n, 1)`. -/
@[simp]
theorem signature_robertsonWalkerMetricOn (p : U × N) :
    (robertsonWalkerMetricOn a ha ha₀ h).val.signature p = (Module.finrank ℝ F, 1) := by
  rw [robertsonWalkerMetricOn_eq, LorentzianMetric.val_warpedProdTangentSpace,
    ContMDiffNondegenerateMetric.signature_warpedProdTangentSpace,
    LorentzianMetric.val_restrictOpenTangentSpace,
    ContMDiffNondegenerateMetric.signature_restrictOpenTangentSpace, signature_timeLineMetric,
    ContMDiffRiemannianMetric.signature_toNondegenerateMetric, Prod.mk_add_mk, zero_add, add_zero]

/-- The time orientation `[∂_t]` of the Robertson–Walker spacetime `U ×_a N`. -/
def robertsonWalkerTimeOrientationOn : (robertsonWalkerMetricOn a ha ha₀ h).TimeOrientation :=
  ((timeLineTimeOrientation k).restrict U).warpedProd ha ha₀ h

/-- The time orientation `[∂_t]` of a Robertson–Walker spacetime over `U` is the lift of the
restriction to `U` of the time orientation `[∂_t]` of the time line. -/
theorem robertsonWalkerTimeOrientationOn_eq :
    robertsonWalkerTimeOrientationOn ha ha₀ h =
      ((timeLineTimeOrientation k).restrict U).warpedProd ha ha₀ h :=
  (rfl)

instance : Nonempty (robertsonWalkerMetricOn a ha ha₀ h).TimeOrientation :=
  ⟨robertsonWalkerTimeOrientationOn ha ha₀ h⟩

/-- **Future-directed causal vectors of a Robertson–Walker spacetime.** A tangent vector is
future-directed causal for `[∂_t]` exactly when it is causal and its time component is
positive. -/
theorem isFutureCausal_robertsonWalkerTimeOrientationOn_iff {p : U × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (robertsonWalkerTimeOrientationOn ha ha₀ h).IsFutureCausal v ↔
      (robertsonWalkerMetricOn a ha ha₀ h p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) :=
  (LorentzianMetric.TimeOrientation.isFutureCausal_warpedProd_iff ha ha₀ h).trans
    (and_congr_right' (LorentzianMetric.TimeOrientation.isFutureCausal_restrict_iff.trans
      isFutureCausal_timeLineTimeOrientation_iff))

/-- **Future-directed timelike vectors of a Robertson–Walker spacetime.** A tangent vector is
future-directed timelike for `[∂_t]` exactly when it is timelike and its time component is
positive. -/
theorem isFutureTimelike_robertsonWalkerTimeOrientationOn_iff {p : U × N}
    {v : TangentSpace (𝓘(ℝ).prod J) p} :
    (robertsonWalkerTimeOrientationOn ha ha₀ h).IsFutureTimelike v ↔
      (robertsonWalkerMetricOn a ha ha₀ h p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace (p.1 : ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1 (tangentSpaceProdEquiv p v).1) :=
  (LorentzianMetric.TimeOrientation.isFutureTimelike_warpedProd_iff ha ha₀ h).trans
    (and_congr_right' (LorentzianMetric.TimeOrientation.isFutureCausal_restrict_iff.trans
      isFutureCausal_timeLineTimeOrientation_iff))

end TauCeti.Manifold
