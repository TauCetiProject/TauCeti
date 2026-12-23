/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pregeodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Images of integral curves as geodesics and pregeodesics

Let `f : N → M` be a map, `X` a vector field on `N` and `V` a tangent field along `f` with
`df X = V`. If `σ` is an integral curve of `X`, then `f ∘ σ` has velocity `V ∘ σ` and covariant
acceleration `(∇_X V) ∘ σ`, for `∇` differentiation along `f` (`CovariantDerivative.alongMap`).
Therefore `f ∘ σ` is a geodesic when `∇_X V = 0` along `σ`, and a pregeodesic when
`∇_X V = κ V` along `σ` with `κ ∘ σ` continuous and `V` without zeros on `σ`. For `f = id` this is
the statement that the integral curves of a vector field `X` on `M` with `∇_X X = 0` are geodesics.

The curves may meet the boundary of `N` or of `M`, and `V` need only be `C¹`, `X` continuous.

## Main results

* `TauCeti.Manifold.contMDiffOn_comp_of_isMIntegralCurveOn`: the image curve is `C²`.
* `TauCeti.Manifold.curveVelocityWithin_comp_of_isMIntegralCurveOn` and
  `CovariantDerivative.accelerationWithin_comp_of_isMIntegralCurveOn`: its velocity and
  acceleration.
* `CovariantDerivative.isGeodesicOn_comp_of_isMIntegralCurveOn` and
  `CovariantDerivative.isPregeodesicOn_comp_of_isMIntegralCurveOn`: geodesics and pregeodesics.
* `CovariantDerivative.accelerationWithin_of_isMIntegralCurveOn`,
  `CovariantDerivative.isPregeodesicOn_of_isMIntegralCurveOn` and
  `CovariantDerivative.isGeodesicOn_of_isMIntegralCurveOn`: the integral curves of a vector field
  on `M`.
-/

public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → M} {X : Π y : N, TangentSpace J y} {V : ∀ y, TangentSpace I (f y)}
  {σ : ℝ → N} {s : Set ℝ}

namespace TauCeti.Manifold

/-- The image of an integral curve of `X` under `f` has velocity `df X`. -/
theorem curveVelocityWithin_comp_of_isMIntegralCurveOn (hσ : IsMIntegralCurveOn σ X s)
    (hs : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s) (hf : MDifferentiableAt J I f (σ t)) :
    curveVelocityWithin I (f ∘ σ) s t = mfderiv J I f (σ t) (X (σ t)) := by
  rw [curveVelocityWithin_map hf (hs t ht) (hσ t ht).mdifferentiableWithinAt,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]

/-- Let `σ` be an integral curve of a continuous vector field `X`, and let `df X = V` along `σ` for
a tangent field `V` along `f` which is `C¹` at the points of `σ`. Then `f ∘ σ` is `C²`. -/
theorem contMDiffOn_comp_of_isMIntegralCurveOn [IsManifold I 2 M] [IsManifold J 1 N]
    (hσ : IsMIntegralCurveOn σ X s) (hs : UniqueDiffOn ℝ s)
    (hX : ∀ t ∈ s, ContinuousAt (T% X) (σ t))
    (hV : ∀ t ∈ s, ContMDiffAt J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (V y)) (σ t))
    (hfX : ∀ t ∈ s, mfderiv J I f (σ t) (X (σ t)) = V (σ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 (f ∘ σ) s := by
  have hσd : MDifferentiableOn 𝓘(ℝ, ℝ) J σ s := fun t ht ↦ (hσ t ht).mdifferentiableWithinAt
  have hf (t : ℝ) (ht : t ∈ s) : MDifferentiableAt J I f (σ t) :=
    ((mdifferentiableAt_totalSpace_iff I _).mp ((hV t ht).mdifferentiableAt one_ne_zero)).1
  -- The velocity of `σ` is continuous, so `σ` is `C¹`.
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ) J 1 σ s := by
    have : IsManifold J ((0 : ℕ) + 1) N := by simpa using ‹IsManifold J 1 N›
    have h := contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 0) hs hσd <| by
      rw [Nat.cast_zero, contMDiffOn_zero_iff]
      refine ContinuousOn.congr (f := fun t ↦ (T% X) (σ t))
        (fun t ht ↦ (hX t ht).comp_continuousWithinAt (hσ t ht).continuousWithinAt) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]
    simpa using h
  -- The velocity `V ∘ σ` of `f ∘ σ` is then `C¹`.
  have : IsManifold I ((1 : ℕ) + 1) M := by simpa [one_add_one_eq_two] using ‹IsManifold I 2 M›
  have h := contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (I := I) (n := 1) hs
    (fun t ht ↦ (hf t ht).comp_mdifferentiableWithinAt t (hσd t ht)) <| by
      rw [Nat.cast_one]
      refine ContMDiffOn.congr
        (fun t ht ↦ (hV t ht).comp_contMDiffWithinAt t (hσ1 t ht)) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_comp_of_isMIntegralCurveOn hσ hs ht (hf t ht), hfX t ht]
      rfl
  simpa [one_add_one_eq_two] using h

end TauCeti.Manifold

namespace CovariantDerivative

variable [FiniteDimensional ℝ E]

/-- The image under `f` of an integral curve `σ` of `X` with `df X = V` along `σ` has covariant
acceleration `∇_X V`, the covariant derivative of `V` along `f`. -/
theorem accelerationWithin_comp_of_isMIntegralCurveOn [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hσ : IsMIntegralCurveOn σ X s) (hs : UniqueDiffOn ℝ s)
    (hf : ∀ t ∈ s, MDifferentiableAt J I f (σ t))
    (hfX : ∀ t ∈ s, mfderiv J I f (σ t) (X (σ t)) = V (σ t)) {t : ℝ} (ht : t ∈ s)
    (hV : MDifferentiableAt J I.tangent
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (V y)) (σ t)) :
    cov.accelerationWithin (f ∘ σ) s t = cov.alongMap J f V (σ t) (X (σ t)) := by
  have hvel (r : ℝ) (hr : r ∈ s) : curveVelocityWithin I (f ∘ σ) s r = V (σ r) := by
    rw [curveVelocityWithin_comp_of_isMIntegralCurveOn hσ hs hr (hf r hr), hfX r hr]
  rw [accelerationWithin_def, alongCurveWithin_congr cov (f ∘ σ) (W := fun r ↦ V (σ r)) _
      (Filter.eventually_of_mem self_mem_nhdsWithin hvel) (hvel t ht),
    ← alongMap_curveVelocityWithin f cov V (hσ t ht).mdifferentiableWithinAt hV,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]

section Image

variable [IsManifold I 2 M] [IsManifold J 1 N]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **Images of integral curves as pregeodesics.** Let `σ` be an integral curve of a continuous
vector field `X`, and let `V` be a tangent field along `f`, `C¹` at the points of `σ`, with
`df X = V ≠ 0` and `∇_X V = κ V` along `σ`, where `κ ∘ σ` is continuous. Then `f ∘ σ` is a
pregeodesic. -/
theorem isPregeodesicOn_comp_of_isMIntegralCurveOn (hσ : IsMIntegralCurveOn σ X s)
    (hs : UniqueDiffOn ℝ s) (hX : ∀ t ∈ s, ContinuousAt (T% X) (σ t))
    (hV : ∀ t ∈ s, ContMDiffAt J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (V y)) (σ t))
    (hfX : ∀ t ∈ s, mfderiv J I f (σ t) (X (σ t)) = V (σ t)) (hV0 : ∀ t ∈ s, V (σ t) ≠ 0)
    {κ : N → ℝ} (hκ : ContinuousOn (κ ∘ σ) s)
    (hacc : ∀ t ∈ s, cov.alongMap J f V (σ t) (X (σ t)) = κ (σ t) • V (σ t)) :
    cov.IsPregeodesicOn (f ∘ σ) s := by
  have hf (t : ℝ) (ht : t ∈ s) : MDifferentiableAt J I f (σ t) :=
    ((mdifferentiableAt_totalSpace_iff I _).mp ((hV t ht).mdifferentiableAt one_ne_zero)).1
  have hvel (r : ℝ) (hr : r ∈ s) : curveVelocityWithin I (f ∘ σ) s r = V (σ r) := by
    rw [curveVelocityWithin_comp_of_isMIntegralCurveOn hσ hs hr (hf r hr), hfX r hr]
  refine ⟨hs, contMDiffOn_comp_of_isMIntegralCurveOn hσ hs hX hV hfX, fun t ht ↦ ?_,
    κ ∘ σ, hκ, fun t ht ↦ ?_⟩
  · rw [hvel t ht]
    exact hV0 t ht
  · rw [accelerationWithin_comp_of_isMIntegralCurveOn hσ hs hf hfX ht
      ((hV t ht).mdifferentiableAt one_ne_zero), hvel t ht]
    exact hacc t ht

/-- **Images of integral curves as geodesics.** Let `σ` be an integral curve of a continuous vector
field `X`, and let `V` be a tangent field along `f`, `C¹` at the points of `σ`, with `df X = V` and
`∇_X V = 0` along `σ`. Then `f ∘ σ` is a geodesic. -/
theorem isGeodesicOn_comp_of_isMIntegralCurveOn (hσ : IsMIntegralCurveOn σ X s)
    (hs : UniqueDiffOn ℝ s) (hX : ∀ t ∈ s, ContinuousAt (T% X) (σ t))
    (hV : ∀ t ∈ s, ContMDiffAt J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (V y)) (σ t))
    (hfX : ∀ t ∈ s, mfderiv J I f (σ t) (X (σ t)) = V (σ t))
    (hacc : ∀ t ∈ s, cov.alongMap J f V (σ t) (X (σ t)) = 0) :
    cov.IsGeodesicOn (f ∘ σ) s where
  uniqueDiffOn := hs
  contMDiffOn := contMDiffOn_comp_of_isMIntegralCurveOn hσ hs hX hV hfX
  accelerationWithin_eq_zero t ht := by
    rw [accelerationWithin_comp_of_isMIntegralCurveOn hσ hs (fun r hr ↦
      ((mdifferentiableAt_totalSpace_iff I _).mp ((hV r hr).mdifferentiableAt one_ne_zero)).1)
      hfX ht ((hV t ht).mdifferentiableAt one_ne_zero)]
    exact hacc t ht

end Image

/-! ### Integral curves of a vector field on `M` -/

section Ambient

variable {X : Π x : M, TangentSpace I x} {γ : ℝ → M}

/-- An integral curve `γ` of a vector field `X` on `M` has covariant acceleration `∇_X X`. -/
theorem accelerationWithin_of_isMIntegralCurveOn [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hγ : IsMIntegralCurveOn γ X s) (hs : UniqueDiffOn ℝ s) {t : ℝ} (ht : t ∈ s)
    (hX : MDiffAt (T% X) (γ t)) :
    cov.accelerationWithin γ s t = cov X (γ t) (X (γ t)) := by
  rw [← alongMap_id cov hX]
  exact accelerationWithin_comp_of_isMIntegralCurveOn (f := id) (V := X) hγ hs
    (fun _ _ ↦ mdifferentiableAt_id) (fun t _ ↦ by rw [mfderiv_id]; rfl) ht hX

variable [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- If `X` is a vector field on `M`, `C¹` and nonzero at the points of an integral curve `γ` of `X`,
and `∇_X X = κ X` along `γ` with `κ ∘ γ` continuous, then `γ` is a pregeodesic. -/
theorem isPregeodesicOn_of_isMIntegralCurveOn (hγ : IsMIntegralCurveOn γ X s)
    (hs : UniqueDiffOn ℝ s) (hX : ∀ t ∈ s, ContMDiffAt I I.tangent 1 (T% X) (γ t))
    (hX0 : ∀ t ∈ s, X (γ t) ≠ 0) {κ : M → ℝ} (hκ : ContinuousOn (κ ∘ γ) s)
    (hacc : ∀ t ∈ s, cov X (γ t) (X (γ t)) = κ (γ t) • X (γ t)) : cov.IsPregeodesicOn γ s := by
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  refine isPregeodesicOn_comp_of_isMIntegralCurveOn (f := id) (V := X) hγ hs
    (fun t ht ↦ (hX t ht).continuousAt) hX (fun t _ ↦ by rw [mfderiv_id]; rfl) hX0 hκ fun t ht ↦ ?_
  rw [alongMap_id cov ((hX t ht).mdifferentiableAt one_ne_zero)]
  exact hacc t ht

/-- **Integral curves of a geodesic vector field.** If `X` is a vector field on `M`, `C¹` at the
points of an integral curve `γ` of `X`, and `∇_X X = 0` along `γ`, then `γ` is a geodesic. -/
theorem isGeodesicOn_of_isMIntegralCurveOn (hγ : IsMIntegralCurveOn γ X s)
    (hs : UniqueDiffOn ℝ s) (hX : ∀ t ∈ s, ContMDiffAt I I.tangent 1 (T% X) (γ t))
    (hacc : ∀ t ∈ s, cov X (γ t) (X (γ t)) = 0) : cov.IsGeodesicOn γ s := by
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  refine isGeodesicOn_comp_of_isMIntegralCurveOn (f := id) (V := X) hγ hs
    (fun t ht ↦ (hX t ht).continuousAt) hX (fun t _ ↦ by rw [mfderiv_id]; rfl) fun t ht ↦ ?_
  rw [alongMap_id cov ((hX t ht).mdifferentiableAt one_ne_zero)]
  exact hacc t ht

end Ambient

end CovariantDerivative
