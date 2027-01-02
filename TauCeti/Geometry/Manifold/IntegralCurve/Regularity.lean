/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.IntegralCurve.Velocity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of integral curves on parameter sets

An integral curve on a parameter set `s` gains one derivative over its vector field, for finite and
infinite orders. The field need only be `C^n` within the image of `s`. The manifold may have
boundary, and the curve may meet it. The set `s` is arbitrary, for example a closed interval: no
extension of the curve beyond its endpoints is assumed.

The velocity of the curve is the field evaluated along the curve, so it is as regular as the curve
up to order `n`. A curve whose velocity lift is `C^k` is `C^(k + 1)`
(`ContMDiffWithinAt.succ_of_eventually_hasMFDerivWithinAt`), and the order `n + 1` is reached one
step at a time. Applied to the geodesic spray, this removes the separate regularity assumption on
the projected curve in the spray characterization of geodesics.

The manifold need only be `C¹`, which is what the smoothness of a vector field as a map to the
tangent bundle needs to be stated. At each parameter `t` the smoothness of the field and of the
curve is then read in the preferred charts at `γ t`, and may depend on them. On a `C^(n + 1)`
manifold both notions are independent of the choice of charts.

Let `σ` be an integral curve of `X` on a parameter set with unique derivatives, and let `f` be a
map. If `X` is continuous and `df X` is, along `σ`, a tangent field along `f` which is `C¹` at the
points of `σ`, then `f ∘ σ` is `C²`, also where the curve meets the boundary.

## Main results

* `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`: regularity at one parameter.
* `TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn`: regularity on arbitrary parameter sets.
* `TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt`: local `C²` regularity.
* `TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve` and
  `TauCeti.Manifold.contMDiff_of_isMIntegralCurve`: regularity of curves defined for all time.
* `TauCeti.Manifold.contMDiffOn_comp_of_isMIntegralCurveOn`: `C²` regularity of the image of an
  integral curve under a map.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An integral curve on a parameter set `s` is `C^(n + 1)` within `s` at a parameter `t₀ ∈ s` if
the vector field is `C^n` at `γ t₀` within the image `γ '' s`. The point `γ t₀` may lie on the
boundary of the manifold.

The manifold need only be `C¹`. Both smoothness statements are then read in the preferred charts
at `γ t₀`; on a `C^(n + 1)` manifold they do not depend on the choice of charts. -/
theorem contMDiffWithinAt_succ_of_isMIntegralCurveOn (n : ℕ∞) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ} {t₀ : ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (ht₀ : t₀ ∈ s)
    (hv : ContMDiffWithinAt I I.tangent n (T% v) (γ '' s) (γ t₀)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I (n + 1) γ s t₀ := by
  -- If `γ` is `C^k` with `k ≤ n`, then so is its velocity `v ∘ γ`, and `γ` is `C^(k + 1)`.
  have step (k : ℕ∞) (hk : k ≤ n) (h : ContMDiffWithinAt 𝓘(ℝ, ℝ) I k γ s t₀) :
      ContMDiffWithinAt 𝓘(ℝ, ℝ) I (k + 1) γ s t₀ :=
    ((hv.of_le (mod_cast hk)).comp t₀ h (mapsTo_image γ s)).succ_of_eventually_hasMFDerivWithinAt
      (V := fun t ↦ v (γ t)) <| by
        rw [insert_eq_of_mem ht₀]
        exact eventually_nhdsWithin_of_forall hγ
  refine step n le_rfl (contMDiffWithinAt_iff_nat.mpr fun k ↦ ?_)
  induction k with
  | zero => exact fun _ ↦ contMDiffOn_zero_iff.mpr hγ.continuousOn t₀ ht₀
  | succ k ih =>
    intro hk
    have hk' : (k : ℕ∞) ≤ n := (Nat.cast_le.mpr k.le_succ).trans hk
    exact_mod_cast step k hk' (ih hk')

/-- An integral curve is `C^(n + 1)` within any parameter set `s` if the vector field is `C^n` on
the image `γ '' s`. The curve may meet the boundary of the manifold, which need only be `C¹`;
see `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`. -/
theorem contMDiffOn_succ_of_isMIntegralCurveOn (n : ℕ∞) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hv : ContMDiffOn I I.tangent n (T% v) (γ '' s)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1) γ s :=
  fun _ ht ↦ contMDiffWithinAt_succ_of_isMIntegralCurveOn n hγ ht (hv _ (mem_image_of_mem γ ht))

/-- An integral curve is `C²` within any parameter set `s` when the vector field is `C¹` on the
image `γ '' s`. This includes closed interval endpoints and points on the boundary of the
manifold. -/
theorem contMDiffOn_two_of_isMIntegralCurveOn [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hv : ContMDiffOn I I.tangent 1 (T% v) (γ '' s)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := by
  simpa [one_add_one_eq_two] using contMDiffOn_succ_of_isMIntegralCurveOn 1 hγ hv

/-- A local integral curve is `C²` at its initial parameter if the vector field is `C¹` at the
corresponding point within the image of the curve. -/
theorem contMDiffAt_two_of_isMIntegralCurveAt [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffWithinAt I I.tangent 1 (T% v) (range γ) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ := by
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  have h := contMDiffWithinAt_succ_of_isMIntegralCurveOn 1 hγs (mem_of_mem_nhds hs)
    (hv.mono (image_subset_range γ s))
  simpa [one_add_one_eq_two] using h.contMDiffAt hs

/-- An integral curve of a `C^n` vector field is `C^(n + 1)`. The manifold need only be `C¹`. If the
field is smooth only along the curve, use
`TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn` with `s = univ`. -/
theorem contMDiff_succ_of_isMIntegralCurve (n : ℕ∞) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v) (hv : CMDiff n (T% v)) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1) γ :=
  contMDiffOn_univ.mp
    (contMDiffOn_succ_of_isMIntegralCurveOn n (hγ.isMIntegralCurveOn univ) hv.contMDiffOn)

/-- An integral curve of an infinitely smooth vector field is infinitely smooth. The manifold need
only be `C¹`; see `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`. -/
theorem contMDiff_of_isMIntegralCurve [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v) (hv : CMDiff ∞ (T% v)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  contMDiff_succ_of_isMIntegralCurve ⊤ hγ hv

/-! ### Images of integral curves -/

section Image

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → M} {X : Π y : N, TangentSpace J y} {σ : ℝ → N} {s : Set ℝ}

/-- Let `σ` be an integral curve, on a set with unique derivatives, of a vector field `X` which is
continuous at the points of `σ`, and let `df X = V` along `σ` for a tangent field `V` along `f`
which is `C¹` at the points of `σ`. Then `f ∘ σ` is `C²`. -/
theorem contMDiffOn_comp_of_isMIntegralCurveOn [IsManifold I 2 M] [IsManifold J 1 N]
    {V : ∀ y, TangentSpace I (f y)}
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
    have h := hσd.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 0) <| by
      rw [contMDiffOn_zero_iff]
      refine ContinuousOn.congr (f := fun t ↦ (T% X) (σ t))
        (fun t ht ↦ (hX t ht).comp_continuousWithinAt (hσ t ht).continuousWithinAt) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]
    simpa using h
  -- The velocity `V ∘ σ` of `f ∘ σ` is then `C¹`.
  have h := MDifferentiableOn.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (I := I)
    (n := 1) (fun t ht ↦ (hf t ht).comp_mdifferentiableWithinAt t (hσd t ht)) <| by
      refine ContMDiffOn.congr
        (fun t ht ↦ (hV t ht).comp_contMDiffWithinAt t (hσ1 t ht)) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_comp_of_isMIntegralCurveOn hσ (hs t ht) ht (hf t ht), hfX t ht]
      rfl
  simpa [one_add_one_eq_two] using h

end Image

end TauCeti.Manifold
