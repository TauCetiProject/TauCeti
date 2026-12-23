/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of integral curves on parameter sets

On any parameter set, `IsMIntegralCurveOn.contMDiffOn_one` gives C¹ regularity
from continuity of the field along the curve, even on manifolds with boundary.

An integral curve gains one derivative when its vector field is `C^n` within the curve image.
This holds on arbitrary parameter sets, including at closed interval endpoints. The atlas need
only be `C¹`. As in `ContMDiffWithinAt`, higher orders are read in the preferred charts at each
point when the atlas itself has lower regularity.

The field evaluated along the curve gives its velocity lift. At each order, composing the
field with the curve and applying `TauCeti.Manifold.contMDiffWithinAt_succ_of_hasMFDerivWithinAt`
gives the next order of regularity.

## Main results

* `IsMIntegralCurveOn.contMDiffWithinAt_succ`: the pointwise result for finite and smooth orders.
* `TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn`: regularity on arbitrary parameter sets.
* `TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt`: local `C²` regularity.
* `TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve` and
  `TauCeti.Manifold.contMDiff_of_isMIntegralCurve`: all-time finite-order and smooth regularity.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ} {t : ℝ}

/-- An integral curve is C¹ on any parameter set if the field along it is continuous.
The field supplies the prescribed velocity, including at isolated parameters. -/
theorem _root_.IsMIntegralCurveOn.contMDiffOn_one (hγ : IsMIntegralCurveOn γ v s)
    (hv : ContinuousOn (fun t ↦ (⟨γ t, v (γ t)⟩ : TangentBundle I M)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s :=
  fun t ht ↦ contMDiffWithinAt_succ_of_hasMFDerivWithinAt (V := fun r ↦ v (γ r)) (n := 0)
    hγ ht (contMDiffOn_zero_iff.mpr hv t ht)

/-- At a parameter `t ∈ s`, an integral curve gains one derivative over the field.
Regularity of the field within the curve image at `γ t` suffices. -/
theorem _root_.IsMIntegralCurveOn.contMDiffWithinAt_succ {n : ℕ∞}
    (hγ : IsMIntegralCurveOn γ v s) (ht : t ∈ s)
    (hv : ContMDiffWithinAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))
      (γ '' s) (γ t)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I (n + 1) γ s t := by
  suffices ∀ k : ℕ, k ≤ n + 1 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I k γ s t by
    exact_mod_cast contMDiffWithinAt_iff_nat.mpr this
  intro k hk
  induction k with
  | zero => exact contMDiffOn_zero_iff.mpr hγ.continuousOn t ht
  | succ k ih =>
    have hkn : (k : ℕ∞) ≤ n := by simpa using hk
    apply contMDiffWithinAt_succ_of_hasMFDerivWithinAt (n := k) (V := fun r ↦ v (γ r)) hγ ht
    exact (hv.of_le (mod_cast hkn)).comp t (ih (hkn.trans le_self_add)) (mapsTo_image _ _)

/-- An integral curve is `C^(n + 1)` on any parameter set if the vector field is `C^n`
within the curve image. This includes closed interval endpoints. -/
theorem contMDiffOn_succ_of_isMIntegralCurveOn (n : ℕ∞) (hγ : IsMIntegralCurveOn γ v s)
    (hv : ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ '' s)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1) γ s :=
  fun _ ht ↦ hγ.contMDiffWithinAt_succ ht (hv _ (mem_image_of_mem γ ht))

/-- An integral curve is `C²` within any parameter set when the vector field is `C¹`
at every point of the curve image. -/
theorem contMDiffOn_two_of_isMIntegralCurveOn (hγ : IsMIntegralCurveOn γ v s)
    (hv : ∀ t ∈ s, ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
  fun t ht ↦ hγ.contMDiffWithinAt_succ (n := 1) ht (hv t ht).contMDiffWithinAt

/-- A local integral curve is `C²` at its initial parameter if the vector field is `C¹`
at the corresponding point of the curve. -/
theorem contMDiffAt_two_of_isMIntegralCurveAt (hγ : IsMIntegralCurveAt γ v t)
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t := by
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  exact (hγs.contMDiffWithinAt_succ (n := 1) (mem_of_mem_nhds hs)
    hv.contMDiffWithinAt).contMDiffAt hs

/-- An integral curve of a `C^n` vector field is `C^(n + 1)`. -/
theorem contMDiff_succ_of_isMIntegralCurve (n : ℕ∞) (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1) γ :=
  contMDiffOn_univ.mp (contMDiffOn_succ_of_isMIntegralCurveOn n
    (hγ.isMIntegralCurveOn univ) hv.contMDiffOn)

/-- An integral curve of a smooth vector field is smooth. -/
theorem contMDiff_of_isMIntegralCurve (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  contMDiff_succ_of_isMIntegralCurve ⊤ hγ hv

end TauCeti.Manifold
