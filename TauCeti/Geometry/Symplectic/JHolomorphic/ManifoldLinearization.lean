/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ManifoldLinearization.Coordinates
import TauCeti.Topology.VectorBundle.Pullback

/-!
# The manifold Cauchy–Riemann linearization

The linearization of the Cauchy–Riemann operator at a pseudoholomorphic curve takes an ambient
section along the curve to a one-form with values in its pullback tangent bundle. The preferred
chart formula at a point `x` agrees with the formula in the preferred charts at a fixed point
`b` and at its image `f b`, whenever `x` and `f x` lie in their domains.
Consequently smooth sections have smooth images, including through critical points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (linearization of the Cauchy–Riemann operator).
-/

public noncomputable section

open Bundle FiberBundle ContinuousLinearMap Filter Set
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

local notation "TS" => (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)
local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The normalized ambient linearization as a one-form in the pullback tangent fibre, computed in
the preferred charts at the evaluation point. The formula is total. It is independent of the
charts, and smooth in the evaluation point, only along a pseudoholomorphic curve; its ordinary
chart derivatives are intrinsic only away from the boundary of the target, so the chart-change
and smoothness results about it assume `I.Boundaryless`. -/
def manifoldCauchyRiemannLinearization (J : SmoothAlmostComplexStructure I N)
    (ξ : ∀ y : S, V y) (x : S) : ℂ →L[ℝ] V x :=
  (trivializationAt E V x).symmL ℝ x ∘L
    normalizedCauchyRiemannLinearization j (J.inChart (f x))
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) (ambientSectionInExtChartAt f ξ x)
      (extChartAt 𝓘(ℝ, ℂ) x x)

/-- In the preferred charts at the evaluation point the native ambient value agrees with
the coordinate linearization. -/
theorem manifoldCauchyRiemannLinearization_apply (J : SmoothAlmostComplexStructure I N)
    (ξ : ∀ y : S, V y) (x : S) (v : ℂ) :
    manifoldCauchyRiemannLinearization f J ξ x v =
      (normalizedCauchyRiemannLinearization j (J.inChart (f x))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) (ambientSectionInExtChartAt f ξ x)
        (extChartAt 𝓘(ℝ, ℂ) x x) v : V x) := by
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he (w : V x) : e.continuousLinearMapAt ℝ x w = w :=
    (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx w).trans
      (tangentCoordChange_self (I := I) (mem_extChartAt_source (f x)))
  have hs (w : E) : e.symmL ℝ x w = (w : V x) :=
    (congrArg (e.symmL ℝ x) (he w)).symm.trans (e.symmL_continuousLinearMapAt hx w)
  exact hs _

/-- The linearization respects real scaling of the ambient section. -/
@[simp]
theorem manifoldCauchyRiemannLinearization_smul (J : SmoothAlmostComplexStructure I N)
    (c : ℝ) (ξ : ∀ y : S, V y) (x : S) :
    manifoldCauchyRiemannLinearization f J (c • ξ) x =
      c • manifoldCauchyRiemannLinearization f J ξ x := by
  rw [manifoldCauchyRiemannLinearization, manifoldCauchyRiemannLinearization,
    ambientSectionInExtChartAt_smul, normalizedCauchyRiemannLinearization_smul, comp_smul]

variable [IsManifold 𝓘(ℂ) ∞ S]

/-- The linearization is additive on smooth ambient sections. -/
@[simp]
theorem manifoldCauchyRiemannLinearization_add (J : SmoothAlmostComplexStructure I N)
    {ξ η : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)))
    (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (η y))) (x : S) :
    manifoldCauchyRiemannLinearization f J (ξ + η) x =
      manifoldCauchyRiemannLinearization f J ξ x + manifoldCauchyRiemannLinearization f J η x := by
  obtain ⟨hU, hxU, -, -⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff x
  have hd {ζ : ∀ y : S, V y} (hζ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ζ y))) :
      DifferentiableAt ℝ (ambientSectionInExtChartAt f ζ x) (extChartAt 𝓘(ℝ, ℂ) x x) :=
    ((contDiffOn_ambientSectionInExtChartAt f hζ x).contDiffAt
      (hU.mem_nhds hxU)).differentiableAt (by simp)
  rw [manifoldCauchyRiemannLinearization, manifoldCauchyRiemannLinearization,
    manifoldCauchyRiemannLinearization, ambientSectionInExtChartAt_add,
    normalizedCauchyRiemannLinearization_add _ _ _ _ _ _ (hd hξ) (hd hη), comp_add]

variable [I.Boundaryless]

/-- Along a pseudoholomorphic curve, the coordinates of the native ambient operator at a point of
a fixed chart equal the normalized first-order expression in that fixed chart. -/
theorem inCoordinates_manifoldCauchyRiemannLinearization
    (J : SmoothAlmostComplexStructure I N)
    (hJu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) {b x : S}
    (hb : x ∈ (extChartAt 𝓘(ℝ, ℂ) b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    inCoordinates ℂ TS E V b x b x (manifoldCauchyRiemannLinearization f J ξ x) =
      normalizedCauchyRiemannLinearization j (J.inChart (f b))
        (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (ambientSectionInExtChartAt f ξ b)
          (extChartAt 𝓘(ℝ, ℂ) b x) := by
  have hb' : x ∈ (chartAt ℂ b).source := by simpa only [extChartAt_source] using hb
  have hTarget : (trivializationAt E V b).continuousLinearMapAt ℝ x =
      (tangentCoordChange (E := E) I (f x) (f b) (f x) : V x →L[ℝ] E) := by
    -- The preferred pullback trivialization is the tangent chart pulled back along `f`.
    change ((trivializationAt E (TangentSpace I) (f b)).pullback f).continuousLinearMapAt ℝ x = _
    rw [Bundle.Trivialization.continuousLinearMapAt_pullback _ f x]
    exact TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (by simpa only [extChartAt_source] using hfb)
  have hSource : (trivializationAt ℂ TS b).symmL ℝ x =
      (tangentCoordChange (E := ℂ) 𝓘(ℝ, ℂ) b x x : ℂ →L[ℝ] TS x) :=
    TangentBundle.symmL_trivializationAt_eq_core hb'
  have hcov :=
    normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp
      f J hJu hξ hb hfb
  let A := normalizedCauchyRiemannLinearization j (J.inChart (f x))
    (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) (ambientSectionInExtChartAt f ξ x)
      (extChartAt 𝓘(ℝ, ℂ) x x)
  have hA (v : ℂ) : manifoldCauchyRiemannLinearization f J ξ x v = (A v : V x) :=
    manifoldCauchyRiemannLinearization_apply f J ξ x v
  ext v
  have h_coord :
      inCoordinates ℂ TS E V b x b x (manifoldCauchyRiemannLinearization f J ξ x) v =
        tangentCoordChange I (f x) (f b) (f x)
          (A (tangentCoordChange 𝓘(ℝ, ℂ) b x x v)) := by
    unfold ContinuousLinearMap.inCoordinates
    rw [hTarget, hSource]
    exact congrArg (tangentCoordChange I (f x) (f b) (f x))
      (hA (tangentCoordChange 𝓘(ℝ, ℂ) b x x v))
  have hAcov : A = _ := hcov
  rw [h_coord, DFunLike.congr_fun hAcov]
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (I := I) ⟨⟨hfb, mem_extChartAt_source (f x)⟩, hfb⟩,
    tangentCoordChange_self (I := I) hfb,
    tangentCoordChange_comp (I := 𝓘(ℝ, ℂ)) ⟨⟨hb, mem_extChartAt_source x⟩, hb⟩,
    tangentCoordChange_self (I := 𝓘(ℝ, ℂ)) hb]

/-- Along a pseudoholomorphic curve, the linearization of a smooth ambient section is a smooth
one-form. -/
theorem contMDiff_manifoldCauchyRiemannLinearization
    (J : SmoothAlmostComplexStructure I N)
    (hJu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    {ξ : ∀ y : S, V y}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] E) (E := fun y ↦ TS y →L[ℝ] V y) x
        (manifoldCauchyRiemannLinearization f J ξ x)) := by
  intro b
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨hU, hbU, _, _⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff b
  let g := normalizedCauchyRiemannLinearization j (J.inChart (f b))
    (writtenInExtChartAt 𝓘(ℝ, ℂ) I b f) (ambientSectionInExtChartAt f ξ b)
  have hg : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, ℂ) b b) :=
    (contDiffOn_normalizedCauchyRiemannLinearization_writtenInExtChartAt f J hξ b
      ).contDiffAt (hU.mem_nhds hbU)
  refine (hg.contMDiffAt.comp b contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  have hb := (isOpen_extChartAt_source b).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) b)
  have hfb := f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (f b)).mem_nhds (mem_extChartAt_source (I := I) (f b)))
  filter_upwards [hb, hfb] with x hx hfx
  rw [hom_trivializationAt_apply]
  exact inCoordinates_manifoldCauchyRiemannLinearization f J hJu hξ hx hfx

end TauCeti
