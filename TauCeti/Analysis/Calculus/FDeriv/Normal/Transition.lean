/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.LinearAlgebra.Prod

/-!
# Normal derivative of a plane-preserving change of coordinates

For a differentiable coordinate change between products preserving the zero-normal planes near
the base point, the tangent-to-normal block of the derivative vanishes. Differentiating the
local inverse identities shows that the normal blocks of the derivative and inverse derivative
are inverse continuous linear maps. In particular, when the inverse change of coordinates is
differentiable at the image of the point, the derivative of the normal-coordinate function on a
transverse slice is a continuous linear equivalence.

This is the differential input for comparing positively oriented normal fibres across
holomorphic coordinate charts.

## References

* Adapted from
  [Paul-Lez/HodgeConjecture, HolomorphicNormalTransition.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/HolomorphicNormalTransition.lean).
-/

public section

open Filter Topology

variable {𝕜 E N E' N' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup N'] [NormedSpace 𝕜 N']

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph (E × N) (E' × N')) {a : E}
  (ha : (a, 0) ∈ e.source)
  (hplane : ∀ᶠ p in 𝓝 (a, 0), (e p).2 = 0 ↔ p.2 = 0)
  (he : DifferentiableAt 𝕜 e (a, 0)) (hei : DifferentiableAt 𝕜 e.symm (e (a, 0)))

/-- The normal derivative of a differentiable change of coordinates preserving the zero-normal
plane near the base point is a continuous linear equivalence if the inverse change of coordinates
is differentiable. -/
noncomputable def normalFDerivEquiv : N ≃L[𝕜] N' := by
  let A := fderiv 𝕜 e (a, 0)
  let B := fderiv 𝕜 e.symm (e (a, 0))
  have hA : ∀ v : E, (A (v, 0)).2 = 0 := by
    intro v
    apply he.hasFDerivAt.snd_apply_inl_eq_zero_of_eventuallyEq_const (c := 0) _ v
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hplane] with w hw
    exact hw.2 rfl
  have hB : ∀ v : E', (B (v, 0)).2 = 0 := by
    have hcenter : e (a, 0) = ((e (a, 0)).1, (0 : N')) :=
      Prod.ext rfl (hplane.self_of_nhds.2 rfl)
    have hder := hei.hasFDerivAt
    rw [hcenter] at hder
    have hback := (e.tendsto_symm ha).eventually hplane
    have hright := e.eventually_right_inverse' ha
    rw [hcenter] at hback hright
    have hzero : ∀ᶠ w in 𝓝 (e (a, 0)).1, (e.symm (w, 0)).2 = 0 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hback,
        (continuousAt_id.prodMk continuousAt_const).eventually hright] with w hw hi
      exact hw.1 (congrArg Prod.snd hi)
    intro v
    simpa only [B, ← hcenter] using hder.snd_apply_inl_eq_zero_of_eventuallyEq_const hzero v
  have hBA : B.comp A = ContinuousLinearMap.id 𝕜 (E × N) :=
    e.fderiv_symm_comp_fderiv_of_mem_source ha he hei
  have hAB : A.comp B = ContinuousLinearMap.id 𝕜 (E' × N') :=
    e.fderiv_comp_fderiv_symm_of_mem_source ha he hei
  let C := (ContinuousLinearMap.snd 𝕜 E' N').comp (A.comp (ContinuousLinearMap.inr 𝕜 E N))
  let D := (ContinuousLinearMap.snd 𝕜 E N).comp (B.comp (ContinuousLinearMap.inr 𝕜 E' N'))
  exact ContinuousLinearEquiv.ofContinuousLinearMap C D
    (ContinuousLinearMap.ext (LinearMap.snd_block_leftInverse
      (congrArg ContinuousLinearMap.toLinearMap hAB : A.toLinearMap.comp B.toLinearMap = _) hA))
    (ContinuousLinearMap.ext (LinearMap.snd_block_leftInverse
      (congrArg ContinuousLinearMap.toLinearMap hBA : B.toLinearMap.comp A.toLinearMap = _) hB))

/-- The normal derivative equivalence is the normal component of the full derivative on a normal
vector. -/
@[simp] theorem normalFDerivEquiv_apply (v : N) :
    e.normalFDerivEquiv ha hplane he hei v = (fderiv 𝕜 e (a, 0) (0, v)).2 := by
  unfold normalFDerivEquiv
  rfl

/-- The inverse normal derivative equivalence is the normal component of the inverse transition's
derivative. -/
@[simp] theorem normalFDerivEquiv_symm_apply (v : N') :
    (e.normalFDerivEquiv ha hplane he hei).symm v =
      (fderiv 𝕜 e.symm (e (a, 0)) (0, v)).2 := by
  unfold normalFDerivEquiv
  rfl

/-- The normal component of the coordinate transition restricted to a normal slice has derivative
given by the normal derivative equivalence. -/
theorem hasFDerivAt_normalFDerivEquiv :
    HasFDerivAt (fun v : N ↦ (e (a, v)).2)
      (e.normalFDerivEquiv ha hplane he hei).toContinuousLinearMap 0 := by
  have h := (ContinuousLinearMap.snd 𝕜 E' N').hasFDerivAt.comp (0 : N)
    (he.hasFDerivAt.comp (0 : N) (hasFDerivAt_prodMk_right a 0))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe] using
      (e.normalFDerivEquiv_apply ha hplane he hei v).symm

end OpenPartialHomeomorph
