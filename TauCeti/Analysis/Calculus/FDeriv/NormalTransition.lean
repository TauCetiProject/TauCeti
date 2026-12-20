/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Normal derivative of a plane-preserving change of coordinates

For a differentiable coordinate change between products preserving the zero-normal planes, the
tangent-to-normal block of the derivative vanishes. Differentiating the local inverse identities
shows that the normal blocks of the derivative and inverse derivative are inverse continuous
linear maps. In particular, when the inverse change of coordinates is differentiable at the
image of the point, the derivative of the normal-coordinate function on a transverse slice is
a continuous linear equivalence.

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

/-- If the normal component of a differentiable map is locally constant on the zero-normal plane,
the tangent-to-normal block of its derivative vanishes. -/
theorem HasFDerivAt.snd_apply_inl_eq_zero_of_eventuallyEq_const {f : E × N → E' × N'}
    {A : (E × N) →L[𝕜] (E' × N')} {a : E}
    (hf : HasFDerivAt f A (a, 0))
    {c : N'} (hplane : ∀ᶠ v in 𝓝 a, (f (v, 0)).2 = c) (v : E) : (A (v, 0)).2 = 0 := by
  have hc := (ContinuousLinearMap.snd 𝕜 E' N').hasFDerivAt.comp a
    (hf.comp a (ContinuousLinearMap.inl 𝕜 E N).hasFDerivAt)
  have hp : (fun v : E ↦ (f (v, 0)).2) =ᶠ[𝓝 a] fun _ ↦ c := hplane
  have heq := (hc.congr_of_eventuallyEq hp.symm).unique (hasFDerivAt_const c a)
  exact DFunLike.congr_fun heq v

namespace OpenPartialHomeomorph

private theorem snd_block_leftInverse {A : (E × N) →L[𝕜] (E' × N')}
    {B : (E' × N') →L[𝕜] (E × N)}
    (hBA : B.comp A = ContinuousLinearMap.id 𝕜 (E × N))
    (hBT : ∀ v : E', (B (v, 0)).2 = 0) :
    Function.LeftInverse (fun v : N' ↦ (B (0, v)).2) (fun v : N ↦ (A (0, v)).2) := by
  intro v
  have h : (B (A (0, v))).2 = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg Prod.snd (DFunLike.congr_fun hBA (0, v))
  have hs : A (0, v) = ((A (0, v)).1, 0) + (0, (A (0, v)).2) := by simp
  rw [hs, map_add, Prod.snd_add, hBT, zero_add] at h
  exact h

variable (e : OpenPartialHomeomorph (E × N) (E' × N')) {a : E}
  (ha : (a, 0) ∈ e.source)
  (hplane : ∀ p ∈ e.source, (e p).2 = 0 ↔ p.2 = 0)
  (he : DifferentiableAt 𝕜 e (a, 0)) (hei : DifferentiableAt 𝕜 e.symm (e (a, 0)))

/-- The normal derivative of a differentiable change of coordinates preserving the zero-normal
plane is a continuous linear equivalence if the inverse change of coordinates is differentiable. -/
noncomputable def normalFDerivEquiv : N ≃L[𝕜] N' := by
  let A := fderiv 𝕜 e (a, 0)
  let B := fderiv 𝕜 e.symm (e (a, 0))
  have hA : ∀ v : E, (A (v, 0)).2 = 0 := by
    intro v
    apply he.hasFDerivAt.snd_apply_inl_eq_zero_of_eventuallyEq_const (c := 0) _ v
    filter_upwards [(continuousAt_id.prodMk continuousAt_const)
      (e.open_source.mem_nhds ha)] with w hw
    exact (hplane (w, 0) hw).2 rfl
  have hB : ∀ v : E', (B (v, 0)).2 = 0 := by
    have hcenter : e (a, 0) = ((e (a, 0)).1, (0 : N')) :=
      Prod.ext rfl ((hplane (a, 0) ha).2 rfl)
    have hder := hei.hasFDerivAt
    rw [hcenter] at hder
    have htarget : ((e (a, 0)).1, (0 : N')) ∈ e.target := hcenter ▸ e.map_source ha
    have hzero : ∀ᶠ w in 𝓝 (e (a, 0)).1, (e.symm (w, 0)).2 = 0 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const)
        (e.open_target.mem_nhds htarget)] with w hw
      -- The preimage of the target open under the tangent inclusion is membership of `(w, 0)`.
      change (w, 0) ∈ e.target at hw
      apply (hplane (e.symm (w, 0)) (e.map_target hw)).1
      rw [e.right_inv hw]
    intro v
    simpa only [B, ← hcenter] using hder.snd_apply_inl_eq_zero_of_eventuallyEq_const hzero v
  have hBA : B.comp A = ContinuousLinearMap.id 𝕜 (E × N) := by
    have hi : (e.symm ∘ e) =ᶠ[𝓝 (a, (0 : N))] id := e.eventually_left_inverse ha
    exact ((hei.hasFDerivAt.comp (a, (0 : N)) he.hasFDerivAt).congr_of_eventuallyEq
      hi.symm).unique (hasFDerivAt_id _)
  have hAB : A.comp B = ContinuousLinearMap.id 𝕜 (E' × N') := by
    have hder : HasFDerivAt e A (e.symm (e (a, 0))) := by
      rw [e.left_inv ha]
      exact he.hasFDerivAt
    have hi : (e ∘ e.symm) =ᶠ[𝓝 (e (a, (0 : N)))] id := e.eventually_right_inverse' ha
    exact ((hder.comp (e (a, 0)) hei.hasFDerivAt).congr_of_eventuallyEq
      hi.symm).unique (hasFDerivAt_id _)
  exact
    { toLinearEquiv :=
        { toLinearMap := ((ContinuousLinearMap.snd 𝕜 E' N').comp
            (A.comp (ContinuousLinearMap.inr 𝕜 E N))).toLinearMap
          invFun := fun v ↦ (B (0, v)).2
          left_inv := snd_block_leftInverse hBA hB
          right_inv := snd_block_leftInverse hAB hA }
      continuous_toFun := ((ContinuousLinearMap.snd 𝕜 E' N').comp
        (A.comp (ContinuousLinearMap.inr 𝕜 E N))).continuous
      continuous_invFun := ((ContinuousLinearMap.snd 𝕜 E N).comp
        (B.comp (ContinuousLinearMap.inr 𝕜 E' N'))).continuous }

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
  convert h using 1 <;> rfl

end OpenPartialHomeomorph
