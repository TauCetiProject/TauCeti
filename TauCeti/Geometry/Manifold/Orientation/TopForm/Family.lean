/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.TopForm
import Mathlib.Topology.Instances.Sign
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Orientations of continuous families of nowhere-vanishing top forms

A nowhere-vanishing continuous top form orients the manifold
(`TauCeti.Manifold.Orientation.ofTopForm`). This file shows that the orientation does not change
along a family of such forms while the parameter stays in a preconnected set on which the forms
depend continuously on it: evaluated on a fixed tangent basis, the forms give a continuous
nowhere-vanishing function of the parameter, which has constant sign. Continuity in the parameter is
needed only at each point of the manifold separately, and the forms need be nowhere-vanishing only
for parameters in the set.

## Main results

* `TauCeti.Manifold.Orientation.ofTopForm_eq_of_forall_continuousOn`: two members of a family of
  nowhere-vanishing top forms define the same orientation if their parameters lie in a preconnected
  set on which the family is continuous.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Proposition 15.5.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ}

/-- **The orientation is constant along a continuous family of top forms.** Let `S` be a
preconnected set of parameters, let `θ_p` be nowhere-vanishing continuous top forms for `p ∈ S`, and
let `p ↦ θ_p x` be continuous on `S` for every `x`. Then all the `θ_p` with `p ∈ S` define the same
orientation. Nothing is assumed of the forms `θ_p` with `p ∉ S`. -/
theorem ofTopForm_eq_of_forall_continuousOn {P : Type*} [TopologicalSpace P] {S : Set P}
    (hS : IsPreconnected S) (hk : Module.finrank ℝ E = k) {θ : P → RoughForm I M ℝ k}
    (hθ : ∀ p ∈ S, IsSmoothForm I 0 (θ p)) (h0 : ∀ p ∈ S, ∀ x, θ p x ≠ 0)
    (hc : ∀ x, ContinuousOn (fun p ↦ θ p x) S) {p q : P} (hp : p ∈ S) (hq : q ∈ S) :
    ofTopForm hk (θ p) (hθ p hp) (h0 p hp) = ofTopForm hk (θ q) (hθ q hq) (h0 q hq) := by
  ext x
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x)
    ((finrank_tangentSpace (I := I) x).trans hk)
  -- The form evaluated on a fixed basis cannot change sign along a preconnected set.
  have hsign : SignType.sign (θ p x b) = SignType.sign (θ q x b) :=
    hS.sign_eq_of_continuousOn ((hc x).eval_const (b : Fin k → TangentSpace I x))
      (fun t ht ↦ ((θ t x).map_basis_ne_zero_iff b).2 (h0 t ht x)) hp hq
  refine (b.eq_iff_eq_orientation_iff _ _).2 ?_
  simp only [eq_comm (b := b.orientation), orientation_eq_orientationAt_ofTopForm_iff,
    ← sign_eq_one_iff, hsign]

end TauCeti.Manifold.Orientation
