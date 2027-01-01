/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Pullback of harmonic functions under holomorphic maps

Let `f : ℂ → F` be harmonic at `m z` and let `m : ℂ → ℂ` be holomorphic on a neighborhood of `z`.
Then the pullback `f ∘ m` is harmonic at `z`. The proof uses the conformal covariance of the
planar Laplacian, `TauCeti.laplacian_comp_eq_norm_deriv_sq_smul`,

`Δ (f ∘ m) w = ‖deriv m w‖² • Δ f (m w)`,

on a neighborhood of `z`: holomorphy makes `m` smooth there, and `Δ f` vanishes near `m z`.

This is the coordinate-change law for harmonic functions on a Riemann surface: harmonicity of a
function read in one holomorphic chart is preserved when passing to another, because the
transition map between two holomorphic charts is holomorphic.

## Main results

* `InnerProductSpace.HarmonicAt.comp_analyticAt`: composing a harmonic function with a map
  holomorphic at the point gives a harmonic function.
* `InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd`: the same for functions harmonic on a
  neighborhood of the image of a set and maps holomorphic on a neighborhood of the set.

## References

* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 4, Section 6.1 (the Laplacian of a
  composition with an analytic function).
-/

public section

open Filter InnerProductSpace Laplacian Topology

namespace InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Pullback of a harmonic function along a holomorphic map.** If `f : ℂ → F` is harmonic at
`m z` and `m : ℂ → ℂ` is holomorphic on a neighborhood of `z`, then `f ∘ m` is harmonic at `z`. -/
theorem HarmonicAt.comp_analyticAt {f : ℂ → F} {m : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (m z)) (hm : AnalyticAt ℂ m z) :
    HarmonicAt (f ∘ m) z := by
  have hmC : ContDiffAt ℂ 2 m z := hm.contDiffAt
  refine ⟨hf.1.comp z (hmC.restrict_scalars ℝ), ?_⟩
  filter_upwards [hmC.eventually (by simp),
    hmC.continuousAt.tendsto.eventually hf.eventually] with w hwC hwf
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hwf.1 hwC, hwf.2.self_of_nhds]
  simp

/-- **Pullback of a harmonic function on a set along a holomorphic map.** If `f` is harmonic at
every point of `m '' U` and `m` is holomorphic on a neighborhood of every point of `U`, then
`f ∘ m` is harmonic at every point of `U`. -/
theorem HarmonicOnNhd.comp_analyticOnNhd {f : ℂ → F} {m : ℂ → ℂ} {U : Set ℂ}
    (hf : HarmonicOnNhd f (m '' U)) (hm : AnalyticOnNhd ℂ m U) :
    HarmonicOnNhd (f ∘ m) U := by
  intro z hz
  exact (hf (m z) ⟨z, hz, rfl⟩).comp_analyticAt (hm z hz)

end InnerProductSpace
