/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# The sign of an isomorphism is locally constant

Let `E` and `F` be real normed spaces, `E` finite-dimensional, oriented by `o` and `o'`. The sign
`Orientation.linearMapSign o o' L` of a continuous linear map `L : E → F` is `1` or `-1` when `L`
is an isomorphism, according to whether it carries `o` to `o'`, and `0` otherwise. The isomorphisms
form an open set of continuous linear maps, on which the sign is locally constant
(`Orientation.eventually_bijective_and_linearMapSign_eq`): nearby isomorphisms transport
orientations alike (`Orientation.eventually_map_eq_map_of_continuousAt`). So the signs of a
continuous family of linear maps are constant near every parameter at which the map is an
isomorphism.

## Main results

* `Orientation.eventually_bijective_and_linearMapSign_eq`: the continuous linear maps near an
  isomorphism are isomorphisms with the same sign.
-/

public section

open Filter Function Module
open scoped Topology

namespace Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- **The sign of an isomorphism is locally constant.** Let `L₀ : E → F` be a bijective continuous
linear map out of a finite-dimensional real normed space, and `o` and `o'` orientations of `E` and
`F`. Then every continuous linear map near `L₀` is bijective, with the same sign
`Orientation.linearMapSign` for `o` and `o'` as `L₀`. -/
theorem eventually_bijective_and_linearMapSign_eq (hι : Fintype.card ι = finrank ℝ E)
    (o : Orientation ℝ E ι) (o' : Orientation ℝ F ι) {L₀ : E →L[ℝ] F} (hL₀ : Bijective L₀) :
    ∀ᶠ L : E →L[ℝ] F in 𝓝 L₀, Bijective L ∧
      linearMapSign o o' L.toLinearMap = linearMapSign o o' L₀.toLinearMap := by
  set f₀ : E ≃L[ℝ] F := (LinearEquiv.ofBijective L₀.toLinearMap hL₀).toContinuousLinearEquiv
  have hf₀ : (f₀ : E →L[ℝ] F) = L₀ := ContinuousLinearMap.ext fun v ↦ by
    simp [f₀, LinearEquiv.coe_toContinuousLinearEquiv']
  filter_upwards [ContinuousLinearEquiv.isOpen.mem_nhds ⟨f₀, hf₀⟩,
    eventually_map_eq_map_of_continuousAt (X := E →L[ℝ] F) hι o (L := id)
      (fun _ ↦ continuousAt_id) hf₀.symm] with L ⟨f, hf⟩ hL
  have hb : Bijective L := by
    rw [← hf]
    exact f.bijective
  have h : LinearEquiv.ofBijective L.toLinearMap hb = f.toLinearEquiv :=
    LinearEquiv.ext fun v ↦ by simp [← hf]
  refine ⟨hb, ?_⟩
  rw [linearMapSign_of_bijective hb, linearMapSign_of_bijective hL₀, h, hL f hf,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]

end Orientation
