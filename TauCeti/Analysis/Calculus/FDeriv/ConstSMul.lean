/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The derivative of a dilation

The dilation `x ↦ c • x` of a normed space over a nontrivially normed field `𝕜` has derivative
`c • id` at every point. Its operator norm is thus at most `‖c‖`, and its determinant is
`c ^ n`, where `n` is the dimension. These are the bounds that a change of variables by a dilation
needs. The affine maps `x ↦ c • x + b`, `c ≠ 0`, preserve sets of unique differentiability under
preimages, and derivatives within such preimages scale by `c`.

## Main declarations

* `TauCeti.fderiv_const_smul'`: `D(c • ·) = c • id`.
* `TauCeti.norm_fderiv_const_smul_le`: `‖D(c • ·)‖ ≤ ‖c‖`.
* `TauCeti.det_fderiv_const_smul`: `det D(c • ·) = c ^ n`.
* `UniqueDiffOn.preimage_smul_add`: the preimage of a set of unique differentiability under
  `x ↦ c • x + b`, `c ≠ 0`.
* `TauCeti.fderivWithin_comp_smul_add`: the derivative of `x ↦ f (c • x + b)` within such a
  preimage is `c` times the derivative of `f`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The dilation `x ↦ c • x` has derivative `c • id` everywhere: the case `f = id` of
`fderiv_const_smul`. -/
theorem fderiv_const_smul' (c : 𝕜) (x : E) :
    fderiv 𝕜 (fun y : E => c • y) x = c • ContinuousLinearMap.id 𝕜 E :=
  ((hasFDerivAt_id x).const_smul c).fderiv

/-- The derivative `c • id` of the dilation `x ↦ c • x` has operator norm at most `‖c‖`. -/
theorem norm_fderiv_const_smul_le (c : 𝕜) (x : E) :
    ‖fderiv 𝕜 (fun y : E => c • y) x‖ ≤ ‖c‖ := by
  rw [fderiv_const_smul']
  exact (norm_smul_le c _).trans
    (mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le)

/-- The derivative `c • id` of the dilation `x ↦ c • x` has determinant `c ^ n`, where `n` is the
dimension. -/
@[simp]
theorem det_fderiv_const_smul (c : 𝕜) (x : E) :
    (fderiv 𝕜 (fun y : E => c • y) x).det = c ^ Module.finrank 𝕜 E := by
  rw [fderiv_const_smul', ContinuousLinearMap.det_smul,
    ContinuousLinearMap.det_id, mul_one]

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {c : 𝕜}

/-- The preimage of a set of unique differentiability under `x ↦ c • x + b`, `c ≠ 0`, is a set of
unique differentiability. -/
theorem _root_.UniqueDiffOn.preimage_smul_add (hs : UniqueDiffOn 𝕜 s) (hc : c ≠ 0) (b : E) :
    UniqueDiffOn 𝕜 ((fun x ↦ c • x + b) ⁻¹' s) := by
  have himage : (fun x ↦ c • x + b) ⁻¹' s = (fun x ↦ c⁻¹ • (x - b)) '' s := by
    ext x
    refine ⟨fun h ↦ ⟨_, h, by simp [smul_smul, hc]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa [smul_smul, hc] using hy
  rw [himage]
  refine hs.image (f' := fun _ ↦ c⁻¹ • ContinuousLinearMap.id 𝕜 E)
    (fun x _ ↦ (((hasFDerivAt_id x).sub_const b).const_smul c⁻¹).hasFDerivWithinAt) fun _ _ ↦ ?_
  exact Function.Surjective.denseRange fun y ↦ ⟨c • y, by simp [smul_smul, hc]⟩

/-- The derivative of `x ↦ f (c • x + b)`, `c ≠ 0`, within the preimage of `s` is `c` times the
derivative of `f` within `s`. -/
theorem fderivWithin_comp_smul_add {f : E → F} {b x : E} (hs : UniqueDiffOn 𝕜 s) (hc : c ≠ 0)
    (hx : c • x + b ∈ s) (hf : DifferentiableWithinAt 𝕜 f s (c • x + b)) :
    fderivWithin 𝕜 (fun y ↦ f (c • y + b)) ((fun y ↦ c • y + b) ⁻¹' s) x =
      c • fderivWithin 𝕜 f s (c • x + b) := by
  have h := hs.preimage_smul_add hc b x hx
  simp only [add_comm _ b] at h hf ⊢
  exact fderivWithin_comp_add_smul hf (Set.mapsTo_preimage _ _) h

end Affine

end TauCeti
