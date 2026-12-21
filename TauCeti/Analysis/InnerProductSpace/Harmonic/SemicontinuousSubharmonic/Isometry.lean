/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Subharmonic functions under linear isometries

Let `E` and `F` be finite-dimensional real inner product spaces and `e : E ≃ₗᵢ[ℝ] F` a linear
isometry equivalence. It carries the sphere of radius `r` about `z` onto the sphere of radius `r`
about `e z`, and it carries the surface measure of the unit sphere of `E` to that of `F`
(`LinearIsometryEquiv.map_toSphere`, Lebesgue measure being preserved by `e`). So it preserves the
sub-mean-value inequality on spheres that defines upper semicontinuous subharmonic functions with
values in `[-∞, ∞)` (`TauCeti.ESubharmonicOn`).

This moves subharmonic functions between models of the same space, for instance between `ℂ`,
where planar potential theory is written with the logarithmic kernels, and
`EuclideanSpace ℝ (Fin 2)`, where the Green functions of `TauCeti.greenFunction` live. It parallels
`TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff` for harmonic functions; translations and
dilations are `TauCeti.eSubharmonicOn_comp_const_add_smul_iff`.

## Main declarations

* `TauCeti.ESubharmonicOn.comp_linearIsometryEquiv`: if `u` is subharmonic on `U`, then `u ∘ e`
  is subharmonic on `e ⁻¹' U`.
* `TauCeti.eSubharmonicOn_comp_linearIsometryEquiv_iff`: the converse holds as well.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {u : F → EReal} {U : Set F}

/-- **Subharmonicity is preserved by linear isometries.** If `u` is subharmonic on `U` and `e` is
a linear isometry equivalence, then `u ∘ e` is subharmonic on `e ⁻¹' U`. -/
theorem ESubharmonicOn.comp_linearIsometryEquiv (hu : ESubharmonicOn u U) (e : E ≃ₗᵢ[ℝ] F) :
    ESubharmonicOn (u ∘ e) (e ⁻¹' U) := by
  refine ⟨hu.upperSemicontinuousOn.comp e.continuous.continuousOn (mapsTo_preimage _ _),
    fun z hz ↦ hu.ne_top _ hz, fun z r hr hzr ↦ ?_⟩
  -- The closed ball of radius `r` about `e z` is the image of `closedBall z r`.
  have hball : closedBall (e z) r ⊆ U := fun y hy ↦ by
    simpa using hzr (show e.symm y ∈ closedBall z r by
      rwa [mem_closedBall, ← e.dist_map, e.apply_symm_apply])
  -- `e` restricts to a measurable embedding of the unit spheres carrying one surface measure to
  -- the other.
  set g : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map e fun x hx ↦ by simpa using hx
  have hg : MeasurableEmbedding g :=
    e.toHomeomorph.measurableEmbedding.subtype_map isClosed_sphere.measurableSet _
  have hsph : (volume : Measure E).toSphere.map g = (volume : Measure F).toSphere := by
    rw [e.map_toSphere, e.measurePreserving.map_eq]
  have h := hu.mul_le_erealIntegral_toSphere (e z) r hr hball
  rw [← hsph, hg.erealIntegral_map, measureReal_def, hg.map_apply, preimage_univ,
    ← measureReal_def] at h
  refine h.trans_eq ?_
  congr 1
  ext θ
  simp [g, Subtype.map]

/-- **Subharmonicity is invariant under linear isometries.** For a linear isometry equivalence
`e`, the function `u ∘ e` is subharmonic on `e ⁻¹' U` exactly when `u` is subharmonic on `U`. -/
theorem eSubharmonicOn_comp_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) :
    ESubharmonicOn (u ∘ e) (e ⁻¹' U) ↔ ESubharmonicOn u U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  have := h.comp_linearIsometryEquiv e.symm
  rwa [Function.comp_assoc, e.self_comp_symm, Function.comp_id, ← preimage_comp,
    e.self_comp_symm, preimage_id] at this

end TauCeti
