/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# Rotation-invariant measures and their radial parts

Let `E` be a finite-dimensional real inner product space of positive dimension. An s-finite measure
`ν` on `ℝ` gives a rotation-invariant measure on `E`, the image of the product of the uniform law
on the unit sphere and `ν` under `(ξ, r) ↦ r • ξ`. Its image under the norm is the image of `ν`
under `|·|`, so it is `ν` again if `ν` is carried by `[0, ∞)`. Conversely, every
rotation-invariant s-finite measure on `E` arises in this way from its own image under the norm.

## Main results

* `TauCeti.Probability.map_norm_map_smul_prod_uniformSphereMeasure`: the image under the norm of the
  rotation-invariant measure with radial part `ν` is `ν.map |·|`, and
  `TauCeti.Probability.map_norm_map_smul_prod_uniformSphereMeasure_of_ae_nonneg`: it is `ν` if
  `ν` is carried by `[0, ∞)`.
* `TauCeti.Probability.eq_map_smul_prod_map_norm`: a rotation-invariant measure is the image of the
  product of the uniform sphere law and its image under the norm.
-/

public section

open MeasureTheory Metric

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The radial part of a mixture of spheres**: the image under the norm of the law of `r • ξ`,
with `ξ` uniform on the unit sphere and `r` distributed by `ν`, is the image of `ν` under `|·|`. -/
theorem map_norm_map_smul_prod_uniformSphereMeasure (ν : Measure ℝ) [SFinite ν] :
    (((uniformSphereMeasure E).prod ν).map fun z ↦ z.2 • (z.1 : E)).map norm = ν.map (|·|) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have h : (norm ∘ fun z : sphere (0 : E) 1 × ℝ ↦ z.2 • (z.1 : E)) = (|·|) ∘ Prod.snd := by
    ext z
    simp [norm_smul]
  rw [h, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul]

/-- If `ν` is carried by `[0, ∞)`, it is the image under the norm of the law of `r • ξ`, with `ξ`
uniform on the unit sphere and `r` distributed by `ν`. -/
theorem map_norm_map_smul_prod_uniformSphereMeasure_of_ae_nonneg {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ r ∂ν, 0 ≤ r) :
    (((uniformSphereMeasure E).prod ν).map fun z ↦ z.2 • (z.1 : E)).map norm = ν := by
  rw [map_norm_map_smul_prod_uniformSphereMeasure,
    Measure.map_congr (hν.mono fun _ hr ↦ abs_of_nonneg hr), Measure.map_id']

/-- **Polar decomposition of a rotation-invariant measure**: an s-finite measure `μ` on `E`
invariant under all linear isometries is the image of the product of the uniform law on the unit
sphere and of the image of `μ` under the norm, under `(ξ, r) ↦ r • ξ`. -/
theorem eq_map_smul_prod_map_norm {μ : Measure E} [SFinite μ]
    (hμ : ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ) :
    μ = ((uniformSphereMeasure E).prod (μ.map norm)).map fun z ↦ z.2 • (z.1 : E) := by
  set H := haarProb (unitary (E →L[ℝ] E))
  -- a Haar-random rotation moves `x` to a uniform point of the sphere of radius `‖x‖`
  have horbit (x : E) : H.map (· • x) =
      (uniformSphereMeasure E).map fun ξ : sphere (0 : E) 1 ↦ ‖x‖ • (ξ : E) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact map_smul_haarProb_of_norm_eq (norm_pos_iff.2 hx) rfl
  have hinv (U : unitary (E →L[ℝ] E)) : μ.map (U • ·) = μ :=
    -- `U` acts as `Unitary.linearIsometryEquiv U` by definition, as in
    -- `Unitary.coe_linearIsometryEquiv_apply`.
    hμ (Unitary.linearIsometryEquiv U)
  have hleft := Measure.map_uncurry_prod_eq_bind_map H μ
    (f := fun U x ↦ U • x) (by fun_prop)
  have hright := Measure.map_uncurry_prod_eq_bind_map μ H
    (f := fun x U ↦ U • x) (by fun_prop)
  have hsphere := Measure.map_uncurry_prod_eq_bind_map μ (uniformSphereMeasure E)
    (f := fun x ξ ↦ ‖x‖ • (ξ : E)) (by fun_prop)
  simp only [Function.uncurry_def, hinv, horbit] at hleft hright hsphere
  calc
    μ = (H.prod μ).map fun p ↦ p.1 • p.2 := by simp [hleft, Measure.bind_const]
    _ = (μ.prod H).map fun p ↦ p.2 • p.1 := by
      rw [← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
      simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
    _ = (μ.prod (uniformSphereMeasure E)).map fun p ↦ ‖p.1‖ • (p.2 : E) := by
      rw [hright, hsphere]
    _ = _ := by
      rw [← (((MeasurePreserving.id _).prod (measurable_norm.measurePreserving μ)).comp
        Measure.measurePreserving_swap).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
      simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap, id]

end TauCeti.Probability
