/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Variational.KleinGordon.Action
public import TauCeti.Analysis.PDE.Wave.Operator
import TauCeti.Analysis.Distribution.TestFunction.Prod

/-!
# Spacetime interpretation of the scalar action

On `ℝ × X`, take the time direction `(1, 0)` and the spatial directions of an
orthonormal basis of `X`. The operator `P` on test functions is then the classical
wave operator `TauCeti.waveOp` plus the mass term. In particular it does not depend
on the choice of spatial orthonormal basis.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction TauCeti TauCeti.KleinGordon
open scoped Distributions LineDeriv Laplacian

namespace OrthonormalBasis

variable {X ι 𝕜 : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {Ω : Opens (ℝ × X)}
  (b : OrthonormalBasis ι ℝ X) (m : 𝕜)

/-- At a spacetime point the massive wave operator gives the classical second time
derivative minus the spatial Laplacian, plus the mass term `m² φ`. -/
theorem massiveWaveOperator_apply_eq_waveOp_add (φ : 𝓓(Ω, 𝕜)) (t : ℝ) (x : X) :
    let := b.toBasis.finiteDimensional_of_finite
    massiveWaveOperator (1, (0 : X)) (fun i ↦ (0, b i)) m φ (t, x) =
      waveOp (fun s y ↦ φ (s, y)) t x + m ^ 2 * φ (t, x) := by
  intro hX
  have hO : Set.MapsTo Prod.snd (Ω : Set (ℝ × X)) (⊤ : Opens X) := fun _ _ ↦ Set.mem_univ _
  have hx := DFunLike.congr_fun (laplacianCLM_sliceRight (hO := hO) b φ t) x
  rw [laplacianCLM_apply, sliceRight_apply, funext (sliceRight_apply (hO := hO) φ t)] at hx
  rw [massiveWaveOperator_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, waveOp_def, hx,
    lineDerivOp_one_zero_apply_eq_deriv,
    funext (fun s ↦ lineDerivOp_one_zero_apply_eq_deriv φ s x)]

/-- A source continuous on `Ω` gives the inhomogeneous Klein–Gordon equation there.
The source may be nonzero outside `Ω` and need not have compact support. -/
theorem stationary_iff_waveOp_add_eq [MeasurableSpace (ℝ × X)] [OpensMeasurableSpace (ℝ × X)]
    (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure] {J : ℝ × X → 𝕜}
    (hJ : ContinuousOn J Ω) (φ : 𝓓(Ω, 𝕜)) :
    let := b.toBasis.finiteDimensional_of_finite
    (∀ h, HasDerivAt (fun r : 𝕜 ↦ action (1, (0 : X)) (fun i ↦ (0, b i)) m μ (φ + r • h) +
      ∫ p, (φ + r • h) p * J p ∂μ) 0 0) ↔
      ∀ p ∈ Ω, waveOp (fun s y ↦ φ (s, y)) p.1 p.2 + m ^ 2 * φ p = J p := by
  intro hX
  rw [stationary_iff_massiveWaveOperator_eqOn _ _ _ _ hJ]
  constructor
  · rintro h ⟨t, x⟩ hp
    rw [← massiveWaveOperator_apply_eq_waveOp_add b]
    exact h hp
  · rintro h ⟨t, x⟩ hp
    rw [massiveWaveOperator_apply_eq_waveOp_add]
    exact h (t, x) hp

end OrthonormalBasis
