/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Variational.KleinGordon.Action
public import TauCeti.Analysis.PDE.Wave.Operator
import Mathlib.Analysis.Calculus.Deriv.Shift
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

open MeasureTheory TopologicalSpace TestFunction
open scoped Distributions LineDeriv Laplacian

namespace TauCeti.KleinGordon

variable {X ι 𝕜 : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {Ω : Opens (ℝ × X)}
  (b : OrthonormalBasis ι ℝ X) (m : 𝕜)

private theorem time_derivative (φ : 𝓓(Ω, 𝕜)) (t : ℝ) (x : X) :
    ∂_{((1 : ℝ), (0 : X))} φ (t, x) = deriv (fun s ↦ φ (s, x)) t := by
  rw [lineDerivOp_apply, lineDeriv]
  simpa using deriv_comp_const_add (fun s ↦ φ (s, x)) t 0

/-- The test function operator evaluated at a spacetime point agrees with the
classical time derivative and spatial Laplacian, in signature `(+, -, …, -)`. -/
theorem waveOperator_eq_waveOp (φ : 𝓓(Ω, 𝕜)) (t : ℝ) (x : X) :
    let := b.toBasis.finiteDimensional_of_finite
    waveOperator (1, (0 : X)) (fun i ↦ (0, b i)) m φ (t, x) =
      waveOp (fun s y ↦ φ (s, y)) t x + m ^ 2 * φ (t, x) := by
  intro hX
  have hO : Set.MapsTo Prod.snd (Ω : Set (ℝ × X)) (⊤ : Opens X) := fun _ _ ↦ Set.mem_univ _
  have hx := DFunLike.congr_fun (laplacianCLM_sliceRight (hO := hO) b φ t) x
  rw [laplacianCLM_apply, sliceRight_apply, funext (sliceRight_apply (hO := hO) φ t)] at hx
  rw [waveOperator_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, waveOp_def, hx,
    time_derivative, funext (fun s ↦ time_derivative φ s x)]

/-- A test source specifies the inhomogeneous Klein–Gordon equation at each spacetime
point. For three spatial dimensions take a basis indexed by `Fin 3`. -/
theorem stationary_iff_waveOp_eq [MeasurableSpace (ℝ × X)] [OpensMeasurableSpace (ℝ × X)]
    (μ : Measure (ℝ × X)) [μ.IsAddHaarMeasure] (J φ : 𝓓(Ω, 𝕜)) :
    let := b.toBasis.finiteDimensional_of_finite
    (∀ h, HasDerivAt (fun r : 𝕜 ↦ actionWithSource (1, (0 : X)) (fun i ↦ (0, b i)) m μ
      (bilinearPairing μ J) (φ + r • h)) 0 0) ↔
      ∀ t x, waveOp (fun s y ↦ φ (s, y)) t x + m ^ 2 * φ (t, x) = J (t, x) := by
  intro hX
  rw [stationary_iff_waveOperator_eq]
  constructor
  · intro h t x
    rw [← waveOperator_eq_waveOp b, h]
  · intro h
    ext ⟨t, x⟩
    rw [waveOperator_eq_waveOp, h]

end TauCeti.KleinGordon
