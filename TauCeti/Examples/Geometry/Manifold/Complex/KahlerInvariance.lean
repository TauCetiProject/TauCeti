/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Laplacian
import TauCeti.Geometry.Manifold.Complex.HessianEquation.KahlerConstant
import TauCeti.Geometry.Manifold.DeRham.Basic

/-!
# The Laplacian on a Riemann surface, and a constant Monge–Ampère equation

On a compact Riemann surface, for instance a complex torus of dimension one, every Hermitian metric
is closed, so the complex Laplacian of every `C²` function has integral zero.

For `χ = κ` closed and `F = a` constant, the formula for the Monge–Ampère constant gives
`c^n = e^{-na}`, in agreement with the solution `φ = 0`.
-/

open Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {κ : SmoothTwoForm 𝓘(ℝ, E) X}

/-- In complex dimension one, `∫ (Δ_κ u) κ = 0` for every Hermitian metric `κ`. -/
example (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hE : finrank ℂ E = 1) {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    formPowIntegral κ (complexLaplacian E κ u) = 0 :=
  hκ.formPowIntegral_complexLaplacian_eq_zero (SmoothForm.mem_closedForms_iff_isClosed.1
    (mem_closedForms_of_finrank_le 𝓘(ℝ, E) (by rw [finrank_real_of_complex, hE]) κ)) hu

/-- For `χ = κ` closed and `F = a` constant, the Monge–Ampère constant satisfies
`c^n = e^{-na}`. -/
example (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hdκ : κ.IsClosed) (hn : finrank ℂ E ≠ 0) {a c : ℝ} {φ : X → ℝ}
    (hs : IsNormalizedSolution κ κ.val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) (fun _ ↦ a) c φ) :
    c ^ finrank ℂ E = Real.exp (-(finrank ℂ E * a)) := by
  have : NeZero (finrank ℂ E) := ⟨hn⟩
  have : Nonempty X := hs.exists_eq_zero.nonempty
  have hV := hκ.tames.formPowIntegral_one_pos.ne'
  have hexp : formPowIntegral κ (fun _ ↦ Real.exp (finrank ℂ E * a)) =
      Real.exp (finrank ℂ E * a) * formPowIntegral κ 1 := by
    rw [← div_eq_iff hV, div_formPowIntegral_const κ hV]
  rw [hs.pow_constant_eq_of_isClosed_of_prod hκ hκ.invariant.apply_I_smul_I_smul hdκ hn, hexp,
    Real.exp_neg]
  field_simp
