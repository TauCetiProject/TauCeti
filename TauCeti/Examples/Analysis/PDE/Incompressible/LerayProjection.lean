/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Fourier
import TauCeti.Examples.Analysis.PDE.Incompressible.Plane
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The Leray projection of explicit fields

This file computes the Leray projection `ℙ` of `TauCeti.lerayProjection` on explicit fields. The
field with one component and the identity `ℙ(∇^⊥ψ) = ∇^⊥ψ` are on `ℝ² = EuclideanSpace ℝ (Fin 2)`,
with coordinates `x = (x 0, x 1)`. The checks of the energy identity and of the sign in the
Riesz-transform formula hold on every finite-dimensional real inner product space.

* **A field with one component.** For `φ ∈ L²(ℝ²; ℝ)` and `u = (φ, 0)`,
  `(ℙu)^ = (ξ₂² φ̂, -ξ₁ ξ₂ φ̂) / ‖ξ‖²` (`coeFn_fourier_lerayProjection_fst`,
  `coeFn_fourier_lerayProjection_snd`), which is orthogonal to `ξ`, and the remainder
  `(u - ℙu)^ = (ξ₁ φ̂ / ‖ξ‖²) ξ` is a multiple of `ξ` (`coeFn_fourier_sub_lerayProjection`).
* **Stream functions and potentials.** For a test function `ψ`, `ℙ(∇ψ) = 0` by
  `TauCeti.lerayProjection_toLp_gradient`, while `ℙ(∇^⊥ψ) = ∇^⊥ψ`
  (`lerayProjection_eq_self_of_ae_eq_perp_gradient`). In the energy identity
  `‖u‖² = ‖ℙu‖² + ‖u - ℙu‖²` the first term vanishes on limits of test gradients, and the second on
  solenoidal fields.
* **The sign in the Riesz-transform formula.** On a gradient `w` the formula
  `wⱼ + ∑ₖ Rⱼ Rₖ wₖ` gives `0 = (ℙw)ⱼ`, while the opposite sign `wⱼ - ∑ₖ Rⱼ Rₖ wₖ` gives `2 wⱼ`
  (`sub_sum_rieszTransform_eq_two_smul`). So the sign in front of the sum matters, although
  replacing every `Rⱼ` by `-Rⱼ` changes nothing.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped EuclideanSpace FourierTransform Gradient

/-! ### A field with one component -/

section OneComponent

variable {φ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
  {u : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}

/-- The first component of `u = (φ, 0)` is `φ`. -/
private theorem compLp_fst (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0]) :
    (Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).compLp u =
      Complex.ofRealCLM.compLp φ := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      (Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)) u,
    Complex.ofRealCLM.coeFn_compLp φ, hu] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp [EuclideanSpace.inner_single_left]

/-- The second component of `u = (φ, 0)` vanishes. -/
private theorem compLp_snd (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0]) :
    (Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).compLp u = 0 := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      (Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))), hu] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp [EuclideanSpace.inner_single_left]

/-- The Fourier transform of the `j`-th component of the projection of `u = (φ, 0)` is
`ûⱼ - (ξ₁ ξⱼ / ‖ξ‖²) φ̂`. -/
private theorem coeFn_fourier_lerayProjection_aux (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0])
    (j : Fin 2) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)).compLp
      (lerayProjection volume u)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      =ᵐ[volume] fun ξ ↦
        𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)).compLp u) ξ -
          ((ξ 0 * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (Complex.ofRealCLM.compLp φ) ξ := by
  filter_upwards [coeFn_fourier_compLp_lerayProjection (EuclideanSpace.basisFun (Fin 2) ℝ)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))] with ξ h₁ h₂
  rw [h₁, Fin.sum_univ_two, compLp_fst hu, compLp_snd hu, FourierTransform.fourier_zero, h₂]
  simp [hessianSymbol_apply, EuclideanSpace.inner_single_right, mul_comm]

/-- For `u = (φ, 0)`, the first component of `ℙu` has Fourier transform `ξ₂² φ̂ / ‖ξ‖²`. -/
theorem coeFn_fourier_lerayProjection_fst (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0]) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).compLp
      (lerayProjection volume u)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      =ᵐ[volume] fun ξ ↦
        ((ξ 1 ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (Complex.ofRealCLM.compLp φ) ξ := by
  filter_upwards [coeFn_fourier_lerayProjection_aux hu 0, Measure.ae_ne volume 0] with ξ h hξ
  have hsum : (1 : ℝ) - ξ 0 * ξ 0 / ‖ξ‖ ^ 2 = ξ 1 ^ 2 / ‖ξ‖ ^ 2 := by
    rw [one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    ring
  rw [h, compLp_fst hu, ← hsum]
  push_cast
  ring

/-- For `u = (φ, 0)`, the second component of `ℙu` has Fourier transform `-ξ₁ ξ₂ φ̂ / ‖ξ‖²`. -/
theorem coeFn_fourier_lerayProjection_snd (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0]) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).compLp
      (lerayProjection volume u)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      =ᵐ[volume] fun ξ ↦
        ((-(ξ 0 * ξ 1) / ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (Complex.ofRealCLM.compLp φ) ξ := by
  filter_upwards [coeFn_fourier_lerayProjection_aux hu 1,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))] with ξ h h₀
  rw [h, compLp_snd hu, FourierTransform.fourier_zero, h₀, Pi.zero_apply, neg_div]
  push_cast
  ring

/-- For `u = (φ, 0)`, the `j`-th component of the gradient part `u - ℙu` has Fourier transform
`ξ₁ ξⱼ φ̂ / ‖ξ‖²`, so the Fourier transform of `u - ℙu` is `(ξ₁ φ̂ / ‖ξ‖²) ξ`. -/
theorem coeFn_fourier_sub_lerayProjection (hu : u =ᵐ[volume] fun x ↦ !₂[φ x, 0]) (j : Fin 2) :
    (𝓕 ((Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)).compLp
      (u - lerayProjection volume u)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      =ᵐ[volume] fun ξ ↦
        ((ξ 0 * ξ j / ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (Complex.ofRealCLM.compLp φ) ξ := by
  set L := Complex.ofRealCLM ∘L innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)
  have hL : L.compLp (u - lerayProjection volume u) =
      L.compLp u - L.compLp (lerayProjection volume u) := by
    simpa only [ContinuousLinearMap.compLpL_apply] using
      map_sub (L.compLpL 2 volume) u (lerayProjection volume u)
  rw [hL, FourierTransform.fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (L.compLp u)) (𝓕 (L.compLp (lerayProjection volume u))),
    coeFn_fourier_lerayProjection_aux hu j] with ξ h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, sub_sub_cancel]

end OneComponent

/-! ### Stream functions and potentials -/

/-- `ℙ(∇^⊥ψ) = ∇^⊥ψ` for a `C²` function `ψ` on the plane with square integrable `∇^⊥ψ`. -/
theorem lerayProjection_eq_self_of_ae_eq_perp_gradient {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    {w : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))}
    (hw : w =ᵐ[volume] fun x ↦ !₂[-(∇ ψ x) 1, (∇ ψ x) 0]) :
    lerayProjection volume w = w := by
  rw [lerayProjection_eq_self_iff, mem_solenoidalLp_iff]
  exact hψ.isSolenoidalOn_perp_gradient.congr_ae (ae_restrict_of_ae hw.symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a limit of test gradients, the first term of the energy identity vanishes. -/
example {w : Lp E 2 (volume : Measure E)} (hw : w ∈ wassersteinTangentSpace volume) :
    ‖lerayProjection volume w‖ ^ 2 = 0 := by
  simp [lerayProjection_eq_zero_iff.2 hw]

/-- On a solenoidal field, the second term of the energy identity vanishes. -/
example {w : Lp E 2 (volume : Measure E)} (hw : w ∈ solenoidalLp E 2 volume) :
    ‖w - lerayProjection volume w‖ ^ 2 = 0 := by
  simp [lerayProjection_eq_self_iff.2 hw]

/-! ### The sign in the Riesz-transform formula -/

/-- **The opposite sign does not give the Leray projection.** On a limit `w` of test gradients,
where `ℙw = 0`, changing the sign in front of the sum in the Riesz-transform formula gives
`wᵥ - ∑ₖ R_v Rₖ wₖ = 2 wᵥ`, which is nonzero for some direction `v` unless `w = 0`. -/
theorem sub_sum_rieszTransform_eq_two_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E) {w : Lp E 2 (volume : Measure E)} (hw : w ∈ wassersteinTangentSpace volume) :
    (Complex.ofRealCLM ∘L innerSL ℝ v).compLp w - ∑ k, rieszTransform ℂ v
      (rieszTransform ℂ (b k) ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp w)) =
        (2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ v).compLp w := by
  have h := compLp_lerayProjection_eq_add_sum_rieszTransform b v w
  rw [lerayProjection_eq_zero_iff.2 hw, ← ContinuousLinearMap.compLpL_apply, map_zero] at h
  rw [eq_neg_of_add_eq_zero_right h.symm, sub_neg_eq_add, two_smul]

end TauCeti
