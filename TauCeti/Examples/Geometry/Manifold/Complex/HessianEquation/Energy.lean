/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Complex.HessianEquation.Energy

/-!
# The energy for the background `(1 + t) κ`

For `χ = κ` the background is `ω_t = (1 + t) κ`, with `λ_κ[ω_t] = (1 + t, …, 1 + t)` and
`V_t = (1 + t)^n V`. For the Monge–Ampère function `f(μ) = (∏ᵢ μᵢ)^{1/n}` the zero potential solves
the equation with `F = 0` and `c_t = 1 + t` for every `t > 0`. So `c_t^n / V_t = 1 / V` for every
`t > 0`, and the energy of the solution is zero.
-/

open Module TauCeti TauCeti.SmoothTwoForm
open scoped ContDiff Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {t : ℝ}

/-- The zero potential solves the Monge–Ampère equation for `ω_t = (1 + t) κ` with `F = 0` and
constant `1 + t`. -/
example [Nonempty X] (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hn : finrank ℂ E ≠ 0) (ht : 0 < t) :
    IsNormalizedSolution κ (degeneratingKahlerForm κ κ t).val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) 0 (1 + t) 0 := by
  have hspec (x : X) :
      relEigenvalueFunction E κ (degeneratingKahlerForm κ κ t).val 0 x = fun _ ↦ 1 + t := by
    rw [degeneratingKahlerForm_self, ← degeneratingKahlerForm_zero_left]
    exact hκ.relEigenvalueFunction_degeneratingKahlerForm_zero_left x
  refine ⟨by positivity, continuous_const, ⟨contMDiff_const, fun x i ↦ ?_⟩, fun x ↦ ?_,
    fun _ ↦ le_rfl, ⟨Classical.arbitrary X, rfl⟩⟩
  · rw [hspec]
    positivity
  · simp only [hspec, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.zero_apply,
      Real.exp_zero, mul_one]
    exact Real.pow_rpow_inv_natCast (by positivity) hn

/-- For `χ = κ` and `c_t = 1 + t`, the quotient `c_t^n / V_t = 1 / V` does not depend on `t`. -/
example (ht : 0 < t) :
    (1 + t) ^ finrank ℂ E / degeneratingKahlerVolume κ κ t = 1 / formPowIntegral κ 1 := by
  have h : (1 + t) ^ finrank ℂ E ≠ 0 := by positivity
  rw [degeneratingKahlerVolume_self, ← div_div, div_self h]

/-- The zero potential, which solves the Monge–Ampère equation above, has zero energy. -/
example :
    hessianEnergy κ κ (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) t 0 = 0 :=
  hessianEnergy_zero

/-- Conversely, for a closed `κ` the normalization `c_t^n / V_t = 1 / V` forces `c_t = 1 + t` up
to the `n`-th power: every normalized Monge–Ampère solution for the background `(1 + t) κ` with
normalized density has `c_t^n = (1 + t)^n`. -/
example [T2Space X] [CompactSpace X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hn : finrank ℂ E ≠ 0) (ht : 0 < t) {F φ : X → ℝ} {c : ℝ}
    (hs : IsNormalizedSolution κ (degeneratingKahlerForm κ κ t).val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hF : IsNormalizedHessianDensity κ F) :
    c ^ finrank ℂ E = (1 + t) ^ finrank ℂ E := by
  have : NeZero (finrank ℂ E) := ⟨hn⟩
  have : Nonempty X := hs.exists_eq_zero.nonempty
  have hV : formPowIntegral κ 1 ≠ 0 := hκ.tames.formPowIntegral_one_pos.ne'
  have h := hs.pow_constant_div_degeneratingKahlerVolume_eq_of_prod hκ hdκ hκ.invariant hdκ hF
  rw [degeneratingKahlerVolume_self, div_eq_iff (by positivity)] at h
  rw [h]
  field_simp
