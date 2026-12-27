/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Lifting
public import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The adjoint of weak divergence

In L² on an arbitrary open set, the adjoint of the maximal divergence is the
negative gradient with homogeneous Dirichlet boundary conditions. In particular,
a scalar function whose pairing with the divergence of every field is represented
by an L² vector field belongs to H¹₀. This identifies the possible scalar test
functions for bounded projections that commute with divergence.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

local notation "V" => Lp E 2 (μ.restrict Ω)
local notation "W" => Lp ℝ 2 (μ.restrict Ω)
local notation "H" => W1p μ Ω 2
local notation "H₀" => W1p0 μ Ω 2

/-- Weak divergence of square-integrable data can be tested against all of H¹₀. -/
theorem hasWeakDivergenceOn_iff_inner_gradient {v : V} {g : W} :
    HasWeakDivergenceOn μ Ω v g ↔
      ∀ u : H₀, ⟪v, W1p.gradient (u : H)⟫ = -⟪g, W1p0.valueL u⟫ := by
  rw [hasWeakDivergenceOn_iff_inner_gradientTestFunctionLp]
  constructor
  · intro h u
    rw [W1p0.valueL_apply]
    refine w1p0Submodule_subset_of_isClosed
      (s := {w : H | ⟪v, W1p.gradient w⟫ = -⟪g, W1p.value w⟫})
      (isClosed_eq (continuous_const.inner W1p.gradient.continuous)
        (continuous_const.inner W1p.value.continuous).neg) (fun φ ↦ ?_) u.property
    simpa only [Set.mem_ofPred_eq, W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ]
      using h φ
  · intro h φ
    simpa only [W1p0.valueL_apply, W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ]
      using h ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

/-- A pair `(f, F)` consists of the value and gradient of a zero-boundary Sobolev
function exactly when it annihilates every pair `(div v, v)` in L². No regularity of
the boundary is required. -/
theorem W1p0.exists_valueL_eq_and_gradient_eq_iff {f : W} {F : V} :
    (∃ u : H₀, W1p0.valueL u = f ∧ W1p.gradient (u : H) = F) ↔
      ∀ (v : V) (g : W), HasWeakDivergenceOn μ Ω v g → ⟪v, F⟫ = -⟪g, f⟫ := by
  constructor
  · rintro ⟨u, rfl, rfl⟩ v g hv
    exact hasWeakDivergenceOn_iff_inner_gradient.mp hv u
  intro h
  -- The residual after orthogonal projection onto the Sobolev graph is a divergence pair.
  let G : H₀ →L[ℝ] V := W1p.gradient.comp (w1p0Submodule μ Ω 2).toSubmodule.subtypeL
  let u := (InnerProductSpace.toDual ℝ H₀).symm
    (((innerSL ℝ f).comp W1p0.valueL) + (innerSL ℝ F).comp G)
  have he (w : H₀) : ⟪W1p0.valueL u, W1p0.valueL w⟫ + ⟪G u, G w⟫ =
      ⟪f, W1p0.valueL w⟫ + ⟪F, G w⟫ := by
    calc
      _ = ⟪u, w⟫ := by
        rw [Submodule.coe_inner, W1p.inner_eq_inner_value_add_inner_gradient]
        simp only [W1p0.valueL_apply, G, comp_apply, Submodule.subtypeL_apply]
      _ = _ := by
        simp only [u, InnerProductSpace.toDual_symm_apply, add_apply, comp_apply,
          innerSL_apply_apply]
  have hd : HasWeakDivergenceOn μ Ω (F - G u : V) (f - W1p0.valueL u : W) := by
    refine hasWeakDivergenceOn_iff_inner_gradient.mpr fun w ↦ ?_
    rw [inner_sub_left, inner_sub_left]
    simp only [G, comp_apply, Submodule.subtypeL_apply] at he ⊢
    linarith only [he w]
  have h₁ := h _ _ hd
  have h₂ := hasWeakDivergenceOn_iff_inner_gradient.mp hd u
  have hz : ‖F - G u‖ ^ 2 + ‖f - W1p0.valueL u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_right,
      inner_sub_right, h₁]
    simp only [G, comp_apply, Submodule.subtypeL_apply] at h₂ ⊢
    linarith only [h₂]
  obtain ⟨hF, hf⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).mp hz
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hF hf
  exact ⟨u, hf.symm, hF.symm⟩

end TauCeti
