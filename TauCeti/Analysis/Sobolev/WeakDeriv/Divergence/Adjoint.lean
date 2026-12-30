/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Lifting
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain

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

attribute [local instance] W1p0.instNormedAddCommGroup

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
  let G : H₀ →L[ℝ] V := W1p.gradient.comp (w1p0Submodule μ Ω 2).toSubmodule.subtypeL
  let S := (W1p0.valueL.prod G).range
  have hc : IsClosed (Set.range (W1p0.valueL.prod G)) := by
    refine isClosed_range_prod_of_norm_le (D := H₀) (C := 1) ?_
    intro u
    simp only [one_mul, W1p0.valueL_apply, G, comp_apply, Submodule.subtypeL_apply]
    exact W1p.norm_le_norm_value_add_norm_gradient (u : H)
  suffices (f, F) ∈ S by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, by simpa only [coe_coe, ContinuousLinearMap.prod_apply, G, comp_apply,
      Submodule.subtypeL_apply, Prod.mk.injEq] using hu⟩
  rw [← S.adjoint_adjoint hc.isComplete, Submodule.mem_adjoint_iff]
  intro v g hvg
  -- The adjoint graph consists of fields paired with their negative divergence.
  have hv : HasWeakDivergenceOn μ Ω v (-g : W) := by
    apply hasWeakDivergenceOn_iff_inner_gradient.mpr
    intro u
    have he := (Submodule.mem_adjoint_iff S (v, g)).mp hvg _ _ ⟨u, rfl⟩
    rw [inner_neg_left, neg_neg, real_inner_comm _ v, real_inner_comm _ g]
    simpa only [coe_coe, G, comp_apply, Submodule.subtypeL_apply] using sub_eq_zero.mp he
  exact sub_eq_zero.mpr (by simpa only [inner_neg_left, neg_neg] using (h _ _ hv).symm)

end TauCeti
