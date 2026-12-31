/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Weak harmonicity in the first Sobolev space

Integration by parts and density of test functions identify the distributional Laplace
equation with vanishing of the Dirichlet pairing against the zero-trace space.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace Laplacian

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}

/-- An H¹ function is weakly harmonic exactly when its gradient is orthogonal to the
gradients of all functions in H¹₀. -/
theorem W1p.weaklyHarmonicOn_value_iff (u : W1p mu Ω 2) :
    WeaklyHarmonicOn mu Ω (W1p.value u) ↔
      ∀ φ ∈ w1p0Submodule mu Ω 2, ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ = 0 := by
  have htest (φ : 𝓓(Ω, ℝ)) :
      (∫ x, Δ (φ : F → ℝ) x • W1p.value u x ∂mu) = 0 ↔
        ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ mu Ω 2 φ)⟫_ℝ = 0 := by
    rw [(W1p.hasWeakFDerivOn u).integral_laplacian_smul_eq_neg_integral_inner, neg_eq_zero,
      W1p.gradient_ofTestFunctionₗ, Lp.inner_gradientTestFunctionLp]
    simp_rw [real_inner_comm (W1p.gradient u _)]
  rw [weaklyHarmonicOn_iff, and_iff_right (W1p.hasWeakFDerivOn u).locallyIntegrableOn]
  simp_rw [htest]
  constructor
  · intro h φ hφ
    have hc : IsClosed {w : W1p mu Ω 2 | ⟪W1p.gradient u, W1p.gradient w⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner W1p.gradient.continuous) continuous_const
    exact w1p0Submodule_subset_of_isClosed hc h hφ
  · exact fun h φ ↦ h _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)

end TauCeti
