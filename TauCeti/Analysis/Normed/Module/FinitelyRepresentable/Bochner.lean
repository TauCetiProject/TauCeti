/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Finite representability passes to Bochner spaces

If `E` is finitely representable in `F`, then `Lᵖ(μ; E)` is finitely representable in
`Lᵖ(μ; F)` for every finite exponent `p ≥ 1` and every measure. No completeness or
separability of either fibre is required.

Approximate a finite-dimensional family by simple functions. Their values lie in one
finite-dimensional subspace of `E`, which can be transported almost isometrically into `F`.
Pointwise norm bounds pass to the Bochner norm with the same constants. In particular,
local scalar models for Hilbert fibres also give local models for Hilbert-valued Bochner
spaces, without a separability assumption on the full Hilbert space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3 (finite representability and Bochner spaces).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

attribute [local instance] Lp.simpleFunc.normedSpace

namespace TauCeti

variable {𝕜 E F Ω : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

/-- Finite representability of fibres passes to their Bochner spaces at every finite
exponent at least one, for an arbitrary measure. -/
theorem FinitelyRepresentable.bochner (h : FinitelyRepresentable 𝕜 E F) (hp : p ≠ ∞) :
    FinitelyRepresentable 𝕜 (Lp E p μ) (Lp F p μ) := by
  -- `coeToLp` is the subtype coercion by definition, so its norm and dense range
  -- are those of the inclusion of simple classes into `Lp`.
  let I : Lp.simpleFunc E p μ →ₗᵢ[𝕜] Lp E p μ :=
    { (Lp.simpleFunc.coeToLp Ω E 𝕜 (p := p) (μ := μ)).toLinearMap with
      norm_map' := AddSubgroup.norm_coe }
  apply (I.finitelyRepresentable_of_denseRange (Lp.simpleFunc.denseRange hp)).trans
  apply finitelyRepresentable_of_forall_lt_one
  intro V _ ε hε hε₁
  obtain ⟨S, hS, hV⟩ :=
    V.subtype.exists_finiteDimensional_forall_mem_lp (p := p) (μ := μ)
  let := hS
  obtain ⟨T, hT⟩ := h.exists_continuousLinearMap S hε
  let U := (I.comp V.subtypeₗᵢ).codRestrict (S.lp p μ) hV
  let J := (S.lpEquiv p μ).symm.toLinearIsometry.comp U
  refine ⟨(T.compLpL p μ).comp J.toContinuousLinearMap, fun x ↦ ?_⟩
  have hlo : (1 - ε) * ‖J x‖ ≤ ‖T.compLpL p μ (J x)‖ := by
    have hbound : ‖J x‖ ≤ (1 - ε)⁻¹ * ‖T.compLpL p μ (J x)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [T.coeFn_compLpL (J x)] with ω hω
      rw [hω]
      exact (le_inv_mul_iff₀ (by linarith : 0 < 1 - ε)).2 (hT (J x ω)).1
    exact (le_inv_mul_iff₀ (by linarith : 0 < 1 - ε)).1 hbound
  have hup : ‖T.compLpL p μ (J x)‖ ≤ (1 + ε) * ‖J x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [T.coeFn_compLpL (J x)] with ω hω
    rw [hω]
    exact (hT (J x ω)).2
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    J.norm_map] using And.intro hlo hup

end TauCeti
