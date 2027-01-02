/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The integral pairing on elementary tensors

Let `p` and `q` be Hölder conjugate exponents. The integral pairing
`TauCeti.bochnerDualMap 𝕜 X μ p q` of `L^q(μ; X⋆)` with `Lᵖ(μ; X)` sends an elementary tensor
`c ⊗ φ` with `c ∈ L^q(μ)` and `φ ∈ X⋆` to the functional `f ↦ φ (∫ c f dμ)`
(`MeasureTheory.Lp.bochnerDualMap_toSpanSingleton_compLp_apply`). It pairs `g ∈ L^q(μ; X⋆)` with an
elementary tensor `c ⊗ x`, where `c ∈ Lᵖ(μ)` and `x ∈ X`, to the value of the moment `∫ c g dμ`
at `x` (`MeasureTheory.Lp.bochnerDualMap_apply_toSpanSingleton_compLp`). The measure is arbitrary
and either exponent may be infinite. Pairing two elementary tensors gives the scalar integral
times the pairing of their vector coefficients
(`MeasureTheory.Lp.bochnerDualMap_toSpanSingleton_compLp_toSpanSingleton_compLp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.3.a.
-/

public section

open ContinuousLinearMap TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

section TwoTensors

variable {S 𝕜 X : Type*} [MeasurableSpace S] [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [SMulCommClass ℝ 𝕜 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure S} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Pairing two elementary tensors multiplies the scalar integral by the pairing of their
vector coefficients. -/
theorem bochnerDualMap_toSpanSingleton_compLp_toSpanSingleton_compLp
    (c : Lp 𝕜 q μ) (φ : StrongDual 𝕜 X) (a : Lp 𝕜 p μ) (x : X) :
    bochnerDualMap 𝕜 X μ p q ((toSpanSingleton 𝕜 φ).compLp c)
      ((toSpanSingleton 𝕜 x).compLp a) = (∫ s, c s * a s ∂μ) * φ x := by
  rw [bochnerDualMap_apply_of_ae_eq ((toSpanSingleton 𝕜 φ).coeFn_compLp c)
    ((toSpanSingleton 𝕜 x).coeFn_compLp a), mul_comm _ (φ x), ← smul_eq_mul, ← integral_smul]
  simp only [toSpanSingleton_apply, smul_apply, map_smul, smul_eq_mul, mul_assoc, mul_left_comm,
    mul_comm]

end TwoTensors

variable {S 𝕜 X : Type*} [MeasurableSpace S] [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {μ : Measure S} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Pairing the elementary tensor `c ⊗ φ` with `f` evaluates `φ` at the moment `∫ c f dμ`. -/
theorem bochnerDualMap_toSpanSingleton_compLp_apply [NormedSpace ℝ X] [CompleteSpace X]
    (c : Lp 𝕜 q μ) (φ : StrongDual 𝕜 X) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q ((toSpanSingleton 𝕜 φ).compLp c) f = φ (∫ s, c s • f s ∂μ) := by
  rw [bochnerDualMap_apply_of_ae_eq ((toSpanSingleton 𝕜 φ).coeFn_compLp c) .rfl,
    ← φ.integral_comp_comm ((Lp.memLp c).integrable_smul (Lp.memLp f))]
  simp

/-- Pairing `g` with the elementary tensor `c ⊗ x` evaluates the moment `∫ c g dμ` at `x`. -/
theorem bochnerDualMap_apply_toSpanSingleton_compLp (g : Lp (StrongDual 𝕜 X) q μ)
    (c : Lp 𝕜 p μ) (x : X) :
    bochnerDualMap 𝕜 X μ p q g ((toSpanSingleton 𝕜 x).compLp c) = (∫ s, c s • g s ∂μ) x := by
  have : p.HolderConjugate q := (inferInstance : q.HolderConjugate p).symm
  rw [bochnerDualMap_apply_of_ae_eq .rfl ((toSpanSingleton 𝕜 x).coeFn_compLp c),
    integral_apply ((Lp.memLp c).integrable_smul (Lp.memLp g))]
  simp

end MeasureTheory.Lp
