/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Transposing conditional expectation under the Bochner pairing

Conditional expectation on a finite measure space is its own transpose under the
pairing between vector-valued and dual-valued Bochner spaces at conjugate exponents.
This includes the endpoint exponents and does not require reflexivity of the fibre.
Finite linear combinations of conditional differences can therefore be transposed
without identifying the whole continuous dual of a Bochner space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕜 X : Type*} [RCLike 𝕜] {m m0 : MeasurableSpace Ω}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
  {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Conditional expectation on dual-valued `L^q` is the transpose of conditional
expectation on vector-valued `Lᵖ`, including at the conjugate endpoints. -/
theorem bochnerDualMap_condExpLpCLM (hm : m ≤ m0)
    (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q (condExpLpCLM 𝕜 q m μ g) f =
      bochnerDualMap 𝕜 X μ p q g (condExpLpCLM 𝕜 p m μ f) := by
  let B := (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).bilinearRestrictScalars ℝ ℝ
  have hgf := (Lp.memLp g).integrable_apply ((Lp.memLp f).condExp (m := m) Fact.out)
  have hef := ((Lp.memLp g).condExp (m := m) Fact.out).integrable_apply (Lp.memLp f)
  have heef := ((Lp.memLp g).condExp (m := m) Fact.out).integrable_apply
    ((Lp.memLp f).condExp (m := m) Fact.out)
  have h₁ := TauCeti.MeasureTheory.integral_bilin_sub_condExp B hm
    (f := μ[g | m]) stronglyMeasurable_condExp.aestronglyMeasurable
    ((Lp.memLp f).integrable Fact.out)
  have h₂ := TauCeti.MeasureTheory.integral_bilin_sub_condExp B.flip hm
    (f := μ[f | m]) stronglyMeasurable_condExp.aestronglyMeasurable
    ((Lp.memLp g).integrable Fact.out)
  simp only [B, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', map_sub] at h₁ h₂
  rw [integral_sub hef heef, sub_eq_zero] at h₁
  rw [integral_sub hgf heef, sub_eq_zero] at h₂
  rw [bochnerDualMap_apply_of_ae_eq (coeFn_condExpLpCLM g) .rfl,
    bochnerDualMap_apply_of_ae_eq .rfl (coeFn_condExpLpCLM f), h₁, h₂]

end TauCeti
