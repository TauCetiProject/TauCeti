/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport

/-!
# Test functions acting on a representation of a Lie group

Let `π` be a strongly continuous representation of a Lie group `G` on a complex Banach space `V`
(every orbit `g ↦ π g v` is continuous) and `μ` a measure on `G` that is finite on compact sets.
A test function `a ∈ C_c^∞(G)` acts on `V` by the **integrated operator**

`π(a) v = ∫ y, a y • π y v ∂μ`,

a bounded operator, linear in `a`. By `ContRepresentation.exists_norm_le_of_isCompact` (the
Banach–Steinhaus theorem) the operators `π y` are uniformly bounded on the compact support of `a`,
which bounds `π(a)`. For a left-invariant measure `π g ∘ π(a) = π(L_g a)`, where
`L_g a = a (g⁻¹ * ·)` is left translation, and `π(a * b) = π(a) ∘ π(b)`. Along the smooth
approximate identities `u_U` of `TauCeti/Geometry/Lie/TestFunction/ApproximateIdentity.lean`,
`π(u_U) v → v` for every `v`.

This is the operator of Gårding's smoothing argument, which shows that each `π(a) v` is a smooth
vector and hence that the smooth vectors are dense.

## Main definitions

* `ContRepresentation.lieIntegratedOperator π hπ μ`: the integrated operator `a ↦ π(a)`, a linear
  map from the test functions to the bounded operators on `V`.

## Main results

* `ContRepresentation.lieIntegratedOperator_apply`: `π(a) v = ∫ y, a y • π y v ∂μ`.
* `ContRepresentation.norm_lieIntegratedOperator_le`: `‖π(a)‖ ≤ C * ∫ ‖a‖ dμ` when `‖π y‖ ≤ C`
  on the support of `a`.
* `ContRepresentation.apply_lieIntegratedOperator`: `π g (π(a) v) = π(L_g a) v` for a
  left-invariant measure.
* `ContRepresentation.lieIntegratedOperator_convolution`: `π(a * b) = π(a) ∘ π(b)` for a
  left-invariant measure.
* `ContRepresentation.IsUnitary.adjoint_lieIntegratedOperator`: `π(a)† = π(a^*)` for a unitary
  representation and an inversion-invariant measure.
* `ContRepresentation.tendsto_lieIntegratedOperator_smoothApproximateIdentity`:
  `π(u_U) v → v` as `U` shrinks to the identity.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [MeasurableSpace G]
  [OpensMeasurableSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (π : ContRepresentation ℂ G V) (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

include hπ in
/-- The integrand `y ↦ a y • π y v` of the integrated operator is integrable. -/
theorem integrable_lieTestFunction_smul (a : LieTestFunction I G) (v : V) :
    Integrable (fun y ↦ a y • π y v) μ := by
  simpa using integrable_compactlySupported_smul π hπ μ
    (LieTestFunction.toCompactlySupportedContinuousMap I G a) v

variable [CompleteSpace V]

/-- The **integrated operator** of a strongly continuous representation of a Lie group on a
complex Banach space: a test function `a` acts by `π(a) v = ∫ y, a y • π y v ∂μ`. It is the
integrated operator `ContRepresentation.integratedOperatorCc` of the compactly supported continuous
function underlying `a`. -/
def lieIntegratedOperator : LieTestFunction I G →ₗ[ℂ] V →L[ℂ] V :=
  integratedOperatorCc π hπ μ ∘ₗ LieTestFunction.toCompactlySupportedContinuousMap I G

/-- The integrated operator of a test function is that of the underlying compactly supported
continuous function. -/
theorem lieIntegratedOperator_eq_integratedOperatorCc (a : LieTestFunction I G) :
    lieIntegratedOperator π hπ μ a =
      integratedOperatorCc π hπ μ (LieTestFunction.toCompactlySupportedContinuousMap I G a) :=
  (rfl)

/-- The integrated operator is integration of the orbit against the test function. -/
theorem lieIntegratedOperator_apply (a : LieTestFunction I G) (v : V) :
    lieIntegratedOperator π hπ μ a v = ∫ y, a y • π y v ∂μ := by
  simp [lieIntegratedOperator_eq_integratedOperatorCc, integratedOperatorCc_apply]

/-- `‖π(a)‖ ≤ C * ∫ ‖a‖ dμ` when `‖π y‖ ≤ C` on a set containing the support of `a`. -/
theorem norm_lieIntegratedOperator_le (a : LieTestFunction I G) {K : Set G}
    (hK : tsupport a ⊆ K) {C : ℝ} (hC : ∀ y ∈ K, ‖(π y : V →L[ℂ] V)‖ ≤ C) :
    ‖lieIntegratedOperator π hπ μ a‖ ≤ C * ∫ y, ‖a y‖ ∂μ := by
  simpa [lieIntegratedOperator_eq_integratedOperatorCc] using
    norm_integratedOperatorCc_le π hπ μ (LieTestFunction.toCompactlySupportedContinuousMap I G a)
      (by simpa using hK) hC

/-- `‖π(a) v‖ ≤ C * (∫ ‖a‖ dμ) * ‖v‖` when `‖π y‖ ≤ C` on a set containing the support of `a`. -/
theorem norm_lieIntegratedOperator_apply_le (a : LieTestFunction I G) {K : Set G}
    (hK : tsupport a ⊆ K) {C : ℝ} (hC : ∀ y ∈ K, ‖(π y : V →L[ℂ] V)‖ ≤ C) (v : V) :
    ‖lieIntegratedOperator π hπ μ a v‖ ≤ C * (∫ y, ‖a y‖ ∂μ) * ‖v‖ :=
  (lieIntegratedOperator π hπ μ a).le_of_opNorm_le (norm_lieIntegratedOperator_le π hπ μ a hK hC) v

variable [LieGroup I ∞ G] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **Translation.** For a left-invariant measure, `π g (π(a) v) = π(L_g a) v`, where
`L_g a = a (g⁻¹ * ·)` is the left translate of `a`. -/
theorem apply_lieIntegratedOperator (g : G) (a : LieTestFunction I G) (v : V) :
    π g (lieIntegratedOperator π hπ μ a v) =
      lieIntegratedOperator π hπ μ (LieTestFunction.leftTranslate g a) v := by
  simp only [lieIntegratedOperator_eq_integratedOperatorCc]
  rw [← ContinuousLinearMap.comp_apply,
    comp_integratedOperatorCc π hπ μ (measurePreserving_mul_left μ g) fun y ↦ ?_]
  simp [LieTestFunction.leftTranslate_apply]

/-- **Convolution acts by composition**: `π(a * b) = π(a) ∘ π(b)` for a left-invariant measure. -/
theorem lieIntegratedOperator_convolution (a b : LieTestFunction I G) :
    lieIntegratedOperator π hπ μ (LieTestFunction.convolution μ a b) =
      lieIntegratedOperator π hπ μ a ∘L lieIntegratedOperator π hπ μ b := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simp only [lieIntegratedOperator_eq_integratedOperatorCc]
  exact integratedOperatorCc_eq_comp_of_mconvolution π hπ μ fun g ↦ by simp [mconvolution_def]

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
/-- **The adjoint of an integrated operator.** For a unitary representation and an
inversion-invariant measure, `π(a)† = π(a^*)` with `a^* g = conj (a g⁻¹)`. -/
theorem IsUnitary.adjoint_lieIntegratedOperator [MeasurableInv G] [μ.IsInvInvariant] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ G W} (hu : IsUnitary σ) (hσ : ∀ w, Continuous fun g ↦ σ g w)
    (a : LieTestFunction I G) :
    ContinuousLinearMap.adjoint (lieIntegratedOperator σ hσ μ a) =
      lieIntegratedOperator σ hσ μ (LieTestFunction.involution a) := by
  simp only [lieIntegratedOperator_eq_integratedOperatorCc]
  exact hu.adjoint_integratedOperatorCc μ hσ fun g ↦ by simp

end ContRepresentation

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V} (hπ : ∀ v, Continuous fun g ↦ π g v) (μ : Measure G)
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- **Approximate identity.** Along the smooth approximate identities `u_U`, the integrated
operators tend strongly to the identity: `π(u_U) v → v` as `U` shrinks to the identity. -/
theorem tendsto_lieIntegratedOperator_smoothApproximateIdentity (v : V) :
    Tendsto (fun U ↦ lieIntegratedOperator π hπ μ
      (LieTestFunction.smoothApproximateIdentity I μ U) v) atBot (𝓝 v) := by
  simpa [lieIntegratedOperator_apply] using
    LieTestFunction.tendsto_integral_smoothApproximateIdentity_smul I μ (hπ v)

end ContRepresentation
