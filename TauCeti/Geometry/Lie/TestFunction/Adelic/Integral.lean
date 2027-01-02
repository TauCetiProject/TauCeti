/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Integrals against pure tensors of test functions

Let `a` be a test function on `G` and `e` a locally constant function with compact support on `Gf`.
Let `Φ` be a function on `G × Gf` such that `Φ (g, u)` does not depend on `u` in the support of `e`,
say `Φ (g, u) = φ g`. Then the integral of `Φ` against the adelic test function `a ⊗ e` is the
integral of `φ` against `a`, times the integral of `e`.

## Main results

* `TauCeti.AdelicTestFunction.integral_toFunction_tmul_smul`: the formula for an s-finite measure on
  `G`.
* `TauCeti.AdelicTestFunction.integral_toFunction_tmul_smul_of_measure_ne_top`: the formula for a
  measure on `G` which is finite on the support of `a`, for instance a Haar measure.
-/

public section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [MeasurableSpace G]
  {Gf : Type*} [TopologicalSpace Gf] [MeasurableSpace Gf]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {m : Measure Gf} [SFinite m]

/-- **Integration against `a ⊗ e`.** If `Φ (g, u) = φ g` for all `g` and all `u` in the support of
`e`, then the integral of `Φ` against `a ⊗ e` over `G × Gf` is the integral of `φ` against `a` over
`G`, times the integral of `e`. -/
theorem integral_toFunction_tmul_smul (μ : Measure G) [SFinite μ] (a : LieTestFunction I G)
    (e : compactlySupported ℂ Gf ℂ) {Φ : G × Gf → V} {φ : G → V}
    (hΦ : ∀ g, ∀ u ∈ support e.val, Φ (g, u) = φ g) :
    ∫ p, toFunction I G Gf (a ⊗ₜ[ℂ] e) p • Φ p ∂μ.prod m =
      (∫ t, e.val t ∂m) • ∫ g, a g • φ g ∂μ := by
  have hpt (p : Gf × G) : toFunction I G Gf (a ⊗ₜ[ℂ] e) p.swap • Φ p.swap =
      e.val p.1 • a p.2 • φ p.2 := by
    rw [toFunction_tmul, mul_comm, mul_smul, Prod.fst_swap, Prod.snd_swap]
    by_cases hp : e.val p.1 = 0
    · simp [hp]
    · rw [← hΦ _ _ hp, Prod.swap]
  rw [← integral_prod_swap]
  simp_rw [hpt]
  exact integral_prod_smul (fun t ↦ e.val t) fun g ↦ a g • φ g

/-- `integral_toFunction_tmul_smul` for a measure on `G` which need not be s-finite, but is finite
on the support of `a`, for instance a Haar measure. -/
theorem integral_toFunction_tmul_smul_of_measure_ne_top [OpensMeasurableSpace G] {μ : Measure G}
    {a : LieTestFunction I G} (hμ : μ (tsupport a) ≠ ⊤) (e : compactlySupported ℂ Gf ℂ)
    {Φ : G × Gf → V} {φ : G → V} (hΦ : ∀ g, ∀ u ∈ support e.val, Φ (g, u) = φ g) :
    ∫ p, toFunction I G Gf (a ⊗ₜ[ℂ] e) p • Φ p ∂μ.prod m =
      (∫ t, e.val t ∂m) • ∫ g, a g • φ g ∂μ := by
  have ha {g : G} (hg : g ∉ tsupport a) : a g = 0 := image_eq_zero_of_notMem_tsupport hg
  have : IsFiniteMeasure (μ.restrict (tsupport a)) := isFiniteMeasure_restrict.2 hμ
  have h := integral_toFunction_tmul_smul (m := m) (μ.restrict (tsupport a)) a e hΦ
  rw [Measure.restrict_prod_eq_prod_univ_of_measurableSet _ _ (isClosed_tsupport a).measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [toFunction_tmul, ha fun hp' ↦ hp ⟨hp', trivial⟩, zero_mul, zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by rw [ha hg, zero_smul]] at h
  exact h

end TauCeti.AdelicTestFunction
