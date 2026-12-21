/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating multiplicative tests on a compact space

Characters restricted to a compact orbit still multiply and conjugate pointwise, even
when the orbit has no group law. If they separate points, their moments determine a
continuous density for any finite measure positive on open sets.
-/

public section

open MeasureTheory ContinuousMap

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- A continuous density vanishes if its moments against a separating monoid of tests
closed under conjugation vanish. -/
theorem Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → 𝕜} (hf : Continuous f)
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ x, φ x * f x ∂μ = 0) : f = 0 := by
  have hd := S.dense_span_of_separatesPoints hstar hsep
  exact hf.eq_zero_of_forall_integral_smul_eq_zero (μ := μ)
    (hf.integrable_of_compactSpace.integral_smul_eq_zero_of_span_closure_eq_top
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd) h)
