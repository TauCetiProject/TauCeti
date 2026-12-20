/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating multiplicative tests on a compact space

Characters restricted to a compact orbit still multiply and conjugate pointwise, even
when the orbit has no group law. If they separate points, their moments determine a
continuous density for any finite measure positive on open sets.
-/

public section

open MeasureTheory ContinuousMap Set Submodule
open scoped Pointwise

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- Stone–Weierstrass for the linear span of a conjugation-stable monoid of tests. -/
theorem ContinuousMap.dense_span_submonoid_of_separatesPoints (S : Submonoid C(X, 𝕜))
    (hstar : ∀ φ ∈ S, star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y) :
    Dense (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
  have hs : star (S : Set C(X, 𝕜)) ⊆ S := fun φ hφ ↦ by
    simpa using hstar (star φ) hφ
  have ha : (StarAlgebra.adjoin 𝕜 (S : Set C(X, 𝕜))).SeparatesPoints := by
    intro x y hxy
    obtain ⟨φ, hφ, hne⟩ := hsep x y hxy
    exact ⟨φ, ⟨φ, StarAlgebra.subset_adjoin 𝕜 _ hφ, rfl⟩, hne⟩
  have hd := starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ha
  have he : (StarAlgebra.adjoin 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) =
      (span 𝕜 (S : Set C(X, 𝕜)) : Set C(X, 𝕜)) := by
    rw [← StarSubalgebra.coe_toSubalgebra, ← Subalgebra.coe_toSubmodule,
      StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hs, Submonoid.closure_eq]
  rw [dense_iff_closure_eq, ← he, ← StarSubalgebra.topologicalClosure_coe, hd,
    StarSubalgebra.coe_top]

/-- A continuous density vanishes if its moments against a separating monoid of tests
closed under conjugation vanish. -/
theorem Continuous.eq_zero_of_integral_mul_eq_zero_of_separatesPoints
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → 𝕜} (hf : Continuous f)
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ x, φ x * f x ∂μ = 0) : f = 0 := by
  have hd := dense_span_submonoid_of_separatesPoints S hstar hsep
  exact hf.eq_zero_of_forall_integral_smul_eq_zero (μ := μ)
    (hf.integrable_of_compactSpace.integral_smul_eq_zero_of_span_closure_eq_top
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd) h)
