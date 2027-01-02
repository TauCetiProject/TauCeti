/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary

/-!
# Laurent monomials on the circle

For any finite measure on the circle and `1 ≤ p < ∞`, the Laurent monomials span a dense
subspace of `Lᵖ(μ)`. The proof uses Stone–Weierstrass and density of continuous functions.
-/

public section

open MeasureTheory
open scoped ENNReal
open Circle (coordinate)

variable {μ : Measure Circle} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A closed complex subspace of `Lᵖ(μ)` containing all Laurent monomials is the whole space. -/
theorem Submodule.eq_top_of_laurent_monomials_mem (S : Submodule ℂ (Lp ℂ p μ))
    (hp : p ≠ ∞) (hS : IsClosed (S : Set (Lp ℂ p μ)))
    (h : ∀ k n : ℕ, ContinuousMap.toLp p μ ℂ (star coordinate ^ k * coordinate ^ n) ∈ S) :
    S = ⊤ := by
  have htop := Circle.elemental_coordinate_eq_top
  rw [StarAlgebra.elemental] at htop
  have hle : (StarAlgebra.adjoin ℂ {coordinate}).toSubalgebra.toSubmodule ≤
      S.comap (ContinuousMap.toLp p μ ℂ).toLinearMap := by
    rw [StarAlgebra.adjoin_eq_span, Set.star_singleton, Set.singleton_union, Submodule.span_le]
    intro g hg
    obtain ⟨n, k, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hg
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, mul_comm]
    exact h k n
  rw [← Submodule.coe_eq_univ, ← hS.dense_iff]
  exact (ContinuousMap.toLp_denseRange ℂ μ ℂ hp).dense_of_mapsTo
    (ContinuousMap.toLp p μ ℂ).continuous
    (StarSubalgebra.dense_iff_topologicalClosure_eq_top.2 htop) fun _ hg ↦ hle hg
