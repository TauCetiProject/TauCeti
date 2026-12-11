/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Topology.ContinuousMap.CompactConvergence.StoneWeierstrass

/-!
# Density of ridge functions

A *ridge function* on a real inner product space `E` is a function of the form `x ↦ h ⟪a, x⟫`
with `a ∈ E` and `h : ℝ → ℝ` continuous. The linear span of the exponential ridge functions
`x ↦ exp ⟪a, x⟫` forms a point-separating algebra of continuous functions: it contains `1`
(`a = 0`), is closed under multiplication by `exp ⟪a, x⟫ * exp ⟪b, x⟫ = exp ⟪a + b, x⟫`, and
separates distinct points `x ≠ y` via `a = x - y`. By Stone–Weierstrass on each compact set, the
linear span of the exponential ridge functions—and hence of all ridge functions—is dense on
compact sets of any real inner product space.

## Main results

* `TauCeti.denseOnCompacts_span_exp_inner`: the linear span of `x ↦ exp ⟪a, x⟫` is dense on
  compact sets.
* `TauCeti.denseOnCompacts_span_ridge`: the linear span of continuous ridge functions
  `x ↦ h ⟪a, x⟫` is dense on compact sets.

## References

* Allan Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8
  (1999), p. 154 and Theorem 3.2.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

/-- The linear span of the exponential ridge functions `x ↦ exp ⟪a, x⟫` is dense on compact sets
of any real inner product space. -/
theorem denseOnCompacts_span_exp_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    DenseOnCompacts
      ((Submodule.span ℝ (Set.range fun a : E => fun x : E => Real.exp ⟪a, x⟫) :
        Submodule ℝ (E → ℝ)) : Set (E → ℝ)) := by
  let expInner (a : E) : C(E, ℝ) := ⟨fun x => Real.exp ⟪a, x⟫, by fun_prop⟩
  let M : Submonoid C(E, ℝ) :=
    { carrier := Set.range expInner
      one_mem' := ⟨0, by ext x; simp [expInner]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by ext x; simp [expInner, inner_add_left, Real.exp_add]⟩ }
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ (M : Set C(E, ℝ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨expInner (x - y), ?_, fun heq => hxy ?_⟩
    · refine ⟨expInner (x - y), Algebra.subset_adjoin ⟨x - y, rfl⟩, rfl⟩
    · have hinner : ⟪x - y, x⟫ = ⟪x - y, y⟫ := Real.exp_injective heq
      have hsub : ⟪x - y, x - y⟫ = 0 := by rw [inner_sub_right, hinner, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  have hdense := denseOnCompacts_of_separatesPoints hsep
  have himg : ((fun g : C(E, ℝ) => (g : E → ℝ)) '' (A : Set C(E, ℝ))) =
      (Submodule.span ℝ (Set.range fun a : E => fun x : E => Real.exp ⟪a, x⟫) :
        Set (E → ℝ)) := by
    have hA : (A : Set C(E, ℝ)) = (Submodule.span ℝ (Set.range expInner) : Set C(E, ℝ)) := by
      rw [← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]
      have hM : (M : Set C(E, ℝ)) = Set.range expInner :=
        Set.ext fun g => SetLike.mem_coe.trans M.mem_carrier.symm
      rw [hM]
    have hcoe : (fun g : C(E, ℝ) => (g : E → ℝ)) = ContinuousMap.coeFnLinearMap ℝ := by
      ext g x
      simp
    have hrange : (ContinuousMap.coeFnLinearMap ℝ) '' Set.range expInner =
        Set.range (fun a : E => fun x : E => Real.exp ⟪a, x⟫) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun a => by ext x; simp [expInner])
    rw [hA, hcoe, ← Submodule.map_coe, Submodule.map_span, hrange]
  rwa [himg] at hdense

/-- **Density of ridge functions.** The linear span of the ridge functions `x ↦ h ⟪a, x⟫`, with
`a ∈ E` and `h : ℝ → ℝ` continuous, is dense on compact sets of any real inner product space. -/
theorem denseOnCompacts_span_ridge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    DenseOnCompacts ((Submodule.span ℝ
      {g : E → ℝ | ∃ (a : E) (h : ℝ → ℝ), Continuous h ∧ g = fun x => h ⟪a, x⟫} :
        Submodule ℝ (E → ℝ)) : Set (E → ℝ)) := by
  refine denseOnCompacts_span_exp_inner.of_approx ?_
  refine (subset_closureOnCompacts _).trans' (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨a, rfl⟩
  exact ⟨a, Real.exp, Real.continuous_exp, rfl⟩

end TauCeti
