/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Simple
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Stable subspaces in the weak-module comparison

Exponent coefficients and native modes act on the same complex vector space.
The involution `j = -n - 1` identifies the subspaces stable under the two
actions. Their restrictions agree as complete weak modules, and the original
submodule inclusion intertwines all modes. Stability transports the nonzero
simple-module condition and the existence of stable complements.

The restriction formulas and the two predicates use the conventions of the
Apache-2.0 Lean VOA development of Fedor K. Popov and Leonardo Rastelli,
revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, and of _Vertex Operator
Algebras in Lean_, v1.1, with Claude (Anthropic), Definitions 12.1, 12.4, and
12.5, printed pages 569–570, 572, and 574. Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- Complete exponent data for a weak module over the fixed formal vertex algebra. -/
abbrev ExponentWeakModule (A : FormalVertexAxioms ℂ V) (M : Type*)
    [AddCommGroup M] [Module ℂ M] :=
  {Y : StateCoefficients ℂ V M // IsRegular Y ∧ HasExponentVacuum A Y ∧ HasExponentJacobi A Y}

namespace ExponentWeakModule

variable {A : FormalVertexAxioms ℂ V} (Y : ExponentWeakModule A M)

/-- Every exponent coefficient preserves the specified linear subspace. -/
def IsStable (p : Submodule ℂ M) : Prop :=
  ∀ (a : V) (j : ℤ) (x : M), x ∈ p → Y.val a j x ∈ p

/-- The coefficient and native mode stability tests agree on the same subspace. -/
theorem isStable_iff_native (p : Submodule ℂ M) :
    Y.IsStable p ↔ (exponentCoefficientsEquivWeakModule A Y).IsStable p := by
  rw [FormalVertexAxioms.WeakModule.isStable_iff]
  simp only [exponentCoefficientsEquivWeakModule_apply_field, ncoeff_toNativeFields]
  constructor
  · intro h a n x hx
    exact h a (-n - 1) x hx
  · intro h a j x hx
    have hj : -(-j - 1) - 1 = j := by omega
    simpa only [hj] using h a (-j - 1) x hx

/-- Carrier-preserving equivalence between coefficient-stable and mode-stable subspaces. -/
def stableSubspaceEquiv :
    {p : Submodule ℂ M // Y.IsStable p} ≃
      {p : Submodule ℂ M // (exponentCoefficientsEquivWeakModule A Y).IsStable p} where
  toFun p := ⟨p.val, (Y.isStable_iff_native p.val).mp p.property⟩
  invFun p := ⟨p.val, (Y.isStable_iff_native p.val).mpr p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The forward comparison leaves the underlying subspace unchanged. -/
@[simp]
theorem stableSubspaceEquiv_apply_val (p : {p : Submodule ℂ M // Y.IsStable p}) :
    (Y.stableSubspaceEquiv p).val = p.val := by
  rfl

/-- The inverse comparison leaves the underlying subspace unchanged. -/
@[simp]
theorem stableSubspaceEquiv_symm_apply_val
    (p : {p : Submodule ℂ M // (exponentCoefficientsEquivWeakModule A Y).IsStable p}) :
    (Y.stableSubspaceEquiv.symm p).val = p.val := by
  rfl

variable (p : {p : Submodule ℂ M // Y.IsStable p})

/-- Restrict the complete exponent weak-module structure to a stable subspace. -/
def restrict : ExponentWeakModule A p.val :=
  (exponentCoefficientsEquivWeakModule A).symm
    ((exponentCoefficientsEquivWeakModule A Y).restrict p.val
      ((Y.isStable_iff_native p.val).mp p.property))

/-- Forward transport of the restricted exponent data recovers the full native restriction. -/
@[simp]
theorem toNative_restrict :
    exponentCoefficientsEquivWeakModule A (Y.restrict p) =
      (exponentCoefficientsEquivWeakModule A Y).restrict p.val
        ((Y.isStable_iff_native p.val).mp p.property) :=
  (exponentCoefficientsEquivWeakModule A).apply_symm_apply _

/-- The restricted exponent coefficient agrees after coercion with its ambient coefficient. -/
theorem coe_restrict_coeff (a : V) (j : ℤ) (x : p.val) :
    ((Y.restrict p).val a j x : M) = Y.val a j (x : M) := by
  unfold restrict
  simp only [exponentCoefficientsEquivWeakModule_symm_apply_val,
    LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff]
  rw [FormalVertexAxioms.WeakModule.coe_ncoeff_restrict_apply,
    exponentCoefficientsEquivWeakModule_apply_field, ncoeff_toNativeFields]
  rw [show -(-j - 1) - 1 = j by omega]

/-- The submodule inclusion is a morphism for the transported weak-module structures. -/
def restrictInclusion :
    FormalVertexAxioms.WeakModule.Hom
      (exponentCoefficientsEquivWeakModule A (Y.restrict p))
      (exponentCoefficientsEquivWeakModule A Y) where
  toLinearMap := p.val.subtype
  map_ncoeff_field_apply' a n x := by
    rw [Y.toNative_restrict p]
    exact FormalVertexAxioms.WeakModule.coe_ncoeff_restrict_apply _ _ _ a n x

/-- The transported morphism is the original submodule inclusion as a linear map. -/
@[simp]
theorem restrictInclusion_toLinearMap : (Y.restrictInclusion p).toLinearMap = p.val.subtype := by
  rfl

/-- The original inclusion intertwines every integer mode of every state. -/
theorem restrictInclusion_map_mode (a : V) (n : ℤ) (x : p.val) :
    p.val.subtype ((((exponentCoefficientsEquivWeakModule A (Y.restrict p)).field a)[[n]]) x) =
      (((exponentCoefficientsEquivWeakModule A Y).field a)[[n]]) (p.val.subtype x) :=
  (Y.restrictInclusion p).map_ncoeff_field_apply a n x

/-- A nonzero coefficient module with no proper nonzero stable subspace is native-simple. -/
theorem isSimple_iff :
    (Nontrivial M ∧ ∀ p : {p : Submodule ℂ M // Y.IsStable p}, p.val = ⊥ ∨ p.val = ⊤) ↔
      (exponentCoefficientsEquivWeakModule A Y).IsSimple := by
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun p hp => h (Y.stableSubspaceEquiv.symm ⟨p, hp⟩)⟩
  · intro h
    refine ⟨h.nontrivial, fun p => ?_⟩
    exact h.eq_bot_or_eq_top p.val ((Y.isStable_iff_native p.val).mp p.property)

/-- Existence of a stable complement for every stable subspace is convention-independent. -/
theorem exists_stable_complement_iff :
    (∀ p : {p : Submodule ℂ M // Y.IsStable p},
      ∃ q : {p : Submodule ℂ M // Y.IsStable p}, IsCompl p.val q.val) ↔
    (∀ p : {p : Submodule ℂ M // (exponentCoefficientsEquivWeakModule A Y).IsStable p},
      ∃ q : {p : Submodule ℂ M // (exponentCoefficientsEquivWeakModule A Y).IsStable p},
        IsCompl p.val q.val) := by
  constructor
  · intro h p
    obtain ⟨q, hq⟩ := h (Y.stableSubspaceEquiv.symm p)
    exact ⟨Y.stableSubspaceEquiv q, hq⟩
  · intro h p
    obtain ⟨q, hq⟩ := h (Y.stableSubspaceEquiv p)
    exact ⟨Y.stableSubspaceEquiv.symm q, hq⟩

end ExponentWeakModule

end TauCeti.VertexCoefficientComparison
