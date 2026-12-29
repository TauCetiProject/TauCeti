/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Simple

/-!
# Stable subspaces in the weak-module comparison

Exponent coefficients and native modes act on the same module over a commutative ring.
The involution `j = -n - 1` identifies the subspaces stable under the two
actions. Their restrictions agree as complete weak modules, and the original
submodule inclusion intertwines all modes. Stability transports the nonzero
simple-module condition and the existence of stable complements.

The restriction formulas and the two predicates use the conventions of the
Apache-2.0 Lean VOA development of Fedor K. Popov and Leonardo Rastelli,
revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, and of _Vertex Operator
Algebras in Lean_, v1.1, with Claude (Anthropic), Definitions 12.1, 12.4, and
12.5, printed pages 569–570, 572, and 574. The sources work over `ℂ`; the comparison here holds
over any commutative ring. Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M]
  [Module R M]

namespace ExponentWeakModule

variable {A : FormalVertexAxioms R V} (Y : ExponentWeakModule A M)

/-- Every exponent coefficient preserves the specified linear subspace. -/
def IsStable (p : Submodule R M) : Prop :=
  ∀ (a : V) (j : ℤ) (x : M), x ∈ p → Y.val a j x ∈ p

/-- Stability is exactly closure under every exponent coefficient of every state. -/
theorem isStable_iff (p : Submodule R M) :
    Y.IsStable p ↔ ∀ (a : V) (j : ℤ) (x : M), x ∈ p → Y.val a j x ∈ p :=
  Iff.rfl

/-- The coefficient and native mode stability tests agree on the same subspace. -/
theorem isStable_iff_native (p : Submodule R M) :
    Y.IsStable p ↔ (exponentCoefficientsEquivWeakModule A Y).IsStable p := by
  rw [FormalVertexAxioms.WeakModule.isStable_iff, exponentCoefficientsEquivWeakModule_apply_field]
  constructor
  · intro h a n x hx
    simpa only [ncoeff_toNativeFields] using h a (-n - 1) x hx
  · intro h a j x hx
    rw [← coeff_toNativeFields Y.val Y.property.1, VertexOperator.coeff_eq_ncoeff]
    exact h a (-j - 1) x hx

/-- Carrier-preserving equivalence between coefficient-stable and mode-stable subspaces. -/
def stableSubspaceEquiv :
    {p : Submodule R M // Y.IsStable p} ≃
      {p : Submodule R M // (exponentCoefficientsEquivWeakModule A Y).IsStable p} :=
  Equiv.subtypeEquivRight Y.isStable_iff_native

/-- The forward comparison leaves the underlying subspace unchanged. -/
@[simp]
theorem stableSubspaceEquiv_apply_val (p : {p : Submodule R M // Y.IsStable p}) :
    (Y.stableSubspaceEquiv p).val = p.val := by
  rfl

/-- The inverse comparison leaves the underlying subspace unchanged. -/
@[simp]
theorem stableSubspaceEquiv_symm_apply_val
    (p : {p : Submodule R M // (exponentCoefficientsEquivWeakModule A Y).IsStable p}) :
    (Y.stableSubspaceEquiv.symm p).val = p.val := by
  rfl

variable (p : {p : Submodule R M // Y.IsStable p})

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
@[simp]
theorem coe_restrict_coeff (a : V) (j : ℤ) (x : p.val) :
    ((Y.restrict p).val a j x : M) = Y.val a j (x : M) := by
  unfold restrict
  simp only [exponentCoefficientsEquivWeakModule_symm_apply_val,
    LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff]
  rw [FormalVertexAxioms.WeakModule.coe_ncoeff_restrict_apply,
    exponentCoefficientsEquivWeakModule_apply_field, ← VertexOperator.coeff_eq_ncoeff,
    coeff_toNativeFields]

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

/-- The transported morphism sends a vector of the stable subspace to itself in the ambient
module. -/
@[simp]
theorem restrictInclusion_apply (x : p.val) : Y.restrictInclusion p x = (x : M) := (rfl)

/-- The original inclusion intertwines every integer mode of every state. -/
theorem restrictInclusion_map_mode (a : V) (n : ℤ) (x : p.val) :
    p.val.subtype ((((exponentCoefficientsEquivWeakModule A (Y.restrict p)).field a)[[n]]) x) =
      (((exponentCoefficientsEquivWeakModule A Y).field a)[[n]]) (p.val.subtype x) :=
  (Y.restrictInclusion p).map_ncoeff_field_apply a n x

/-- A nonzero coefficient module with no proper nonzero stable subspace is native-simple. -/
theorem isSimple_iff :
    (Nontrivial M ∧ ∀ p : {p : Submodule R M // Y.IsStable p}, p.val = ⊥ ∨ p.val = ⊤) ↔
      (exponentCoefficientsEquivWeakModule A Y).IsSimple := by
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun p hp => h (Y.stableSubspaceEquiv.symm ⟨p, hp⟩)⟩
  · intro h
    refine ⟨h.nontrivial, fun p => ?_⟩
    exact h.eq_bot_or_eq_top p.val ((Y.isStable_iff_native p.val).mp p.property)

/-- Existence of a stable complement for every stable subspace is convention-independent. -/
theorem exists_stable_complement_iff :
    (∀ p : {p : Submodule R M // Y.IsStable p},
      ∃ q : {p : Submodule R M // Y.IsStable p}, IsCompl p.val q.val) ↔
    (∀ p : {p : Submodule R M // (exponentCoefficientsEquivWeakModule A Y).IsStable p},
      ∃ q : {p : Submodule R M // (exponentCoefficientsEquivWeakModule A Y).IsStable p},
        IsCompl p.val q.val) :=
  Y.stableSubspaceEquiv.forall_congr fun _ => Y.stableSubspaceEquiv.exists_congr fun _ => Iff.rfl

end ExponentWeakModule

end TauCeti.VertexCoefficientComparison
