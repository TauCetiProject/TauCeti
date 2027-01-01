/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Equivariant
public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Equivariant

/-!
# Equivariant Kasparov cycles

Let `σ` and `τ` be actions of a topological group `G` on graded C⋆-algebras `(A, α)` and `(B, β)`.
An *equivariant Kasparov cycle* is a Kasparov cycle `(E, φ, F)` for `(A, α)` and `(B, β)` together
with an action of `G` on the Hilbert module `E` over `(B, τ)` such that

* the action preserves the grading of `E`,
* `φ` is equivariant, `g φ(a) g⁻¹ = φ(g a)`,
* `g ↦ g F g⁻¹` is norm-continuous, and
* `(g F g⁻¹ - F) φ(a)` is module-compact for all `g` and `a`.

The theory of `KK_G` takes `G` second countable locally compact and `σ`, `τ` grading-preserving;
the definitions of this file do not use these assumptions. As in
`TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic`, the coefficient action is written on the
left, so the cycles for `KK_G(A, B)` live on modules over `Bᵐᵒᵖ`, with the action
`TauCeti.CStarAction.op` and the grading `TauCeti.StarGrading.op`.

## Main declarations

* `TauCeti.EquivariantKasparovCycle σ τ α β E`: equivariant Kasparov cycles on `E`.
* `TauCeti.EquivariantKasparovCycle.action_rep_apply` and `rep_mul_operatorAction_op_sub_mem`:
  covariance of the representation, and the invariance condition with the representation on the
  left.
* `TauCeti.EquivariantKasparovCycle.IsDegenerate`: degenerate cycles.
* `TauCeti.EquivariantKasparovCycle.comap`: restriction along an equivariant graded
  `⋆`-homomorphism into `A`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 20.2.1.
-/

public section

namespace TauCeti

open AdjointableMap

variable {G A A' A'' B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra B]
  [PartialOrder B] [StarOrderedRing B] {σ : CStarAction G A} {σ' : CStarAction G A'}
  {σ'' : CStarAction G A''} {τ : CStarAction G B} {α : StarGrading A} {α' : StarGrading A'}
  {α'' : StarGrading A''} {β : StarGrading B} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

variable (σ τ α β E) in
/-- An equivariant Kasparov cycle for the graded `G`-algebras `(A, σ, α)` and `(B, τ, β)` on the
Hilbert C⋆-module `E` over `B`: a Kasparov cycle with an action of `G` on `E` which preserves the
grading, makes the representation equivariant, and for which the operator is `G`-continuous and
`G`-invariant modulo module-compact operators on the range of the representation. -/
@[ext]
structure EquivariantKasparovCycle extends KasparovCycle α β E where
  /-- The action of `G` on the module. -/
  action : CStarModuleAction τ E
  /-- The action preserves the grading of the module. -/
  action_grading (g : G) (x : E) : action g (grading x) = grading (action g x)
  /-- The representation is equivariant. -/
  operatorAction_rep (g : G) (a : A) : action.operatorAction g (rep a) = rep (σ g a)
  /-- The operator is `G`-continuous. -/
  continuous_operatorAction_op : Continuous fun g => action.operatorAction g op
  /-- The operator is `G`-invariant modulo module-compact operators, on the range of the
  representation. -/
  operatorAction_op_sub_mul_rep_mem (g : G) (a : A) :
    (action.operatorAction g op - op) * rep a ∈ compactOperator B E E

namespace EquivariantKasparovCycle

attribute [simp] operatorAction_rep

variable (P : EquivariantKasparovCycle σ τ α β E)

/-- The representation is covariant: `g (φ(a) x) = φ(g a) (g x)`. -/
theorem action_rep_apply (g : G) (a : A) (x : E) :
    P.action g (P.rep a x) = P.rep (σ g a) (P.action g x) :=
  P.action.operatorAction_eq_iff.1 (P.operatorAction_rep g a) x

/-- The invariance condition on the operator with the representation on the left:
`φ(a) (g F g⁻¹ - F)` is module-compact. -/
theorem rep_mul_operatorAction_op_sub_mem (g : G) (a : A) :
    P.rep a * (P.action.operatorAction g P.op - P.op) ∈ compactOperator B E E := by
  have h := P.action.operatorAction_mem_compactOperator g
    (P.op_sub_star_mul_rep_mem (σ g⁻¹ (star a)))
  have key := sub_mem (add_mem (P.operatorAction_op_sub_mul_rep_mem g (star a))
    (P.op_sub_star_mul_rep_mem (star a))) h
  rw [← star_mem_compactOperator_iff]
  convert key using 1
  simp only [map_mul, map_sub, map_star, star_mul, star_sub, P.operatorAction_rep,
    CStarAction.apply_inv_apply]
  noncomm_ring

/-- An equivariant Kasparov cycle is degenerate when the operators required to be module-compact
vanish. -/
@[mk_iff]
structure IsDegenerate : Prop extends KasparovCycle.IsDegenerate P.toKasparovCycle where
  /-- The operator of a degenerate cycle is `G`-invariant on the range of the representation. -/
  operatorAction_op_mul_rep (g : G) (a : A) :
    P.action.operatorAction g P.op * P.rep a = P.op * P.rep a

/-- The restriction `(E, φ ∘ f, F)` of an equivariant cycle along an equivariant graded
`⋆`-homomorphism `f : A' → A`. -/
def comap (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) (he : σ'.IsEquivariant σ f) :
    EquivariantKasparovCycle σ' τ α' β E where
  toKasparovCycle := P.toKasparovCycle.comap f hf
  action := P.action
  action_grading g x := by simpa using P.action_grading g x
  operatorAction_rep g a := by simp [he.apply g a]
  continuous_operatorAction_op := by simpa using P.continuous_operatorAction_op
  operatorAction_op_sub_mul_rep_mem g a := by
    simpa using P.operatorAction_op_sub_mul_rep_mem g (f a)

section Comap

variable (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) (he : σ'.IsEquivariant σ f)

@[simp]
theorem toKasparovCycle_comap :
    (P.comap f hf he).toKasparovCycle = P.toKasparovCycle.comap f hf :=
  (rfl)

@[simp]
theorem action_comap : (P.comap f hf he).action = P.action :=
  (rfl)

@[simp]
theorem comap_id : P.comap (.id ℂ A) (.id α) .id = P := by
  ext1 <;> simp

/-- Restriction along a composite is the iterated restriction. -/
@[simp]
theorem comap_comap (g : A'' →⋆ₙₐ[ℂ] A') (hg : α''.IsGradedHom α' g)
    (hge : σ''.IsEquivariant σ' g) :
    (P.comap f hf he).comap g hg hge = P.comap (f.comp g) (hf.comp hg) (he.comp hge) := by
  ext1 <;> simp

variable {P} in
/-- The restriction of a degenerate cycle is degenerate. -/
theorem IsDegenerate.comap (hP : P.IsDegenerate) : (P.comap f hf he).IsDegenerate :=
  ⟨hP.toIsDegenerate.comap f hf,
    fun g a => by simpa using hP.operatorAction_op_mul_rep g (f a)⟩

end Comap

end EquivariantKasparovCycle

end TauCeti
