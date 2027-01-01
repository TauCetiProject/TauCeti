/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Bases of weight vectors for a diagonalizable group

Let `V` be a comodule over a coalgebra `C` and let `π : C → R[X]` be a coalgebra morphism, for
instance the coordinate morphism of a homomorphism `D(X) → G`. This file describes the weight spaces
`TauCeti.DiagonalizableGroup.weightSpace V π x` through a basis of `V` consisting of weight vectors.
The basis vectors of weight `x` span the `x`-weight space, so the multiplicity of `x` is the number
of basis vectors of weight `x`. Every finite torsion-free `V` over a principal ideal domain has such
a basis, and so does every finite-dimensional `V` over a field.

## Main statements

* `Module.Basis.diagonalizableGroupWeightSpace_eq_span`: the basis vectors of weight `x` span the
  `x`-weight space.
* `Module.Basis.finrank_diagonalizableGroupWeightSpace_eq_card`: the dimension of the `x`-weight
  space is the number of basis vectors of weight `x`.
* `Module.Basis.diagonalizableGroupWeightSpace_ne_bot_iff`: the weights are the weights of the
  basis vectors.
* `TauCeti.DiagonalizableGroup.exists_basis_mem_weightSpace`: a finite torsion-free comodule
  over a principal ideal domain has a basis of weight vectors.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open Module

namespace TauCeti.DiagonalizableGroup

universe v w

section Semiring

variable {R C V X ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid V] [Module R V] [Comodule R C V] (π : C →ₗc[R] MonoidAlgebra R X)
  (b : Basis ι R V) {wt : ι → X} (hb : ∀ i, b i ∈ weightSpace V π (wt i)) (x : X)
include hb

/-- In a basis of weight vectors, those of weight `x` span the `x`-weight space. -/
theorem _root_.Module.Basis.diagonalizableGroupWeightSpace_eq_span :
    weightSpace V π x = Submodule.span R (b '' {i | wt i = x}) := by
  simp only [weightSpace_eq_comoduleWeightSpace] at hb
  rw [weightSpace_eq_comoduleWeightSpace]
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  exact b.comoduleWeightSpace_eq_span wt hb x

/-- **Weight multiplicities count weight basis vectors.** In a basis of weight vectors, the
dimension of the `x`-weight space is the number of basis vectors of weight `x`. -/
theorem _root_.Module.Basis.finrank_diagonalizableGroupWeightSpace_eq_card
    [StrongRankCondition R] :
    finrank R (weightSpace V π x) = Nat.card {i // wt i = x} := by
  simp only [weightSpace_eq_comoduleWeightSpace] at hb
  rw [weightSpace_eq_comoduleWeightSpace]
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  exact b.finrank_comoduleWeightSpace_eq_card wt hb x

/-- **The weights are the weights of the basis vectors.** In a basis of weight vectors, the
`x`-weight space is nonzero exactly when `x` is the weight of a basis vector. -/
theorem _root_.Module.Basis.diagonalizableGroupWeightSpace_ne_bot_iff [Nontrivial R] :
    weightSpace V π x ≠ ⊥ ↔ x ∈ Set.range wt := by
  rw [b.diagonalizableGroupWeightSpace_eq_span π hb, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv₀⟩
    by_contra h
    have hempty : {i | wt i = x} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ h ⟨i, hi⟩
    rw [hempty, Set.image_empty, Submodule.span_empty] at hv
    exact hv₀ hv
  · rintro ⟨i, hi⟩
    exact ⟨b i, Submodule.subset_span ⟨i, hi, rfl⟩, b.ne_zero i⟩

end Semiring

variable {R C : Type*} {V : Type w} {X : Type v} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommGroup V] [Module R V] [Comodule R C V]
  (π : C →ₗc[R] MonoidAlgebra R X)

variable (V) in
/-- **Finite torsion-free comodules have a basis of weight vectors**, over a principal ideal domain.
In particular every finite-dimensional comodule over a field has one. -/
theorem exists_basis_mem_weightSpace [Module.Finite R V] [Module.IsTorsionFree R V] :
    ∃ (ι : Type (max v w)) (_ : Fintype ι) (b : Basis ι R V) (wt : ι → X),
      ∀ i, b i ∈ weightSpace V π (wt i) := by
  classical
  let b := (isInternal_weightSpace V π).collectedBasis fun x ↦
    Module.Free.chooseBasis R (weightSpace V π x)
  have := Module.Finite.finite_basis b
  exact ⟨_, Fintype.ofFinite _, b, Sigma.fst, (isInternal_weightSpace V π).collectedBasis_mem _⟩

end TauCeti.DiagonalizableGroup
