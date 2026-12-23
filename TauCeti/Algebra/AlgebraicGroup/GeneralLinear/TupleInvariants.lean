/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.RepresentationTheory.OfGL
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Dynamic.OrbitClosure
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimplification
import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple.Coaction
import TauCeti.RingTheory.PiTensorProduct.FiniteType

/-!
# Characters of the invariant functions on tuples of invertible matrices

Let `k` be a field of any characteristic and let `ι` be a finite type. The group `GL_n` acts on
`GL_n ^ ι` by simultaneous conjugation. This file proves that the characters of the algebra of
invariant functions come from tuples of matrices. If `k` is algebraically closed, then the tuple can
be chosen such that the representation of the free group on `ι` that it defines is semisimple. The
free group and the subgroup that the tuple generates have the same stable subspaces, so this says
that the representation of this subgroup on `k ^ n` is semisimple.

First, a character has a tuple above it, because the affine quotient by `GL_n` is surjective on
points. Then the limit of the tuple along a cocharacter is semisimple, and the invariant functions
have the same values at the tuple and at its limit.

For `n = 2` and one matrix, a character of the invariant functions is a pair of a trace `t` and an
invertible determinant `d`. The semisimple matrix is the diagonal matrix of the two roots of
`X ^ 2 - t * X + d`, also when the roots are equal.

## Main results

* `TauCeti.GeneralLinear.exists_tupleEval_eq`: over an infinite field, each character with values in
  an algebraically closed field is the evaluation at a tuple.
* `TauCeti.GeneralLinear.exists_isSemisimpleRepresentation_tupleEval_eq`: over an algebraically
  closed field, each character is the evaluation at a semisimple tuple.

## References

* [K. Emerson, S. Morel, *Comparison of different definitions of pseudocharacters*, Theorem
  4.1](https://arxiv.org/abs/2310.03869)
* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), 1-35, Theorem 3.6.
-/

public section

open WithConv Matrix TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable {k ι : Type*} [Field k] {n : ℕ} [Fintype ι] [DecidableEq ι]

/-- **Characters of the invariant functions come from tuples.** Let `k` be an infinite field and let
`K` be an algebraically closed field over `k`. Each `k`-algebra homomorphism to `K` from the
functions on `GL_n ^ ι` that are invariant under simultaneous conjugation is the evaluation at a
tuple in `GL_n(K)`. -/
theorem exists_tupleEval_eq [Infinite k] {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
    (χ : tupleInvariants k (coordinateHopfAlgebra k n) ι →ₐ[k] K) :
    ∃ g : ι → GL (Fin n) K,
      ∀ f, tupleEval (fun i ↦ (pointsMulEquiv n).symm (g i)) f.val = χ f := by
  let := (tupleConjugationAction k (coordinateHopfAlgebra k n) ι).toComoduleAlgebra
  have key (S : Subalgebra k (⨂[k] _ : ι, coordinateHopfAlgebra k n))
      (hS : ComoduleAlgebra.coinvariants k (coordinateHopfAlgebra k n) _ = S) (χ : S →ₐ[k] K) :
      ∃ ψ : (⨂[k] _ : ι, coordinateHopfAlgebra k n) →ₐ[k] K, ψ.comp S.val = χ := by
    subst hS
    exact surjective_comp_val_coinvariants χ
  obtain ⟨ψ, rfl⟩ := key _ (coinvariants_tupleConjugationAction k _ ι) χ
  refine ⟨fun i ↦ pointsMulEquiv n (toConv (ψ.comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι ↦ coordinateHopfAlgebra k n) i))),
    fun f ↦ ?_⟩
  simp only [MulEquiv.symm_apply_apply, tupleEval_toConv_comp_singleAlgHom]
  rw [AlgHom.comp_apply, Subalgebra.val_apply]

/-- **Characters of the invariant functions come from semisimple tuples.** Let `k` be an
algebraically closed field of any characteristic. Each character of the algebra of functions on
`GL_n ^ ι` that are invariant under simultaneous conjugation is the evaluation at a tuple in
`GL_n(k)` whose representation of the free group on `ι` is semisimple. -/
theorem exists_isSemisimpleRepresentation_tupleEval_eq [IsAlgClosed k]
    (χ : tupleInvariants k (coordinateHopfAlgebra k n) ι →ₐ[k] k) :
    ∃ g : ι → GL (Fin n) k,
      (Representation.ofGL (FreeGroup.lift g)).IsSemisimpleRepresentation ∧
        ∀ f, tupleEval (fun i ↦ (pointsMulEquiv n).symm (g i)) f.val = χ f := by
  have : Infinite k := IsAlgClosed.instInfinite
  have : Infinite kˣ :=
    unitsEquivNeZero.infinite_iff.mpr (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  obtain ⟨g, hg⟩ := exists_tupleEval_eq χ
  obtain ⟨l, hl, σ, hσ, hs⟩ := (FreeGroup.lift g).exists_isSemisimpleRepresentation_limit
  refine ⟨σ ∘ FreeGroup.of, ?_, fun f ↦ ?_⟩
  · have h : FreeGroup.lift (σ ∘ FreeGroup.of) = σ := FreeGroup.ext_hom _ _ fun i ↦ by simp
    rwa [h]
  · have h := Cocharacter.tupleEval_limit (fun i ↦ hl (FreeGroup.of i)) f.property
    simp only [hσ] at h
    simp only [FreeGroup.lift_apply_of] at h
    exact h.trans (hg f)

end TauCeti.GeneralLinear
