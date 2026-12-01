/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the exported statements use the total-splitting, separable-closure, and
-- intermediate-field APIs.
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.Algebra.CentralSimple.SplittingDescent
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.RingTheory.TotallySplit

/-!
# Finite separable splitting fields

Every finite-dimensional central simple algebra over a field has a finite separable splitting
field. The separable closure splits the algebra, and finite descent produces a finite intermediate
field which is automatically separable over the base field.

A finite separable extension also becomes a product of copies of any field splitting its
minimal polynomials, by counting embeddings and applying
`Algebra.IsFiniteSplit.of_finrank_le_card_algHom`.

## Main results

* `TauCeti.Algebra.exists_isSplittingField_finiteDimensional_isSeparable`: every
  finite-dimensional central simple algebra has a finite separable splitting field.
* `TauCeti.Algebra.algEquivPiOfSeparableExtension`: base change to a field splitting the
  minimal polynomials identifies the tensor product with functions on the embeddings.

## References

See P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Section 2.2,
and R. S. Pierce, *Associative Algebras*, Chapter 13.
-/

public section

namespace TauCeti

namespace Algebra

universe u w

variable (K : Type u) [Field K] (A : Type w) [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- **Every finite-dimensional central simple algebra has a finite separable splitting field.**

The result exposes a finite intermediate field of the separable closure which splits the algebra.
It is automatically separable over `K` by the intermediate-field instance. -/
theorem exists_isSplittingField_finiteDimensional_isSeparable :
    ∃ L : IntermediateField K (SeparableClosure K),
      FiniteDimensional K L ∧ IsSplittingField K A L :=
  exists_intermediateField_isSplittingField_finiteDimensional (K := K) (A := A)
    (isSplittingField_of_isSepClosed K A (SeparableClosure K))

section Extension

open scoped _root_.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- Base change of a finite separable extension `E/F` to a field `Ω` splitting its minimal
polynomials is totally split: it has as many `Ω`-valued characters as its dimension. -/
theorem isFiniteSplit_tensorProduct_of_splits
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    _root_.Algebra.IsFiniteSplit Ω (Ω ⊗[F] E) := by
  have hcard : Nat.card (Ω ⊗[F] E →ₐ[Ω] Ω) = Module.finrank F E :=
    (Nat.card_congr (AlgHom.liftEquiv F Ω E Ω).symm).trans
      (AlgHom.natCard_of_splits F E Ω hΩ)
  exact _root_.Algebra.IsFiniteSplit.of_finrank_le_card_algHom
    (by rw [Module.finrank_baseChange, hcard])

/-- For a finite separable extension `E/F` and a field `Ω` splitting its minimal polynomials,
`algEquivPiOfSeparableExtension` identifies `E ⊗[F] Ω` with functions on the
`F`-algebra embeddings of `E` into `Ω`. -/
noncomputable def algEquivPiOfSeparableExtension
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    E ⊗[F] Ω ≃ₐ[Ω] ((E →ₐ[F] Ω) → Ω) :=
  haveI := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  (_root_.Algebra.TensorProduct.commRight F Ω E).symm.trans
    (IsFiniteSplit.tensorProductEquivPi F Ω E)

variable {F E Ω} in
/-- The `τ`-coordinate of the splitting is the tensor product of `τ` and the identity on `Ω`,
followed by multiplication in `Ω`. -/
@[simp]
theorem algEquivPiOfSeparableExtension_apply
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits)
    (t : E ⊗[F] Ω) (τ : E →ₐ[F] Ω) :
    algEquivPiOfSeparableExtension F E Ω hΩ t τ =
      _root_.Algebra.TensorProduct.productMap τ (AlgHom.id F Ω) t :=
  haveI := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  IsFiniteSplit.tensorProductEquivPi_comm_apply t τ

/-- The inverse splitting sends the function `τ ↦ τ e * ω` back to the pure tensor `e ⊗ ω`. -/
@[simp]
theorem algEquivPiOfSeparableExtension_symm_tmul
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) (e : E) (ω : Ω) :
    (algEquivPiOfSeparableExtension F E Ω hΩ).symm (fun τ ↦ τ e * ω) = e ⊗ₜ[F] ω := by
  apply (AlgEquiv.symm_apply_eq _).mpr
  funext τ
  simp only [algEquivPiOfSeparableExtension_apply,
    _root_.Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_id, id_eq]

end Extension

end Algebra

end TauCeti
