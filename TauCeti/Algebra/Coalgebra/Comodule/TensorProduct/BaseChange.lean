/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

/-!
# Scalar extension of trivial and diagonal coactions

Let `H` be a bialgebra over a commutative semiring `R`, and let `A` be a commutative `R`-algebra.
Scalar extension sends an `H`-comodule `M` to the comodule `A ⊗[R] M` over `A ⊗[R] H`
(`TauCeti.Comodule.baseChange`). This file shows that the canonical equivalences `A ⊗[R] R ≃ A` and
`A ⊗[R] (M ⊗[R] N) ≃ (A ⊗[R] M) ⊗[A] (A ⊗[R] N)` respect the coactions. These are the unit and
tensor comparisons of the monoidal functor `TauCeti.FGComoduleCat.baseChange`; no finiteness is
needed for them.

The coaction of `H` on `A ⊗[R] M` that is obtained by restriction of scalars
(`TauCeti.Comodule.restrictScalars`) is the diagonal coaction for the trivial coaction on `A`.

## Main results

* `TauCeti.Comodule.map_coact_rid_baseChange`: scalar extension preserves the trivial comodule.
* `TauCeti.Comodule.map_coact_distribBaseChange`: scalar extension preserves tensor products.
* `TauCeti.Comodule.tensorCoact_eq_restrictScalarsCoact_baseChange`: the restriction of the coaction
  of a scalar extension is a diagonal coaction.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, change of base ring.
-/

public section

open TensorProduct.AlgebraTensorModule
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H M : Type*} (A : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [AddCommMonoid M] [Module R M]

/-- The equivalence `A ⊗[R] R ≃ A` identifies the scalar extension of the trivial comodule `R` over
`H` with the trivial comodule `A` over `A ⊗[R] H`. -/
theorem map_coact_rid_baseChange :
    letI : Comodule R H R := trivial (R := R) (C := H) (M := R)
    letI : Comodule A (A ⊗[R] H) A := trivial (R := A) (C := A ⊗[R] H) (M := A)
    letI := baseChange (R := R) (H := H) (M := R) A
    TensorProduct.map (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap LinearMap.id ∘ₗ
        coact (R := A) (C := A ⊗[R] H) (M := A ⊗[R] R) =
      coact (R := A) (C := A ⊗[R] H) (M := A) ∘ₗ
        (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap := by
  let : Comodule R H R := trivial (R := R) (C := H) (M := R)
  let : Comodule A (A ⊗[R] H) A := trivial (R := A) (C := A ⊗[R] H) (M := A)
  let := baseChange (R := R) (H := H) (M := R) A
  refine TensorProduct.AlgebraTensorModule.ext fun a r ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChange_coact,
    baseChangeCoact_tmul, trivial_coact_apply, distribBaseChange_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, Algebra.TensorProduct.one_def]

/-- **Scalar extension commutes with tensor products of comodules.** The equivalence
`A ⊗[R] (M ⊗[R] N) ≃ (A ⊗[R] M) ⊗[A] (A ⊗[R] N)` identifies the scalar extension of the diagonal
coaction on `M ⊗[R] N` with the diagonal coaction on the tensor product of the scalar extensions. -/
theorem map_coact_distribBaseChange {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R H M]
    [Comodule R H N] :
    letI := tensor R H M N
    letI := baseChange (R := R) (H := H) (M := M) A
    letI := baseChange (R := R) (H := H) (M := N) A
    letI := baseChange (R := R) (H := H) (M := M ⊗[R] N) A
    letI := tensor A (A ⊗[R] H) (A ⊗[R] M) (A ⊗[R] N)
    TensorProduct.map (distribBaseChange R A M N).toLinearMap LinearMap.id ∘ₗ
        coact (R := A) (C := A ⊗[R] H) (M := A ⊗[R] (M ⊗[R] N)) =
      coact (R := A) (C := A ⊗[R] H) (M := (A ⊗[R] M) ⊗[A] (A ⊗[R] N)) ∘ₗ
        (distribBaseChange R A M N).toLinearMap := by
  let := tensor R H M N
  let := baseChange (R := R) (H := H) (M := M) A
  let := baseChange (R := R) (H := H) (M := N) A
  let := baseChange (R := R) (H := H) (M := M ⊗[R] N) A
  let := tensor A (A ⊗[R] H) (A ⊗[R] M) (A ⊗[R] N)
  apply (LinearMap.liftBaseChangeEquiv A).symm.injective
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, distribBaseChange_tmul, tensorCoact_tmul, baseChange_coact,
    baseChangeCoact_tmul, tensor_coact]
  induction coact (R := R) (C := H) m with
  | add x y hx hy => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
  | tmul m c =>
    induction coact (R := R) (C := H) n with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n d => simp

variable {A} in
/-- If the coaction of `H` on `A` is trivial, the diagonal coaction on `A ⊗[R] M` is the restriction
of the coaction of the scalar extension. -/
theorem tensorCoact_eq_restrictScalarsCoact_baseChange [Comodule R H M] [Comodule R H A]
    (hA : ∀ a : A, coact (R := R) (C := H) a = a ⊗ₜ 1) (x : A ⊗[R] M) :
    letI := baseChange (R := R) (H := H) (M := M) A
    tensorCoact (R := R) (C := H) x = restrictScalarsCoact (R := R) (A := A) (C := H) x := by
  let := baseChange (R := R) (H := H) (M := M) A
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a m =>
    rw [restrictScalarsCoact_baseChange_tmul, tensorCoact_tmul_of_coact_eq_tmul_one (hA a)]

end TauCeti.Comodule
