/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

/-!
# Pullback of relative Hopf modules along equivariant morphisms

Let `H` be a commutative bialgebra over `R`, let `A → B` be a morphism of right `H`-comodule
algebras with `A` commutative, and let `N` be a relative Hopf module over `A`. Then `B ⊗[A] N` is a
relative Hopf module over `B`, for the coaction `b ⊗ n ↦ (b₀ ⊗ n₀) ⊗ b₁ n₁`.

For commutative `B` this is the pullback of a `Spec H`-equivariant quasi-coherent module along the
equivariant morphism `Spec B → Spec A`. The file `ComoduleAlgebra/BaseChange.lean` treats another
construction: the base change of a comodule algebra along a morphism of its invariants.

The coaction is the diagonal coaction of `B ⊗[R] N`, which descends to the quotient `B ⊗[A] N`
because `A → B` is equivariant and `N` is a relative Hopf module.

## Main definitions

* `TauCeti.IsRelativeHopfModule.pullbackCoact`: the coaction on `B ⊗[A] N`.
* `TauCeti.IsRelativeHopfModule.pullbackComodule`: the comodule structure on `B ⊗[A] N`.

## Main results

* `TauCeti.IsRelativeHopfModule.pullback`: `B ⊗[A] N` is a relative Hopf module over `B`.
* `TauCeti.IsRelativeHopfModule.pullbackCoact_comp_lTensor`: the pullback of an `A`-linear morphism
  of comodules is a morphism of comodules.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer, 1994,
  Chapter 1, §3, for linearisations.
* M. Takeuchi, *Relative Hopf modules — equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open scoped TensorProduct
open TensorProduct (mapOfCompatibleSMul mapOfCompatibleSMul_surjective)

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact tensorCoact tensorCombine)

variable {R H A B N : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] [Algebra A B] [IsScalarTower R A B]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]

omit [ComoduleAlgebra R H A] [ComoduleAlgebra R H B] [Comodule R H N] in
/-- The action of `A ⊗ H` is balanced for the diagonal combination of `B ⊗ H` and `N ⊗ H`, after
passage to `B ⊗[A] N`. -/
private theorem rTensor_tensorCombine_balanced (s : A ⊗[R] H) (u : B ⊗[R] H) (v : N ⊗[R] H) :
    (mapOfCompatibleSMul A R R B N).rTensor H
        (tensorCombine (R := R) (C := H)
          (((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor H s * u) ⊗ₜ[R] v)) =
      (mapOfCompatibleSMul A R R B N).rTensor H
        (tensorCombine (R := R) (C := H)
          (u ⊗ₜ[R] (TensorProduct.lift (Algebra.lsmul R R N).toLinearMap).rTensor H
            (tensorCombine (R := R) (C := H) (s ⊗ₜ[R] v)))) := by
  induction s with
  | add s s' hs hs' => simp only [map_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      hs, hs']
  | tmul a h =>
    induction u with
    | add u u' hu hu' => simp only [map_add, mul_add, TensorProduct.add_tmul, hu, hu']
    | tmul b h₁ =>
      induction v with
      | add v v' hv hv' => simp only [map_add, TensorProduct.tmul_add, hv, hv']
      | tmul n h₂ =>
        simp [← Algebra.smul_def, TensorProduct.smul_tmul, mul_left_comm, mul_assoc]

omit [ComoduleAlgebra R H A] [ComoduleAlgebra R H B] [Comodule R H N] in
/-- Left multiplication by `B ⊗ H` commutes with passage to `B ⊗[A] N`. -/
private theorem rTensor_tensorCombine_mul (s u : B ⊗[R] H) (v : N ⊗[R] H) :
    (mapOfCompatibleSMul A R R B N).rTensor H
        (tensorCombine (R := R) (C := H) ((s * u) ⊗ₜ[R] v)) =
      (TensorProduct.lift (Algebra.lsmul R R (B ⊗[A] N)).toLinearMap).rTensor H
        (tensorCombine (R := R) (C := H)
          (s ⊗ₜ[R] (mapOfCompatibleSMul A R R B N).rTensor H
            (tensorCombine (R := R) (C := H) (u ⊗ₜ[R] v)))) := by
  induction s with
  | add s s' hs hs' => simp only [map_add, add_mul, TensorProduct.add_tmul, hs, hs']
  | tmul b h =>
    induction u with
    | add u u' hu hu' => simp only [map_add, mul_add, TensorProduct.add_tmul,
        TensorProduct.tmul_add, hu, hu']
    | tmul b' h₁ =>
      induction v with
      | add v v' hv hv' => simp only [map_add, TensorProduct.tmul_add, hv, hv']
      | tmul n h₂ => simp [TensorProduct.smul_tmul', mul_assoc]

section Coact

variable [IsRelativeHopfModule R H A N]
  (hAB : ∀ a : A, coact (R := R) (C := H) (algebraMap A B a) =
    (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor H (coact a))

variable (B N) in
/-- The coaction `b ⊗ n ↦ (b₀ ⊗ n₀) ⊗ b₁ n₁` on the pullback `B ⊗[A] N` of a relative Hopf module
along a morphism `A → B` of comodule algebras. The hypothesis `hAB` says that `A → B` respects the
coactions. -/
noncomputable def pullbackCoact : B ⊗[A] N →ₗ[R] (B ⊗[A] N) ⊗[R] H where
  __ := TensorProduct.liftAddHom
    (LinearMap.toAddMonoidHom'.comp
      ((TensorProduct.mk R B N).compr₂
        ((mapOfCompatibleSMul A R R B N).rTensor H ∘ₗ
          tensorCoact (R := R) (C := H))).toAddMonoidHom)
    fun a b n ↦ by
      simpa [Algebra.smul_def, ComoduleAlgebra.coact_mul, hAB] using
        rTensor_tensorCombine_balanced (coact a) (coact b) (coact n)
  map_smul' r x := by
    induction x with
    | add x y hx hy => simp_all [smul_add]
    | tmul b n =>
      rw [TensorProduct.smul_tmul']
      simp

@[simp]
theorem pullbackCoact_tmul (b : B) (n : N) :
    pullbackCoact B N hAB (b ⊗ₜ[A] n) =
      (mapOfCompatibleSMul A R R B N).rTensor H
        (tensorCombine (R := R) (C := H) (coact b ⊗ₜ[R] coact n)) := by
  rw [← Comodule.tensorCoact_tmul]
  rfl

/-- The coaction of the pullback is the image of the diagonal coaction on `B ⊗[R] N`. -/
theorem pullbackCoact_comp_mapOfCompatibleSMul :
    pullbackCoact B N hAB ∘ₗ mapOfCompatibleSMul A R R B N =
      (mapOfCompatibleSMul A R R B N).rTensor H ∘ₗ tensorCoact (R := R) (C := H) :=
  TensorProduct.ext' fun b n ↦ by simp

variable (B N) in
/-- The comodule structure on the **pullback** `B ⊗[A] N` of a relative Hopf module along a morphism
`A → B` of comodule algebras. It depends on the proof that `A → B` respects the coactions, so it is
not a global instance. -/
@[implicit_reducible]
noncomputable def pullbackComodule : Comodule R H (B ⊗[A] N) :=
  letI := Comodule.tensor R H B N
  .ofSurjective (mapOfCompatibleSMul A R R B N) (mapOfCompatibleSMul_surjective A R R B N)
    (pullbackCoact B N hAB) (pullbackCoact_comp_mapOfCompatibleSMul hAB)

/-- The coaction of `TauCeti.IsRelativeHopfModule.pullbackComodule` is
`TauCeti.IsRelativeHopfModule.pullbackCoact`. -/
@[simp]
theorem coact_pullbackComodule (x : B ⊗[A] N) :
    letI := pullbackComodule B N hAB
    coact (R := R) (C := H) x = pullbackCoact B N hAB x :=
  (rfl)

/-- The pullback of a relative Hopf module along a morphism `A → B` of comodule algebras is a
relative Hopf module over `B`. -/
theorem pullback :
    letI := pullbackComodule B N hAB
    IsRelativeHopfModule R H B (B ⊗[A] N) := by
  let _ := pullbackComodule B N hAB
  refine ⟨fun b x ↦ ?_⟩
  induction x with
  | add x y hx hy => simp only [smul_add, map_add, TensorProduct.tmul_add, hx, hy]
  | tmul b' n =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, Comodule.tensorCoact_tmul, coact_pullbackComodule,
      coact_pullbackComodule, pullbackCoact_tmul, pullbackCoact_tmul, ComoduleAlgebra.coact_mul,
      rTensor_tensorCombine_mul]

/-- The pullback of an `A`-linear map that respects the coactions respects the coactions. -/
theorem pullbackCoact_comp_lTensor {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] [Comodule R H N'] [IsRelativeHopfModule R H A N'] (f : N →ₗ[A] N')
    (hf : ∀ n, coact (R := R) (C := H) (f n) = (f.restrictScalars R).rTensor H (coact n))
    (x : B ⊗[A] N) :
    pullbackCoact B N' hAB (f.lTensor B x) =
      (((f.lTensor B).restrictScalars R).rTensor H) (pullbackCoact B N hAB x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b n =>
    rw [LinearMap.lTensor_tmul, pullbackCoact_tmul, pullbackCoact_tmul, hf]
    induction coact (R := R) (C := H) b with
    | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
    | tmul b h =>
      induction coact (R := R) (C := H) n with
      | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
      | tmul n h' => simp

end Coact

end TauCeti.IsRelativeHopfModule
