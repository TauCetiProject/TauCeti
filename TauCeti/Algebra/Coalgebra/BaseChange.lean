/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of coalgebras

This file records formulas for the coalgebra structure on a scalar extension `A ⊗[R] H`.
Cocommutativity can be checked after faithfully flat extension of scalars, without requiring
an algebra structure on the coalgebra. For a flat coalgebra an injective extension of scalars is
enough, for instance from a domain to its fraction field.

## Main declarations

* `TauCeti.Coalgebra.baseChange_comul_tmul`: the comultiplication of a scalar extension on
  pure tensors.
* `TauCeti.Coalgebra.baseChange_comul`: the comultiplication of a scalar extension is the scalar
  extension of the comultiplication, followed by `distribBaseChange`.
* `TauCeti.Coalgebra.rid_counit_distrib`: contraction against the counit of a scalar
  extension, after `distribBaseChange`, is the scalar extension of contraction against the
  counit.
* `TauCeti.Coalgebra.baseChange_counit_eq_rid`: the counit of a scalar extension is contraction
  against the original counit.
* `TauCeti.Coalgebra.baseChange_counit_comul`: over `A`, the counit of `A ⊗[R] A` sends `Δ a`
  back to `a`.
* `TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor_lTensor_comul`: cancellation
  commutes with comultiplication on a scalar-extended tensor factor.
* `TensorProduct.rid_counit_cancelBaseChange`: contraction against the counit commutes
  with cancellation of scalar extension.
* `TensorProduct.counit_eq_dualDistrib`, `TensorProduct.counit_baseChange_eq_dualBaseChange`:
  counits of tensor products and scalar extensions via `dualDistrib` and `Module.Dual.baseChange`.
* `Coalgebra.TensorProduct.cancelBaseChange`: the cancellation `M ⊗[A] (A ⊗[R] C) ≃ M ⊗[R] C` is an
  equivalence of coalgebras. For `M = B` it says that scalar extension of coalgebras composes in
  stages along a tower `R → A → B`.
* `LinearMap.counit_rTensor`: the counit of `B ⊗[R] H` on the image of `x ∈ A ⊗[R] H` under
  `f ⊗ id`, for an `R`-linear map `f : A → B`, is `f` of the counit of `x`.
* `TauCeti.Coalgebra.IsCocomm.of_baseChange_of_injective`: cocommutativity of `H` descends along
  `k → K` when `H ⊗ H → K ⊗ (H ⊗ H)` is injective.
* `TauCeti.Coalgebra.IsCocomm.of_baseChange`: cocommutativity descends along a faithfully flat
  commutative algebra.
* `TauCeti.Coalgebra.IsCocomm.of_baseChange_of_flat`: cocommutativity of a flat coalgebra descends
  along an injective map of semirings.
-/

public section

open scoped TensorProduct

namespace TauCeti.Coalgebra

universe u v w

variable {R : Type u} (A : Type v) {H : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]

/-- The comultiplication of a base-changed coalgebra on a pure tensor. -/
theorem baseChange_comul_tmul (a : A) (h : H) :
    Coalgebra.comul (R := A) (A := A ⊗[R] H) (a ⊗ₜ[R] h) =
      TensorProduct.AlgebraTensorModule.distribBaseChange R A H H
        (a ⊗ₜ[R] Coalgebra.comul (R := R) (A := H) h) := by
  rw [TensorProduct.comul_tmul, CommSemiring.comul_apply,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul_eq_distribBaseChange, one_mul]

/-- The comultiplication of a base-changed coalgebra is the base change of the comultiplication,
followed by `distribBaseChange`. -/
theorem baseChange_comul :
    Coalgebra.comul (R := A) (A := A ⊗[R] H) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).baseChange A := by
  ext h
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap,
    LinearMap.baseChange_tmul]
  exact baseChange_comul_tmul A 1 h

/-- Tensor distribution intertwines counit projection with scalar extension. -/
theorem rid_counit_distrib {M : Type*} [AddCommMonoid M] [Module R M] (a : A) (z : M ⊗[R] H) :
    TensorProduct.AlgebraTensorModule.rid A A (A ⊗[R] M)
        (Coalgebra.counit.lTensor (A ⊗[R] M)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M H)
            (a ⊗ₜ[R] z))) =
      a ⊗ₜ[R] TensorProduct.rid R M (Coalgebra.counit.lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul m h =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        LinearMap.lTensor_tmul, TensorProduct.counit_tmul,
        CommSemiring.counit_apply]
      rw [TensorProduct.AlgebraTensorModule.rid_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rw [TensorProduct.tmul_smul]
      simp [Algebra.smul_def, mul_comm]

/-- The counit of a scalar extension `A ⊗[R] H` is contraction against the counit of `H`. -/
theorem baseChange_counit_eq_rid (x : A ⊗[R] H) :
    Coalgebra.counit (R := A) x = TensorProduct.rid R A (Coalgebra.counit.lTensor A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a h => simp [TensorProduct.counit_tmul, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a coalgebra `A` over `R` that is also a commutative `R`-algebra, the counit of the scalar
extension `A ⊗[R] A` over `A` sends `Δ a` back to `a`. -/
theorem baseChange_counit_comul [_root_.Coalgebra R A] (a : A) :
    Coalgebra.counit (R := A) (Coalgebra.comul (R := R) a : A ⊗[R] A) = a := by
  simp [baseChange_counit_eq_rid, _root_.Coalgebra.lTensor_counit_comul]

end TauCeti.Coalgebra

namespace TensorProduct

variable {R A C M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

namespace AlgebraTensorModule

/-- Tensor cancellation identifies comultiplication on a scalar-extended tensor factor with
comultiplication on the original tensor factor. -/
@[simp]
theorem cancelBaseChangeTensor_lTensor_comul (z : M ⊗[A] (A ⊗[R] C)) :
    cancelBaseChangeTensor R A M C C (Coalgebra.comul.lTensor M z) =
      Coalgebra.comul.lTensor M (cancelBaseChange R A A M C z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul m d =>
    induction d using TensorProduct.inductionOn with
    | add d e hd he => simp only [TensorProduct.tmul_add, map_add, hd, he]
    | tmul a c =>
      rw [LinearMap.lTensor_tmul, TauCeti.Coalgebra.baseChange_comul_tmul]
      simp

end AlgebraTensorModule

/-- Tensor cancellation identifies contraction against a base-changed counit with
contraction against the original counit. -/
theorem rid_counit_cancelBaseChange (z : M ⊗[A] (A ⊗[R] C)) :
    TensorProduct.rid R M (Coalgebra.counit.lTensor M
        (AlgebraTensorModule.cancelBaseChange R A A M C z)) =
      AlgebraTensorModule.rid A A M (Coalgebra.counit.lTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul m d =>
    induction d using TensorProduct.inductionOn with
    | add d e hd he => simp only [TensorProduct.tmul_add, map_add, hd, he]
    | tmul a c =>
      simp only [AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul,
        TensorProduct.counit_tmul, CommSemiring.counit_apply, AlgebraTensorModule.rid_tmul]
      rw [← IsScalarTower.algebraMap_smul A, smul_smul, _root_.Algebra.smul_def, mul_comm]

end TensorProduct

namespace TensorProduct

/-- The counit of `A ⊗[R] B` over `R` is `TensorProduct.dualDistrib` applied to the pure tensor of
counits. -/
theorem counit_eq_dualDistrib {R A B : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R B] :
    Coalgebra.counit (R := R) (A := A ⊗[R] B) =
      TensorProduct.dualDistrib R A B (Coalgebra.counit ⊗ₜ[R] Coalgebra.counit) := by
  ext a b; simp [mul_comm]

/-- The counit of a scalar-extended coalgebra `S ⊗[R] B` is `Module.Dual.baseChange S` applied to
the counit of `B`. -/
theorem counit_baseChange_eq_dualBaseChange {R S B : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid B] [Module R B] [CoalgebraStruct R B] :
    Coalgebra.counit (R := S) (A := S ⊗[R] B) =
      Module.Dual.baseChange S (Coalgebra.counit (R := R) (A := B)) :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ => by simp

end TensorProduct

namespace Coalgebra.TensorProduct

variable (R A B M C : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] [Algebra A B] [AddCommMonoid M] [Module R M] [Module A M] [Module B M]
  [IsScalarTower R A M] [IsScalarTower R B M] [IsScalarTower A B M] [Coalgebra B M]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- **Cancellation of scalar extension is an equivalence of coalgebras**, for a coalgebra `M` over
`B` and a coalgebra `C` over `R`. In particular, for a tower `R → A → B`, extending the scalars of
`C` to `A` and then to `B` is extending them to `B` in one step. The underlying linear equivalence
is `TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
protected noncomputable def cancelBaseChange : M ⊗[A] (A ⊗[R] C) ≃ₗc[B] M ⊗[R] C :=
  { _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R A B M C with
    counit_comp := _root_.TensorProduct.AlgebraTensorModule.ext fun m x ↦ by
      induction x with
      | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
      | tmul a c =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          _root_.TensorProduct.counit_tmul, CommSemiring.counit_apply,
          ← LinearMap.map_smul_of_tower, smul_assoc]
    map_comp_comul := _root_.TensorProduct.AlgebraTensorModule.curry_injective <|
      LinearMap.ext fun m ↦ (LinearMap.liftBaseChangeEquiv A).symm.injective <|
        LinearMap.ext fun c ↦ by
      simp only [LinearMap.liftBaseChangeEquiv_symm_apply,
        _root_.TensorProduct.AlgebraTensorModule.curry_apply, _root_.TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
        _root_.TensorProduct.comul_tmul, CommSemiring.comul_apply]
      induction comul (R := B) m with
      | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
      | tmul m₁ m₂ =>
        induction comul (R := R) c with
        | add x y hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, hx, hy]
        | tmul c₁ c₂ => simp }

/-- The linear equivalence underlying `Coalgebra.TensorProduct.cancelBaseChange`. -/
@[simp]
theorem cancelBaseChange_toLinearEquiv :
    (Coalgebra.TensorProduct.cancelBaseChange R A B M C).toLinearEquiv =
      _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R A B M C :=
  (rfl)

variable {R M C}

/-- On a nested pure tensor, cancellation moves the intermediate scalar to the left factor. -/
@[simp]
theorem cancelBaseChange_tmul (m : M) (a : A) (c : C) :
    Coalgebra.TensorProduct.cancelBaseChange R A B M C (m ⊗ₜ (a ⊗ₜ c)) = (a • m) ⊗ₜ c :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R A B m c a

/-- The inverse of the cancellation inserts the unit of the intermediate ring. -/
@[simp]
theorem cancelBaseChange_symm_tmul (m : M) (c : C) :
    (Coalgebra.TensorProduct.cancelBaseChange R A B M C).symm (m ⊗ₜ c) = m ⊗ₜ (1 ⊗ₜ c) :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R A B m c

end Coalgebra.TensorProduct

namespace LinearMap

variable {R A B H : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] (f : A →ₗ[R] B) [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]

/-- The counit of `B ⊗[R] H` on the image of `x` under `f ⊗ id` is `f` of the counit of `x`. -/
@[simp]
theorem counit_rTensor (x : A ⊗[R] H) :
    Coalgebra.counit (R := B) (f.rTensor H x) = f (Coalgebra.counit (R := A) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a h => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearMap

namespace TauCeti.Coalgebra.IsCocomm

universe u v w

section Semiring

variable {k : Type u} {K : Type v} {H : Type w} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid H] [Module k H] [_root_.Coalgebra k H]

/-- Cocommutativity descends along `k → K` as soon as `H ⊗ H → K ⊗ (H ⊗ H)` is injective. -/
theorem of_baseChange_of_injective
    (hinj : Function.Injective (TensorProduct.mk k K (H ⊗[k] H) 1))
    (h : _root_.Coalgebra.IsCocomm K (K ⊗[k] H)) : _root_.Coalgebra.IsCocomm k H := by
  refine ⟨LinearMap.ext fun x ↦ hinj ?_⟩
  apply (TensorProduct.AlgebraTensorModule.distribBaseChange k K H H).injective
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← TensorProduct.AlgebraTensorModule.comm_distribBaseChange_tmul,
    ← TauCeti.Coalgebra.baseChange_comul_tmul, _root_.Coalgebra.comm_comul]

/-- A flat coalgebra is cocommutative if it is so after extension of scalars along an injective map
of semirings. -/
theorem of_baseChange_of_flat [FaithfulSMul k K] [Module.Flat k H]
    [h : _root_.Coalgebra.IsCocomm K (K ⊗[k] H)] : _root_.Coalgebra.IsCocomm k H :=
  of_baseChange_of_injective (Module.Flat.tensorProduct_mk_injective (R := k) (S := K) _) h

end Semiring

/-- Cocommutativity descends along a faithfully flat commutative algebra. -/
theorem of_baseChange {k : Type u} {K : Type v} {H : Type w} [CommRing k] [CommRing K]
    [Algebra k K] [AddCommMonoid H] [Module k H] [_root_.Coalgebra k H]
    [Module.FaithfullyFlat k K] [h : _root_.Coalgebra.IsCocomm K (K ⊗[k] H)] :
    _root_.Coalgebra.IsCocomm k H :=
  let _ : AddCommGroup (H ⊗[k] H) := Module.addCommMonoidToAddCommGroup k
  of_baseChange_of_injective
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) _) h

end TauCeti.Coalgebra.IsCocomm
