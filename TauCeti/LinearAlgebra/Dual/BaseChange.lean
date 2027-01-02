/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.Dual.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.Coevaluation
public import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Ideal.Operations

/-!
# Evaluation after scalar extension

This file defines the canonical pairing between the scalar extensions of a module and its linear
dual. It sends an `R`-linear functional extended to `A` to the corresponding `A`-linear functional
on the scalar extension of its domain. For a finite projective module, this map is an equivalence.
For an arbitrary base-change map, a nonzero functional remains nonzero when the scalar extension
is faithful, as recorded by `IsBaseChange.toDual_ne_zero`.

## Main declarations

* `TauCeti.Module.Dual.baseChangeEvaluation`: the canonical scalar-extended evaluation map.
* `Module.Dual.baseChangeEvaluation_tmul_eq_smul`: evaluation at `a ⊗ φ` is `a` times
  the base change of `φ`.
* `Module.Dual.liftBaseChange_flip_baseChange`: the coordinates of a scalar-extended vector,
  extended linearly, are the pairing with this vector.
* `LinearMap.tensorComponent_eq_restrictScalars_baseChange` and
  `LinearMap.tensorComponentEquiv_eq_flip_baseChange`: contraction of a scalar-extended vector
  against `φ` is the base change of `φ`, so `LinearMap.tensorComponentEquiv` sends the vector to its
  coordinates.
* `TauCeti.Module.Dual.baseChangeEvaluation_one_tmul`: evaluation at a scalar-extended
  functional with coefficient one is its base change.
* `TauCeti.Module.Dual.baseChangeEvaluation_tmul`: its value on two pure tensors.
* `AlgHom.baseChangeEvaluation_rTensor`: naturality of evaluation in the scalar algebra.
* `Module.Dual.baseChangeEvaluation_one_tmul_baseChange`: naturality of evaluation
  with respect to a base-changed linear map.
* `LinearMap.baseChangeEvaluation_comp_baseChange_dualMap`: naturality of
  `baseChangeEvaluation` with respect to dual maps.
* `LinearMap.map_range_baseChange_dualMap_le`: `baseChangeEvaluation` maps the range of a
  base-changed dual map into the range of the dual of the base-changed map.
* `Module.Dual.baseChange_rTensor`: base change of a functional is compatible with a change of
  coefficients `A ⟶ B`.
* `Module.Dual.baseChange_apply_one_tmul`, `Module.Dual.baseChange_apply_toAddMonoidHom_mk_one`,
  `Module.Dual.baseChange_apply_one`: the value of a base-changed functional at `1 ⊗ m`, at
  `(TensorProduct.mk ℤ A M 1).toAddMonoidHom m`, and at the unit of a base-changed algebra.
* `LinearMap.tensorComponent_distribBaseChange`: contracting a scalar-extended tensor by a
  base-changed functional is the scalar extension of the contraction.
* `AddMonoidHom.apply_liftBaseChangeSemilinear_baseChange`: compatibility between a semilinear
  extension of `f : X →+ V` and the base change of an integral linear form agreeing with a linear
  form on `f(X)`.
* `TauCeti.Module.Dual.baseChangeEvaluationEquiv`: scalar extension commutes with the dual of a
  finite projective module.
* `TauCeti.Module.Dual.baseChangeEvaluation_injective`: flat scalar extension gives an
  injective dual comparison for a finite module.
* `TauCeti.Module.Dual.baseChangeEvaluation_surjective_of_dualTensorHom`: surjectivity of
  `dualTensorHom` implies surjectivity of the dual comparison.
* `TauCeti.Module.Dual.baseChangeLinearMapEquiv`: the scalar extension to `A` of the dual of a
  finite projective module `M` is the module of linear maps `M →ₗ[R] A`.
* `TauCeti.tangentCharactersEquiv`: flat scalar extension of the integral annihilator of a
  vector gives the additive characters that vanish on it.
* `TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap`: the underlying linear map of
  `baseChangeEvaluationEquiv` is `baseChangeEvaluation`.
* `LinearMap.map_range_baseChange_dualMap_eq`: when the target module is finitely generated and
  projective, `baseChangeEvaluation` maps the range of a base-changed dual map onto the range
  of the dual of the base-changed map.
* `LinearMap.map_range_baseChange_dualMap_eq_of_range_le`: these ranges agree for a linear map
  with projective target whose range lies in a finitely generated submodule.
* `TauCeti.Module.Dual.baseChange_coord`: base-changed dual basis elements recover the
  coordinates in the base-changed basis.
* `TauCeti.Module.Dual.sum_baseChange_smul_one_tmul`: a dual basis `bⱼ`, `ψⱼ` of `M` extends to
  the dual basis `1 ⊗ bⱼ`, `A ⊗ ψⱼ` of `A ⊗[R] M`.
* `TauCeti.Module.Dual.eq_of_baseChange_eq`: base changes of all dual elements jointly
  separate vectors when the original module is projective.
* `TauCeti.Module.Dual.eq_of_rTensor_baseChange_eq`: they also separate tensors of the scalar
  extension with any module.
* `TauCeti.Module.Dual.forall_baseChange_apply_mem_iff`: when the original module is projective,
  `z ∈ I • (A ⊗[R] M)` exactly when every base-changed functional takes a value in `I` at `z`.
* `TensorProduct.eq_zero_of_forall_liftBaseChangeSemilinear_apply_eq_zero`: when `A ⊗[R] M` is
  projective over `A`, for instance over a field `A`, the `A`-linear extensions of a spanning
  family of semilinear maps `M → A` separate the points of `A ⊗[R] M`.
* `TauCeti.Module.Dual.ext_baseChangeEvaluation_one_tmul`: when `A` is projective over `R`,
  elements of `A ⊗[R] Module.Dual R M` are determined by their `baseChangeEvaluation` values
  on `1 ⊗ₜ m`.
* `TauCeti.Module.Dual.eq_zero_of_forall_baseChange_eq_zero`: base changes to a fraction ring of
  a set of functionals separating points separate points.
* `Module.Dual.ker_baseChange`: over a flat coefficient algebra, the kernel of a base-changed
  functional is the base change of its kernel.
* `TauCeti.Module.Dual.distribBaseChange_symm_lTensor_coevaluationTensor`: for a finite
  projective module, the coevaluation tensor of the scalar extension is the scalar extension
  `1 ⊗ coevaluationTensor R M` of the coevaluation tensor.
* `TauCeti.Module.Dual.baseChange_contractLeft_tmulBaseChange`: the scalar extension of the
  contraction `φ ⊗ m ↦ φ m` evaluates a product of scalar-extended vectors by
  `baseChangeEvaluation`.
* `IsBaseChange.toDualBaseChange_tmul_tmul`: the value of Mathlib's comparison
  `IsBaseChange.toDualBaseChange` on two pure tensors, in simp normal form.
* `Module.Basis.baseChange_dualBasis`: the canonical dual comparison transports the
  scalar extension of the dual basis to the dual of the scalar-extended basis.
* `LinearEquiv.dualMapSymmOfBaseChange`: the inverse dual of an equivalence of scalar
  extensions, transported to the scalar extensions of the coefficient duals.

## References

The finite-projective equivalence is assembled from Mathlib's `dualTensorHomEquiv` and
`LinearMap.liftBaseChangeEquiv`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Module.Dual

universe u w x

variable {R : Type u} {M : Type w} {A : Type x}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [CommSemiring A] [Algebra R A]

/-- The canonical pairing of scalar extensions, as the map sending a scalar-extended
`R`-linear functional to an `A`-linear functional on the scalar extension of its domain.

This map needs no finiteness hypothesis; for finite projective `M` it is an equivalence, see
`baseChangeEvaluationEquiv`. -/
def baseChangeEvaluation :
    A ⊗[R] Module.Dual R M →ₗ[A] Module.Dual A (A ⊗[R] M) :=
  (Module.Dual.baseChange A).liftBaseChange A

/-- Evaluating at the pure tensor `a ⊗ φ` is `a` times the base change of `φ`. -/
theorem _root_.Module.Dual.baseChangeEvaluation_tmul_eq_smul (a : A) (φ : Module.Dual R M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ[R] φ) =
      a • Module.Dual.baseChange A φ := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul]

/-- Contracting a scalar-extended vector against `φ` is the base change of `φ`. -/
theorem _root_.LinearMap.tensorComponent_eq_restrictScalars_baseChange (φ : Module.Dual R M) :
    LinearMap.tensorComponent (M := A) φ = (Module.Dual.baseChange A φ).restrictScalars R :=
  TensorProduct.ext' fun a m ↦ by
    rw [LinearMap.tensorComponent_tmul, LinearMap.restrictScalars_apply,
      Module.Dual.baseChange_apply_tmul]

/-- For a finite projective module `M`, the equivalence of `A ⊗[R] M` with the linear maps
`Module.Dual R M →ₗ[R] A` sends a vector `z` to its coordinates `φ ↦ φ(z)`. -/
theorem _root_.LinearMap.tensorComponentEquiv_eq_flip_baseChange [Module.Finite R M]
    [Module.Projective R M] (z : A ⊗[R] M) :
    LinearMap.tensorComponentEquiv z = (Module.Dual.baseChange A).flip z := by
  ext φ
  rw [LinearMap.tensorComponentEquiv_apply, LinearMap.tensorComponent_eq_restrictScalars_baseChange,
    LinearMap.restrictScalars_apply, LinearMap.flip_apply]

/-- The coordinates `φ ↦ φ(z)` of a scalar-extended vector `z`, extended linearly to
`A ⊗[R] Module.Dual R M`, are the canonical pairing with `z`. -/
@[simp]
theorem _root_.Module.Dual.liftBaseChange_flip_baseChange (z : A ⊗[R] M)
    (ξ : A ⊗[R] Module.Dual R M) :
    ((Module.Dual.baseChange A).flip z).liftBaseChange A ξ =
      baseChangeEvaluation (R := R) (M := M) (A := A) ξ z := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' hξ hξ' => simp only [map_add, LinearMap.add_apply, hξ, hξ']
  | tmul a φ =>
    rw [Module.Dual.baseChangeEvaluation_tmul_eq_smul, LinearMap.liftBaseChange_tmul,
      LinearMap.flip_apply, LinearMap.smul_apply]

/-- Evaluating at the pure tensor `1 ⊗ φ` is the base change of `φ`. -/
theorem baseChangeEvaluation_one_tmul (φ : Module.Dual R M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (1 ⊗ₜ[R] φ) =
      Module.Dual.baseChange A φ := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul, one_smul]

/-- On pure tensors, scalar-extended evaluation is
`⟨a ⊗ φ, b ⊗ m⟩ = a * b * algebraMap R A (φ m)`. -/
@[simp]
theorem baseChangeEvaluation_tmul (a b : A) (φ : Module.Dual R M) (m : M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ[R] φ) (b ⊗ₜ[R] m) =
      a * b * algebraMap R A (φ m) := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
    Module.Dual.baseChange_apply_tmul, Algebra.smul_def]
  rw [Algebra.algebraMap_self_apply]
  ac_rfl

/-- Scalar-extended evaluation is natural in the scalar algebra: extending scalars along
`f : A →ₐ[R] B` and then evaluating is `f` of the evaluation over `A`. -/
theorem _root_.AlgHom.baseChangeEvaluation_rTensor {B : Type*} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) (ξ : A ⊗[R] Module.Dual R M) (v : A ⊗[R] M) :
    baseChangeEvaluation (R := R) (M := M) (A := B)
        (LinearMap.rTensor (Module.Dual R M) f.toLinearMap ξ)
        (LinearMap.rTensor M f.toLinearMap v) =
      f (baseChangeEvaluation (R := R) (M := M) (A := A) ξ v) := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' hξ hξ' => simp only [map_add, LinearMap.add_apply, hξ, hξ']
  | tmul a φ =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul b m => simp [map_mul]

/-- Evaluation against a base-changed functional is natural with respect to the base change of
a linear map. -/
@[simp]
theorem _root_.Module.Dual.baseChangeEvaluation_one_tmul_baseChange
    {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (φ : Module.Dual R N) (t : A ⊗[R] M) :
    baseChangeEvaluation (R := R) (M := N) (A := A) (1 ⊗ₜ[R] φ) (f.baseChange A t) =
      baseChangeEvaluation (R := R) (M := M) (A := A) (1 ⊗ₜ[R] (φ.comp f)) t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simpa only [map_add] using congrArg₂ (· + ·) hs ht
  | tmul a m => simp [baseChangeEvaluation_tmul]

/-- Scalar-extended evaluation is natural with respect to dual maps: applying `baseChangeEvaluation`
after the base change of `f.dualMap` agrees with applying `(f.baseChange A).dualMap` after
`baseChangeEvaluation`. -/
theorem _root_.LinearMap.baseChangeEvaluation_comp_baseChange_dualMap
    {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (baseChangeEvaluation (R := R) (M := M) (A := A)).comp (f.dualMap.baseChange A) =
      (f.baseChange A).dualMap.comp (baseChangeEvaluation (R := R) (M := N) (A := A)) := by
  ext a ψ
  simp

/-- Scalar-extended evaluation maps the range of the base-changed dual map into the range of the
dual of the base-changed map. -/
theorem _root_.LinearMap.map_range_baseChange_dualMap_le
    {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (LinearMap.range (f.dualMap.baseChange A)).map
        (baseChangeEvaluation (R := R) (M := M) (A := A)) ≤
      LinearMap.range (f.baseChange A).dualMap := by
  rw [← LinearMap.range_comp, f.baseChangeEvaluation_comp_baseChange_dualMap]
  exact LinearMap.range_comp_le_range _ _

/-- The base change of a functional `φ` takes `1 ⊗ m` to the image of `φ m` in `A`. -/
theorem _root_.Module.Dual.baseChange_apply_one_tmul (φ : Module.Dual R M) (m : M) :
    φ.baseChange A (1 ⊗ₜ[R] m) = algebraMap R A (φ m) := by
  rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]

/-- The base change of an integral functional `φ : Module.Dual ℤ M` evaluated at
`(TensorProduct.mk ℤ A M 1).toAddMonoidHom m` yields `(φ m : A)`. -/
theorem _root_.Module.Dual.baseChange_apply_toAddMonoidHom_mk_one {M A : Type*} [AddCommGroup M]
    [CommRing A] (φ : Module.Dual ℤ M) (m : M) :
    φ.baseChange A ((TensorProduct.mk ℤ A M 1).toAddMonoidHom m) = (φ m : A) := by
  rw [LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply,
    Module.Dual.baseChange_apply_one_tmul, eq_intCast]

/-- Base change of a functional is compatible with a change of coefficients `A ⟶ B`: evaluating
the base change to `B` on the image of `v : A ⊗[R] M` is the image in `B` of the base change to
`A` evaluated on `v`. -/
theorem _root_.Module.Dual.baseChange_rTensor {B : Type*} [CommSemiring B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (φ : Module.Dual R M) (v : A ⊗[R] M) :
    φ.baseChange B (((Algebra.linearMap A B).restrictScalars R).rTensor M v) =
      algebraMap A B (φ.baseChange A v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a m =>
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A B]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Contracting a scalar-extended tensor by a scalar-extended functional is the scalar extension
of the contraction. -/
@[simp]
theorem _root_.LinearMap.tensorComponent_distribBaseChange {N : Type*} [AddCommMonoid N]
    [Module R N] (φ : Module.Dual R N) (a : A) (z : M ⊗[R] N) :
    LinearMap.tensorComponent (Module.Dual.baseChange A φ)
        (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N (a ⊗ₜ[R] z)) =
      a ⊗ₜ[R] LinearMap.tensorComponent φ z := by
  induction z using TensorProduct.inductionOn with
  | tmul m n => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The base change of a functional `φ` on an `R`-algebra `S` takes the unit of `A ⊗[R] S` to
the image of `φ 1` in `A`. -/
@[simp]
theorem _root_.Module.Dual.baseChange_apply_one {S : Type*} [Semiring S] [Algebra R S]
    (φ : Module.Dual R S) : φ.baseChange A 1 = algebraMap R A (φ 1) := by
  rw [Algebra.TensorProduct.one_def, Module.Dual.baseChange_apply_one_tmul]

/-- Evaluating `F : V →ₗ[T] T` on `f.liftBaseChangeSemilinear σ z` agrees with
`σ (Module.Dual.baseChange S φ z)` whenever `F` agrees with an integral linear form `φ` on
`f(X)`. -/
theorem _root_.AddMonoidHom.apply_liftBaseChangeSemilinear_baseChange {S T X V : Type*}
    [CommRing S] [Ring T] [AddCommGroup X] [AddCommGroup V] [Module T V]
    (f : X →+ V) (σ : S →+* T) (F : V →ₗ[T] T) (φ : Module.Dual ℤ X)
    (hF : ∀ x : X, F (f x) = (φ x : T)) (z : S ⊗[ℤ] X) :
    F (f.liftBaseChangeSemilinear σ z) = σ (Module.Dual.baseChange S φ z) :=
  f.apply_liftBaseChangeSemilinear σ F (Module.Dual.baseChange S φ)
    (fun x ↦ by rw [Module.Dual.baseChange_apply_one_tmul, eq_intCast, map_intCast, hF x]) z

section FiniteProjective

variable [Module.Finite R M] [Module.Projective R M]

/-- The scalar extension of the dual of a finite projective module is canonically equivalent to
the dual of its scalar extension. -/
private noncomputable def baseChangeEvaluationEquivRestrictScalars :
    A ⊗[R] Module.Dual R M ≃ₗ[R] Module.Dual A (A ⊗[R] M) :=
  (TensorProduct.comm R A (Module.Dual R M)).trans
    (dualTensorHomEquiv R M A) |>.trans
      ((LinearMap.liftBaseChangeEquiv A).restrictScalars R)

private theorem baseChangeEvaluationEquivRestrictScalars_toLinearMap :
    (baseChangeEvaluationEquivRestrictScalars (R := R) (A := A) (M := M)).toLinearMap =
      (baseChangeEvaluation (R := R) (M := M) (A := A)).restrictScalars R := by
  ext a φ b
  simp [baseChangeEvaluationEquivRestrictScalars, baseChangeEvaluation]

/-- Scalar extension commutes with the linear dual of a finite projective module. -/
noncomputable def baseChangeEvaluationEquiv :
    A ⊗[R] Module.Dual R M ≃ₗ[A] Module.Dual A (A ⊗[R] M) :=
  LinearEquiv.ofBijective (baseChangeEvaluation (R := R) (M := M) (A := A)) <| by
    rw [← LinearMap.coe_restrictScalars R]
    rw [← baseChangeEvaluationEquivRestrictScalars_toLinearMap]
    exact (baseChangeEvaluationEquivRestrictScalars (R := R) (A := A) (M := M)).bijective

/-- The finite-projective equivalence is the canonical scalar-extended evaluation map. -/
@[simp]
theorem baseChangeEvaluationEquiv_apply (z : A ⊗[R] Module.Dual R M) :
    baseChangeEvaluationEquiv (R := R) (A := A) (M := M) z =
      baseChangeEvaluation (R := R) (M := M) (A := A) z :=
  by simp only [baseChangeEvaluationEquiv, LinearEquiv.ofBijective_apply]

/-- For a finite projective module `M`, the scalar extension `A ⊗[R] Module.Dual R M` of its dual
is the module of `R`-linear maps `M →ₗ[R] A`: the pure tensor `a ⊗ φ` is sent to
`m ↦ a * φ m` (`Module.Dual.baseChangeLinearMapEquiv_tmul_apply`). -/
noncomputable def baseChangeLinearMapEquiv : A ⊗[R] Module.Dual R M ≃ₗ[A] (M →ₗ[R] A) :=
  baseChangeEvaluationEquiv.trans (LinearMap.liftBaseChangeEquiv A).symm

/-- The linear map attached to the pure tensor `a ⊗ φ` is `m ↦ a * φ m`. -/
@[simp]
theorem _root_.Module.Dual.baseChangeLinearMapEquiv_tmul_apply (a : A) (φ : Module.Dual R M)
    (m : M) :
    baseChangeLinearMapEquiv (R := R) (A := A) (M := M) (a ⊗ₜ[R] φ) m =
      a * algebraMap R A (φ m) := by
  simp [baseChangeLinearMapEquiv, LinearMap.liftBaseChangeEquiv_symm_apply]

/-- The identification of `A ⊗[R] Module.Dual R M` with `M →ₗ[R] A` is natural in the scalar
algebra: extending scalars along `f : A →ₐ[R] B` corresponds to post-composition with `f`. -/
theorem _root_.AlgHom.baseChangeLinearMapEquiv_rTensor {B : Type*} [CommSemiring B]
    [Algebra R B] (f : A →ₐ[R] B) (ξ : A ⊗[R] Module.Dual R M) :
    baseChangeLinearMapEquiv (R := R) (A := B) (M := M)
        (LinearMap.rTensor (Module.Dual R M) f.toLinearMap ξ) =
      f.toLinearMap ∘ₗ baseChangeLinearMapEquiv ξ := by
  induction ξ using TensorProduct.inductionOn with
  | tmul a φ =>
    ext m
    simp
  | add ξ ξ' hξ hξ' => rw [map_add, map_add, hξ, hξ', map_add, LinearMap.comp_add]

/-- The underlying linear map of `baseChangeEvaluationEquiv` is `baseChangeEvaluation`. -/
@[simp]
theorem baseChangeEvaluationEquiv_toLinearMap :
    (baseChangeEvaluationEquiv (R := R) (A := A) (M := M)).toLinearMap =
      baseChangeEvaluation (R := R) (M := M) (A := A) :=
  LinearMap.ext baseChangeEvaluationEquiv_apply

/-- **The coevaluation tensor commutes with scalar extension.** For a finite projective
`R`-module `M`, the coevaluation tensor of `A ⊗[R] M` over `A` (the tensor corresponding to the
identity), read in `A ⊗[R] (M ⊗[R] Module.Dual R M)` through `baseChangeEvaluationEquiv` and
`distribBaseChange`, is `1 ⊗ coevaluationTensor R M`. When `M` has a basis `eᵢ`, this is
`1 ⊗ ∑ eᵢ ⊗ eᵢ^∨` (`Module.Basis.coevaluationTensor_eq_sum`). -/
theorem distribBaseChange_symm_lTensor_coevaluationTensor :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A M (Module.Dual R M)).symm
        ((baseChangeEvaluationEquiv (R := R) (A := A) (M := M)).symm.toLinearMap.lTensor
          (A ⊗[R] M) (coevaluationTensor A (A ⊗[R] M))) =
      1 ⊗ₜ[R] coevaluationTensor R M := by
  let e := baseChangeEvaluationEquiv (R := R) (A := A) (M := M)
  -- On `1 ⊗ m`, contracting the image of `1 ⊗ t` under `e` gives the scalar extension of the
  -- contraction of `t`; for the coevaluation tensor both contractions are the identity.
  have key (t : M ⊗[R] Module.Dual R M) (m : M) :
      dualTensorHom A (A ⊗[R] M) (A ⊗[R] M) (TensorProduct.comm A _ _
        (e.toLinearMap.lTensor (A ⊗[R] M)
          (TensorProduct.AlgebraTensorModule.distribBaseChange R A M (Module.Dual R M)
            (1 ⊗ₜ[R] t)))) (1 ⊗ₜ[R] m) =
        1 ⊗ₜ[R] dualTensorHom R M M (TensorProduct.comm R _ _ t) m := by
    induction t using TensorProduct.inductionOn with
    | tmul n φ =>
      simp [e, baseChangeEvaluation_tmul, Algebra.smul_def, TensorProduct.smul_tmul']
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ht, ht']
  have hA : coevaluationTensor A (A ⊗[R] M) = e.toLinearMap.lTensor (A ⊗[R] M)
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M (Module.Dual R M)
        (1 ⊗ₜ[R] coevaluationTensor R M)) := by
    apply (TensorProduct.comm A (A ⊗[R] M) (Module.Dual A (A ⊗[R] M))).injective
    apply dualTensorHom_bijective.1
    rw [dualTensorHom_comm_coevaluationTensor]
    ext m
    simp [key]
  rw [hA, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearEquiv.symm_comp,
    LinearMap.lTensor_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]

end FiniteProjective

/-- The dual comparison for a finite module is injective under flat scalar extension. -/
theorem baseChangeEvaluation_injective [Module.Finite R M] [Module.Flat R A] :
    Function.Injective (baseChangeEvaluation (R := R) (M := M) (A := A)) := by
  -- Pull back along a finite free cover, where evaluation is an equivalence.
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R M
  apply Function.Injective.of_comp (f := (q.baseChange A).dualMap)
  rw [← LinearMap.coe_comp, ← q.baseChangeEvaluation_comp_baseChange_dualMap,
    ← baseChangeEvaluationEquiv_toLinearMap, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact baseChangeEvaluationEquiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _
      (LinearMap.dualMap_injective_of_surjective hq))

/-- The dual comparison is surjective if every linear map from `M` to `A` is a sum of
scalar multiples of `R`-valued functionals. -/
theorem baseChangeEvaluation_surjective_of_dualTensorHom
    (h : Function.Surjective (dualTensorHom R M A)) :
    Function.Surjective (baseChangeEvaluation (R := R) (M := M) (A := A)) := by
  intro f
  obtain ⟨x, rfl⟩ := ((LinearMap.liftBaseChangeEquiv A).surjective.comp h) f
  refine ⟨TensorProduct.comm R _ _ x, ?_⟩
  simp only [Function.comp_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul φ a =>
    apply LinearMap.ext_one_tmul
    intro m
    simp [Algebra.smul_def, mul_comm]

/-- Scalar extension of the contraction `φ ⊗ m ↦ φ m` evaluates the product
`TensorProduct.AlgebraTensorModule.tmulBaseChange` of `y : A ⊗[R] Module.Dual R M` and
`x : A ⊗[R] M` by the scalar-extended pairing: the result is `⟨y, x⟩ ⊗ 1`. -/
theorem baseChange_contractLeft_tmulBaseChange (y : A ⊗[R] Module.Dual R M) (x : A ⊗[R] M) :
    (contractLeft R M).baseChange A
        (TensorProduct.AlgebraTensorModule.tmulBaseChange R A (Module.Dual R M) M y x) =
      baseChangeEvaluation y x ⊗ₜ[R] (1 : R) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy', TensorProduct.add_tmul]
  | tmul a φ =>
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, hx, hx', TensorProduct.add_tmul]
    | tmul b m =>
      simp [baseChangeEvaluation_tmul, mul_comm _ (algebraMap R A _), ← Algebra.smul_def,
        TensorProduct.smul_tmul]

/-- Scalar extension of the dual of a finite projective `ℤ`-module identifies it with the
additive characters valued in the coefficient ring. -/
noncomputable def baseChangeAddMonoidHomEquiv (A : Type*) [CommRing A]
    {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Projective ℤ N] :
    A ⊗[ℤ] Module.Dual ℤ N ≃ₗ[A] (N →+ A) :=
  baseChangeLinearMapEquiv ≪≫ₗ (addMonoidHomLequivInt A).symm

/-- On a pure tensor, the extended character is the coefficient times the cast of the
integral character. -/
@[simp]
theorem _root_.Module.Dual.baseChangeAddMonoidHomEquiv_tmul_apply {A N : Type*} [CommRing A]
    [AddCommGroup N] [Module.Finite ℤ N] [Module.Projective ℤ N] (a : A) (m : Module.Dual ℤ N)
    (v : N) :
    baseChangeAddMonoidHomEquiv A (a ⊗ₜ[ℤ] m) v = a * (m v : A) := by
  simp [baseChangeAddMonoidHomEquiv]

/-- When the target module `N` is finitely generated and projective, scalar-extended evaluation
carries the range of the base-changed dual map onto the range of the dual of the base-changed map.
No finiteness or projectivity hypothesis is needed on the source `M`. -/
theorem _root_.LinearMap.map_range_baseChange_dualMap_eq
    {N : Type*} [AddCommMonoid N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) :
    (LinearMap.range (f.dualMap.baseChange A)).map
        (baseChangeEvaluation (R := R) (M := M) (A := A)) =
      LinearMap.range (f.baseChange A).dualMap := by
  rw [← LinearMap.range_comp, f.baseChangeEvaluation_comp_baseChange_dualMap,
    ← baseChangeEvaluationEquiv_toLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- For a linear map `f : M → N` with `N` projective whose range lies in a finitely generated
submodule, `baseChangeEvaluation` maps the range of the base-changed dual map onto the range of the
dual of the base-changed map. If the range of `f` is itself finitely generated, for instance if `M`
is, take `Submodule.FG.of_finite` and `le_rfl` for the hypotheses. If `N` is finitely generated,
then the range can be arbitrary (`LinearMap.map_range_baseChange_dualMap_eq`). -/
theorem _root_.LinearMap.map_range_baseChange_dualMap_eq_of_range_le
    {N : Type*} [AddCommMonoid N] [Module R N] [Module.Projective R N] (f : M →ₗ[R] N)
    {P : Submodule R N} (hP : P.FG) (hf : LinearMap.range f ≤ P) :
    (LinearMap.range (f.dualMap.baseChange A)).map
        (baseChangeEvaluation (R := R) (M := M) (A := A)) =
      LinearMap.range (f.baseChange A).dualMap := by
  refine le_antisymm f.map_range_baseChange_dualMap_le ?_
  have := Module.Finite.iff_fg.2 hP
  -- an endomorphism `N → Rⁿ → N` fixes `P`, and so it fixes the range of `f`
  obtain ⟨n, b, a, hab⟩ := P.subtype.exists_comp_comp_eq_self_of_projective
  have hf' : a ∘ₗ b ∘ₗ f = f := LinearMap.ext fun m ↦ by
    simpa using LinearMap.congr_fun hab ⟨f m, hf ⟨m, rfl⟩⟩
  calc LinearMap.range (f.baseChange A).dualMap
      = LinearMap.range (((b ∘ₗ f).baseChange A).dualMap ∘ₗ (a.baseChange A).dualMap) := by
        rw [LinearMap.dualMap_comp_dualMap, ← LinearMap.baseChange_comp, hf']
    _ ≤ LinearMap.range ((b ∘ₗ f).baseChange A).dualMap := LinearMap.range_comp_le_range _ _
    _ = (LinearMap.range ((b ∘ₗ f).dualMap.baseChange A)).map baseChangeEvaluation :=
        (b ∘ₗ f).map_range_baseChange_dualMap_eq.symm
    _ ≤ _ := Submodule.map_mono <| by
        rw [← LinearMap.dualMap_comp_dualMap, LinearMap.baseChange_comp]
        exact LinearMap.range_comp_le_range _ _

/-- A coordinate in a base-changed basis is evaluation against the base change of the
corresponding element of the dual basis. -/
@[simp]
theorem baseChange_coord {ι : Type*} (b : Module.Basis ι R M) (i : ι) (z : A ⊗[R] M) :
    ((TensorProduct.isBaseChange R M A).basis b).repr z i =
      Module.Dual.baseChange A (b.coord i) z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add, add_apply] using congrArg₂ (· + ·) hz hw
  | tmul a m =>
      calc
        ((TensorProduct.isBaseChange R M A).basis b).repr (a ⊗ₜ[R] m) i =
            ((TensorProduct.isBaseChange R M A).basis b).repr
              (a • (1 ⊗ₜ[R] m)) i := by
          simp [TensorProduct.smul_tmul']
        _ = a * ((TensorProduct.isBaseChange R M A).basis b).repr (1 ⊗ₜ[R] m) i := by simp
        _ = a * algebraMap R A (b.repr m i) := by
          simpa only [TensorProduct.mk_apply] using congrArg (a * ·)
            (IsBaseChange.basis_repr_comp_apply b (TensorProduct.isBaseChange R M A) m i)
        _ = Module.Dual.baseChange A (b.coord i) (a ⊗ₜ[R] m) := by
          simp [Module.Basis.coord_apply, Algebra.smul_def, mul_comm]

/-- **Base change of a dual basis.** If `x = ∑ⱼ ψⱼ(x) • bⱼ` for every `x : M`, as for the dual
basis of a finite projective module (`TauCeti.exists_sum_dual_smul_eq`), then
`z = ∑ⱼ (A ⊗ ψⱼ)(z) • (1 ⊗ bⱼ)` for every `z : A ⊗[R] M`. -/
theorem sum_baseChange_smul_one_tmul {κ : Type*} [Fintype κ] {b : κ → M}
    {ψ : κ → Module.Dual R M} (hb : ∀ x, ∑ j, ψ j x • b j = x) (z : A ⊗[R] M) :
    ∑ j, Module.Dual.baseChange A (ψ j) z • ((1 : A) ⊗ₜ[R] b j) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    conv_rhs => rw [← hb m]
    simp only [Module.Dual.baseChange_apply_tmul, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  | add z w hz hw => simp only [map_add, add_smul, Finset.sum_add_distrib, hz, hw]

/-- If `M` is projective, the base changes of its `R`-linear functionals jointly separate vectors
in `A ⊗[R] M`.

Since contracting against `φ` is the base change of `φ`, this is the case of
`TensorProduct.tensor_eq_of_forall_tensorComponent_eq` with left factor `A`. -/
theorem eq_of_baseChange_eq [Module.Projective R M] {x y : A ⊗[R] M}
    (h : ∀ φ : Module.Dual R M,
      Module.Dual.baseChange A φ x = Module.Dual.baseChange A φ y) : x = y := by
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  rw [LinearMap.tensorComponent_eq_restrictScalars_baseChange, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply]
  exact h φ

/-- If `M` is projective, the base changes of its `R`-linear functionals, applied to the first
factor of `(A ⊗[R] M) ⊗[A] P`, jointly separate tensors, for every `A`-module `P`. The case `P = A`
is `TauCeti.Module.Dual.eq_of_baseChange_eq`. -/
theorem eq_of_rTensor_baseChange_eq [Module.Projective R M] {P : Type*} [AddCommMonoid P]
    [Module A P] {x y : (A ⊗[R] M) ⊗[A] P}
    (h : ∀ φ : Module.Dual R M,
      (Module.Dual.baseChange A φ).rTensor P x = (Module.Dual.baseChange A φ).rTensor P y) :
    x = y := by
  let : Module R P := Module.compHom P (algebraMap R A)
  have : IsScalarTower R A P := .of_algebraMap_smul fun _ _ ↦ rfl
  -- Identify `(A ⊗[R] M) ⊗[A] P` with `P ⊗[R] M`, and contract the second factor against `φ`.
  let e := (TensorProduct.comm A (A ⊗[R] M) P).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A P M)
  have key (φ : Module.Dual R M) (t : (A ⊗[R] M) ⊗[A] P) :
      LinearMap.tensorComponent φ (e t) =
        TensorProduct.lid A P ((Module.Dual.baseChange A φ).rTensor P t) := by
    induction t with
    | tmul z p =>
      induction z with
      | tmul a m => simp [e, smul_smul, ← algebraMap_smul A (φ m), mul_comm]
      | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  refine e.injective (TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_)
  rw [key, key, h]

/-- If `M` is projective and `I` is an ideal of `A`, the elements of `I • (A ⊗[R] M)` are those at
which the base change of every `R`-linear functional on `M` takes a value in `I`. Only the
functionals of `M` are needed, not all those of `A ⊗[R] M`. For `I = ⊥` this is
`TauCeti.Module.Dual.eq_of_baseChange_eq`. -/
theorem forall_baseChange_apply_mem_iff [Module.Projective R M] (I : Ideal A) (z : A ⊗[R] M) :
    (∀ φ : Module.Dual R M, Module.Dual.baseChange A φ z ∈ I) ↔
      z ∈ I • (⊤ : Submodule A (A ⊗[R] M)) := by
  classical
  refine ⟨fun h ↦ ?_, fun hz φ ↦
    LinearMap.apply_mem_of_mem_smul_top (Module.Dual.baseChange A φ) hz⟩
  -- `M` is a retract of the free module `M →₀ R`, whose coordinates are functionals on `M`.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  have hz : (Finsupp.linearCombination R id).baseChange A (s.baseChange A z) = z := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id,
      LinearMap.id_apply]
  let b := Finsupp.basisSingleOne (R := R) (ι := M)
  have hs' : s.baseChange A z ∈ I • (⊤ : Submodule A (A ⊗[R] (M →₀ R))) := by
    refine ((TensorProduct.isBaseChange R _ A).basis b).mem_smul_top_iff.mpr fun i ↦ ?_
    rw [baseChange_coord, ← baseChangeEvaluation_one_tmul,
      Module.Dual.baseChangeEvaluation_one_tmul_baseChange, baseChangeEvaluation_one_tmul]
    exact h _
  rw [← hz]
  exact Submodule.smul_top_le_comap_smul_top I ((Finsupp.linearCombination R id).baseChange A) hs'

/-- If a set `Φ` of `R`-linear functionals jointly separates the points of `M`, then their base
changes to a fraction ring `K` of `R` jointly separate the points of `K ⊗[R] M`. Unlike
`eq_of_baseChange_eq`, `M` need not be projective. -/
theorem eq_zero_of_forall_baseChange_eq_zero {R M K : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [CommRing K] [Algebra R K] [IsFractionRing R K] {Φ : Set (Module.Dual R M)}
    (hΦ : ∀ m : M, (∀ φ ∈ Φ, φ m = 0) → m = 0) {v : K ⊗[R] M}
    (h : ∀ φ ∈ Φ, Module.Dual.baseChange K φ v = 0) : v = 0 := by
  obtain ⟨⟨m, r⟩, hv⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K M 1) v
  have hm : m = 0 := hΦ m fun φ hφ ↦ IsFractionRing.injective R K <| by
    rw [map_zero, ← Module.Dual.baseChange_apply_one_tmul, ← TensorProduct.mk_apply, ← hv,
      Submonoid.smul_def, LinearMap.map_smul_of_tower, h φ hφ, smul_zero]
  rw [hm, map_zero, Submonoid.smul_def, ← algebraMap_smul K] at hv
  exact (IsLocalization.map_units K r).smul_eq_zero.mp hv

/-- When `A` is projective over `R`, elements of `A ⊗[R] Module.Dual R M` are determined by their
values under `baseChangeEvaluation` on pure tensors `1 ⊗ₜ m`, with no finiteness hypothesis on
`M`. -/
theorem ext_baseChangeEvaluation_one_tmul [Module.Projective R A]
    {x y : A ⊗[R] Module.Dual R M}
    (h : ∀ m : M,
      baseChangeEvaluation (R := R) (M := M) (A := A) x (1 ⊗ₜ[R] m) =
        baseChangeEvaluation (R := R) (M := M) (A := A) y (1 ⊗ₜ[R] m)) :
    x = y := by
  have hcomm (z : A ⊗[R] Module.Dual R M) (ψ : Module.Dual R A) (m : M) :
      LinearMap.tensorComponent ψ (TensorProduct.comm R A (Module.Dual R M) z) m =
        ψ (baseChangeEvaluation (R := R) (M := M) (A := A) z (1 ⊗ₜ[R] m)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      calc LinearMap.tensorComponent ψ (TensorProduct.comm R A (Module.Dual R M) (a ⊗ₜ f)) m
          = ψ a * f m := by simp
        _ = ψ (f m • a) := by simp [map_smul, mul_comm]
        _ = ψ (baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ f) (1 ⊗ₜ[R] m)) := by
          simp [Algebra.smul_def, mul_comm]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  apply (TensorProduct.comm R A (Module.Dual R M)).injective
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun ψ ↦ LinearMap.ext fun m ↦ ?_
  rw [hcomm, hcomm, h m]

end TauCeti.Module.Dual

namespace TauCeti

open TauCeti.Module.Dual (baseChangeAddMonoidHomEquiv)

variable {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Projective ℤ Λ]
variable (R : Type*) [CommRing R]

/-- Pulling the tangent characters back along scalar extension gives the base change of
the kernel of integral evaluation at `v`. -/
theorem comap_tangentCharacters [Module.Flat ℤ R] (v : Λ) :
    (tangentCharacters R v).comap (baseChangeAddMonoidHomEquiv R).toLinearMap =
      (LinearMap.ker (Module.Dual.eval ℤ Λ v)).baseChange R := by
  let eval := Module.Dual.eval ℤ Λ v
  have hx (x : R ⊗[ℤ] Module.Dual ℤ Λ) : baseChangeAddMonoidHomEquiv R x v =
      TensorProduct.AlgebraTensorModule.rid ℤ R R (LinearMap.baseChange R eval x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp [eval, ← Int.cast_smul_eq_zsmul R, mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [← LinearMap.ker_baseChange R]
  ext x
  rw [Submodule.mem_comap, mem_tangentCharacters, LinearMap.mem_ker]
  rw [LinearEquiv.coe_toLinearMap, hx]
  exact map_eq_zero_iff _ (TensorProduct.AlgebraTensorModule.rid ℤ R R).injective

/-- Over flat coefficients, the `R`-valued characters annihilating `v` are the scalar extension
of the integral characters annihilating `v`. In particular this applies to `ℚ`-algebras. -/
noncomputable def tangentCharactersEquiv [Module.Flat ℤ R] (v : Λ) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ v) ≃ₗ[R] tangentCharacters R v :=
  (Submodule.toBaseChange.toLinearEquiv R _).trans
    ((LinearEquiv.ofEq _ _ (comap_tangentCharacters R v).symm).trans
      ((baseChangeAddMonoidHomEquiv R).ofSubmodule' _))

/-- The extension of a pure tensor is the coefficient times the integral character. -/
@[simp]
theorem tangentCharactersEquiv_tmul [Module.Flat ℤ R] (v w : Λ) (r : R)
    (m : LinearMap.ker (Module.Dual.eval ℤ Λ v)) :
    (tangentCharactersEquiv R v (r ⊗ₜ[ℤ] m)).val w = r * (m.val w : R) := by
  simp [tangentCharactersEquiv]

end TauCeti

namespace Module.Dual

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- Over a flat coefficient algebra, the kernel of the base change of a functional is the base
change of its kernel. -/
theorem ker_baseChange [Module.Flat R A] (f : Module.Dual R M) :
    LinearMap.ker (f.baseChange A) = (LinearMap.ker f).baseChange A := by
  have h : f.baseChange A =
      (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ∘ₗ LinearMap.baseChange A f :=
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by simp
  rw [h, LinearEquiv.ker_comp, LinearMap.ker_baseChange]

end Module.Dual

namespace IsBaseChange

variable {R A V W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Module A W]
  [IsScalarTower R A W] {j : V →ₗ[R] W}

/-- The dual map of a base change of a finite projective module is a base change.
This is the scalar-target case of `IsBaseChange.linearMapLeftRight_of_projective`. -/
theorem dual_of_finite_projective (h : IsBaseChange A j) [Module.Finite R V]
    [Module.Projective R V] : IsBaseChange A h.toDual :=
  h.linearMapLeftRight_of_projective (IsBaseChange.linearMap R A)

variable [FaithfulSMul R A]

/-- A nonzero dual element remains nonzero under a faithful extension of scalars. -/
theorem toDual_ne_zero (h : IsBaseChange A j) (s : Module.Dual R V) (hs : s ≠ 0) :
    h.toDual s ≠ 0 := by
  intro hz
  apply hs
  ext v
  apply FaithfulSMul.algebraMap_injective R A
  have hv := DFunLike.congr_fun hz (j v)
  simpa only [toDual_comp_apply, LinearMap.zero_apply, map_zero] using hv

omit [FaithfulSMul R A] in
/-- `IsBaseChange.toDualBaseChange_tmul` for the canonical base change `A ⊗[R] V`, evaluated on
an arbitrary pure tensor `b ⊗ v`. -/
@[simp]
theorem toDualBaseChange_tmul_tmul [Module.Free R V] [Module.Finite R V] (a : A)
    (f : Module.Dual R V) (b : A) (v : V) :
    (TensorProduct.isBaseChange R V A).toDualBaseChange (a ⊗ₜ f) (b ⊗ₜ v) =
      a * b * algebraMap R A (f v) := by
  have h : (TensorProduct.isBaseChange R V A).toDualBaseChange (a ⊗ₜ f) (1 ⊗ₜ v) =
      a * algebraMap R A (f v) := toDualBaseChange_tmul ..
  rw [TensorProduct.tmul_eq_smul_one_tmul b, map_smul, h, smul_eq_mul, mul_left_comm, mul_assoc]

end IsBaseChange

namespace Module.Basis

variable {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [Finite ι] [DecidableEq ι]

/-- The canonical dual comparison transports the scalar extension of the dual basis to the dual
of the scalar-extended basis. -/
theorem baseChange_dualBasis (b : Basis ι R M) :
    (b.dualBasis.baseChange A).map (TensorProduct.isBaseChange R M A).toDualBaseChange =
      (b.baseChange A).dualBasis := by
  ext i : 1
  apply (b.baseChange A).ext
  intro j
  simp [Algebra.algebraMap_eq_smul_one]

end Module.Basis

namespace LinearEquiv

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- The inverse dual of an equivalence of scalar-extended finite free modules, transported
to the scalar extensions of the coefficient duals by the canonical dual comparisons. -/
noncomputable def dualMapSymmOfBaseChange (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N) :
    A ⊗[R] Module.Dual R M ≃ₗ[A] A ⊗[R] Module.Dual R N :=
  (((TensorProduct.isBaseChange R M A).toDualBaseChange.trans e.symm.dualMap).trans
    (TensorProduct.isBaseChange R N A).toDualBaseChange.symm)

/-- Under the canonical dual comparison, the transported inverse dual acts by precomposition
with the inverse equivalence. -/
@[simp]
theorem toDualBaseChange_dualMapSymmOfBaseChange_apply (e : A ⊗[R] M ≃ₗ[A] A ⊗[R] N)
    (φ : A ⊗[R] Module.Dual R M) (x : A ⊗[R] N) :
    (TensorProduct.isBaseChange R N A).toDualBaseChange (e.dualMapSymmOfBaseChange φ) x =
      (TensorProduct.isBaseChange R M A).toDualBaseChange φ (e.symm x) := by
  simp [dualMapSymmOfBaseChange]

end LinearEquiv

namespace TensorProduct

/-- If `A ⊗[R] T` is projective over `A` (for instance, if `A` is a field), the `A`-linear
extensions of a family `b` of semilinear maps `T →ₛₗ[algebraMap R A] A` that spans all of them
separate the points of `A ⊗[R] T`. -/
theorem eq_zero_of_forall_liftBaseChangeSemilinear_apply_eq_zero {R A T ι : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid T] [Module R T]
    [Module.Projective A (A ⊗[R] T)]
    {b : ι → (T →ₛₗ[algebraMap R A] A)} (hb : ⊤ ≤ Submodule.span A (Set.range b))
    {y : A ⊗[R] T} (h : ∀ i, (b i).liftBaseChangeSemilinear (σ := RingHom.id A) y = 0) :
    y = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff A y).mp fun φ ↦ ?_
  -- `φ` is the extension of its restriction `m ↦ φ (1 ⊗ m)`, which lies in the span of `b`.
  let φ₀ : T →ₛₗ[algebraMap R A] A := φ.comp (mkSemilinear R A)
  have hφ : φ = φ₀.liftBaseChangeSemilinear (σ := RingHom.id A) :=
    LinearMap.eq_liftBaseChangeSemilinear_iff.mpr fun m ↦ by simp [φ₀]
  rw [hφ]
  refine Submodule.span_induction
    (p := fun f _ ↦ f.liftBaseChangeSemilinear (σ := RingHom.id A) y = 0) ?_ (by simp)
    (fun f g _ _ hf hg ↦ by
      rw [LinearMap.liftBaseChangeSemilinear_add (σ := RingHom.id A) f g, LinearMap.add_apply, hf,
        hg, add_zero])
    (fun c f _ hf ↦ by
      rw [LinearMap.liftBaseChangeSemilinear_smul (σ := RingHom.id A) c f, LinearMap.smul_apply,
        hf, smul_zero])
    (hb Submodule.mem_top)
  rintro _ ⟨i, rfl⟩
  exact h i

end TensorProduct
