/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extensions of modules

A flat module embeds in its scalar extension along a faithful semiring algebra. The map
`m ↦ 1 ⊗ m` identifies it with the submodule of unit pure tensors, which is free whenever the
original module is free. For a module with a basis, this submodule is the span over the original
semiring of the base-changed basis.

The canonical identification `(E ⊗[K] L) ⊗[L] V ≃ E ⊗[K] V` is linear over `E`, although
`L` acts on the right component of the scalar-extended algebra. This identification compares
scalar extension of an underlying `K`-module with scalar extension of an `L`-module, and is used
when a construction over `L/K` is transported along `K → E`.

The construction uses Mathlib's `Algebra.TensorProduct.commRight`,
`TensorProduct.AlgebraTensorModule.cancelBaseChange`, and `TensorProduct.comm`.

With `B` acting on the left factor instead, `TensorProduct.cancelBaseChangeLeft` is the
`R`-linear identification `(B ⊗[R] P) ⊗[B] N ≃ P ⊗[R] N` for an `R`-module `P`. Under it,
tensoring a `B`-linear map over `B` with the `B`-module `B ⊗[R] P` becomes tensoring the
underlying `R`-linear map with `P` (`TensorProduct.cancelBaseChangeLeft_lTensor`), so the two are
injective together (`LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars`). When
`P` is an `R`-algebra, the first is extension of scalars along `B → B ⊗[R] P`; for `P = κ(p)`,
this compares base change to the fibre ring `B ⊗[R] κ(p)` with base change to `κ(p)`. With the
module `B ⊗[R] P` on the right, `TensorProduct.AlgebraTensorModule.cancelBaseChange` gives the
same injectivity comparison (`LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars`).

## Main declarations

* `Module.Basis.range_mk_one_eq_span`: the unit pure tensors are the span over the original
  semiring of a base-changed basis.
* `TensorProduct.unitTmulEquiv`: a flat module is equivalent to its unit-tensor image
  under a faithful scalar extension.
* `TensorProduct.free_range_mk_one`: the unit-tensor image of a free module is free.
* `TensorProduct.cancelBaseChangeRight` and `TensorProduct.cancelBaseChangeLeft`: cancelling
  a scalar-extended algebra identifies two iterated scalar extensions.
* `TensorProduct.cancelBaseChangeBoth`: the common cancellation of the two scalar extensions,
  with naturality and scalar action laws.
* `TensorProduct.cancelBaseChangeBoth_apply`: evaluation as the successive right and left
  cancellations.
* `Algebra.TensorProduct.baseChangeTensorEquiv`: comparison of the two tensor products over
  intermediate coefficient rings, respecting the scalar actions and tensor maps.
* `Algebra.TensorProduct.baseChangeTensorEquiv_symm_smul`: scalar transport by the inverse
  coefficient comparison.
* `LinearMap.baseChange_ker_subtype_injective_of_surjective_of_flat`: scalar extension to
  `B ⊗[R] S` preserves the kernel inclusion of a surjection onto an `R`-flat module.
* `TensorProduct.exists_rTensor_section`, `TensorProduct.exists_smul_linearMap_eq_self`: after
  tensoring over `R` with an `R`-algebra `Q` such that `Q ⊗[R] P` is `Q`-projective, a surjection
  onto `P` has an `R`-linear section, and after tensoring with any `R`-algebra `Q`, multiplication
  by an element whose image in `Q` is a unit has an `R`-linear right inverse.
* `TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor`: tensoring with two
  scalar-extended modules cancels both copies of the extended coefficient ring.
* `TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul_eq_distribBaseChange`: shuffling
  two coefficients into a tensor distributes the scalar extension by their product.
* `TensorProduct.AlgebraTensorModule.comm_distribBaseChange`: distributing a scalar extension over
  a tensor product commutes with swapping the factors.
* `LinearEquiv.tensorProductCongrOfBaseChange`: the tensor product of equivalences of
  scalar-extended modules, transported to scalar extensions of the coefficient tensor products.
* `TensorProduct.congrIntModule`: `A`-linear equivalence between tensor products `A ⊗[ℤ] M`
  built from any two `ℤ`-module structures on a semiring `A`.
* `LinearMap.baseChangeₛₗ`: a `σ`-semilinear map `M → M'` and a ring homomorphism `τ : A → B`
  restricting to `σ` give the `τ`-semilinear map `A ⊗[R] M → B ⊗[S] M'`. This respects composition
  (`LinearMap.baseChangeₛₗ_comp_baseChangeₛₗ`) and commuting squares of linear and semilinear maps
  (`LinearMap.baseChange_comp_baseChangeₛₗ_of_comm`).
* `LinearEquiv.baseChangeₛₗ`: a `σ`-semilinear equivalence `M ≃ M'` and a ring isomorphism
  `τ : A → B` restricting to `σ` give the `τ`-semilinear equivalence `A ⊗[R] M ≃ B ⊗[S] M'`.
* `TensorProduct.mkSemilinear`, `TensorProduct.bijective_lcompₛₗ_mkSemilinear`: the canonical
  `algebraMap R A`-semilinear map `x ↦ 1 ⊗ₜ x` from `T` to `A ⊗[R] T`, and bijectivity of
  precomposition with it from `(A ⊗[R] T) →ₛₗ[σ] M` to `T →ₛₗ[τ] M`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section RightCancellation

variable (K L E V : Type*) [CommSemiring K] [CommSemiring L] [Semiring E]
  [Algebra K L] [Algebra K E] [AddCommMonoid V] [Module L V] [Module K V]
  [IsScalarTower K L V]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Cancelling the scalar-extended algebra identifies extension of an `L`-module with extension
of its underlying `K`-module. The map sends `(e ⊗ l) ⊗ v` to `e ⊗ (l • v)`. -/
def cancelBaseChangeRight :
    ((E ⊗[K] L) ⊗[L] V) ≃ₗ[E] E ⊗[K] V := by
  let f := (TensorProduct.comm L (E ⊗[K] L) V).restrictScalars K
    ≪≫ₗ (TensorProduct.congr (LinearEquiv.refl L V)
      (Algebra.TensorProduct.commRight K L E).symm.toLinearEquiv).restrictScalars K
    ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange K L L V E).restrictScalars K
    ≪≫ₗ TensorProduct.comm K V E
  refine
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := f.map_add
      map_smul' := fun c x ↦ ?_ }
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul a v =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp [TensorProduct.add_tmul, smul_add, ha, hb]
    | tmul e l => simp [f, TensorProduct.smul_tmul']

/-- The cancellation equivalence acts by the `L`-scalar on the vector component. -/
@[simp]
theorem cancelBaseChangeRight_tmul (e : E) (l : L) (v : V) :
    cancelBaseChangeRight K L E V ((e ⊗ₜ[K] l) ⊗ₜ[L] v) =
      e ⊗ₜ[K] (l • v) := (rfl)

/-- The inverse cancellation inserts the unit of `L` in the scalar-extended algebra. -/
@[simp]
theorem cancelBaseChangeRight_symm_tmul (e : E) (v : V) :
    (cancelBaseChangeRight K L E V).symm (e ⊗ₜ[K] v) =
      (e ⊗ₜ[K] (1 : L)) ⊗ₜ[L] v := (rfl)

end RightCancellation

variable (R B P : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
  [AddCommMonoid P] [Module R P]

/-- Cancelling `B` on the left identifies the tensor product over `B` of the `B`-module
`B ⊗[R] P` with a `B`-module `N` with the tensor product over `R` of `P` and the underlying
`R`-module of `N`. The map sends `(b ⊗ p) ⊗ n` to `p ⊗ (b • n)`. -/
def cancelBaseChangeLeft (N : Type*) [AddCommMonoid N] [Module R N] [Module B N]
    [IsScalarTower R B N] : (B ⊗[R] P) ⊗[B] N ≃ₗ[R] P ⊗[R] N :=
  (TensorProduct.comm B (B ⊗[R] P) N).restrictScalars R ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R B B N P).restrictScalars R ≪≫ₗ
    TensorProduct.comm R N P

variable {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

/-- The left cancellation equivalence moves the `B`-scalar onto the module component. -/
@[simp]
theorem cancelBaseChangeLeft_tmul (b : B) (p : P) (n : N) :
    cancelBaseChangeLeft R B P N ((b ⊗ₜ[R] p) ⊗ₜ[B] n) = p ⊗ₜ[R] (b • n) := by
  simp [cancelBaseChangeLeft]

/-- The inverse left cancellation inserts the unit of `B` in the left factor of `B ⊗[R] P`. -/
@[simp]
theorem cancelBaseChangeLeft_symm_tmul (p : P) (n : N) :
    (cancelBaseChangeLeft R B P N).symm (p ⊗ₜ[R] n) = (1 ⊗ₜ[R] p) ⊗ₜ[B] n := by
  simp [LinearEquiv.symm_apply_eq]

variable {R B P}

/-- Through `cancelBaseChangeLeft`, tensoring a `B`-linear map `f` over `B` with `B ⊗[R] P` is
tensoring the underlying `R`-linear map of `f` with `P`. -/
theorem cancelBaseChangeLeft_lTensor (f : N →ₗ[B] N') (z : (B ⊗[R] P) ⊗[B] N) :
    cancelBaseChangeLeft R B P N' (f.lTensor (B ⊗[R] P) z) =
      (f.restrictScalars R).lTensor P (cancelBaseChangeLeft R B P N z) := by
  induction z with
  | tmul y n =>
    induction y with
    | tmul b p => simp
    | add x y hx hy => simp_all [add_tmul]
  | add x y hx hy => simp_all

section BothCancellations

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open LinearMap

variable {S M : Type*} [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Cancel the extensions over `S` and `B` in an iterated tensor product, respecting the
`S`-module structure on the first factor. -/
def cancelBaseChangeBoth (R S B M N : Type*) [CommSemiring R] [CommSemiring S] [CommSemiring B]
    [Algebra R S] [Algebra R B] [AddCommMonoid M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommMonoid N] [Module R N] [Module B N]
    [IsScalarTower R B N] : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N ≃ₗ[S] M ⊗[R] N := by
  let e := ((cancelBaseChangeRight R S B M).rTensor N).restrictScalars R ≪≫ₗ
    cancelBaseChangeLeft R B M N
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun s x ↦ ?_ }
  simp only [RingHom.id_apply]
  have hs : s • x = ((1 : B) ⊗ₜ[R] s) • x := by
    rw [← Algebra.TensorProduct.right_algebraMap_apply, algebraMap_smul]
  rw [hs]
  clear hs
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul x n =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [add_tmul, smul_add, map_add, hx, hy]
    | tmul x m =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [add_tmul, smul_add, map_add, hx, hy]
      | tmul b t =>
        simp [e, TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, mul_smul]

/-- The underlying function of the `S`-linear cancellation is the composite of the
right and left cancellation maps. -/
theorem cancelBaseChangeBoth_apply (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    cancelBaseChangeBoth R S B M N x =
      cancelBaseChangeLeft R B M N (((cancelBaseChangeRight R S B M).rTensor N) x) :=
  (rfl)

/-- The two cancellations move the coefficients of each algebra onto its module. -/
@[simp]
theorem cancelBaseChangeBoth_tmul (b : B) (s : S) (m : M) (n : N) :
    cancelBaseChangeBoth R S B M N (((b ⊗ₜ[R] s) ⊗ₜ[S] m) ⊗ₜ[B] n) =
      (s • m) ⊗ₜ[R] (b • n) := by
  simp [cancelBaseChangeBoth_apply]

/-- Inverse cancellation inserts the units of the two coefficient algebras. -/
@[simp]
theorem cancelBaseChangeBoth_symm_tmul (m : M) (n : N) :
    (cancelBaseChangeBoth R S B M N).symm (m ⊗ₜ[R] n) =
      (((1 : B) ⊗ₜ[R] (1 : S)) ⊗ₜ[S] m) ⊗ₜ[B] n := by
  simp [LinearEquiv.symm_apply_eq]

/-- Cancelling both scalar extensions commutes with tensoring a linear map on the last
factor. -/
theorem cancelBaseChangeBoth_lTensor
    (f : N →ₗ[B] N') (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    cancelBaseChangeBoth R S B M N' (f.lTensor ((B ⊗[R] S) ⊗[S] M) x) =
      (f.restrictScalars R).lTensor M (cancelBaseChangeBoth R S B M N x) := by
  rw [cancelBaseChangeBoth_apply, cancelBaseChangeBoth_apply]
  rw [← cancelBaseChangeLeft_lTensor]
  congr 1
  exact (LinearMap.lTensor_rTensor_comm (cancelBaseChangeRight R S B M).toLinearMap f x).symm

/-- Cancelling the scalar extensions over `S` and `B` sends the action of `b ⊗ s`
to the action of `s` on the first factor and `b` on the second factor. -/
theorem cancelBaseChangeBoth_tmul_smul
    (b : B) (s : S) (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    cancelBaseChangeBoth R S B M N ((b ⊗ₜ[R] s) • x) =
      s • ((DistribSMul.toLinearMap B N b).restrictScalars R).lTensor M
        (cancelBaseChangeBoth R S B M N x) := by
  have hb : (b ⊗ₜ[R] (1 : S)) = algebraMap B (B ⊗[R] S) b := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hmul : (b ⊗ₜ[R] s : B ⊗[R] S) = ((1 : B) ⊗ₜ[R] s) * (b ⊗ₜ[R] (1 : S)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hact : (DistribSMul.toLinearMap B N b).lTensor ((B ⊗[R] S) ⊗[S] M) x = b • x := by
    simp only [LinearMap.lTensor_smul_action, DistribSMul.toLinearMap_apply]
  rw [hmul, mul_smul, ← Algebra.TensorProduct.right_algebraMap_apply, hb,
    algebraMap_smul, algebraMap_smul, map_smul, ← hact, cancelBaseChangeBoth_lTensor]

/-- A scalar from `S` acts on the first factor after cancelling both scalar extensions. -/
theorem cancelBaseChangeBoth_one_tmul_smul
    (s : S) (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    cancelBaseChangeBoth R S B M N (((1 : B) ⊗ₜ[R] s) • x) =
      s • cancelBaseChangeBoth R S B M N x := by
  rw [← Algebra.TensorProduct.right_algebraMap_apply, algebraMap_smul, map_smul]

end BothCancellations

section CompareBaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A S M : Type*} [CommSemiring A] [CommSemiring S] [Algebra R A] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [Module A N] [Module A N'] [IsScalarTower R A N] [IsScalarTower R A N']

/-- Compare scalar extension over two intermediate algebras via the common tensor product
over the ground ring. -/
def _root_.Algebra.TensorProduct.baseChangeTensorEquiv :
    ((B ⊗[R] S) ⊗[S] M) ⊗[B] N ≃ₗ[S] ((A ⊗[R] S) ⊗[S] M) ⊗[A] N :=
  cancelBaseChangeBoth R S B M N ≪≫ₗ (cancelBaseChangeBoth R S A M N).symm

/-- Applying the comparison is cancellation followed by inverse cancellation. -/
theorem _root_.Algebra.TensorProduct.baseChangeTensorEquiv_apply
    (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    Algebra.TensorProduct.baseChangeTensorEquiv (A := A) x =
      (cancelBaseChangeBoth R S A M N).symm (cancelBaseChangeBoth R S B M N x) := (rfl)

/-- The comparison cancels the source coefficients and inserts units of the target algebras. -/
@[simp]
theorem _root_.Algebra.TensorProduct.baseChangeTensorEquiv_tmul (b : B) (s : S) (m : M)
    (n : N) : Algebra.TensorProduct.baseChangeTensorEquiv (A := A)
      (((b ⊗ₜ[R] s) ⊗ₜ[S] m) ⊗ₜ[B] n) =
      (((1 : A) ⊗ₜ[R] (1 : S)) ⊗ₜ[S] (s • m)) ⊗ₜ[A] (b • n) := by
  simp [Algebra.TensorProduct.baseChangeTensorEquiv_apply]

/-- The inverse comparison cancels the target coefficients and inserts source units. -/
@[simp]
theorem _root_.Algebra.TensorProduct.baseChangeTensorEquiv_symm_tmul (a : A) (s : S)
    (m : M) (n : N) : (Algebra.TensorProduct.baseChangeTensorEquiv (B := B)).symm
      (((a ⊗ₜ[R] s) ⊗ₜ[S] m) ⊗ₜ[A] n) =
      (((1 : B) ⊗ₜ[R] (1 : S)) ⊗ₜ[S] (s • m)) ⊗ₜ[B] (a • n) := by
  simp [Algebra.TensorProduct.baseChangeTensorEquiv]

/-- The comparison is natural in the final tensor factor. -/
theorem _root_.LinearMap.baseChangeTensorEquiv_lTensor [Algebra A B]
    [IsScalarTower A B N] [IsScalarTower A B N'] (f : N →ₗ[B] N')
    (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    Algebra.TensorProduct.baseChangeTensorEquiv (A := A) (M := M) (f.lTensor _ x) =
      (f.restrictScalars A).lTensor _ (Algebra.TensorProduct.baseChangeTensorEquiv x) := by
  apply (cancelBaseChangeBoth R S A M N').injective
  simp only [Algebra.TensorProduct.baseChangeTensorEquiv_apply,
    LinearEquiv.apply_symm_apply, cancelBaseChangeBoth_lTensor, LinearMap.restrictScalars_trans]

/-- The comparison transports the scalar action along the coefficient algebra map. -/
theorem _root_.Algebra.TensorProduct.baseChangeTensorEquiv_smul [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower A B N] (a : A ⊗[R] S)
    (x : ((B ⊗[R] S) ⊗[S] M) ⊗[B] N) :
    Algebra.TensorProduct.baseChangeTensorEquiv
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R S) a • x) =
      a • Algebra.TensorProduct.baseChangeTensorEquiv (A := A) x := by
  apply (cancelBaseChangeBoth R S A M N).injective
  simp only [Algebra.TensorProduct.baseChangeTensorEquiv_apply,
    LinearEquiv.apply_symm_apply]
  induction a with
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | tmul a s =>
    have hscalar : (DistribSMul.toLinearMap B N (algebraMap A B a)).restrictScalars R =
        (DistribSMul.toLinearMap A N a).restrictScalars R :=
      LinearMap.ext fun n ↦ algebraMap_smul B a n
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
      cancelBaseChangeBoth_tmul_smul, cancelBaseChangeBoth_tmul_smul, hscalar,
      LinearEquiv.apply_symm_apply]

/-- The inverse comparison transports the scalar action into the larger coefficient algebra. -/
theorem _root_.Algebra.TensorProduct.baseChangeTensorEquiv_symm_smul [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower A B N] (a : A ⊗[R] S)
    (x : ((A ⊗[R] S) ⊗[S] M) ⊗[A] N) :
    (Algebra.TensorProduct.baseChangeTensorEquiv (B := B)).symm (a • x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R S) a •
        (Algebra.TensorProduct.baseChangeTensorEquiv (B := B)).symm x := by
  apply (Algebra.TensorProduct.baseChangeTensorEquiv (A := A) (B := B) (S := S)
    (M := M) (N := N)).injective
  rw [LinearEquiv.apply_symm_apply, Algebra.TensorProduct.baseChangeTensorEquiv_smul,
    LinearEquiv.apply_symm_apply]

end CompareBaseChange

namespace AlgebraTensorModule

section CancelBaseChangeTensor

variable {Q : Type*} [AddCommMonoid Q] [Module R Q]

/-- Tensoring a module with two scalar-extended modules cancels both extended coefficient rings.
The map sends `n ⊗ ((b ⊗ p) ⊗ (c ⊗ q))` to `(b * c) • n ⊗ (p ⊗ q)`. -/
def cancelBaseChangeTensor (R B N P Q : Type*) [CommSemiring R] [CommSemiring B]
    [Algebra R B] [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] :
    N ⊗[B] ((B ⊗[R] P) ⊗[B] (B ⊗[R] Q)) ≃ₗ[B] N ⊗[R] (P ⊗[R] Q) :=
  TensorProduct.congr (LinearEquiv.refl B N) (distribBaseChange R B P Q).symm ≪≫ₗ
    cancelBaseChange R B B N (P ⊗[R] Q)

/-- Cancellation moves both scalar coefficients onto the unextended module factor. -/
@[simp]
theorem cancelBaseChangeTensor_tmul (n : N) (b c : B) (p : P) (q : Q) :
    cancelBaseChangeTensor R B N P Q (n ⊗ₜ[B] ((b ⊗ₜ[R] p) ⊗ₜ[B] (c ⊗ₜ[R] q))) =
      ((b * c) • n) ⊗ₜ[R] (p ⊗ₜ[R] q) := by
  simp [cancelBaseChangeTensor]

/-- The inverse cancellation inserts the unit scalar into each extended module factor. -/
@[simp]
theorem cancelBaseChangeTensor_symm_tmul (n : N) (p : P) (q : Q) :
    (cancelBaseChangeTensor R B N P Q).symm (n ⊗ₜ[R] (p ⊗ₜ[R] q)) =
      n ⊗ₜ[B] ((1 ⊗ₜ[R] p) ⊗ₜ[B] (1 ⊗ₜ[R] q)) := by
  simp [cancelBaseChangeTensor]

/-- Cancellation after distributing scalar extension recovers the original tensor factor. -/
@[simp]
theorem cancelBaseChangeTensor_tmul_distribBaseChange (n : N) (b : B) (z : P ⊗[R] Q) :
    cancelBaseChangeTensor R B N P Q (n ⊗ₜ[B] distribBaseChange R B P Q (b ⊗ₜ[R] z)) =
      (b • n) ⊗ₜ[R] z := by
  simp [cancelBaseChangeTensor]

end CancelBaseChangeTensor

section DistribBaseChange

variable {Q : Type*} [AddCommMonoid Q] [Module R Q]

/-- Shuffling two coefficients into the factors of a tensor agrees with distributing scalar
extension by the product of the coefficients. -/
theorem tensorTensorTensorComm_tmul_eq_distribBaseChange (b c : B) (z : P ⊗[R] Q) :
    tensorTensorTensorComm R B R B B B P Q ((b ⊗ₜ[B] c) ⊗ₜ[R] z) =
      distribBaseChange R B P Q ((b * c) ⊗ₜ[R] z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul p q =>
    rw [tensorTensorTensorComm_tmul, ← LinearEquiv.symm_apply_eq, distribBaseChange_symm_tmul]

/-- Distributing scalar extension over a tensor product commutes with swapping the factors. -/
theorem comm_distribBaseChange (x : B ⊗[R] (P ⊗[R] Q)) :
    TensorProduct.comm B (B ⊗[R] P) (B ⊗[R] Q) (distribBaseChange R B P Q x) =
      distribBaseChange R B Q P ((TensorProduct.comm R P Q).toLinearMap.baseChange B x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b z =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [tmul_add, map_add, hz, hw]
    | tmul p q =>
      rw [distribBaseChange_tmul, comm_tmul, LinearMap.baseChange_tmul,
        LinearEquiv.coe_toLinearMap, comm_tmul, ← LinearEquiv.symm_apply_eq,
        distribBaseChange_symm_tmul, one_mul]

/-- `TensorProduct.AlgebraTensorModule.comm_distribBaseChange` on a pure tensor `b ⊗ z`. -/
theorem comm_distribBaseChange_tmul (b : B) (z : P ⊗[R] Q) :
    TensorProduct.comm B (B ⊗[R] P) (B ⊗[R] Q) (distribBaseChange R B P Q (b ⊗ₜ[R] z)) =
      distribBaseChange R B Q P (b ⊗ₜ[R] TensorProduct.comm R P Q z) := by
  rw [comm_distribBaseChange, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]

end DistribBaseChange

/-- Tensor cancellation commutes with tensoring a `B`-linear map on the right, for any
compatible linearity rings `S` and `S'`. -/
theorem cancelBaseChange_rTensor (S S' : Type*) [Semiring S] [Algebra R S] [Algebra B S]
    [Module S N] [IsScalarTower R S N] [IsScalarTower B S N]
    [Semiring S'] [Algebra R S'] [Algebra B S']
    [Module S' N'] [IsScalarTower R S' N'] [IsScalarTower B S' N']
    (f : N →ₗ[B] N') (z : N ⊗[B] (B ⊗[R] P)) :
    cancelBaseChange R B S' N' P (f.rTensor (B ⊗[R] P) z) =
      (f.restrictScalars R).rTensor P (cancelBaseChange R B S N P z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul n d =>
    induction d using TensorProduct.inductionOn with
    | add d e hd he => simp only [TensorProduct.tmul_add, map_add, hd, he]
    | tmul b p => simp

/-- Tensor cancellation is transitive along a tower `R → B → T`: cancelling
`M ⊗[T] (T ⊗[B] (B ⊗[R] P)) ≃ M ⊗[B] (B ⊗[R] P) ≃ M ⊗[R] P` in two steps agrees with cancelling
`T ⊗[B] (B ⊗[R] P) ≃ T ⊗[R] P` under `M ⊗[T] -`, followed by `M ⊗[T] (T ⊗[R] P) ≃ M ⊗[R] P`. -/
theorem cancelBaseChange_cancelBaseChange {T S M : Type*} [CommSemiring T] [Algebra R T]
    [Algebra B T] [IsScalarTower R B T] [Semiring S] [Algebra R S] [Algebra B S] [Algebra T S]
    [AddCommMonoid M] [Module R M] [Module B M] [Module T M] [Module S M]
    [IsScalarTower R B M] [IsScalarTower B T M] [IsScalarTower R T M]
    [IsScalarTower R S M] [IsScalarTower B S M] [IsScalarTower T S M]
    (x : M ⊗[T] (T ⊗[B] (B ⊗[R] P))) :
    cancelBaseChange R B S M P (cancelBaseChange B T S M (B ⊗[R] P) x) =
      cancelBaseChange R T S M P ((cancelBaseChange R B T T P).toLinearMap.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul m y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul b p => simp [smul_assoc]

end AlgebraTensorModule

end TensorProduct

namespace LinearMap

open TensorProduct

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] (P : Type*)
  [AddCommMonoid P] [Module R P] {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N]
  [IsScalarTower R B N] [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

/-- Tensoring a `B`-linear map over `B` with `B ⊗[R] P` gives an injective map exactly when
tensoring its underlying `R`-linear map with `P` does. -/
theorem injective_lTensor_iff_injective_lTensor_restrictScalars (f : N →ₗ[B] N') :
    Function.Injective (f.lTensor (B ⊗[R] P)) ↔
      Function.Injective ((f.restrictScalars R).lTensor P) := by
  have : ⇑((f.restrictScalars R).lTensor P) = cancelBaseChangeLeft R B P N' ∘
      f.lTensor (B ⊗[R] P) ∘ (cancelBaseChangeLeft R B P N).symm := by
    ext z
    simp [cancelBaseChangeLeft_lTensor]
  rw [this, EquivLike.comp_injective, EquivLike.injective_comp]

/-- Tensoring a `B`-linear map over `B` on the right with `B ⊗[R] P` gives an injective map
exactly when tensoring its underlying `R`-linear map on the right with `P` does. -/
theorem injective_rTensor_iff_injective_rTensor_restrictScalars (f : N →ₗ[B] N') :
    Function.Injective (f.rTensor (B ⊗[R] P)) ↔
      Function.Injective ((f.restrictScalars R).rTensor P) := by
  have h : AlgebraTensorModule.cancelBaseChange R B B N' P ∘ f.rTensor (B ⊗[R] P) =
      (f.restrictScalars R).rTensor P ∘ AlgebraTensorModule.cancelBaseChange R B B N P :=
    funext (AlgebraTensorModule.cancelBaseChange_rTensor B B f)
  rw [← EquivLike.comp_injective _ (AlgebraTensorModule.cancelBaseChange R B B N' P), h,
    EquivLike.injective_comp]

/-- If a surjective linear map has codomain flat over the base ring `R`, then extending scalars
from `B` to `B ⊗[R] S` preserves injectivity of its kernel inclusion. -/
theorem baseChange_ker_subtype_injective_of_surjective_of_flat
    {R B : Type*} [CommRing R] [CommSemiring B] [Algebra R B]
    {P M : Type*} [AddCommMonoid P] [Module B P]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M] [Module.Flat R M]
    (f : P →ₗ[B] M) (hf : Function.Surjective f) (S : Type*) [Semiring S] [Algebra R S] :
    Function.Injective ((LinearMap.ker f).subtype.baseChange (B ⊗[R] S)) := by
  let : Module R P := Module.compHom P (algebraMap R B)
  have : IsScalarTower R B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup (LinearMap.ker f) := Module.addCommMonoidToAddCommGroup R
  rw [LinearMap.baseChange_eq_lTensor]
  exact (injective_lTensor_iff_injective_lTensor_restrictScalars S _).mpr <|
    LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars R) hf
      ((LinearMap.ker f).subtype.restrictScalars R) (LinearMap.ker f).subtype_injective
      (fun x ↦ by simp) S

end LinearMap

namespace TensorProduct

open Module

universe u v w

variable {R : Type u} {K : Type v} {M : Type w}

section CommSemiring

variable [CommSemiring R] [Semiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]

/-- The unit pure tensors are the `R`-span of the base change of any basis. -/
theorem _root_.Module.Basis.range_mk_one_eq_span {ι : Type*} (b : Basis ι R M) :
    LinearMap.range (mk R K M 1) =
      Submodule.span R (Set.range (b.baseChange K)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span R)
    (congrArg Set.range (funext fun i ↦ (Basis.baseChange_apply K b i).symm))

variable [FaithfulSMul R K]

section Flat

variable [Module.Flat R M]

variable (R K M) in
/-- A flat module is canonically isomorphic to the module of unit pure tensors in its scalar
extension along a faithful algebra. -/
noncomputable def unitTmulEquiv : M ≃ₗ[R] LinearMap.range (mk R K M 1) :=
  LinearEquiv.ofInjective _ (Module.Flat.tensorProduct_mk_injective R M K)

/-- The unit-tensor equivalence sends a vector to its unit pure tensor. This equation
characterizes the equivalence. -/
@[simp]
theorem coe_unitTmulEquiv_apply (m : M) :
    (unitTmulEquiv R K M m : K ⊗[R] M) = 1 ⊗ₜ[R] m := by
  rw [unitTmulEquiv, LinearEquiv.ofInjective_apply, mk_apply]

/-- The inverse unit-tensor equivalence recovers a vector from its unit pure tensor. -/
@[simp]
theorem unitTmulEquiv_symm_tmul (m : M)
    (h : (1 : K) ⊗ₜ[R] m ∈ LinearMap.range (mk R K M 1)) :
    (unitTmulEquiv R K M).symm ⟨1 ⊗ₜ[R] m, h⟩ = m := by
  apply (unitTmulEquiv R K M).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (coe_unitTmulEquiv_apply m).symm

end Flat

/-- The module of unit pure tensors is free whenever the original module is free. -/
instance free_range_mk_one [Module.Free R M] :
    Module.Free R (LinearMap.range (mk R K M 1)) :=
  Module.Free.of_equiv (unitTmulEquiv R K M)

end CommSemiring

/-- Scalar multiples of the base change of a nonzero vector in a flat module distinguish
the scalars over a ring without zero divisors with faithful action of the base semiring. -/
theorem smul_one_tmul_injective {R K M : Type*} [CommSemiring R] [Ring K] [IsCancelMulZero K]
    [Algebra R K] [FaithfulSMul R K] [AddCommMonoid M] [Module R M] [Module.Flat R M]
    {m : M} (hm : m ≠ 0) :
    Function.Injective (fun c : K ↦ c • ((1 : K) ⊗ₜ[R] m)) := by
  let : AddCommGroup (K ⊗[R] M) := Module.addCommMonoidToAddCommGroup K
  intro c₁ c₂ h
  by_contra hne
  have hsub : (c₁ - c₂) • ((1 : K) ⊗ₜ[R] m) = 0 := by rw [sub_smul, sub_eq_zero]; exact h
  have hmul : Function.Injective (LinearMap.mulLeft R (c₁ - c₂)) :=
    mul_right_injective₀ (sub_ne_zero.mpr hne)
  have hzero : (1 : K) ⊗ₜ[R] m = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hmul <| by
      simpa [smul_tmul'] using hsub
  exact hm (Module.Flat.tensorProduct_mk_injective R M K (by simpa using hzero))

section ProjectiveSections

variable {R : Type*} [CommSemiring R] (Q : Type*) [Semiring Q] [Algebra R Q]

/-- A surjection of `R`-modules onto `P` has an `R`-linear section after tensoring on the right
with an `R`-algebra `Q` whenever `Q ⊗[R] P` is projective over `Q` (in particular, when `Q` is a
division ring). -/
theorem exists_rTensor_section {N P : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [Module.Projective Q (Q ⊗[R] P)]
    {g : N →ₗ[R] P} (hg : Function.Surjective g) :
    ∃ s : P ⊗[R] Q →ₗ[R] N ⊗[R] Q, ∀ x, g.rTensor Q (s x) = x := by
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property
    (AlgebraTensorModule.lTensor Q Q g) LinearMap.id
    (LinearMap.lTensor_surjective Q hg)
  refine ⟨(TensorProduct.comm R Q N).toLinearMap ∘ₗ
    s₀.restrictScalars R ∘ₗ (TensorProduct.comm R P Q).toLinearMap, fun x ↦ ?_⟩
  have hcomm (y : Q ⊗[R] N) : g.rTensor Q (TensorProduct.comm R Q N y) =
      TensorProduct.comm R Q P (AlgebraTensorModule.lTensor Q Q g y) :=
    LinearMap.rTensor_comm g y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomm,
    LinearMap.restrictScalars_apply, ← LinearMap.comp_apply, hs₀, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, comm_comm]

end ProjectiveSections

section Invertible

variable {R : Type*} [CommSemiring R] (Q : Type*) [Semiring Q] [Algebra R Q]

/-- If the image of `n : R` in `Q` is a unit, multiplication by `n` on `P ⊗[R] Q`
has an `R`-linear right inverse. -/
theorem exists_smul_linearMap_eq_self {P : Type*} [AddCommMonoid P] [Module R P]
    {n : R} (hn : IsUnit (algebraMap R Q n)) :
    ∃ u : P ⊗[R] Q →ₗ[R] P ⊗[R] Q, ∀ x, n • u x = x := by
  refine ⟨(LinearMap.mulLeft R (↑hn.unit⁻¹ : Q)).lTensor P, fun x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
    rw [LinearMap.lTensor_tmul, smul_tmul', smul_tmul,
      LinearMap.mulLeft_apply, _root_.Algebra.smul_def, ← mul_assoc, hn.mul_val_inv, one_mul]
  | add x y hx hy => simp_all

end Invertible

section IntModule

/-- Any two `ℤ`-module structures on a semiring `A` (such as `AddCommGroup.toIntModule A`
and `Algebra.toModule` from an `Algebra ℤ A` instance) yield `A`-linearly isomorphic tensor
products `A ⊗[ℤ] M`. -/
def congrIntModule (A M : Type*) [Semiring A] [AddCommMonoid M] [Module ℤ M]
    (m₁ m₂ : Module ℤ A) [@SMulCommClass ℤ A A m₁.toSMul _]
    [@SMulCommClass ℤ A A m₂.toSMul _] :
    (@TensorProduct ℤ _ A M _ _ m₁ _) ≃ₗ[A] (@TensorProduct ℤ _ A M _ _ m₂ _) := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  exact LinearEquiv.refl A _

/-- `TensorProduct.congrIntModule` sends a pure tensor `a ⊗ₜ[ℤ] x` to the corresponding pure
tensor for the target `ℤ`-module structure. -/
@[simp]
theorem congrIntModule_tmul (A M : Type*) [Semiring A] [AddCommMonoid M] [Module ℤ M]
    (m₁ m₂ : Module ℤ A) [@SMulCommClass ℤ A A m₁.toSMul _]
    [@SMulCommClass ℤ A A m₂.toSMul _] (a : A) (x : M) :
    congrIntModule A M m₁ m₂ (@TensorProduct.tmul ℤ _ A M _ _ m₁ _ a x) =
      @TensorProduct.tmul ℤ _ A M _ _ m₂ _ a x := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  rfl

/-- The inverse of `TensorProduct.congrIntModule` swaps the two `ℤ`-module structures. -/
@[simp]
theorem congrIntModule_symm (A M : Type*) [Semiring A] [AddCommMonoid M] [Module ℤ M]
    (m₁ m₂ : Module ℤ A) [@SMulCommClass ℤ A A m₁.toSMul _]
    [@SMulCommClass ℤ A A m₂.toSMul _] :
    (congrIntModule A M m₁ m₂).symm = congrIntModule A M m₂ m₁ := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  rfl

end IntModule

section SemilinearPullback

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  {T : Type*} [AddCommMonoid T] [Module R T]

/-- The canonical `algebraMap R A`-semilinear map `x ↦ (1 : A) ⊗ₜ[R] x` into the scalar extension
`A ⊗[R] T`. -/
def mkSemilinear : T →ₛₗ[algebraMap R A] (A ⊗[R] T) where
  toFun x := (1 : A) ⊗ₜ[R] x
  map_add' x y := TensorProduct.tmul_add 1 x y
  map_smul' r x := by
    rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- Evaluation formula for `TensorProduct.mkSemilinear`. -/
@[simp]
theorem mkSemilinear_apply (x : T) : mkSemilinear R A x = (1 : A) ⊗ₜ[R] x :=
  (rfl)

/-- Precomposition with `TensorProduct.mkSemilinear R A` is bijective from
`(A ⊗[R] T) →ₛₗ[σ] M` to `T →ₛₗ[τ] M` for any compatible ring homomorphisms `σ : A →+* B` and
`τ : R →+* B`. -/
theorem bijective_lcompₛₗ_mkSemilinear {B S M : Type*} [Semiring B] [Semiring S]
    [AddCommMonoid M] [Module B M] [Module S M] [SMulCommClass B S M]
    {σ : A →+* B} {τ : R →+* B} [RingHomCompTriple (algebraMap R A) σ τ] :
    Function.Bijective
      (LinearMap.lcompₛₗ S M σ (mkSemilinear R A (T := T)) :
        ((A ⊗[R] T) →ₛₗ[σ] M) →ₗ[S] (T →ₛₗ[τ] M)) := by
  let inv : (T →ₛₗ[τ] M) → ((A ⊗[R] T) →ₛₗ[σ] M) := fun ψ ↦
    LinearMap.liftBaseChangeSemilinear (σ := σ)
      { __ := ψ.toAddHom
        map_smul' := fun r x ↦ by simp }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun φ ↦ ?_, fun ψ ↦ ?_⟩
  · exact LinearMap.ext_one_tmul fun x ↦ by simp [inv, LinearMap.lcompₛₗ_apply]
  · ext x
    simp [inv, LinearMap.lcompₛₗ_apply]

end SemilinearPullback

end TensorProduct

namespace LinearMap

open TensorProduct

variable {R S A B M M' : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {τ : A →+* B}
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']

/-- The scalar extension of a semilinear map along a compatible ring homomorphism: for a
`σ`-semilinear map `f : M →ₛₗ[σ] M'` and a ring homomorphism `τ : A → B` of algebras that
restricts to `σ` on scalars, the `τ`-semilinear map `A ⊗[R] M → B ⊗[S] M'` sending `a ⊗ m` to
`τ a ⊗ f m`. -/
def baseChangeₛₗ (f : M →ₛₗ[σ] M') (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    A ⊗[R] M →ₛₗ[τ] B ⊗[S] M' where
  __ := TensorProduct.map
    { __ := τ.toAddMonoidHom
      map_smul' r a := by simp [Algebra.smul_def, h] : A →ₛₗ[σ] B } f
  map_smul' a t := by
    induction t with
    | tmul b m => simp [smul_tmul']
    | add x y hx hy => simp_all

/-- `LinearMap.baseChangeₛₗ` sends `a ⊗ m` to `τ a ⊗ f m`. -/
@[simp]
theorem baseChangeₛₗ_tmul (f : M →ₛₗ[σ] M') (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r))
    (a : A) (m : M) : baseChangeₛₗ f h (a ⊗ₜ m) = τ a ⊗ₜ f m :=
  (rfl)

/-- If `τ` restricts to `σ` and `τ₂` restricts to `σ₂` on scalars, then the composite of `τ` and
`τ₂` restricts to the composite of `σ` and `σ₂`. -/
theorem _root_.RingHomCompTriple.map_algebraMap {S' C : Type*} [CommSemiring S'] [Semiring C]
    [Algebra S' C] {σ₂ : S →+* S'} {σ₁₂ : R →+* S'} [RingHomCompTriple σ σ₂ σ₁₂] {τ₂ : B →+* C}
    {τ₁₂ : A →+* C} [RingHomCompTriple τ τ₂ τ₁₂]
    (hg : ∀ s, τ₂ (algebraMap S B s) = algebraMap S' C (σ₂ s))
    (hf : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) (r : R) :
    τ₁₂ (algebraMap R A r) = algebraMap S' C (σ₁₂ r) := by
  have h := hg (σ r)
  rw [← hf] at h
  simpa only [RingHomCompTriple.comp_apply] using h

/-- The scalar extensions of two composable semilinear maps compose to the scalar extension of the
composite. -/
@[simp]
theorem baseChangeₛₗ_comp_baseChangeₛₗ {S' C M'' : Type*} [CommSemiring S'] [Semiring C]
    [Algebra S' C] [AddCommMonoid M''] [Module S' M''] {σ₂ : S →+* S'} {σ₁₂ : R →+* S'}
    [RingHomCompTriple σ σ₂ σ₁₂] {τ₂ : B →+* C} {τ₁₂ : A →+* C} [RingHomCompTriple τ τ₂ τ₁₂]
    (g : M' →ₛₗ[σ₂] M'') (f : M →ₛₗ[σ] M')
    (hg : ∀ s, τ₂ (algebraMap S B s) = algebraMap S' C (σ₂ s))
    (hf : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    ((g.baseChangeₛₗ hg).comp (f.baseChangeₛₗ hf) : A ⊗[R] M →ₛₗ[τ₁₂] C ⊗[S'] M'') =
      (g.comp f : M →ₛₗ[σ₁₂] M'').baseChangeₛₗ
        (RingHomCompTriple.map_algebraMap hg hf) :=
  LinearMap.ext_one_tmul fun m ↦ by simp

/-- For a `σ`-semilinear map `f` and a ring homomorphism `τ` whose underlying function is that of a
`σ`-semilinear map `φ`, the function of `LinearMap.baseChangeₛₗ` is `φ ⊗ f`. -/
theorem coe_baseChangeₛₗ (φ : A →ₛₗ[σ] B) (hφ : ∀ a, τ a = φ a) (f : M →ₛₗ[σ] M')
    (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    ⇑(f.baseChangeₛₗ h) = TensorProduct.map φ f := by
  funext t
  induction t with
  | tmul a m => simp [hφ]
  | add x y hx hy => simp_all

/-- For the identity of `M` and an algebra homomorphism `f`, `LinearMap.baseChangeₛₗ` is the map
`f ⊗ id`. -/
theorem coe_baseChangeₛₗ_id {C : Type*} [Semiring C] [Algebra R C] (f : A →ₐ[R] C) :
    ⇑((id : M →ₗ[R] M).baseChangeₛₗ (τ := f.toRingHom) f.commutes) = f.toLinearMap.rTensor M := by
  rw [coe_baseChangeₛₗ f.toLinearMap fun _ ↦ rfl, rTensor_def]

/-- For a linear map and the identity of the algebra, `LinearMap.baseChangeₛₗ` is
`LinearMap.baseChange`. -/
@[simp]
theorem baseChangeₛₗ_eq_baseChange {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (h : ∀ r, RingHom.id A (algebraMap R A r) = algebraMap R A (RingHom.id R r)) :
    f.baseChangeₛₗ h = f.baseChange A :=
  LinearMap.ext_one_tmul fun m ↦ by simp

/-- Scalar extension preserves a commuting square of two linear maps `p`, `q` and two semilinear
maps `f`, `g`. In particular, a linear map that intertwines two semilinear endomorphisms
intertwines their scalar extensions. -/
theorem baseChange_comp_baseChangeₛₗ_of_comm {N N' : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid N'] [Module S N'] {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'} {p : M →ₗ[R] N}
    {q : M' →ₗ[S] N'} (hpq : q.comp f = g.comp p)
    (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    (q.baseChange B).comp (f.baseChangeₛₗ h) = (g.baseChangeₛₗ h).comp (p.baseChange A) :=
  LinearMap.ext_one_tmul fun m ↦ by
    simpa using congrArg ((1 : B) ⊗ₜ[S] ·) (LinearMap.congr_fun hpq m)

end LinearMap

namespace LinearEquiv

section BaseChangeSemilinear

open TensorProduct

variable {R S A B M M' : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra S B]
  {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : A →+* B} {τ' : B →+* A} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']

/-- The scalar extension of a semilinear equivalence along a compatible ring isomorphism: for a
`σ`-semilinear equivalence `f : M ≃ₛₗ[σ] M'` and a ring isomorphism `τ : A → B` of algebras that
restricts to `σ` on scalars, the `τ`-semilinear equivalence `A ⊗[R] M ≃ B ⊗[S] M'` sending
`a ⊗ m` to `τ a ⊗ f m`. -/
def baseChangeₛₗ (f : M ≃ₛₗ[σ] M') (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    A ⊗[R] M ≃ₛₗ[τ] B ⊗[S] M' where
  __ := (f : M →ₛₗ[σ] M').baseChangeₛₗ h
  invFun := (f.symm : M' →ₛₗ[σ'] M).baseChangeₛₗ (τ := τ') fun s ↦ by
    simpa using congrArg τ' (h (σ' s)).symm
  left_inv t := by
    induction t with
    | tmul a m => simp
    | add x y hx hy => simp_all
  right_inv t := by
    induction t with
    | tmul b m => simp
    | add x y hx hy => simp_all

variable (f : M ≃ₛₗ[σ] M') (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r))

/-- `LinearEquiv.baseChangeₛₗ` sends `a ⊗ m` to `τ a ⊗ f m`. -/
@[simp]
theorem baseChangeₛₗ_tmul (a : A) (m : M) : baseChangeₛₗ f h (a ⊗ₜ m) = τ a ⊗ₜ f m :=
  (rfl)

/-- The inverse of `LinearEquiv.baseChangeₛₗ` sends `b ⊗ m` to `τ' b ⊗ f.symm m`. -/
@[simp]
theorem baseChangeₛₗ_symm_tmul (b : B) (m : M') :
    (baseChangeₛₗ f h).symm (b ⊗ₜ m) = τ' b ⊗ₜ f.symm m :=
  (rfl)

/-- The semilinear map underlying `LinearEquiv.baseChangeₛₗ` is the scalar extension of the
underlying semilinear map. -/
@[simp]
theorem coe_baseChangeₛₗ :
    (baseChangeₛₗ f h : A ⊗[R] M →ₛₗ[τ] B ⊗[S] M') = (f : M →ₛₗ[σ] M').baseChangeₛₗ h :=
  (rfl)

end BaseChangeSemilinear

section TensorProductCongrOfBaseChange

open TensorProduct.AlgebraTensorModule

variable {R S M N M' N' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- The tensor product of two equivalences of scalar extensions, transported to the scalar
extensions of the tensor products of the coefficient modules. -/
def tensorProductCongrOfBaseChange (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (f : S ⊗[R] M' ≃ₗ[S] S ⊗[R] N') : S ⊗[R] (M ⊗[R] M') ≃ₗ[S] S ⊗[R] (N ⊗[R] N') :=
  ((distribBaseChange R S M M').trans (TensorProduct.congr e f)).trans
    (distribBaseChange R S N N').symm

/-- Under distributivity of scalar extension, the transported tensor comparison acts by
the tensor product of the two equivalences. -/
@[simp]
theorem distribBaseChange_tensorProductCongrOfBaseChange_apply (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (f : S ⊗[R] M' ≃ₗ[S] S ⊗[R] N') (x : S ⊗[R] (M ⊗[R] M')) :
    distribBaseChange R S N N' (e.tensorProductCongrOfBaseChange f x) =
      TensorProduct.congr e f (distribBaseChange R S M M' x) := by
  simp [tensorProductCongrOfBaseChange]

end TensorProductCongrOfBaseChange

end LinearEquiv
