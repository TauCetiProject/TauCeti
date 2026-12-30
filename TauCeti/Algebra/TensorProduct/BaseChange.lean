/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: `Mathlib.RingTheory.TensorProduct.Basic` carries the `L`-algebra structure
-- `Algebra.TensorProduct.leftAlgebra` on `L ⊗[K] A`, which occurs in both types below.
-- `Mathlib.LinearAlgebra.TensorProduct.Opposite` carries the algebra structures on `Aᵐᵒᵖ` and
-- `(L ⊗[K] A)ᵐᵒᵖ` in the types of `baseChangeOpAlgEquiv` and `AlgEquiv.baseChangeOp`, and the
-- compiler needs `Algebra.TensorProduct.opAlgEquiv`, used in the body of the former, to be public.
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.TensorProduct.Basic
-- `Tower` supplies the underlying linear scalar-extension equivalences.
public import Mathlib.LinearAlgebra.TensorProduct.Tower
-- Public: `Algebra.TensorProduct.congr` supplies the scalar-automorphism action exported below,
-- and `TensorProduct.map` occurs in the type of `ScalarAut.comul_smul` downstream.
public import Mathlib.RingTheory.TensorProduct.Maps
-- Proof-only: `tensorProductMap_toLinearMap_eq_smul` proves `ScalarAut.tensorProductMap_eq_smul`
-- and `Algebra.TensorProduct.comm_smul_eq_map`.
import TauCeti.LinearAlgebra.TensorProduct.Basic
-- Proof-only: `LinearMap.baseChangeₛₗ` defines `ScalarAut.semilinearMap`, and
-- `LinearEquiv.baseChangeₛₗ` defines `ScalarAut.semilinearEquiv`.
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change is compatible with `⊗`, with `ᵐᵒᵖ`, and with itself

Scalar extension along a commutative `K`-algebra `L` distributes over the tensor product, commutes
with passing to the opposite algebra, and composes in stages:

* `LinearMap.lid_rTensor_distribBaseChange_symm`: pairing against a linear functional commutes with
  distributing scalar extension over a tensor product.
* `AlgHom.liftEquiv_toLinearMap`: the algebra map out of a scalar extension attached to `f` is
  the scalar extension `LinearMap.liftBaseChange` of `f`, as a linear map.
* `AlgHom.toLinearMap_tensorProduct_map_id`, `AlgHom.coe_tensorProduct_map_id`:
  `Algebra.TensorProduct.map (AlgHom.id S R') f` agrees, as an `S`-linear map (and as a function),
  with `f.toLinearMap.baseChange R'`, for any intermediate commutative semiring `S` between `R`
  and `R'`.
* `Subalgebra.coe_lTensor_val_eq_lTensor_subtype`: scalar extension of a subalgebra inclusion
  acts as the tensor of its submodule inclusion.
* `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`:
  `L ⊗[K] (A ⊗[K] B) ≃ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B)`;
* `Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul_eq_mul`: its inverse multiplies
  the images of the two factors in `L ⊗[K] (A ⊗[K] B)`;
* `TauCeti.Algebra.mulBaseChange`: the map
  `(L ⊗[K] A) ⊗[K] (L ⊗[K] B) →ₐ[L] L ⊗[K] (A ⊗[K] B)` multiplying the scalar factors;
* `TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv`: `L ⊗[K] Aᵐᵒᵖ ≃ₐ[L] (L ⊗[K] A)ᵐᵒᵖ`;
* `AlgEquiv.baseChangeOp`: the base change `R ⊗[F] A ≃ₐ[R] (R ⊗[F] A')ᵐᵒᵖ`, `r ⊗ a ↦ r ⊗ e a`,
  of an anti-isomorphism `e : A ≃ₐ[F] A'ᵐᵒᵖ`; the base change of an involutive anti-automorphism
  is involutive (`AlgEquiv.baseChangeOp_unop_baseChangeOp`, `AlgEquiv.baseChangeOp_symm_apply`);
* `TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`:
  `M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A` for a tower `K → L → M`.
* `TauCeti.Algebra.TensorProduct.baseChangeTowerRightAlgEquiv`: the same tower comparison as an
  `M`-algebra equivalence with tensor factors in coordinate-ring order,
  `(L ⊗[K] A) ⊗[L] M ≃ₐ[M] A ⊗[K] M`.
* `Algebra.TensorProduct.comm_smul_eq_map`: exchanging the factors of `L ⊗[K] A` turns the action of
  a monoid on the left factor into the map that it induces on the right factor.
* `Algebra.TensorProduct.rightMulSemiringAction`: a monoid acting on `L` by
  `K`-algebra endomorphisms acts on `A ⊗[K] L` through the right factor.
* `TauCeti.Algebra.TensorProduct.baseChangeAutHom`: the base change `σ ↦ id ⊗ σ` of
  automorphisms of `L` along a commutative algebra `A`, acting on `A ⊗[K] L`; it is
  `MulSemiringAction.toAlgAut` of the right-factor action
  (`rightMulSemiringAction_smul_eq_baseChangeAutHom`).
* `TauCeti.ScalarAut.smul_add_tensor`, `TauCeti.ScalarAut.mul_smul_tensor`,
  `TauCeti.ScalarAut.smul_inv_smul_tensor`, `TauCeti.ScalarAut.inv_smul_smul_tensor`: the laws of
  the scalar action, for the `SMul` instance of the tensor product.
* `TauCeti.ScalarAut.semilinearMap`: the scalar action as a semilinear map over `L`.
* `TauCeti.ScalarAut.semilinearEquiv`: the scalar action as a semilinear equivalence over `L`.
* `TauCeti.ScalarAut.tensorProductMap_eq_smul`, `TauCeti.ScalarAut.algebraTensorProductMap_eq_smul`:
  the scalar-factor action of `σ` is both `TensorProduct.map σ id` and
  `Algebra.TensorProduct.map σ id`; `TauCeti.ScalarAut.rTensor_toLinearMap_eq_smul`: it is
  `LinearMap.rTensor` of `σ`.
* `TauCeti.ScalarAut.map_smul_eq_of_forall_one_tmul`: an `L`-linear map out of `L ⊗[K] A`
  intertwines the action of `σ` with a `σ`-semilinear map fixing the images of the tensors `1 ⊗ a`.
* `TauCeti.ScalarAut.toAlgAut` and `TauCeti.ScalarAut.instMulSemiringAction`: scalar
  automorphisms act on a scalar extension through its scalar factor, by algebra automorphisms.
* `TauCeti.ScalarAut.toAlgAut_apply`: this algebra automorphism is the linear map `σ ⊗ id`.
* `AlgHom.scalarConj`: conjugation of maps between scalar extensions.
* `TauCeti.ScalarAut.baseChangeMap_smul`: scalar extension of an algebra map is equivariant for
  scalar automorphisms.
* `TauCeti.Algebra.TensorProduct.baseChangeSemilinearAction`: the semilinear ring-automorphism
  action `γ • (b ⊗ d) = (γ • b) ⊗ d` of a group acting on `B` by `A`-algebra automorphisms,
  agreeing pointwise with `TensorProduct.leftHasSMul`
  (`TensorProduct.baseChangeSemilinearAction_eq_smul`).

## Implementation notes

All four equivalences are opaque: their bodies are not `@[expose]`d. The `_tmul` and
`_symm_tmul` simp lemmas describe their action in both directions. For tensor-product base change,
`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv` identifies the underlying
Mathlib linear equivalence. Equalities of algebra-map composites record compatibility with
the second-factor inclusion, with fourfold tensor interchange and with scalar extension in stages.

Mathlib's `Algebra.TensorProduct.cancelBaseChange` supplies the tower comparison for a commutative
algebra being extended. The tower comparisons here also support noncommutative algebras, including
central simple algebras.

These are statements about scalar extension as such, with no central-simplicity hypotheses. They
supply the compatibility isomorphisms needed to extend central simple algebras, Brauer classes,
and coordinate rings along base field extensions.

## References

P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Section 2.2.
-/

public section

namespace TauCeti

open scoped TensorProduct

universe u v w x

/-- Pairing the scalar factor against an `R`-linear functional commutes with distributing scalar
extension over a tensor product. -/
theorem _root_.LinearMap.lid_rTensor_distribBaseChange_symm
    {R : Type u} {A : Type v} {M : Type w} {N : Type x}
    [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (l : A →ₗ[R] R) (y : A ⊗[R] M) (n : N) :
    TensorProduct.lid R (M ⊗[R] N) (l.rTensor (M ⊗[R] N)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm
          (y ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n)))) =
      TensorProduct.lid R M (l.rTensor M y) ⊗ₜ[R] n := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a m =>
    rw [← TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, LinearEquiv.symm_apply_apply]
    simp [TensorProduct.smul_tmul']

/-- The algebra map `S ⊗[R] A →ₐ[S] B` attached to `f : A →ₐ[R] B`, as a linear map, is the scalar
extension of `f`. -/
theorem _root_.AlgHom.liftEquiv_toLinearMap {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] [Algebra R S] [Algebra R B]
    [IsScalarTower R S B] (f : A →ₐ[R] B) :
    (AlgHom.liftEquiv R S A B f).toLinearMap = f.toLinearMap.liftBaseChange S :=
  rfl

/-- Extending an `R`-algebra map `f : A →ₐ[R] B` along `R'` via `Algebra.TensorProduct.map`
with `AlgHom.id S R'` agrees, as an `S`-linear map, with restricting scalars of
`f.toLinearMap.baseChange R'`. Unlike `AlgHom.lTensor_toLinearMap_apply`, this allows any
intermediate commutative semiring `S` between `R` and `R'`. -/
theorem _root_.AlgHom.toLinearMap_tensorProduct_map_id {R S R' A B : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring R'] [Algebra R R']
    [Algebra S R'] [IsScalarTower R S R'] [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] (f : A →ₐ[R] B) :
    (Algebra.TensorProduct.map (AlgHom.id S R') f).toLinearMap =
      (f.toLinearMap.baseChange R').restrictScalars S := by
  apply LinearMap.restrictScalars_injective R
  ext r' a
  simp

/-- Extending an `R`-algebra map `f : A →ₐ[R] B` along `R'` via `Algebra.TensorProduct.map`
with `AlgHom.id S R'` agrees as a function with `f.toLinearMap.baseChange R'`. -/
theorem _root_.AlgHom.coe_tensorProduct_map_id {R S R' A B : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring R'] [Algebra R R']
    [Algebra S R'] [IsScalarTower R S R'] [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] (f : A →ₐ[R] B) :
    ⇑(Algebra.TensorProduct.map (AlgHom.id S R') f) = ⇑(f.toLinearMap.baseChange R') := by
  simpa only [AlgHom.coe_toLinearMap, LinearMap.coe_restrictScalars] using
    congrArg DFunLike.coe (f.toLinearMap_tensorProduct_map_id (S := S) (R' := R'))

/-- The scalar extension of a subalgebra inclusion acts as the tensor of the underlying
submodule inclusion. -/
theorem _root_.Subalgebra.coe_lTensor_val_eq_lTensor_subtype {R A S R' : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [CommSemiring S] [Algebra R S]
    [Semiring R'] [Algebra R R'] [Algebra S R'] [IsScalarTower R S R']
    (P : Subalgebra R A) :
    ⇑(Algebra.TensorProduct.lTensor (S := S) R' P.val) = ⇑(P.toSubmodule.subtype.lTensor R') := by
  rw [AlgHom.coe_tensorProduct_map_id, LinearMap.baseChange_eq_lTensor,
    Subalgebra.toSubmodule_subtype, AlgHom.toLinearMap_eq_coe]

namespace Algebra.TensorProduct

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- **Base change distributes over the tensor product**: extending `A ⊗[K] B` to `L` is the same as
extending each factor and tensoring over `L`.

Neither factor has to be commutative, central, or simple. The underlying linear equivalence is
`TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
def baseChangeTensorAlgEquiv :
    L ⊗[K] (A ⊗[K] B) ≃ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange K L A B)
    (fun l₁ l₂ z₁ z₂ => by
      induction z₁ using TensorProduct.inductionOn with
      | add x y hx hy => simp [TensorProduct.tmul_add, add_mul, hx, hy]
      | tmul a₁ b₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | add x y hx hy => simp [TensorProduct.tmul_add, mul_add, hx, hy]
        | tmul a₂ b₂ => simp [Algebra.TensorProduct.tmul_mul_tmul])
    (by simp [Algebra.TensorProduct.one_def])

/-- Base change distribution sends pure tensors to pure tensors. -/
@[simp]
theorem baseChangeTensorAlgEquiv_tmul (l : L) (a : A) (b : B) :
    baseChangeTensorAlgEquiv K L A B (l ⊗ₜ[K] (a ⊗ₜ[K] b)) = (l ⊗ₜ[K] a) ⊗ₜ[L] (1 ⊗ₜ[K] b) :=
  (Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply _ _ _ _).trans
    (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange_tmul ..)

/-- The inverse base change distribution sends pure tensors to pure tensors. -/
@[simp]
theorem baseChangeTensorAlgEquiv_symm_tmul (l₁ l₂ : L) (a : A) (b : B) :
    (baseChangeTensorAlgEquiv K L A B).symm ((l₁ ⊗ₜ[K] a) ⊗ₜ[L] (l₂ ⊗ₜ[K] b)) =
      (l₁ * l₂) ⊗ₜ[K] (a ⊗ₜ[K] b) := by
  refine (baseChangeTensorAlgEquiv K L A B).symm_apply_eq.mpr <|
    Eq.trans ?_ (Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply _ _ _ _).symm
  exact (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange K L A B).symm_apply_eq.mp
    (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul ..)

/-- The linear equivalence underlying tensor-product base change is Mathlib's distribution
of scalar extension over a tensor product. -/
@[simp]
theorem baseChangeTensorAlgEquiv_toLinearEquiv :
    (baseChangeTensorAlgEquiv K L A B).toLinearEquiv =
      _root_.TensorProduct.AlgebraTensorModule.distribBaseChange K L A B := (rfl)

/-- Distributing base change over `⊗` carries the first-factor inclusion of the base-changed
factors to the base change of the first-factor inclusion. -/
theorem baseChangeTensorAlgEquiv_symm_comp_includeLeft :
    (baseChangeTensorAlgEquiv K L A B).symm.toAlgHom.comp
        (Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := L ⊗[K] A) (B := L ⊗[K] B)) =
      Algebra.TensorProduct.map (AlgHom.id L L) Algebra.TensorProduct.includeLeft := by
  refine Algebra.TensorProduct.ext' fun l a ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.one_def]
  simp

/-- Distributing base change over `⊗` carries the second-factor inclusion of the base-changed
factors to the base change of the second-factor inclusion. -/
theorem baseChangeTensorAlgEquiv_symm_comp_includeRight :
    (baseChangeTensorAlgEquiv K L A B).symm.toAlgHom.comp
        (Algebra.TensorProduct.includeRight (R := L) (A := L ⊗[K] A) (B := L ⊗[K] B)) =
      Algebra.TensorProduct.map (AlgHom.id L L) Algebra.TensorProduct.includeRight := by
  refine Algebra.TensorProduct.ext' fun l b ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.one_def]
  simp

/-- The inverse base change distribution sends `x ⊗ y` to the product of the images of `x` and `y`
under the base changes of the two inclusions. Here `x` and `y` need not be pure tensors. -/
theorem _root_.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul_eq_mul
    (x : L ⊗[K] A) (y : L ⊗[K] B) :
    (baseChangeTensorAlgEquiv K L A B).symm (x ⊗ₜ[L] y) =
      Algebra.TensorProduct.map (AlgHom.id L L) Algebra.TensorProduct.includeLeft x *
        Algebra.TensorProduct.map (AlgHom.id L L) Algebra.TensorProduct.includeRight y := by
  rw [← baseChangeTensorAlgEquiv_symm_comp_includeLeft,
    ← baseChangeTensorAlgEquiv_symm_comp_includeRight]
  simp [← map_mul]

/-- The distribution of scalar extension over the tensor product sends the scalar extension of
`a ↦ a ⊗ 1` to `z ↦ z ⊗ 1`. -/
theorem baseChangeTensorAlgEquiv_comp_map_includeLeft :
    (baseChangeTensorAlgEquiv K L A B).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L)
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B)) =
      Algebra.TensorProduct.includeLeft (R := L) (S := L) (A := L ⊗[K] A) (B := L ⊗[K] B) := by
  refine AlgHom.ext fun z ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_tensorProduct_map_id,
    Algebra.TensorProduct.toLinearMap_includeLeft, TensorProduct.AlgebraTensorModule.mk_eq,
    AlgEquiv.coe_toAlgHom, ← AlgEquiv.coe_toLinearEquiv,
    baseChangeTensorAlgEquiv_toLinearEquiv]
  exact TensorProduct.AlgebraTensorModule.distribBaseChange_baseChange_mk_flip (1 : B) z

end Algebra.TensorProduct

namespace Algebra

open TauCeti.Algebra.TensorProduct (baseChangeTensorAlgEquiv baseChangeTensorAlgEquiv_toLinearEquiv)

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- Tensoring two scalar extensions over the original base and multiplying their scalar
factors. This factors through the tensor product over `L`, followed by the inverse of
`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`. The algebras `A` and `B` need not be
commutative. -/
noncomputable def mulBaseChange :
    (L ⊗[K] A) ⊗[K] (L ⊗[K] B) →ₐ[L] L ⊗[K] (A ⊗[K] B) :=
  (baseChangeTensorAlgEquiv K L A B).symm.toAlgHom.comp
    (Algebra.TensorProduct.mapOfCompatibleSMul L K L _ _)

/-- Multiplying the scalar factors of a pure tensor. -/
@[simp]
theorem mulBaseChange_tmul (l₁ l₂ : L) (a : A) (b : B) :
    mulBaseChange K L A B ((l₁ ⊗ₜ a) ⊗ₜ (l₂ ⊗ₜ b)) = (l₁ * l₂) ⊗ₜ (a ⊗ₜ b) := by
  simp [mulBaseChange]

variable {K L A B} in
/-- Multiplying scalar factors agrees with the inverse distribution of scalar extension,
after changing the tensor-product base from `K` to `L`. -/
theorem _root_.TensorProduct.mulBaseChange_tmul_eq_distribBaseChange_symm
    (u : L ⊗[K] A) (v : L ⊗[K] B) :
    mulBaseChange K L A B (u ⊗ₜ[K] v) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange K L A B).symm (u ⊗ₜ[L] v) := by
  simp only [mulBaseChange, AlgHom.comp_apply,
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul, AlgEquiv.coe_toAlgHom,
    ← baseChangeTensorAlgEquiv_toLinearEquiv, ← AlgEquiv.toLinearEquiv_symm,
    AlgEquiv.coe_toLinearEquiv]

variable {K L A B} in
/-- Multiplying scalar factors is natural in the scalar algebra. -/
theorem _root_.AlgHom.map_comp_mulBaseChange {L' : Type*} [CommSemiring L'] [Algebra K L']
    (f : L →ₐ[K] L') :
    (Algebra.TensorProduct.map f (AlgHom.id K (A ⊗[K] B))).comp
        ((mulBaseChange K L A B).restrictScalars K) =
      ((mulBaseChange K L' A B).restrictScalars K).comp
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id K A))
          (Algebra.TensorProduct.map f (AlgHom.id K B))) := by
  ext <;> simp [Algebra.TensorProduct.one_def]

end Algebra

namespace Algebra.TensorProduct

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- Distributing scalar extension in both tensor factors commutes with interchanging the
middle two factors of a fourfold tensor product, as an equality of algebra maps. -/
theorem map_baseChangeTensorAlgEquiv_comp_tensorTensorTensorComm
    (C D : Type*) [Semiring C] [Algebra K C] [Semiring D] [Algebra K D] :
    (Algebra.TensorProduct.map
        (baseChangeTensorAlgEquiv K L A C).toAlgHom
        (baseChangeTensorAlgEquiv K L B D).toAlgHom).comp
      ((baseChangeTensorAlgEquiv K L (A ⊗[K] C) (B ⊗[K] D)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id L L)
          (Algebra.TensorProduct.tensorTensorTensorComm K K K K A B C D).toAlgHom)) =
      (Algebra.TensorProduct.tensorTensorTensorComm
        L L L L (L ⊗[K] A) (L ⊗[K] B) (L ⊗[K] C) (L ⊗[K] D)).toAlgHom.comp
        ((Algebra.TensorProduct.map
          (baseChangeTensorAlgEquiv K L A B).toAlgHom
          (baseChangeTensorAlgEquiv K L C D).toAlgHom).comp
            (baseChangeTensorAlgEquiv K L (A ⊗[K] B) (C ⊗[K] D)).toAlgHom) := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- **Base change commutes with passing to the opposite algebra.** Together with
`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` this is what makes base change respect both
the multiplication and the inversion of Brauer classes. -/
def baseChangeOpAlgEquiv : L ⊗[K] Aᵐᵒᵖ ≃ₐ[L] (L ⊗[K] A)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.toOpposite L L)
      (AlgEquiv.refl (R := K) (A₁ := Aᵐᵒᵖ))).trans (Algebra.TensorProduct.opAlgEquiv K L L A)

/-- The opposite comparison sends a pure tensor to the opposite of a pure tensor. -/
@[simp]
theorem baseChangeOpAlgEquiv_tmul (l : L) (a : Aᵐᵒᵖ) :
    baseChangeOpAlgEquiv K L A (l ⊗ₜ[K] a) = MulOpposite.op (l ⊗ₜ[K] a.unop) := by
  simp [baseChangeOpAlgEquiv]

/-- The inverse opposite comparison sends the opposite of a pure tensor to a pure tensor. -/
@[simp]
theorem baseChangeOpAlgEquiv_symm_tmul (l : L) (a : A) :
    (baseChangeOpAlgEquiv K L A).symm (MulOpposite.op (l ⊗ₜ[K] a)) =
      l ⊗ₜ[K] MulOpposite.op a :=
  (baseChangeOpAlgEquiv K L A).symm_apply_eq.mpr <| by
    rw [baseChangeOpAlgEquiv_tmul, MulOpposite.unop_op]

/-! ### Base change in stages -/

section Tower

variable (M : Type*) [CommSemiring M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- **Base change composes in stages**: for a tower `K → L → M`, extending `A` first to `L` and
then to `M` is extending it to `M` in one step, `M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A`.

The underlying linear equivalence is `TensorProduct.AlgebraTensorModule.cancelBaseChange`.
Unlike `Algebra.TensorProduct.cancelBaseChange`, this allows noncommutative `A`. -/
def baseChangeTowerAlgEquiv : M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A :=
  (AlgEquiv.ofLinearEquiv (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M A).symm
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ ↦ by simp)).symm

/-- The linear equivalence underlying the scalar-extension tower comparison is tensor
cancellation. -/
@[simp]
theorem baseChangeTowerAlgEquiv_toLinearEquiv :
    (baseChangeTowerAlgEquiv K L A M).toLinearEquiv =
      _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M A :=
  (rfl)

/-- The tower comparison moves the intermediate scalar onto the top scalar factor. -/
@[simp]
theorem baseChangeTowerAlgEquiv_tmul (m : M) (l : L) (a : A) :
    baseChangeTowerAlgEquiv K L A M (m ⊗ₜ[L] (l ⊗ₜ[K] a)) = (l • m) ⊗ₜ[K] a :=
  _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul K L M m a l

/-- The inverse tower comparison inserts the unit of the intermediate scalar algebra. -/
@[simp]
theorem baseChangeTowerAlgEquiv_symm_tmul (m : M) (a : A) :
    (baseChangeTowerAlgEquiv K L A M).symm (m ⊗ₜ[K] a) = m ⊗ₜ[L] (1 ⊗ₜ[K] a) :=
  (baseChangeTowerAlgEquiv K L A M).symm_apply_eq.mpr <| by
    rw [baseChangeTowerAlgEquiv_tmul, one_smul]

/-- `M ⊗[K] A` is the base change of `L ⊗[K] A` along `L → M`: the inverse tower comparison sends
the image of `x ∈ L ⊗[K] A` under the scalar map `L → M` to `1 ⊗ x`. -/
theorem _root_.Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor (x : L ⊗[K] A) :
    (baseChangeTowerAlgEquiv K L A M).symm
        (Algebra.TensorProduct.rTensor A (IsScalarTower.toAlgHom K L M) x) =
      (1 : M) ⊗ₜ[L] x := by
  induction x with
  | tmul l a =>
    simp [Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul,
      _root_.TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, _root_.TensorProduct.tmul_add, hx, hy]

/-- Collapsing a scalar-extension tower in both tensor factors commutes with distributing
scalar extension over their tensor product, as an equality of algebra maps. -/
theorem map_baseChangeTowerAlgEquiv_comp_baseChangeTensorAlgEquiv :
    (Algebra.TensorProduct.map
        (baseChangeTowerAlgEquiv K L A M).toAlgHom
        (baseChangeTowerAlgEquiv K L B M).toAlgHom).comp
      ((baseChangeTensorAlgEquiv L M (L ⊗[K] A) (L ⊗[K] B)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id M M)
          (baseChangeTensorAlgEquiv K L A B).toAlgHom)) =
      (baseChangeTensorAlgEquiv K M A B).toAlgHom.comp
        (baseChangeTowerAlgEquiv K L (A ⊗[K] B) M).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

end Tower

section RightTower

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (K L A M : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [CommSemiring M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- Successive scalar extension, with tensor factors in coordinate-ring order, agrees with direct
scalar extension as an `M`-algebra, also for noncommutative `A`. Both `M`-algebra structures act
through the right tensor factor. Mathlib's `Algebra.TensorProduct.commRight` transports the
left-factor tower comparison to this order. -/
def baseChangeTowerRightAlgEquiv :
    ((L ⊗[K] A) ⊗[L] M) ≃ₐ[M] (A ⊗[K] M) :=
  (Algebra.TensorProduct.commRight L M (L ⊗[K] A)).symm.trans
    ((baseChangeTowerAlgEquiv K L A M).trans (Algebra.TensorProduct.commRight K M A))

/-- The coordinate-ring-order tower comparison sends nested pure tensors to pure tensors. -/
@[simp]
theorem baseChangeTowerRightAlgEquiv_tmul_tmul (l : L) (a : A) (m : M) :
    baseChangeTowerRightAlgEquiv K L A M ((l ⊗ₜ[K] a) ⊗ₜ[L] m) = a ⊗ₜ[K] (l • m) := by
  simp [baseChangeTowerRightAlgEquiv]

/-- The inverse coordinate-ring-order tower comparison sends pure tensors to nested pure
tensors. -/
@[simp]
theorem baseChangeTowerRightAlgEquiv_symm_tmul (a : A) (m : M) :
    (baseChangeTowerRightAlgEquiv K L A M).symm (a ⊗ₜ[K] m) =
      (1 ⊗ₜ[K] a) ⊗ₜ[L] m := by
  simp [baseChangeTowerRightAlgEquiv]

end RightTower

end Algebra.TensorProduct

namespace ScalarAut

section Module

-- The action of a scalar automorphism on `L ⊗[K] A` is the left-factor action, which is already
-- available as soon as `A` is a `K`-module. `instMulSemiringAction` below records that it is a
-- `MulSemiringAction` when `A` carries an algebra structure; it does not introduce the action.
variable {K L A : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
  [AddCommMonoid A] [Module K A]

/-- Scalar multiplication on a pure tensor acts through the first factor. -/
@[simp]
theorem smul_tmul (σ : L ≃ₐ[K] L) (a : L) (x : A) :
    σ • (a ⊗ₜ[K] x) = σ a ⊗ₜ[K] x := by
  rw [TensorProduct.smul_tmul', AlgEquiv.smul_def]

/-- The scalar-factor action is additive. This is `smul_add` stated with the tensor product's own
`SMul` instance: since Mathlib c3e54abe, `simp` and `rw` no longer unify that instance with the one
`smul_add` produces through `DistribSMul`. -/
theorem smul_add_tensor (σ : L ≃ₐ[K] L) (x y : L ⊗[K] A) : σ • (x + y) = σ • x + σ • y :=
  smul_add σ x y

/-- The scalar-factor action of a product is the composite of the actions. This is `mul_smul` for
the `SMul` instance of the tensor product, as in `smul_add_tensor`. -/
theorem mul_smul_tensor (σ τ : L ≃ₐ[K] L) (x : L ⊗[K] A) : (σ * τ) • x = σ • τ • x :=
  mul_smul σ τ x

/-- The scalar-factor action of `σ⁻¹` is a right inverse of the action of `σ`. This is
`smul_inv_smul` for the `SMul` instance of the tensor product, as in `smul_add_tensor`. -/
@[simp]
theorem smul_inv_smul_tensor (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) : σ • σ⁻¹ • x = x :=
  smul_inv_smul σ x

/-- The scalar-factor action of `σ⁻¹` is a left inverse of the action of `σ`. This is
`inv_smul_smul` for the `SMul` instance of the tensor product, as in `smul_add_tensor`. -/
@[simp]
theorem inv_smul_smul_tensor (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) : σ⁻¹ • σ • x = x :=
  inv_smul_smul σ x

/-- The scalar-factor action of `σ` is `TensorProduct.map σ id`, the form in which Galois
equivariance of maps between scalar extensions is stated. -/
theorem tensorProductMap_eq_smul (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    TensorProduct.map σ.toLinearMap LinearMap.id x = σ • x := by
  have h : σ.toLinearMap = DistribSMul.toLinearMap K L σ := by
    ext l
    rw [AlgEquiv.toLinearMap_apply, DistribSMul.toLinearMap_apply, AlgEquiv.smul_def]
  rw [h, TauCeti.tensorProductMap_toLinearMap_eq_smul]

/-- The scalar-factor action of `σ` is the base change of `σ` as an algebra homomorphism. -/
theorem rTensor_toLinearMap_eq_smul (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    (σ : L →ₐ[K] L).toLinearMap.rTensor A x = σ • x := by
  rw [AlgEquiv.toAlgHom_toLinearMap, LinearMap.rTensor_def, tensorProductMap_eq_smul]

/-- The scalar action as a semilinear map over `L`. -/
noncomputable def semilinearMap (σ : L ≃ₐ[K] L) :
    L ⊗[K] A →ₛₗ[σ.toRingHom] L ⊗[K] A :=
  (LinearMap.id : A →ₗ[K] A).baseChangeₛₗ (τ := σ.toRingHom) fun r ↦ by simp

/-- The semilinear scalar map agrees pointwise with the scalar action. -/
@[simp]
theorem semilinearMap_apply (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    semilinearMap (A := A) σ x = σ • x := by
  rw [semilinearMap, LinearMap.coe_baseChangeₛₗ σ.toLinearMap fun _ ↦ rfl, tensorProductMap_eq_smul]

section SemilinearEquiv

-- `LinearEquiv.baseChangeₛₗ` needs the inverse pair of the scalar automorphism. Mathlib does not
-- register this pair globally.
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The scalar action as a semilinear equivalence over `L`: the scalar extension of the identity of
`A` along `σ`. -/
noncomputable def semilinearEquiv (σ : L ≃ₐ[K] L) :
    L ⊗[K] A ≃ₛₗ[(σ.toRingEquiv : L →+* L)] L ⊗[K] A :=
  (LinearEquiv.refl K A).baseChangeₛₗ (τ := (σ.toRingEquiv : L →+* L)) fun r ↦ by simp

/-- The semilinear map underlying the semilinear scalar equivalence is the semilinear scalar
map. -/
@[simp]
theorem semilinearEquiv_toLinearMap (σ : L ≃ₐ[K] L) :
    (semilinearEquiv (A := A) σ).toLinearMap = semilinearMap σ := by
  rw [semilinearEquiv, LinearEquiv.coe_baseChangeₛₗ, LinearEquiv.refl_toLinearMap]
  rfl

/-- The semilinear scalar equivalence agrees pointwise with the scalar action. -/
@[simp]
theorem semilinearEquiv_apply (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    semilinearEquiv (A := A) σ x = σ • x := by
  rw [← LinearEquiv.coe_toLinearMap, semilinearEquiv_toLinearMap]
  exact semilinearMap_apply σ x

/-- The inverse of the semilinear scalar equivalence is the scalar action of the inverse
automorphism. -/
@[simp]
theorem semilinearEquiv_symm_apply (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    (semilinearEquiv (A := A) σ).symm x = σ⁻¹ • x := by
  rw [LinearEquiv.symm_apply_eq, semilinearEquiv_apply]
  exact (smul_inv_smul σ x).symm

end SemilinearEquiv

/-- The scalar-factor action is semilinear for the corresponding automorphism of `L`. -/
theorem smul_smulₛₗ (σ : L ≃ₐ[K] L) (a : L) (x : L ⊗[K] A) :
    σ • (a • x) = σ a • σ • x := by
  simpa only [semilinearMap_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv] using
    (semilinearMap (A := A) σ).map_smulₛₗ a x

/-- An `L`-linear map `F` out of `L ⊗[K] A` carries the scalar-factor action of `σ` to a
`σ`-semilinear map `g`, as soon as `g` fixes the images `F (1 ⊗ a)`. -/
theorem map_smul_eq_of_forall_one_tmul {M : Type*} [AddCommMonoid M] [Module L M]
    (σ : L ≃ₐ[K] L) (F : L ⊗[K] A →ₗ[L] M) (g : M →ₛₗ[σ.toRingHom] M)
    (hF : ∀ a : A, g (F (1 ⊗ₜ a)) = F (1 ⊗ₜ a)) (x : L ⊗[K] A) :
    F (σ • x) = g (F x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add_tensor, map_add, map_add, map_add, hx, hy]
  | tmul c a =>
    rw [smul_tmul, TensorProduct.tmul_eq_smul_one_tmul, TensorProduct.tmul_eq_smul_one_tmul c,
      map_smul, map_smul, map_smulₛₗ, hF, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]

end Module

variable {K L A : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
  [Semiring A] [Algebra K A]

-- Exposed so that `instMulSemiringAction` stays definitionally the left-factor action of Mathlib
-- (`smul_tmul`, `smul_def`) in importing modules.
/-- Scalar automorphisms act on a scalar extension by `K`-algebra automorphisms through the scalar
factor, `σ ↦ σ ⊗ id`. -/
@[expose] noncomputable def toAlgAut : (L ≃ₐ[K] L) →* (L ⊗[K] A ≃ₐ[K] L ⊗[K] A) where
  toFun σ := Algebra.TensorProduct.congr σ .refl
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' _ _ := AlgEquiv.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

/-- The algebra automorphism attached to a scalar automorphism, on a pure tensor. -/
@[simp]
theorem toAlgAut_tmul (σ : L ≃ₐ[K] L) (a : L) (x : A) :
    toAlgAut (A := A) σ (a ⊗ₜ[K] x) = σ a ⊗ₜ[K] x :=
  (rfl)

/-- The algebra automorphism attached to a scalar automorphism `σ` is the tensor product of the
linear maps `σ` and `id`. -/
theorem toAlgAut_apply (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    toAlgAut (A := A) σ x = TensorProduct.map σ.toLinearMap LinearMap.id x :=
  (rfl)

/-- Scalar automorphisms act on a scalar extension through the scalar factor. -/
noncomputable instance instMulSemiringAction :
    MulSemiringAction (L ≃ₐ[K] L) (L ⊗[K] A) :=
  MulSemiringAction.compHom _ (toAlgAut (A := A))

/-- Scalar multiplication on a base change is the tensor-product congruence. -/
theorem smul_def (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    σ • x = Algebra.TensorProduct.congr σ (.refl : A ≃ₐ[K] A) x :=
  rfl

/-- The algebra map `σ ⊗ id` of a scalar extension is the scalar-factor action of `σ`. -/
theorem algebraTensorProductMap_eq_smul (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K A) x = σ • x := by
  rw [smul_def, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom]

/-- Scalar extension of an algebra morphism commutes with the scalar-factor action. -/
@[simp]
theorem baseChangeMap_smul {B : Type*} [Semiring B] [Algebra K B] (f : A →ₐ[K] B)
    (σ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    Algebra.TensorProduct.map (AlgHom.id K L) f (σ • x) =
      σ • Algebra.TensorProduct.map (AlgHom.id K L) f x := by
  simp only [smul_def, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
    ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]

end ScalarAut

namespace Algebra.TensorProduct

section SemilinearAction

variable (A B D Γ : Type*) [CommSemiring A] [Semiring D] [Algebra A D]
  [Group Γ]

/-- The canonical semilinear action of `Γ` on `B ⊗[A] D` through the left tensor factor
(`γ • (b ⊗ₜ d) = (γ • b) ⊗ₜ d`). -/
noncomputable def baseChangeSemilinearAction [Semiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] : Γ →* RingAut (B ⊗[A] D) :=
  (MulSemiringAction.toRingAut (B ≃ₐ[A] B) (B ⊗[A] D)).comp (MulSemiringAction.toAlgAut Γ A B)

/-- `baseChangeSemilinearAction` acts on pure tensors via the left tensor factor. -/
@[simp]
theorem baseChangeSemilinearAction_tmul [Semiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] (γ : Γ) (b : B) (d : D) :
    baseChangeSemilinearAction A B D Γ γ (b ⊗ₜ[A] d) = (γ • b) ⊗ₜ[A] d :=
  (rfl)

/-- `baseChangeSemilinearAction` is semilinear with respect to `MulSemiringAction.toAlgAut Γ A B`.
-/
theorem baseChangeSemilinearAction_algebraMap [CommSemiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] (γ : Γ) (b : B) :
    baseChangeSemilinearAction A B D Γ γ (algebraMap B (B ⊗[A] D) b) =
      algebraMap B (B ⊗[A] D) (MulSemiringAction.toAlgAut Γ A B γ b) := by
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- `baseChangeSemilinearAction` agrees pointwise with Mathlib's left-factor `Γ`-action
`TensorProduct.leftHasSMul`. It lives in Mathlib's root `TensorProduct` namespace, since it is
stated about an element of the Mathlib type `B ⊗[A] D`. -/
theorem _root_.TensorProduct.baseChangeSemilinearAction_eq_smul [Semiring B] [Algebra A B]
    [MulSemiringAction Γ B] [SMulCommClass Γ A B] [SMulCommClass A Γ B]
    (γ : Γ) (z : B ⊗[A] D) :
    baseChangeSemilinearAction A B D Γ γ z = γ • z := by
  induction z using TensorProduct.inductionOn with
  | tmul b d => rw [baseChangeSemilinearAction_tmul, TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy, smul_add]

end SemilinearAction

end Algebra.TensorProduct

end TauCeti

/-! ### Base change of anti-automorphisms

An anti-isomorphism `e : A ≃ₐ[F] A'ᵐᵒᵖ` extends to `r ⊗ a ↦ r ⊗ e a`; this is the base change of
`e` followed by `TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv`, which is the case
`e = AlgEquiv.refl`. The API is stated in Mathlib's root `AlgEquiv` namespace. -/

namespace AlgEquiv

open MulOpposite
open scoped TensorProduct

section General

variable {F A A' : Type*} [CommSemiring F] [Semiring A] [Algebra F A] [Semiring A'] [Algebra F A']
  (e : A ≃ₐ[F] A'ᵐᵒᵖ) (R : Type*) [CommSemiring R] [Algebra F R]

/-- The **base change of an anti-isomorphism** `e : A ≃ₐ[F] A'ᵐᵒᵖ` of `F`-algebras along a
commutative `F`-algebra `R`: the anti-isomorphism `r ⊗ a ↦ r ⊗ e a` from `R ⊗[F] A` to
`R ⊗[F] A'`. For `A' = A` this is the base change of an anti-automorphism of `A`. -/
noncomputable def baseChangeOp : R ⊗[F] A ≃ₐ[R] (R ⊗[F] A')ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv F R A')

/-- The base change of an anti-isomorphism on pure tensors: `(r ⊗ a)* = r ⊗ a*`. -/
@[simp]
theorem baseChangeOp_tmul (r : R) (a : A) :
    e.baseChangeOp R (r ⊗ₜ a) = MulOpposite.op (r ⊗ₜ (e a).unop) := by
  simp [baseChangeOp]

/-- The inverse of the base change of an anti-isomorphism on pure tensors. -/
@[simp]
theorem baseChangeOp_symm_tmul (r : R) (a : A') :
    (e.baseChangeOp R).symm (MulOpposite.op (r ⊗ₜ a)) = r ⊗ₜ e.symm (MulOpposite.op a) := by
  rw [AlgEquiv.symm_apply_eq, baseChangeOp_tmul, apply_symm_apply, unop_op]

end General

variable {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A] {e : A ≃ₐ[F] Aᵐᵒᵖ}
  (R : Type*) [CommSemiring R] [Algebra F R]

/-- The base change of an involutive anti-automorphism is involutive: `t** = t`. -/
theorem baseChangeOp_unop_baseChangeOp (he : ∀ a, e (e a).unop = MulOpposite.op a)
    (t : R ⊗[F] A) :
    e.baseChangeOp R (e.baseChangeOp R t).unop = MulOpposite.op t := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, unop_add, ht, ht', op_add]
  | tmul r a => simp [he]

/-- The inverse of the base change of an involutive anti-automorphism, read in the opposite
algebra, is the base change itself. -/
theorem baseChangeOp_symm_apply (he : ∀ a, e (e a).unop = MulOpposite.op a)
    (t : (R ⊗[F] A)ᵐᵒᵖ) :
    (e.baseChangeOp R).symm t = (e.baseChangeOp R t.unop).unop := by
  rw [AlgEquiv.symm_apply_eq, baseChangeOp_unop_baseChangeOp R he, op_unop]

end AlgEquiv

namespace AlgHom

open scoped TensorProduct
open TauCeti.ScalarAut

variable {k K A B : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

/-- Conjugate a morphism between scalar extensions by a scalar automorphism. -/
noncomputable def scalarConj (f : K ⊗[k] A →ₐ[K] K ⊗[k] B)
    (σ : K ≃ₐ[k] K) : K ⊗[k] A →ₐ[K] K ⊗[k] B :=
  AlgHom.liftEquiv k K A _ <|
    (toAlgAut σ).toAlgHom.comp ((AlgHom.liftEquiv k K A _).symm f)

/-- On a pure tensor, scalar conjugation transports the value on the original algebra. -/
@[simp]
theorem scalarConj_tmul (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K)
    (s : K) (a : A) :
    f.scalarConj σ (s ⊗ₜ a) = s • σ • f (1 ⊗ₜ a) := by
  simp only [scalarConj, AlgHom.liftEquiv_tmul, AlgHom.comp_apply,
    AlgHom.liftEquiv_symm_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg (s • ·) (smul_def σ (f (1 ⊗ₜ a))).symm

/-- Scalar conjugation applies the inverse automorphism on the input and the automorphism
on the output. -/
theorem scalarConj_apply (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K)
    (x : K ⊗[k] A) :
    f.scalarConj σ x = σ • f (σ⁻¹ • x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [scalarConj_tmul, smul_tmul,
      TensorProduct.tmul_eq_smul_one_tmul (σ⁻¹ s) a, map_smul, smul_smulₛₗ]
    simp
  | add x y hx hy =>
    simp only [map_add, smul_add_tensor, hx, hy]

/-- The identity scalar automorphism fixes each morphism. -/
@[simp]
theorem scalarConj_one (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) : f.scalarConj 1 = f := by
  apply AlgHom.ext
  intro x
  rw [scalarConj_apply, inv_one]
  exact (one_smul (K ≃ₐ[k] K) _).trans (congrArg f (one_smul (K ≃ₐ[k] K) x))

/-- The product of scalar automorphisms acts by successive scalar conjugation. -/
theorem scalarConj_mul (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (σ τ : K ≃ₐ[k] K) :
    f.scalarConj (σ * τ) = (f.scalarConj τ).scalarConj σ := by
  apply AlgHom.ext
  intro x
  simp only [scalarConj_apply, mul_inv_rev]
  exact (mul_smul σ τ _).trans (congrArg (fun y ↦ σ • τ • f y) (mul_smul τ⁻¹ σ⁻¹ x))

/-- Scalar conjugation commutes with composition of morphisms. -/
theorem scalarConj_comp {C : Type*} [Semiring C] [Algebra k C]
    (g : K ⊗[k] B →ₐ[K] K ⊗[k] C) (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) :
    (g.comp f).scalarConj σ = (g.scalarConj σ).comp (f.scalarConj σ) := by
  apply AlgHom.ext
  intro x
  simp only [scalarConj_apply, comp_apply]
  exact congrArg (fun y ↦ σ • g y) (inv_smul_smul σ (f (σ⁻¹ • x))).symm

end AlgHom

/-! The right-factor action lives in Mathlib's root `Algebra.TensorProduct` namespace, since its
API is stated about the Mathlib type `A ⊗[K] L`. -/

open scoped TensorProduct

namespace Algebra.TensorProduct

section Comm

attribute [local instance] SMulCommClass.symm

/-- Let a monoid act on the algebra `L` by `R`-linear maps. Exchanging the factors of `L ⊗[R] A`
turns the action of `g` on the left factor into the map that `g` induces on the right factor. -/
theorem comm_smul_eq_map {R G L A : Type*} [CommSemiring R] [Semiring L] [Algebra R L] [Semiring A]
    [Algebra R A] [Monoid G] [DistribMulAction G L] [SMulCommClass G R L] (g : G) (x : L ⊗[R] A) :
    Algebra.TensorProduct.comm R L A (g • x) =
      _root_.TensorProduct.map LinearMap.id (DistribSMul.toLinearMap R L g)
        (Algebra.TensorProduct.comm R L A x) := by
  rw [← TauCeti.tensorProductMap_toLinearMap_eq_smul, ← AlgEquiv.coe_toLinearEquiv,
    Algebra.TensorProduct.comm_toLinearEquiv, _root_.TensorProduct.map_comm]

end Comm

variable {K : Type*} [CommSemiring K] (A L G : Type*) [CommSemiring A] [Algebra K A] [Semiring L]
  [Algebra K L] [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- A monoid acting on `L` by `K`-algebra endomorphisms acts on `A ⊗[K] L` through the right
factor, by `A`-algebra endomorphisms: `g • (a ⊗ x) = a ⊗ (g • x)`.

This is not a global instance: when `G` also acts on `A`, Mathlib's action through the left factor
would make the action of `G` on `A ⊗[K] L` ambiguous. -/
noncomputable abbrev rightMulSemiringAction : MulSemiringAction G (A ⊗[K] L) where
  smul g := map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g)
  one_smul := DFunLike.congr_fun (f := map (AlgHom.id A A)
    (MulSemiringAction.toAlgHom K L (1 : G))) (g := AlgHom.id A _)
    (ext' fun _ _ ↦ by simp)
  mul_smul g h := DFunLike.congr_fun (f := map (AlgHom.id A A)
    (MulSemiringAction.toAlgHom K L (g * h)))
    (g := (map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g)).comp
      (map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L h)))
    (ext' fun _ _ ↦ by simp [mul_smul])
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

attribute [local instance] rightMulSemiringAction

variable {A L G}

/-- The right-factor action of `g` is the `A`-algebra map `id ⊗ g`. -/
theorem rightMulSemiringAction_smul_def (g : G) (z : A ⊗[K] L) :
    g • z = map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g) z :=
  rfl

/-- The right-factor action on a pure tensor. -/
@[simp]
theorem rightMulSemiringAction_smul_tmul (g : G) (a : A) (x : L) :
    g • (a ⊗ₜ[K] x) = a ⊗ₜ (g • x) :=
  rfl

/-- The right-factor action is by `A`-linear maps. -/
instance rightMulSemiringAction_smulCommClass : SMulCommClass G A (A ⊗[K] L) where
  smul_comm g a z := by
    simp only [rightMulSemiringAction_smul_def, map_smul]

end Algebra.TensorProduct

namespace TauCeti.Algebra.TensorProduct

section AutHom

variable {K : Type*} [CommSemiring K] (A L : Type*) [CommSemiring A] [Algebra K A] [Semiring L]
  [Algebra K L]

attribute [local instance] _root_.Algebra.TensorProduct.rightMulSemiringAction

/-- The base change `σ ↦ id ⊗ σ` of automorphisms of `L` along a commutative `K`-algebra `A`,
as a homomorphism into the `A`-algebra automorphisms of `A ⊗[K] L`: Mathlib's
`MulSemiringAction.toAlgAut` of the right-factor action
`Algebra.TensorProduct.rightMulSemiringAction`. This is the analogue for automorphism groups of
Mathlib's `Module.End.baseChangeHom`. -/
noncomputable def baseChangeAutHom : (L ≃ₐ[K] L) →* (A ⊗[K] L ≃ₐ[A] A ⊗[K] L) :=
  MulSemiringAction.toAlgAut (L ≃ₐ[K] L) A (A ⊗[K] L)

variable {A L}

/-- The base change of an automorphism on a pure tensor. -/
@[simp]
theorem baseChangeAutHom_tmul (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    baseChangeAutHom A L σ (a ⊗ₜ x) = a ⊗ₜ σ x :=
  (rfl)

/-- For the `K`-algebra automorphisms of `L` acting on `L`, the right-factor action is
`baseChangeAutHom`. -/
theorem _root_.Algebra.TensorProduct.rightMulSemiringAction_smul_eq_baseChangeAutHom
    (σ : L ≃ₐ[K] L) (z : A ⊗[K] L) : σ • z = baseChangeAutHom A L σ z :=
  (rfl)

/-- The right inclusion intertwines an automorphism and its base change. -/
theorem _root_.AlgEquiv.includeRightRingHom_comp_eq_baseChangeAutHom_comp
    (σ : L ≃ₐ[K] L) (A : Type*) [CommSemiring A] [Algebra K A] :
    (Algebra.TensorProduct.includeRightRingHom (R := K) (A := A) (B := L)).comp
      σ.toRingEquiv.toRingHom =
      (baseChangeAutHom A L σ).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRightRingHom (R := K) (A := A) (B := L)) := by
  ext x
  simp only [RingHom.comp_apply, Algebra.TensorProduct.includeRightRingHom_apply,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, baseChangeAutHom_tmul]

/-- Tensoring an algebra map on the left factor intertwines the base-changed automorphisms. -/
theorem _root_.AlgEquiv.rTensor_toRingHom_comp_baseChangeAutHom (σ : L ≃ₐ[K] L)
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) :
    (Algebra.TensorProduct.rTensor L f).toRingHom.comp
        (baseChangeAutHom R L σ).toRingEquiv.toRingHom =
      (baseChangeAutHom S L σ).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.rTensor L f).toRingHom := by
  apply Algebra.TensorProduct.ringHom_ext <;>
    ext x <;>
    simp [RingHom.comp_apply, Algebra.TensorProduct.rTensor,
      Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
      baseChangeAutHom_tmul]

end AutHom

end TauCeti.Algebra.TensorProduct
