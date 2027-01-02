/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.TensorProduct.Ideal

import TauCeti.Algebra.Algebra.Bilinear

/-!
# Modules over tensor-product algebras

A module over `A ⊗[k] B` has commuting actions of `A` and `B`, obtained by restricting
along `Algebra.TensorProduct.includeLeft` and `Algebra.TensorProduct.includeRight`.
These actions are explicit definitions, since an existing action of a factor may be different.
For `B = Aᵐᵒᵖ`, they are the left and right actions of an ordinary bimodule.
The factor-action identities are explicit rewrite rules: their tensor-product parameters are
carried by the chosen scalar instance, so global simp would try to infer hidden factors for
unrelated scalar actions.

The factor actions agree with the ground-ring action. This supplies the restriction needed for
balanced tensor products of enveloping-algebra modules; it uses Mathlib's scalar restriction
without a new bimodule type.

A ground-linear map equivariant for the two factor inclusions is linear over the whole
tensor-product algebra. `linearMapOfFactors` packages this criterion, so constructions
with commuting outer actions can reuse the same extension of linearity.
Conversely, a map that is linear for Mathlib's action `(a ⊗ b) • m = a • b • m` commutes with the
given actions of `A` and `B` (`LinearMap.map_smul_left_of_tensorProductAlgebraModule`,
`LinearMap.map_smul_right_of_tensorProductAlgebraModule`).

If an `R`-algebra `C`, not necessarily commutative, is an algebra over two commutative `R`-algebras
`A` and `B`, then it is an algebra over `A ⊗[R] B` (`algebraOfIsScalarTower`).

`BialgebraModule.tensorPairAction` assembles the actions of `A` on `M` and of `B` on `N` into an
action of `A ⊗[R] B` on `M ⊗[R] N`, using Mathlib's `Algebra.lsmul`, `Algebra.TensorProduct.map`,
and `Module.endTensorEndAlgHom`. This construction requires only algebras, without a coproduct. A
pure tensor acts as the tensor product of the two actions
(`TauCeti.BialgebraModule.tensorPairAction_tmul_eq_map`), the action is compatible with the flips
(`TauCeti.BialgebraModule.comm_tensorPairAction`) and with semilinear maps of modules along
semilinear maps of the acting algebras (`TauCeti.BialgebraModule.map_tensorPairAction`), and it can
be computed after a change of algebras (`TauCeti.BialgebraModule.tensorPairAction_map`). On the
regular modules `A` and `B` it is left multiplication in `A ⊗[R] B`
(`TauCeti.BialgebraModule.tensorPairAction_eq_mulLeft`).

When `A` and `B` act through all `R`-linear endomorphisms of finite projective modules `M` and `N`,
so does `A ⊗[R] B` on `M ⊗[R] N` (`TauCeti.BialgebraModule.tensorPairAction_surjective`). Over a
commutative ring, the kernel is the sum of the tensor ideals of the factor-action kernels
(`TauCeti.BialgebraModule.ker_tensorPairAction`).
The actions of the legs `u₁₃ v₁₂` and `u₁₃ v₂₃` of `u v : A ⊗[R] A` on threefold tensor
products are compared with pair actions after a flip
(`TauCeti.BialgebraModule.assoc_comm_map_mul_map`,
`TauCeti.BialgebraModule.assoc_symm_comm_map_mul_map`); these are the native forms of the hexagon
identities of an R-matrix.

Conversely to the factor actions above, commuting actions of a commutative ring `R` and a ring
`A` on `M` give an action of `R ⊗[ℤ] A` on `M` by `R`-linear endomorphisms:
`TauCeti.tensorToModuleEnd R A M`, extending Mathlib's `Module.toModuleEnd`.
It is compatible with tensoring by an `R`-module `N`, `M ↦ M ⊗[R] N`
(`TauCeti.tensorToModuleEnd_rTensor`).
-/

public section

open scoped TensorProduct
open _root_.Algebra.TensorProduct

namespace TauCeti

open _root_.Module

/-- The tensor-product endomorphism action has the same underlying linear map as the
Hom–tensor map. -/
theorem endTensorEndAlgHom_toLinearMap
    {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] :
    (endTensorEndAlgHom (R := R) (S := R) (A := R)
      (M := M) (N := N)).toLinearMap = TensorProduct.homTensorHomMap (.id R) M N M N := by
  ext f g m n
  simp [endTensorEndAlgHom_apply]

/-- The tensor product of endomorphism algebras acts faithfully on the tensor product of
finite projective modules. -/
theorem endTensorEndAlgHom_injective
    {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module.Projective R M] [Module.Finite R M]
    [Module.Projective R N] [Module.Finite R N] :
    Function.Injective (endTensorEndAlgHom (R := R) (S := R) (A := R)
      (M := M) (N := N)) := by
  rw [← AlgHom.coe_toLinearMap, endTensorEndAlgHom_toLinearMap,
    ← homTensorHomEquiv_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact (homTensorHomEquiv R M N M N).injective

end TauCeti

namespace TauCeti.Algebra.TensorProduct

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B]
  (M : Type*) [AddCommMonoid M] [Module (A ⊗[k] B) M]

/-- Restrict a tensor-product algebra module to the first factor. -/
abbrev moduleLeft : Module A M :=
  Module.compHom M (includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom

/-- Restrict a tensor-product algebra module to the second factor. -/
abbrev moduleRight : Module B M :=
  Module.compHom M (includeRight : B →ₐ[k] A ⊗[k] B).toRingHom

/-- The first-factor action is the action of `a ⊗ 1`. -/
theorem smul_moduleLeft (a : A) (m : M) :
    letI := moduleLeft (k := k) (A := A) (B := B) M
    a • m = (a ⊗ₜ[k] (1 : B)) • m := rfl

/-- The second-factor action is the action of `1 ⊗ b`. -/
theorem smul_moduleRight (b : B) (m : M) :
    letI := moduleRight (k := k) (A := A) (B := B) M
    b • m = ((1 : A) ⊗ₜ[k] b) • m := rfl

section

variable {M} {N : Type*} [AddCommMonoid N] [Module (A ⊗[k] B) N]

/-- A tensor-product-linear map commutes with the restricted first-factor action. -/
theorem _root_.LinearMap.map_smul_moduleLeft (f : M →ₗ[A ⊗[k] B] N) (a : A) (m : M) :
    letI := moduleLeft (k := k) (A := A) (B := B) M
    letI := moduleLeft (k := k) (A := A) (B := B) N
    f (a • m) = a • f m := by
  simp only [smul_moduleLeft, map_smul]

/-- A tensor-product-linear map commutes with the restricted second-factor action. -/
theorem _root_.LinearMap.map_smul_moduleRight (f : M →ₗ[A ⊗[k] B] N) (b : B) (m : M) :
    letI := moduleRight (k := k) (A := A) (B := B) M
    letI := moduleRight (k := k) (A := A) (B := B) N
    f (b • m) = b • f m := by
  simp only [smul_moduleRight, map_smul]

end

/-- Successive actions of the restricted factors give the action of their pure tensor. -/
theorem smul_moduleLeft_smul_moduleRight (a : A) (b : B) (m : M) :
    letI := moduleLeft (k := k) (A := A) (B := B) M
    letI := moduleRight (k := k) (A := A) (B := B) M
    a • (b • m) = (a ⊗ₜ[k] b) • m := by
  simp only [smul_moduleLeft, smul_moduleRight, ← mul_smul, tmul_mul_tmul, mul_one, one_mul]

/-- The restricted factor actions commute. -/
theorem moduleSMulCommClass :
    letI := moduleLeft (k := k) (A := A) (B := B) M
    letI := moduleRight (k := k) (A := A) (B := B) M
    SMulCommClass A B M := by
  let _ := moduleLeft (k := k) (A := A) (B := B) M
  let _ := moduleRight (k := k) (A := A) (B := B) M
  refine ⟨fun a b m ↦ ?_⟩
  simp only [smul_moduleLeft, smul_moduleRight, ← mul_smul, tmul_mul_tmul,
    mul_one, one_mul]

variable {M} in
/-- The actions of `a ⊗ 1` and `1 ⊗ b` commute. -/
theorem tmul_one_smul_one_tmul_smul_comm (a : A) (b : B) (m : M) :
    (a ⊗ₜ[k] (1 : B)) • ((1 : A) ⊗ₜ[k] b) • m = ((1 : A) ⊗ₜ[k] b) • (a ⊗ₜ[k] (1 : B)) • m := by
  simp only [← mul_smul, tmul_mul_tmul, mul_one, one_mul]

/-- The action `(a ⊗ b) • m = a • b • m` of `A ⊗[k] B` on a module with commuting actions of `A` and
`B` extends the action of the ground ring. -/
theorem isScalarTower_module (M : Type*) [AddCommMonoid M] [Module k M] [Module A M] [Module B M]
    [IsScalarTower k A M] [IsScalarTower k B M] [SMulCommClass A B M] :
    letI : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
    IsScalarTower k (A ⊗[k] B) M := by
  let _ : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  refine ⟨fun c e m ↦ ?_⟩
  induction e using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
      smul_assoc]
  | add e f he hf => rw [smul_add, add_smul, he, hf, add_smul, smul_add]

/-- The action `(a ⊗ op b) • x = a * x * b` of the enveloping algebra on `A` extends the action of
the ground ring. -/
theorem isScalarTower_enveloping_self :
    let := instModuleTensorProductMop (R := k) (A := A)
    IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A :=
  isScalarTower_module A

section FactorActions

variable {M N : Type*} [AddCommMonoid M] [Module k M] [Module A M] [Module B M]
  [IsScalarTower k A M] [IsScalarTower k B M] [SMulCommClass A B M] [AddCommMonoid N] [Module k N]
  [Module A N] [Module B N] [IsScalarTower k A N] [IsScalarTower k B N] [SMulCommClass A B N]

attribute [local instance] TensorProduct.Algebra.module

/-- For modules with commuting actions of `A` and `B`, a map that is linear for the action
`(a ⊗ b) • m = a • b • m` of `A ⊗[k] B` commutes with the action of `A`. -/
theorem _root_.LinearMap.map_smul_left_of_tensorProductAlgebraModule (f : M →ₗ[A ⊗[k] B] N) (a : A)
    (m : M) : f (a • m) = a • f m := by
  simpa only [TensorProduct.Algebra.smul_def, one_smul] using f.map_smul (a ⊗ₜ[k] (1 : B)) m

/-- For modules with commuting actions of `A` and `B`, a map that is linear for the action
`(a ⊗ b) • m = a • b • m` of `A ⊗[k] B` commutes with the action of `B`. -/
theorem _root_.LinearMap.map_smul_right_of_tensorProductAlgebraModule (f : M →ₗ[A ⊗[k] B] N) (b : B)
    (m : M) : f (b • m) = b • f m := by
  simpa only [TensorProduct.Algebra.smul_def, one_smul] using f.map_smul ((1 : A) ⊗ₜ[k] b) m

end FactorActions

section ScalarTower

variable [Module k M] [IsScalarTower k (A ⊗[k] B) M]

/-- Restricting to the first factor respects the ground-ring action. -/
theorem moduleLeftIsScalarTower :
    letI := moduleLeft (k := k) (A := A) (B := B) M
    IsScalarTower k A M := by
  let _ := moduleLeft (k := k) (A := A) (B := B) M
  refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
  rw [smul_moduleLeft, ← algebraMap_apply, IsScalarTower.algebraMap_smul]

/-- Restricting to the second factor respects the ground-ring action. -/
theorem moduleRightIsScalarTower :
    letI := moduleRight (k := k) (A := A) (B := B) M
    IsScalarTower k B M := by
  let _ := moduleRight (k := k) (A := A) (B := B) M
  refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
  rw [smul_moduleRight, ← algebraMap_apply', IsScalarTower.algebraMap_smul]

end ScalarTower

section LinearMaps

variable [Module k M] {N : Type*} [AddCommMonoid N]
  [Module k N] [Module (A ⊗[k] B) N]

/-- A ground-linear map equivariant for both factor inclusions is tensor-algebra linear. -/
def linearMapOfFactors (f : M →ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), f ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • f m)
    (hright : ∀ (b : B) (m : M), f (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • f m) :
    M →ₗ[A ⊗[k] B] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c m := by
    rw [RingHom.id_apply]
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      have h : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        simp only [tmul_mul_tmul, mul_one, one_mul]
      rw [h, mul_smul, hleft, hright, ← mul_smul]
    | add c d hc hd => simp only [add_smul, map_add, hc, hd]

/-- Extending linearity preserves the underlying function. -/
@[simp]
theorem linearMapOfFactors_apply (f : M →ₗ[k] N) (hleft hright) (m : M) :
    linearMapOfFactors (A := A) (B := B) M f hleft hright m = f m := (rfl)

/-- Restricting the extended linear map returns the original ground-linear map. -/
@[simp]
theorem linearMapOfFactors_restrictScalars [IsScalarTower k (A ⊗[k] B) M]
    [IsScalarTower k (A ⊗[k] B) N] (f : M →ₗ[k] N) (hleft hright) :
    (linearMapOfFactors (A := A) (B := B) M f hleft hright).restrictScalars k = f := (rfl)

end LinearMaps

end TauCeti.Algebra.TensorProduct

namespace TauCeti.Algebra.TensorProduct

section AlgebraOfIsScalarTower

variable (R A B C : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C] [IsScalarTower R A C]
  [IsScalarTower R B C]

/-- An `R`-algebra `C`, not necessarily commutative, that is an algebra over the commutative
`R`-algebras `A` and `B` is an algebra over `A ⊗[R] B`. See note [reducible non-instances]. -/
noncomputable abbrev algebraOfIsScalarTower : Algebra (A ⊗[R] B) C :=
  let f : A ⊗[R] B →ₐ[R] C := lift (IsScalarTower.toAlgHom R A C) (IsScalarTower.toAlgHom R B C)
    fun a _ ↦ _root_.Algebra.commutes a _
  have hf (x : A ⊗[R] B) (c : C) : Commute (f x) c := by
    induction x with
    | add x y hx hy => exact map_add f x y ▸ hx.add_left hy
    | tmul a b =>
      rw [show f (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b from lift_tmul ..]
      exact (_root_.Algebra.commute_algebraMap_left a c).mul_left
        (_root_.Algebra.commute_algebraMap_left b c)
  (f : A ⊗[R] B →+* C).toAlgebra' fun x c ↦ by rw [RingHom.coe_coe, (hf x c).eq]

/-- The structure map of `algebraOfIsScalarTower` on pure tensors. -/
theorem algebraMap_algebraOfIsScalarTower_tmul (a : A) (b : B) :
    letI := algebraOfIsScalarTower R A B C
    algebraMap (A ⊗[R] B) C (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b :=
  lift_tmul (IsScalarTower.toAlgHom R A C) (IsScalarTower.toAlgHom R B C)
    (fun a _ ↦ _root_.Algebra.commutes a _) a b

/-- The structure of `algebraOfIsScalarTower` extends the one over `A`. -/
theorem isScalarTower_algebraOfIsScalarTower :
    letI := algebraOfIsScalarTower R A B C
    IsScalarTower A (A ⊗[R] B) C :=
  letI := algebraOfIsScalarTower R A B C
  IsScalarTower.of_algebraMap_eq (R := A) (S := A ⊗[R] B) (A := C) fun a ↦ by
    rw [algebraMap_apply, _root_.Algebra.algebraMap_self_apply,
      algebraMap_algebraOfIsScalarTower_tmul, map_one, mul_one]

end AlgebraOfIsScalarTower

end TauCeti.Algebra.TensorProduct

namespace TauCeti.BialgebraModule

variable (R : Type*) {A B : Type*} (M N : Type*) [CommSemiring R]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

section PairAction

variable [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable [Module A M] [IsScalarTower R A M] [Module B N] [IsScalarTower R B N]

/-- The action of `A` on `M` and the action of `B` on `N` assembled into an action of
`A ⊗[R] B` on `M ⊗[R] N`. -/
noncomputable def tensorPairAction : A ⊗[R] B →ₐ[R] Module.End R (M ⊗[R] N) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul R R M) (Algebra.lsmul R R N))

/-- A pure tensor of algebra elements acts on the two factors separately. -/
@[simp] theorem tensorPairAction_tmul (a : A) (b : B) (m : M) (n : N) :
    tensorPairAction R M N (a ⊗ₜ[R] b) (m ⊗ₜ[R] n) =
      (a • m) ⊗ₜ[R] (b • n) := (rfl)

/-- A pure tensor `a ⊗ b` acts as the tensor product of the actions of `a` and `b`. -/
theorem tensorPairAction_tmul_eq_map (a : A) (b : B) :
    tensorPairAction R M N (a ⊗ₜ[R] b) =
      TensorProduct.map (Algebra.lsmul R R M a) (Algebra.lsmul R R N b) :=
  TensorProduct.ext' fun m n => by
    rw [tensorPairAction_tmul, TensorProduct.map_tmul, Algebra.lsmul_coe, Algebra.lsmul_coe]

/-- The element `a ⊗ 1` acts on `M ⊗[R] N` through the left factor. -/
@[simp]
theorem tensorPairAction_tmul_one (a : A) (x : M ⊗[R] N) :
    tensorPairAction R M N (a ⊗ₜ[R] (1 : B)) x = a • x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, smul_add, hx, hy]

variable {M N} in
/-- If `R` is an algebra over `S`, then `s • t` for `s : S` acts as `t` does, times the image of `s`
in `R`. -/
theorem tensorPairAction_algebra_smul {S : Type*} [CommSemiring S] [Algebra S R]
    [Module S (A ⊗[R] B)] [IsScalarTower S R (A ⊗[R] B)] (s : S) (t : A ⊗[R] B) (x : M ⊗[R] N) :
    tensorPairAction R M N (s • t) x = algebraMap S R s • tensorPairAction R M N t x := by
  rw [← algebraMap_smul R s t, map_smul, LinearMap.smul_apply]

/-- The element `1 ⊗ b` acts on `M ⊗[R] N` through the right factor. -/
@[simp]
theorem tensorPairAction_one_tmul (b : B) (x : M ⊗[R] N) :
    tensorPairAction R M N ((1 : A) ⊗ₜ[R] b) x = (Algebra.lsmul R R N b).lTensor M x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The flip of `M ⊗ N` intertwines the action of `t : A ⊗ B` with the action on `N ⊗ M` of the
flip of `t`. -/
theorem comm_tensorPairAction (t : A ⊗[R] B) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R M N t x) =
      tensorPairAction R N M (TensorProduct.comm R A B t) (TensorProduct.comm R M N x) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    rw [TensorProduct.comm_tmul, tensorPairAction_tmul_eq_map, tensorPairAction_tmul_eq_map,
      TensorProduct.map_comm]

/-- The element `1 ⊗ b` acts on `M ⊗[R] N` through the right factor, which is the left factor
of `N ⊗[R] M`. -/
theorem comm_tensorPairAction_one_tmul (b : B) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R M N ((1 : A) ⊗ₜ[R] b) x) =
      b • TensorProduct.comm R M N x := by
  rw [tensorPairAction_one_tmul, ← LinearMap.rTensor_comm,
    TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor]

variable {M N} in
/-- Let `σ : R → R'` be a ring homomorphism, and let `f : M → M'` and `g : N → N'` be `σ`-semilinear
maps that intertwine the actions of `A` and `B` with those of `A'` and `B'` along `φ : A → A'` and
`ψ : B → B'`. Then `f ⊗ g` intertwines the action of `t : A ⊗ B` with that of `(φ ⊗ ψ) t`. The maps
`φ` and `ψ` need only be `σ`-semilinear. -/
theorem map_tensorPairAction {R' A' B' M' N' : Type*} [CommSemiring R'] {σ : R →+* R'}
    [Semiring A'] [Algebra R' A'] [Semiring B'] [Algebra R' B']
    [AddCommMonoid M'] [Module R' M'] [Module A' M'] [IsScalarTower R' A' M']
    [AddCommMonoid N'] [Module R' N'] [Module B' N'] [IsScalarTower R' B' N']
    {φ : A →ₛₗ[σ] A'} {ψ : B →ₛₗ[σ] B'} {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}
    (hf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n) (t : A ⊗[R] B) (x : M ⊗[R] N) :
    TensorProduct.map f g (tensorPairAction R M N t x) =
      tensorPairAction R' M' N' (TensorProduct.map φ ψ t) (TensorProduct.map f g x) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m n => simp only [tensorPairAction_tmul, TensorProduct.map_tmul, hf, hg]

variable {M' N' : Type*}
variable [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
variable [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

variable {M N} in
/-- Tensor products of intertwiners commute with the separate factor actions. -/
theorem tensorPairAction_natural (f : M →ₗ[A] M') (g : N →ₗ[B] N')
    (t : A ⊗[R] B) (x : M ⊗[R] N) :
    TensorProduct.map (f.restrictScalars R) (g.restrictScalars R)
        (tensorPairAction R M N t x) =
      tensorPairAction R M' N'
        t (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R) x) := by
  simpa only [TensorProduct.map_id, LinearMap.id_apply] using
    map_tensorPairAction R (φ := .id) (ψ := .id) (f := f.restrictScalars R)
      (g := g.restrictScalars R) f.map_smul g.map_smul t x

variable {A' B' : Type*} [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B']
variable [Module A' M] [IsScalarTower R A' M] [Module B' N] [IsScalarTower R B' N]

variable {M N} in
/-- If `A` acts on `M` through `f : A → A'` and `B` acts on `N` through `g : B → B'`, then
`t : A ⊗ B` acts on `M ⊗ N` as its image in `A' ⊗ B'`. The maps `f` and `g` need only be
`R`-linear. -/
theorem tensorPairAction_map {f : A →ₗ[R] A'} {g : B →ₗ[R] B'}
    (hM : ∀ (a : A) (m : M), f a • m = a • m) (hN : ∀ (b : B) (n : N), g b • n = b • n)
    (t : A ⊗[R] B) :
    tensorPairAction R M N (TensorProduct.map f g t) = tensorPairAction R M N t :=
  LinearMap.ext fun x => by
    simpa only [TensorProduct.map_id, LinearMap.id_apply] using
      (map_tensorPairAction R (φ := f) (ψ := g) (f := .id) (g := .id)
        (fun a m => (hM a m).symm) (fun b n => (hN b n).symm) t x).symm

end PairAction

section Regular

variable {R} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- On the regular modules, `t : A ⊗[R] B` acts on `A ⊗[R] B` by left multiplication. -/
theorem tensorPairAction_eq_mulLeft (t : A ⊗[R] B) :
    tensorPairAction R A B t = LinearMap.mulLeft R t := by
  have h : tensorPairAction R A B = Algebra.lsmul R R (A ⊗[R] B) :=
    Algebra.TensorProduct.ext' fun a b => by
      rw [tensorPairAction_tmul_eq_map, TauCeti.Algebra.lsmul_eq_mulLeft,
        TauCeti.Algebra.lsmul_eq_mulLeft, TauCeti.Algebra.lsmul_eq_mulLeft,
        LinearMap.mulLeft_tmul]
  rw [h, TauCeti.Algebra.lsmul_eq_mulLeft]

end Regular

section LegAction

/-! The actions of the legs `u₁₃ v₁₂` and `u₁₃ v₂₃` of elements `u v : A ⊗[R] A` on threefold
tensor products, in the form needed to compare them with pair actions on two factors after a
flip. -/

variable {R M N} {P : Type*} [AddCommMonoid P] [Module R P]
variable [Semiring A] [Algebra R A]
variable [Module A M] [IsScalarTower R A M] [Module A N] [IsScalarTower R A N]
variable [Module A P] [IsScalarTower R A P]

/-- The action of the legs `u₁₃ v₁₂` on `m ⊗ (n ⊗ p)`, rotated to `N ⊗ (P ⊗ M)`, is the flip
after `v` on `m ⊗ n` followed by the flip after `u` on the factors coming from `m` and `p`. For two
copies of an R-matrix this is the native form of the forward hexagon identity. -/
theorem assoc_comm_map_mul_map (u v : A ⊗[R] A) (m : M) (n : N) (p : P) :
    TensorProduct.assoc R N P M (TensorProduct.comm R M (N ⊗[R] P)
      (TensorProduct.map ((LinearMap.toSpanSingleton A M m).restrictScalars R)
        (TensorProduct.map ((LinearMap.toSpanSingleton A N n).restrictScalars R)
          ((LinearMap.toSpanSingleton A P p).restrictScalars R))
        (map (AlgHom.id R A) (includeRight : A →ₐ[R] A ⊗[R] A) u *
          map (AlgHom.id R A) (includeLeft : A →ₐ[R] A ⊗[R] A) v))) =
      ((TensorProduct.comm R M P).toLinearMap ∘ₗ tensorPairAction R M P u).lTensor N
        (TensorProduct.assoc R N M P
          (((TensorProduct.comm R M N).toLinearMap ∘ₗ tensorPairAction R M N v).rTensor P
            ((m ⊗ₜ[R] n) ⊗ₜ[R] p))) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, add_mul, hu, hu', LinearMap.lTensor_add, LinearMap.comp_add,
      LinearMap.add_apply]
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [map_add, mul_add, hv, hv', LinearMap.rTensor_add, LinearMap.comp_add,
        LinearMap.add_apply]
    | tmul c d => simp [mul_smul]

/-- The action of the legs `u₁₃ v₂₃` on `(m ⊗ n) ⊗ p`, rotated to `(P ⊗ M) ⊗ N`, is the flip
after `v` on `n ⊗ p` followed by the flip after `u` on the factors coming from `m` and `p`. For two
copies of an R-matrix this is the native form of the reverse hexagon identity. -/
theorem assoc_symm_comm_map_mul_map (u v : A ⊗[R] A) (m : M) (n : N) (p : P) :
    (TensorProduct.assoc R P M N).symm (TensorProduct.comm R (M ⊗[R] N) P
      (TensorProduct.map
        (TensorProduct.map ((LinearMap.toSpanSingleton A M m).restrictScalars R)
          ((LinearMap.toSpanSingleton A N n).restrictScalars R))
        ((LinearMap.toSpanSingleton A P p).restrictScalars R)
        (map (includeLeft : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) u *
          map (includeRight : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) v))) =
      ((TensorProduct.comm R M P).toLinearMap ∘ₗ tensorPairAction R M P u).rTensor N
        ((TensorProduct.assoc R M P N).symm
          (((TensorProduct.comm R N P).toLinearMap ∘ₗ tensorPairAction R N P v).lTensor M
            (m ⊗ₜ[R] (n ⊗ₜ[R] p)))) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, add_mul, hu, hu', LinearMap.rTensor_add, LinearMap.comp_add,
      LinearMap.add_apply]
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [map_add, mul_add, hv, hv', LinearMap.lTensor_add, LinearMap.comp_add,
        LinearMap.add_apply]
    | tmul c d => simp [mul_smul]

end LegAction

section Surjective

variable [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable [Module A M] [IsScalarTower R A M] [Module B N] [IsScalarTower R B N]

/-- If `A` acts on `M` and `B` acts on `N` through all of their `R`-linear endomorphisms, and
`M` and `N` are finite projective over `R`, then `A ⊗[R] B` acts on `M ⊗[R] N` through all of its
`R`-linear endomorphisms. -/
theorem tensorPairAction_surjective [Module.Projective R M] [Module.Finite R M]
    [Module.Projective R N] [Module.Finite R N]
    (hM : Function.Surjective (Algebra.lsmul R R M : A →ₐ[R] Module.End R M))
    (hN : Function.Surjective (Algebra.lsmul R R N : B →ₐ[R] Module.End R N)) :
    Function.Surjective (tensorPairAction (A := A) (B := B) R M N) := by
  have h : (tensorPairAction (A := A) (B := B) R M N).toLinearMap =
      (homTensorHomEquiv R M N M N).toLinearMap ∘ₗ
        TensorProduct.map (Algebra.lsmul R R M).toLinearMap (Algebra.lsmul R R N).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by ext m n; simp
  intro φ
  obtain ⟨y, hy⟩ :=
    (homTensorHomEquiv R M N M N).surjective.comp (TensorProduct.map_surjective
      (g := (Algebra.lsmul R R M).toLinearMap) (g' := (Algebra.lsmul R R N).toLinearMap) hM hN) φ
  exact ⟨y, (LinearMap.congr_fun h y).trans hy⟩

end Surjective

section Kernel

variable {R A B M N : Type*} [CommRing R] [Ring A] [Ring B]
variable [Algebra R A] [Algebra R B]
variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- For finite projective modules with surjective factor actions, the kernel of the external
action is the sum of the tensor ideals generated by the kernels of the factor actions. -/
theorem ker_tensorPairAction [Module.Projective R M] [Module.Finite R M]
    [Module.Projective R N] [Module.Finite R N]
    (hM : Function.Surjective (Algebra.lsmul R R M : A →ₐ[R] Module.End R M))
    (hN : Function.Surjective (Algebra.lsmul R R N : B →ₐ[R] Module.End R N)) :
    RingHom.ker (tensorPairAction (A := A) (B := B) R M N :
      A ⊗[R] B →+* Module.End R (M ⊗[R] N)) =
      Ideal.leftTensorIdeal R B
        (RingHom.ker (Algebra.lsmul R R M : A →ₐ[R] Module.End R M).toRingHom) ⊔
        Ideal.rightTensorIdeal R A
          (RingHom.ker (Algebra.lsmul R R N : B →ₐ[R] Module.End R N).toRingHom) := by
  simp only [AlgHom.toRingHom_eq_coe]
  rw [tensorPairAction, AlgHom.comp_toRingHom,
    RingHom.ker_comp_of_injective _ TauCeti.endTensorEndAlgHom_injective,
    AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal _ _ hM hN]

end Kernel

end TauCeti.BialgebraModule

namespace TauCeti

variable (R A M : Type*) [CommRing R] [Ring A] [AddCommMonoid M] [Module R M] [Module A M]
  [SMulCommClass A R M]

/-- Commuting actions of a commutative ring `R` and a ring `A` on `M` combine into the action of
`R ⊗[ℤ] A` on `M` by `R`-linear endomorphisms, `r ⊗ a ↦ (m ↦ r • a • m)`. -/
noncomputable def tensorToModuleEnd : R ⊗[ℤ] A →ₐ[R] Module.End R M :=
  -- `M` is only an `AddCommMonoid`, so `Module.End R M` has no canonical `Ring` instance; this
  -- local one, induced by the `R`-algebra structure, exists only so that `RingHom.toIntAlgHom`
  -- applies. The declared type uses only the semiring structure of `Module.End R M`.
  letI : Ring (Module.End R M) := _root_.Algebra.semiringToRing R
  lift (Algebra.ofId R _) (Module.toModuleEnd R (S := A) M).toIntAlgHom
    fun r _ ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left r _

variable {R A M}

@[simp]
theorem tensorToModuleEnd_tmul (r : R) (a : A) (m : M) :
    tensorToModuleEnd R A M (r ⊗ₜ a) m = r • a • m := by
  simp [tensorToModuleEnd]

/-- **Compatibility with tensoring by an `R`-module `N`**: on `M ⊗[R] N`, with `A` acting on the
first factor, `R ⊗[ℤ] A` acts through its action on `M`. -/
theorem tensorToModuleEnd_rTensor [SMulCommClass R A M] (N : Type*) [AddCommMonoid N]
    [Module R N] (t : R ⊗[ℤ] A) :
    tensorToModuleEnd R A (M ⊗[R] N) t = (tensorToModuleEnd R A M t).rTensor N := by
  induction t using TensorProduct.inductionOn with
  | tmul r a =>
    apply _root_.TensorProduct.ext'
    intro m n
    simp [TensorProduct.smul_tmul']
  | add s t hs ht => rw [map_add, map_add, hs, ht, LinearMap.rTensor_add]

end TauCeti
