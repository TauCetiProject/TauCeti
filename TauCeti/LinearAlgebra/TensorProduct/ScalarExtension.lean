/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Equalizer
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
this compares base change to the fibre ring `B ⊗[R] κ(p)` with base change to `κ(p)`.

## Main declarations

* `Module.Basis.range_mk_one_eq_span`: the unit pure tensors are the span over the original
  semiring of a base-changed basis.
* `TensorProduct.unitTmulEquiv`: a flat module is equivalent to its unit-tensor image
  under a faithful scalar extension.
* `TensorProduct.free_range_mk_one`: the unit-tensor image of a free module is free.
* `TensorProduct.cancelBaseChangeRight` and `TensorProduct.cancelBaseChangeLeft`: cancelling
  a scalar-extended algebra identifies two iterated scalar extensions.
* `LinearMap.baseChange_ker_subtype_injective_of_surjective_of_flat`: scalar extension to
  `B ⊗[R] S` preserves the kernel inclusion of a surjection onto an `R`-flat module.
* `TensorProduct.exists_rTensor_section`, `TensorProduct.exists_smul_linearMap_eq_self`: after
  tensoring over `R` with a division ring `Q` that is an `R`-algebra, a surjection has an
  `R`-linear section, and after tensoring with any `R`-algebra `Q`, multiplication by an element
  whose image in `Q` is a unit has an `R`-linear right inverse.
* `TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor`: tensoring with two
  scalar-extended modules cancels both copies of the extended coefficient ring.
* `TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul_eq_distribBaseChange`: shuffling
  two coefficients into a tensor distributes the scalar extension by their product.
* `TensorProduct.AlgebraTensorModule.comm_distribBaseChange`: distributing a scalar extension over
  a tensor product commutes with swapping the factors.
* `TensorProduct.congrIntModule`: `A`-linear equivalence between tensor products `A ⊗[ℤ] M`
  built from any two `ℤ`-module structures on a commutative ring `A`.
* `LinearMap.baseChangeₛₗ`: a `σ`-semilinear map `M → M'` and a ring homomorphism `τ : A → B`
  restricting to `σ` give the `τ`-semilinear map `A ⊗[R] M → B ⊗[S] M'`. This respects composition
  (`LinearMap.baseChangeₛₗ_comp_baseChangeₛₗ`) and commuting squares of linear and semilinear maps
  (`LinearMap.baseChange_comp_baseChangeₛₗ_of_comm`).
* `LinearEquiv.baseChangeₛₗ`: a `σ`-semilinear equivalence `M ≃ M'` and a ring isomorphism
  `τ : A → B` restricting to `σ` give the `τ`-semilinear equivalence `A ⊗[R] M ≃ B ⊗[S] M'`.
* `TensorProduct.mkSemilinear`, `TensorProduct.bijective_lcompₛₗ_mkSemilinear`: the canonical
  `algebraMap R A`-semilinear map `x ↦ 1 ⊗ₜ x` from `T` to `A ⊗[R] T`, and bijectivity of
  precomposition with it from `(A ⊗[R] T) →ₗ[A] A` to `T →ₛₗ[algebraMap R A] A`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (K L E V : Type*) [CommSemiring K] [CommSemiring L] [CommSemiring E]
  [Algebra K L] [Algebra K E] [AddCommMonoid V] [Module L V] [Module K V]
  [IsScalarTower K L V]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Cancelling the scalar-extended algebra identifies extension of an `L`-module with extension
of its underlying `K`-module. The map sends `(e ⊗ l) ⊗ v` to `e ⊗ (l • v)`. -/
def _root_.TensorProduct.cancelBaseChangeRight :
    ((E ⊗[K] L) ⊗[L] V) ≃ₗ[E] E ⊗[K] V := by
  let f := (TensorProduct.comm L (E ⊗[K] L) V).restrictScalars K
    ≪≫ₗ (TensorProduct.congr (LinearEquiv.refl L V)
      (Algebra.TensorProduct.commRight K L E).symm.toLinearEquiv).restrictScalars K
    ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange K L L V E).restrictScalars K
    ≪≫ₗ TensorProduct.comm K V E
  refine { f.toAddEquiv with map_smul' := ?_ }
  intro c x
  -- Normalize the additive equivalence's `toFun` field before tensor induction.
  change f (c • x) = c • f x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul a v =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp [TensorProduct.add_tmul, smul_add, ha, hb]
    | tmul e l => simp [f, TensorProduct.smul_tmul']

/-- The cancellation equivalence acts by the `L`-scalar on the vector component. -/
@[simp]
theorem _root_.TensorProduct.cancelBaseChangeRight_tmul (e : E) (l : L) (v : V) :
    TensorProduct.cancelBaseChangeRight K L E V ((e ⊗ₜ[K] l) ⊗ₜ[L] v) =
      e ⊗ₜ[K] (l • v) := (rfl)

/-- The inverse cancellation inserts the unit of `L` in the scalar-extended algebra. -/
@[simp]
theorem _root_.TensorProduct.cancelBaseChangeRight_symm_tmul (e : E) (v : V) :
    (TensorProduct.cancelBaseChangeRight K L E V).symm (e ⊗ₜ[K] v) =
      (e ⊗ₜ[K] (1 : L)) ⊗ₜ[L] v := (rfl)

end TauCeti

namespace TensorProduct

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
theorem comm_distribBaseChange (b : B) (z : P ⊗[R] Q) :
    TensorProduct.comm B (B ⊗[R] P) (B ⊗[R] Q) (distribBaseChange R B P Q (b ⊗ₜ[R] z)) =
      distribBaseChange R B Q P (b ⊗ₜ[R] TensorProduct.comm R P Q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul p q =>
    rw [distribBaseChange_tmul, comm_tmul, comm_tmul, ← LinearEquiv.symm_apply_eq,
      distribBaseChange_symm_tmul, one_mul]

end DistribBaseChange

/-- Tensor cancellation commutes with tensoring the underlying linear map on the right. -/
theorem cancelBaseChange_rTensor (f : N →ₗ[B] N') (z : N ⊗[B] (B ⊗[R] P)) :
    cancelBaseChange R B B N' P (f.rTensor (B ⊗[R] P) z) =
      (f.restrictScalars R).rTensor P (cancelBaseChange R B B N P z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul n d =>
    induction d using TensorProduct.inductionOn with
    | add d e hd he => simp only [TensorProduct.tmul_add, map_add, hd, he]
    | tmul b p => simp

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

/-- If a surjective linear map has codomain flat over the base ring `R`, then extending scalars
from `B` to `B ⊗[R] S` preserves injectivity of its kernel inclusion. -/
theorem baseChange_ker_subtype_injective_of_surjective_of_flat
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {P M : Type*} [AddCommGroup P] [Module B P]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M] [Module.Flat R M]
    (f : P →ₗ[B] M) (hf : Function.Surjective f) (S : Type*) [Ring S] [Algebra R S] :
    Function.Injective ((LinearMap.ker f).subtype.baseChange (B ⊗[R] S)) := by
  let : Module R P := Module.compHom P (algebraMap R B)
  have : IsScalarTower R B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [LinearMap.baseChange_eq_lTensor]
  exact (injective_lTensor_iff_injective_lTensor_restrictScalars S _).mpr <|
    LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars R) hf _
      (LinearMap.ker f).subtype_injective f.exact_subtype_ker_map S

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
the scalars over a division ring with faithful action of the base semiring. -/
theorem smul_one_tmul_injective {R K M : Type*} [CommSemiring R] [DivisionRing K] [Algebra R K]
    [FaithfulSMul R K] [AddCommMonoid M] [Module R M] [Module.Flat R M] {m : M} (hm : m ≠ 0) :
    Function.Injective (fun c : K ↦ c • ((1 : K) ⊗ₜ[R] m)) :=
  smul_left_injective K (by
    simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using
      (Module.Flat.tensorProduct_mk_injective R M K).ne hm)

end TensorProduct

namespace TensorProduct

section FieldSections

variable {R : Type*} [CommSemiring R] (Q : Type*) [DivisionRing Q] [Algebra R Q]

/-- A surjection of `R`-modules has an `R`-linear section after tensoring with a division ring `Q`
over `R`, because `P ⊗[R] Q` is a free `Q`-module. -/
theorem exists_rTensor_section {N P : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] {g : N →ₗ[R] P} (hg : Function.Surjective g) :
    ∃ s : P ⊗[R] Q →ₗ[R] N ⊗[R] Q,
      ∀ x, AlgebraTensorModule.rTensor R Q g (s x) = x := by
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property
    (AlgebraTensorModule.lTensor Q Q g) LinearMap.id
    (LinearMap.lTensor_surjective Q hg)
  refine ⟨(TensorProduct.comm R Q N).toLinearMap ∘ₗ
    s₀.restrictScalars R ∘ₗ (TensorProduct.comm R P Q).toLinearMap, fun x ↦ ?_⟩
  have hcomm (y : Q ⊗[R] N) : AlgebraTensorModule.rTensor R Q g
      (TensorProduct.comm R Q N y) = TensorProduct.comm R Q P
        (AlgebraTensorModule.lTensor Q Q g y) :=
    LinearMap.rTensor_comm (g : N →ₗ[R] P) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomm,
    LinearMap.restrictScalars_apply, ← LinearMap.comp_apply, hs₀, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, comm_comm]

end FieldSections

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

/-- Any two `ℤ`-module structures on a commutative ring `A` (such as `AddCommGroup.toIntModule A`
and `Algebra.toModule` from an `Algebra ℤ A` instance) yield `A`-linearly isomorphic tensor
products `A ⊗[ℤ] M`. -/
def congrIntModule (A M : Type*) [CommRing A] [AddCommGroup M] [Module ℤ M]
    (m₁ m₂ : Module ℤ A) [@SMulCommClass ℤ A A m₁.toSMul _]
    [@SMulCommClass ℤ A A m₂.toSMul _] :
    (@TensorProduct ℤ _ A M _ _ m₁ _) ≃ₗ[A] (@TensorProduct ℤ _ A M _ _ m₂ _) := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  exact LinearEquiv.refl A _

/-- `TensorProduct.congrIntModule` sends a pure tensor `a ⊗ₜ[ℤ] x` to the corresponding pure
tensor for the target `ℤ`-module structure. -/
@[simp]
theorem congrIntModule_tmul (A M : Type*) [CommRing A] [AddCommGroup M] [Module ℤ M]
    (m₁ m₂ : Module ℤ A) [@SMulCommClass ℤ A A m₁.toSMul _]
    [@SMulCommClass ℤ A A m₂.toSMul _] (a : A) (x : M) :
    congrIntModule A M m₁ m₂ (@TensorProduct.tmul ℤ _ A M _ _ m₁ _ a x) =
      @TensorProduct.tmul ℤ _ A M _ _ m₂ _ a x := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim m₁ m₂
  rfl

/-- The inverse of `TensorProduct.congrIntModule` swaps the two `ℤ`-module structures. -/
@[simp]
theorem congrIntModule_symm (A M : Type*) [CommRing A] [AddCommGroup M] [Module ℤ M]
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
theorem mkSemilinear_apply (x : T) : mkSemilinear R A x = (1 : A) ⊗ₜ[R] x := by
  rfl

end SemilinearPullback

/-- Precomposition with `TensorProduct.mkSemilinear R A` is bijective from `(A ⊗[R] T) →ₗ[A] A`
to `T →ₛₗ[algebraMap R A] A`. -/
theorem bijective_lcompₛₗ_mkSemilinear (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] {T : Type*} [AddCommMonoid T] [Module R T] :
    Function.Bijective
      (LinearMap.lcompₛₗ A A (RingHom.id A) (mkSemilinear R A (T := T))) := by
  let inv : (T →ₛₗ[algebraMap R A] A) → ((A ⊗[R] T) →ₗ[A] A) := fun ψ ↦
    ψ.liftBaseChangeSemilinear (σ := RingHom.id A)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun φ ↦ ?_, fun ψ ↦ ?_⟩
  · exact LinearMap.ext_one_tmul fun x ↦ by
      simp [inv, LinearMap.lcompₛₗ_apply]
  · ext x
    simp [inv, LinearMap.lcompₛₗ_apply]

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
        (RingHomCompTriple.map_algebraMap hg hf) := by
  refine LinearMap.ext fun t ↦ ?_
  induction t with
  | tmul a m => simp [RingHomCompTriple.comp_apply]
  | add x y hx hy => simp_all

/-- For a linear map `f` and a ring homomorphism `τ` whose underlying function is that of an
`R`-linear map `φ`, the function of `LinearMap.baseChangeₛₗ` is `φ ⊗ f`. -/
theorem coe_baseChangeₛₗ {C N : Type*} [Semiring C] [Algebra R C] [AddCommMonoid N] [Module R N]
    {τ : A →+* C} (φ : A →ₗ[R] C) (hφ : ∀ a, τ a = φ a) (f : M →ₗ[R] N)
    (h : ∀ r, τ (algebraMap R A r) = algebraMap R C (RingHom.id R r)) :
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
    f.baseChangeₛₗ h = f.baseChange A := by
  refine LinearMap.ext fun t ↦ ?_
  induction t with
  | tmul a m => simp
  | add x y hx hy => simp_all

/-- Scalar extension preserves a commuting square of two linear maps `p`, `q` and two semilinear
maps `f`, `g`. In particular, a linear map that intertwines two semilinear endomorphisms
intertwines their scalar extensions. -/
theorem baseChange_comp_baseChangeₛₗ_of_comm {N N' : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid N'] [Module S N'] {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'} {p : M →ₗ[R] N}
    {q : M' →ₗ[S] N'} (hpq : q.comp f = g.comp p)
    (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    (q.baseChange B).comp (f.baseChangeₛₗ h) = (g.baseChangeₛₗ h).comp (p.baseChange A) := by
  refine LinearMap.ext fun t ↦ ?_
  induction t with
  | tmul a m => simpa using congrArg (τ a ⊗ₜ[S] ·) (LinearMap.congr_fun hpq m)
  | add x y hx hy => simp_all

end LinearMap

namespace LinearEquiv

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

end LinearEquiv
