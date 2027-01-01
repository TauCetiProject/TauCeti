/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Associator
import TauCeti.Algebra.Ring.Invertible

/-!
# Scalar extension along algebra maps

For an algebra map `f : A →ₐ[R] B` and an `R`-module `M`, the induced map
`A ⊗[R] M → B ⊗[R] M` is semilinear over `f`.

For a tower `R → A → B` and an `R`-module `M`, the structure map `A → B` induces a map
`A ⊗[R] M → B ⊗[R] M` in two ways: as the `A`-linear map
`TensorProduct.AlgebraTensorModule.rTensor R M (Algebra.linearMap A B)`, and as the `R`-linear
base change of the `R`-algebra map `IsScalarTower.toAlgHom R A B`. This file records that the two
agree as functions, so the `A`-linearity of the first applies to the second.

For a subring `B` of a commutative ring `R` and an `R`-module `M`, an element of `B` can be moved
across the tensor sign of `R ⊗[B] M`.

Base change of submodules and of linear maps along an `R`-algebra `A` interacts well with
elements of `R` that become units in `A`, and with left inverses.

Finally, for an `R`-algebra `A`, not necessarily commutative, and an `A`-module `M`, the action is
an `A`-linear map `A ⊗[R] M → M`. Mathlib's `LinearMap.liftBaseChange` and
`TensorProduct.lidOfCompatibleSMul` give this map only for commutative `A`.

## Main definitions

* `TauCeti.tensorSMul`: the action map `A ⊗[R] M →ₗ[A] M`, `a ⊗ m ↦ a • m`.
* `TensorProduct.AlgebraTensorModule.distribBaseChangeTriple`: scalar extension distributed
  over a tensor product of three modules.
* `LinearMap.rTensor_distribBaseChange`: this distribution is compatible
  with tensoring a linear map on the right.
* `TensorProduct.AlgebraTensorModule.tmulBaseChange`: the product
  `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)` given by the inverse of `distribBaseChange`, as an
  `A`-bilinear map.

## Main results

* `AlgHom.rTensor_toLinearMap_apply_smul`: the scalar-extension comparison induced by an algebra
  map is semilinear over that map.
* `AlgHom.tensorProduct_map_smul`: the tensor product `φ ⊗ f` of an algebra map `φ` and a linear
  map `f` is semilinear over `φ`.
* `TensorProduct.AlgebraTensorModule.rTensor_linearMap_apply`: the `A`-linear base change of the
  structure map `A → B` is the base change of the `R`-algebra map `A →ₐ[R] B`.
* `TensorProduct.AlgebraTensorModule.lTensor_eq_baseChange`: over the coefficient algebra itself,
  `TensorProduct.AlgebraTensorModule.lTensor` is `LinearMap.baseChange`.
* `TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor`: cancelling the base
  change `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M` sends `b ⊗ x` to `b` times the image of `x` in
  `B ⊗[R] M`.
* `LinearMap.injective_lTensor_baseChange_iff`: tensoring with a module over an `R`-algebra gives
  the same injectivity test before and after extending scalars to that algebra.
* `LinearMap.baseChange_bijective_of_isScalarTower`: for a tower `R → A → B`, a linear map that is
  bijective over `A` is bijective over `B`.
* `TensorProduct.AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange`: the
  comparison `(A ⊗[R] M) ⊗[A] (A ⊗[R] N) ≃ A ⊗[R] (M ⊗[R] N)` is natural in `M` and `N`, with
  its pure-tensor form
  `TensorProduct.AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange`.
* `TensorProduct.AlgebraTensorModule.lid_distribBaseChange_symm_tmul` and
  `TensorProduct.AlgebraTensorModule.cancelBaseChange_distribBaseChange_symm_tmul`: the same
  comparison is compatible with the identity `R → R` and with composites `R → A → B`.
* `TensorProduct.AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul`,
  `TensorProduct.AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul`,
  `TensorProduct.AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one` and
  `TensorProduct.AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul`: the product
  `x y` given by the inverse of the same comparison is associative, unital with unit `1 ⊗ 1`
  and commutative along the scalar extensions of the associator, the unitors and the symmetry.
  Mathlib's `Functor.Monoidal` instance on `ModuleCat.extendScalars` contains these identities in
  bundled form; here they are elementwise, for an arbitrary `R`-algebra `A`. The symmetry is
  deduced from `TensorProduct.AlgebraTensorModule.comm_distribBaseChange`, which states it for
  `distribBaseChange` itself.
* `TensorProduct.AlgebraTensorModule.cancelBaseChange_rTensor`: the cancellation
  `N ⊗[B] (B ⊗[R] P) ≃ N ⊗[R] P` is natural in the `B`-module `N`.
* `TensorProduct.AlgebraTensorModule.cancelBaseChange_cancelBaseChange`: cancellation is
  transitive along a tower `R → B → T`.
* `TensorProduct.AlgebraTensorModule.distribBaseChange_baseChange_mk_flip`: the same
  comparison carries the scalar extension of `m ↦ m ⊗ n` to `v ↦ v ⊗ (1 ⊗ n)`.
* `AlgHom.distribBaseChange_symm_rTensor_tmul`: the same comparison is natural in the scalar
  algebra, along an algebra map `f : A →ₐ[R] B`.
* `TensorProduct.tmul_eq_one_tmul_smul_of_mem`: in `R ⊗[B] M`, for a subring `B` of `R` and
  `r ∈ B`, `r ⊗ m = 1 ⊗ r • m`.
* `TensorProduct.inv_natCast_mul_tmul_nsmul`, `TensorProduct.inv_natCast_tmul_nsmul`: a natural
  number `n` invertible in a division semiring `A` cancels across the tensor sign of `A ⊗[R] M`,
  as in `n⁻¹ ⊗ n • x = 1 ⊗ x`.
* `TensorProduct.tmul_inv_ofNat_smul`: `b ⊗ n⁻¹ • x = ⅟n • (b ⊗ x)` in `B ⊗[K] V`, for an algebra
  `B` over a semifield `K` and a numeral `n` invertible in `B`.
* `Submodule.one_tmul_mem_baseChange_of_smul_mem`: if `a • x ∈ N` and `a` becomes a unit in `A`,
  then `1 ⊗ₜ x` lies in the base change of `N` to `A`.
* `LinearMap.map_mem_of_mem_baseChange`: a map out of `S ⊗[R] M` sends the base change of a
  submodule `p` into a submodule `q` if it sends `1 ⊗ x` into `q` for every `x` in `p`.
* `Submodule.map_baseChange_self`, `Submodule.map_baseChange_baseChange`: the base change of a
  submodule along the identity and along a tower `R → K → A`, for arbitrary models of the scalar
  extensions.
* `Submodule.map_cancelBaseChange_baseChange_baseChange`: along a tower `R → K → A`, cancelling
  the base change carries `(N_K)_A` onto `N_A`.
* `Submodule.map_cancelBaseChange_baseChange`: along the same tower, for a `K`-submodule `N` of
  `K ⊗[R] M`, it carries `N_A` onto the `A`-span of the image of `N` in `A ⊗[R] M`.
* `LinearMap.baseChange_leftInverse`: base change preserves left inverses.
* `LinearEquiv.baseChange_refl`: the base change of the identity equivalence is the identity.
* `TensorProduct.AlgebraTensorModule.lTensor_comp_lTensor_eq_smul_id`,
  `TensorProduct.AlgebraTensorModule.lTensorEquivOfCompEqSmul`: if `S`-linear maps `f`, `g`
  compose to `s • id` in both orders, their base changes along `K` compose to
  `algebraMap S K s • id`, so `lTensor K N f` is a `K`-linear equivalence once `algebraMap S K s`
  is a unit.
* `LinearMap.baseChange_sum`: base change commutes with finite sums of linear maps.
* `LinearMap.toSpanSingleton_comp_rid_eq_zero_iff`: the `A`-linear map `A ⊗[R] R → M` that sends
  `1 ⊗ 1` to `x` is zero exactly when `x` is.
* `LinearMap.liftBaseChangeSemilinear`, `AddMonoidHom.liftBaseChangeSemilinear`,
  `LinearMap.ext_one_tmul`, `LinearMap.ext_of_comp_rTensor`, `LinearMap.ext_one_tmul_tmul`,
  `LinearMap.ext_one_tmul₂`,
  `LinearMap.eq_liftBaseChangeSemilinear_iff`, `AddMonoidHom.eq_liftBaseChangeSemilinear_iff`,
  `LinearMap.apply_liftBaseChangeSemilinear`, `AddMonoidHom.apply_liftBaseChangeSemilinear`, and
  `AddMonoidHom.liftBaseChangeSemilinear_mk_one`: semilinear extensions out of `S ⊗[R] M`,
  generalizing Mathlib's linear construction `LinearMap.liftBaseChangeEquiv`, together with their
  universal property and compatibility with linear forms.
* `LinearMap.liftBaseChangeSemilinear_zero`, `LinearMap.liftBaseChangeSemilinear_add`,
  `LinearMap.liftBaseChangeSemilinear_smul`: the semilinear extension is linear in the map.
* `LinearMap.liftBaseChangeSemilinear_comp`: the semilinear extension is natural in the source
  module.

## References

* `lTensor_comp_lTensor_eq_smul_id` and `lTensorEquivOfCompEqSmul` are adapted from
  https://github.com/TauCetiProject/TauCeti/pull/53252 (weiwensangsang), after
  `New.Variety.nonempty_completion_wittOfMaxIdeal_iso` in
  `grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>; Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* `AddMonoidHom.ext_on_of_span_one_tmul_eq_top` generalizes the spanning argument in
  `Mei/Algebra/Lie/Logarithmic/Detection.lean` at commit `b8e87a259d4a511370e5f8365cc9bc604614d979`
  ([Mei](https://github.com/yuma-mizuno-lean/Mei), Apache 2.0, Copyright 2026 Mei contributors,
  original author Codex).
-/

public section

open TensorProduct

/-- The scalar extension of the identity equivalence is the identity. -/
@[simp]
theorem LinearEquiv.baseChange_refl (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] :
    (refl R M).baseChange R A M M = refl A (A ⊗[R] M) := by
  rw [← one_eq_refl, baseChange_one, one_eq_refl]

section DistribBaseChangeTriple

variable (R A M N P : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

/-- Scalar extension distributes over a left-associated tensor product of three modules. -/
noncomputable def TensorProduct.AlgebraTensorModule.distribBaseChangeTriple :
    A ⊗[R] ((M ⊗[R] N) ⊗[R] P) ≃ₗ[A]
      ((A ⊗[R] M) ⊗[A] (A ⊗[R] N)) ⊗[A] (A ⊗[R] P) :=
  distribBaseChange R A (M ⊗[R] N) P ≪≫ₗ
    TensorProduct.congr (distribBaseChange R A M N) (LinearEquiv.refl A _)

/-- Three-factor distribution applies two-factor distribution to the first two factors
after distributing the final factor. -/
theorem TensorProduct.AlgebraTensorModule.distribBaseChangeTriple_apply
    (t : A ⊗[R] ((M ⊗[R] N) ⊗[R] P)) :
    distribBaseChangeTriple R A M N P t =
      (distribBaseChange R A M N).toLinearMap.rTensor (A ⊗[R] P)
        (distribBaseChange R A (M ⊗[R] N) P t) := by
  simp only [distribBaseChangeTriple, LinearEquiv.trans_apply, ← LinearEquiv.coe_toLinearMap,
    TensorProduct.toLinearMap_congr, LinearEquiv.refl_toLinearMap, LinearMap.rTensor_def]

/-- Three-factor scalar distribution on pure tensors. -/
@[simp]
theorem TensorProduct.AlgebraTensorModule.distribBaseChangeTriple_tmul
    (a : A) (m : M) (n : N) (p : P) :
    distribBaseChangeTriple R A M N P (a ⊗ₜ[R] ((m ⊗ₜ[R] n) ⊗ₜ[R] p)) =
      ((a ⊗ₜ[R] m) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n)) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] p) := by
  simp [distribBaseChangeTriple_apply]

/-- Inverse three-factor scalar distribution on pure tensors. -/
@[simp]
theorem TensorProduct.AlgebraTensorModule.distribBaseChangeTriple_symm_tmul
    (a b c : A) (m : M) (n : N) (p : P) :
    (distribBaseChangeTriple R A M N P).symm
        (((a ⊗ₜ[R] m) ⊗ₜ[A] (b ⊗ₜ[R] n)) ⊗ₜ[A] (c ⊗ₜ[R] p)) =
      ((a * b) * c) ⊗ₜ[R] ((m ⊗ₜ[R] n) ⊗ₜ[R] p) := by
  simp [distribBaseChangeTriple]

end DistribBaseChangeTriple

/-- The comparison `A ⊗[R] M → B ⊗[R] M` of scalar extensions induced by an algebra map `f`
is semilinear over `f`. -/
@[simp]
theorem AlgHom.rTensor_toLinearMap_apply_smul {R A B M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
    (f : A →ₐ[R] B) (a : A) (z : A ⊗[R] M) :
    LinearMap.rTensor M f.toLinearMap (a • z) =
      f a • LinearMap.rTensor M f.toLinearMap z := by
  induction z using TensorProduct.inductionOn with
  | tmul x m => simp [smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

/-- For an `R`-algebra map `φ : A →ₐ[R] B` and an `R`-linear map `f : M →ₗ[R] N`, the tensor
product map `φ ⊗ f : A ⊗[R] M → B ⊗[R] N` is semilinear over `φ`. -/
@[simp]
theorem AlgHom.tensorProduct_map_smul {R A B M N : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (φ : A →ₐ[R] B) (f : M →ₗ[R] N) (a : A) (z : A ⊗[R] M) :
    TensorProduct.map φ.toLinearMap f (a • z) =
      φ a • TensorProduct.map φ.toLinearMap f z := by
  induction z using TensorProduct.inductionOn with
  | tmul x m => simp [smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

/-- The `A`-linear base change of the structure map `A → B` is, as a function, the base change
of the `R`-algebra map `A →ₐ[R] B`. -/
@[simp]
theorem TensorProduct.AlgebraTensorModule.rTensor_linearMap_apply {R A B M : Type*}
    [CommSemiring R] [CommSemiring A] [Semiring B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M] [Module R M] (x : A ⊗[R] M) :
    AlgebraTensorModule.rTensor R M (Algebra.linearMap A B) x =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x := by
  rw [AlgebraTensorModule.coe_rTensor]
  exact congrArg (LinearMap.rTensor M · x) (LinearMap.ext fun a ↦ by simp)

/-- Over the coefficient algebra itself, `TensorProduct.AlgebraTensorModule.lTensor` is
`LinearMap.baseChange`: both extend scalars along `A`. -/
theorem TensorProduct.AlgebraTensorModule.lTensor_eq_baseChange {R : Type*} (A : Type*)
    {M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    AlgebraTensorModule.lTensor A A f = f.baseChange A :=
  AlgebraTensorModule.ext fun a x => by simp

/-- Cancelling the base change `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M` sends `b ⊗ x` to `b` times the image
of `x` under the scalar extension `A ⊗[R] M → B ⊗[R] M` of the structure map `A → B`. -/
theorem TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor {R A B M : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M] [Module R M] (b : B) (x : A ⊗[R] M) :
    cancelBaseChange R A B B M (b ⊗ₜ x) =
      b • (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [smul_tmul', Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, smul_add]

/-- For an `A`-module `B` with compatible `R`-action, tensoring an `R`-linear map with `B` over
`R` gives an injective map if and only if extending scalars to `A` and then tensoring with `B`
over `A` does. -/
theorem LinearMap.injective_lTensor_baseChange_iff {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (A B : Type*) [CommSemiring A] [Algebra R A] [AddCommMonoid B] [Module A B] [Module R B]
    [IsScalarTower R A B] :
    Function.Injective ((f.baseChange A).lTensor B) ↔ Function.Injective (f.lTensor B) := by
  let eM := AlgebraTensorModule.cancelBaseChange R A A B M
  let eN := AlgebraTensorModule.cancelBaseChange R A A B N
  have hcomm : eN ∘ (f.baseChange A).lTensor B = f.lTensor B ∘ eM := by
    -- The scalar-linear tensor maps in the naturality lemma have the same underlying functions.
    funext z
    exact LinearMap.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A f).symm z
  rw [← EquivLike.comp_injective _ eN, hcomm, EquivLike.injective_comp]

/-- For a tower `R → A → B`, an `R`-linear map that becomes bijective after extension of scalars to
`A` becomes bijective after extension of scalars to `B`. -/
theorem LinearMap.baseChange_bijective_of_isScalarTower {R A M N : Type*} (B : Type*)
    [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Bijective (f.baseChange A)) :
    Function.Bijective (f.baseChange B) := by
  have h : Function.Bijective ((f.baseChange A).baseChange B) :=
    ((LinearEquiv.ofBijective _ hf).lTensor B).bijective
  rwa [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective,
    EquivLike.bijective_comp] at h

/-- The comparison `(A ⊗[R] M) ⊗[A] (A ⊗[R] N) ≃ A ⊗[R] (M ⊗[R] N)` distributing scalar
extension over a tensor product is natural in both tensor factors. -/
theorem TensorProduct.AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange
    {R A M N P Q : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q) :
    (distribBaseChange R A P Q).symm.toLinearMap ∘ₗ
        TensorProduct.map (f.baseChange A) (g.baseChange A) =
      (TensorProduct.map f g).baseChange A ∘ₗ (distribBaseChange R A M N).symm.toLinearMap := by
  refine TensorProduct.ext' fun x y => ?_
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [LinearMap.comp_apply, add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul b n => simp

open TensorProduct.AlgebraTensorModule in
/-- Distributing scalar extension over a tensor product commutes with linear maps in
both tensor factors. -/
theorem LinearMap.distribBaseChange_comp_baseChange_map
    {R A M N P Q : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q) :
    (distribBaseChange R A P Q).toLinearMap ∘ₗ (TensorProduct.map f g).baseChange A =
      TensorProduct.map (f.baseChange A) (g.baseChange A) ∘ₗ
        (distribBaseChange R A M N).toLinearMap := by
  refine LinearMap.ext fun x ↦ (distribBaseChange R A P Q).symm.injective ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    using (LinearMap.congr_fun (distribBaseChange_symm_comp_map_baseChange f g)
      (distribBaseChange R A M N x)).symm

open TensorProduct.AlgebraTensorModule in
/-- Scalar extension is compatible with tensoring a linear map `f : M → N ⊗[R] P` with `Q` on the
right: distributing and then applying the extended map is the three-factor distribution of the
extension of `f ⊗ Q`. -/
theorem LinearMap.rTensor_distribBaseChange
    {R A M N P Q : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] N ⊗[R] P) (t : A ⊗[R] (M ⊗[R] Q)) :
    ((distribBaseChange R A N P).toLinearMap ∘ₗ f.baseChange A).rTensor (A ⊗[R] Q)
        (distribBaseChange R A M Q t) =
      distribBaseChangeTriple R A N P Q ((f.rTensor Q).baseChange A t) := by
  rw [LinearMap.rTensor_comp_apply, distribBaseChangeTriple_apply]
  have h := LinearMap.congr_fun
    (f.distribBaseChange_comp_baseChange_map (A := A) (LinearMap.id : Q →ₗ[R] Q)) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_id,
    ← LinearMap.rTensor_def, ← LinearMap.rTensor_def] at h
  simp only [LinearEquiv.coe_toLinearMap] at h
  rw [← h]

open TensorProduct TensorProduct.AlgebraTensorModule in
/-- Applying `f.baseChange B ⊗ id` after distributing `b ⊗ t` and mapping the second factor by `φ`
agrees with applying `f ⊗ id` before distributing and mapping by `φ`. -/
theorem TensorProduct.rTensor_baseChange_lTensor_distribBaseChange
    {A B Ω Ω' M N : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    [AddCommMonoid Ω] [Module A Ω] [AddCommMonoid Ω'] [Module B Ω']
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    (φ : B ⊗[A] Ω →ₗ[B] Ω') (f : M →ₗ[A] N) (b : B) (t : M ⊗[A] Ω) :
    (f.baseChange B).rTensor Ω'
        (φ.lTensor (B ⊗[A] M) (distribBaseChange A B M Ω (b ⊗ₜ t))) =
      φ.lTensor (B ⊗[A] N)
        (distribBaseChange A B N Ω (b ⊗ₜ f.rTensor Ω t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul m ω => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Pure-tensor form of `distribBaseChange_symm_comp_map_baseChange`. -/
theorem TensorProduct.AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange
    {R A M N P Q : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (x : A ⊗[R] M) (y : A ⊗[R] N) :
    (distribBaseChange R A P Q).symm (f.baseChange A x ⊗ₜ[A] g.baseChange A y) =
      (TensorProduct.map f g).baseChange A ((distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) :=
  LinearMap.congr_fun (distribBaseChange_symm_comp_map_baseChange f g) (x ⊗ₜ[A] y)

namespace TensorProduct.AlgebraTensorModule

section CancelBaseChange

variable {R B P N N' : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  [AddCommMonoid P] [Module R P]
  [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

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

end CancelBaseChange

variable {R A M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

variable (R A M N) in
/-- The `A`-bilinear product `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)`, sending `x` and `y` to the
inverse of `distribBaseChange` at `x ⊗ y`; on pure tensors `a ⊗ m` and `b ⊗ n` it is
`a b ⊗ (m ⊗ n)`. See `tmulBaseChange_apply` and `tmulBaseChange_eq`. -/
noncomputable def tmulBaseChange : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A ⊗[R] (M ⊗[R] N) :=
  TensorProduct.curry (distribBaseChange R A M N).symm.toLinearMap

@[simp]
theorem tmulBaseChange_apply (x : A ⊗[R] M) (y : A ⊗[R] N) :
    tmulBaseChange R A M N x y = (distribBaseChange R A M N).symm (x ⊗ₜ[A] y) := (rfl)

variable (R A M N) in
/-- The product `tmulBaseChange` is the tensor product map followed by the inverse of
`distribBaseChange`. -/
theorem tmulBaseChange_eq :
    tmulBaseChange R A M N =
      (TensorProduct.mk A (A ⊗[R] M) (A ⊗[R] N)).compr₂
        (distribBaseChange R A M N).symm.toLinearMap := (rfl)

/-- The product `A ⊗[R] M × A ⊗[R] N → A ⊗[R] (M ⊗[R] N)` given by the inverse of
`distribBaseChange` is associative along the scalar extension of the associator. -/
theorem baseChange_assoc_distribBaseChange_symm_tmul (x : A ⊗[R] M) (y : A ⊗[R] N)
    (z : A ⊗[R] P) :
    (TensorProduct.assoc R M N P).toLinearMap.baseChange A
        ((distribBaseChange R A (M ⊗[R] N) P).symm
          ((distribBaseChange R A M N).symm (x ⊗ₜ[A] y) ⊗ₜ[A] z)) =
      (distribBaseChange R A M (N ⊗[R] P)).symm
        (x ⊗ₜ[A] (distribBaseChange R A N P).symm (y ⊗ₜ[A] z)) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂]
    | tmul b n =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
      | tmul d p => simp [mul_assoc]

/-- `1 ⊗ 1` is a left unit for the product given by the inverse of `distribBaseChange`, along
the scalar extension of the left unitor. -/
theorem baseChange_lid_distribBaseChange_symm_one_tmul (x : A ⊗[R] M) :
    (TensorProduct.lid R M).toLinearMap.baseChange A
        ((distribBaseChange R A R M).symm (((1 : A) ⊗ₜ[R] (1 : R)) ⊗ₜ[A] x)) = x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | tmul a m => simp

/-- `1 ⊗ 1` is a right unit for the product given by the inverse of `distribBaseChange`, along
the scalar extension of the right unitor. -/
theorem baseChange_rid_distribBaseChange_symm_tmul_one (x : A ⊗[R] M) :
    (TensorProduct.rid R M).toLinearMap.baseChange A
        ((distribBaseChange R A M R).symm (x ⊗ₜ[A] ((1 : A) ⊗ₜ[R] (1 : R)))) = x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m => simp

/-- Distributing scalar extension over a tensor product commutes with swapping the factors. -/
theorem comm_distribBaseChange (x : A ⊗[R] (M ⊗[R] N)) :
    TensorProduct.comm A (A ⊗[R] M) (A ⊗[R] N) (distribBaseChange R A M N x) =
      distribBaseChange R A N M ((TensorProduct.comm R M N).toLinearMap.baseChange A x) := by
  have h : (TensorProduct.comm A (A ⊗[R] M) (A ⊗[R] N)).toLinearMap ∘ₗ
        (distribBaseChange R A M N).toLinearMap =
      (distribBaseChange R A N M).toLinearMap ∘ₗ
        (TensorProduct.comm R M N).toLinearMap.baseChange A := by
    ext m n
    simp
  exact LinearMap.congr_fun h x

/-- `TensorProduct.AlgebraTensorModule.comm_distribBaseChange` on a pure tensor `a ⊗ z`. -/
theorem comm_distribBaseChange_tmul (a : A) (z : M ⊗[R] N) :
    TensorProduct.comm A (A ⊗[R] M) (A ⊗[R] N) (distribBaseChange R A M N (a ⊗ₜ[R] z)) =
      distribBaseChange R A N M (a ⊗ₜ[R] TensorProduct.comm R M N z) := by
  rw [comm_distribBaseChange, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]

/-- The product given by the inverse of `distribBaseChange` is commutative along the scalar
extension of the symmetry `M ⊗ N ≃ N ⊗ M`. -/
theorem baseChange_comm_distribBaseChange_symm_tmul (x : A ⊗[R] M) (y : A ⊗[R] N) :
    (TensorProduct.comm R M N).toLinearMap.baseChange A
        ((distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) =
      (distribBaseChange R A N M).symm (y ⊗ₜ[A] x) := by
  rw [LinearEquiv.eq_symm_apply, ← comm_distribBaseChange, LinearEquiv.apply_symm_apply,
    TensorProduct.comm_tmul]

/-- Over the ring `R` itself, the inverse of `distribBaseChange` becomes the identity of
`M ⊗[R] N` after the left unitors. -/
theorem lid_distribBaseChange_symm_tmul (x : R ⊗[R] M) (y : R ⊗[R] N) :
    TensorProduct.lid R (M ⊗[R] N) ((distribBaseChange R R M N).symm (x ⊗ₜ[R] y)) =
      TensorProduct.lid R M x ⊗ₜ[R] TensorProduct.lid R N y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul b n =>
      simp only [distribBaseChange_symm_tmul, TensorProduct.lid_tmul, TensorProduct.smul_tmul_smul]

end TensorProduct.AlgebraTensorModule

/-- Scalar extension of `m ↦ m ⊗ n`, followed by the distributivity equivalence, is
`v ↦ v ⊗ (1 ⊗ n)`. For `n = 1` in a bialgebra this says that base change carries the trivial
coaction to the trivial coaction. -/
theorem TensorProduct.AlgebraTensorModule.distribBaseChange_baseChange_mk_flip
    {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (n : N) (v : A ⊗[R] M) :
    distribBaseChange R A M N (((TensorProduct.mk R M N).flip n).baseChange A v) =
      v ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n) := by
  induction v using TensorProduct.inductionOn with
  | tmul a m => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, TensorProduct.add_tmul]

/-- On pure tensors, the comparison maps of scalar extensions along `f : A →ₐ[R] B` intertwine
the comparisons `(A ⊗ M) ⊗[A] (A ⊗ N) ≃ A ⊗ (M ⊗ N)` for the two scalar algebras. -/
theorem AlgHom.distribBaseChange_symm_rTensor_tmul {R A B M N : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : A →ₐ[R] B) (u : A ⊗[R] M) (v : A ⊗[R] N) :
    (AlgebraTensorModule.distribBaseChange R B M N).symm
        (LinearMap.rTensor M f.toLinearMap u ⊗ₜ[B] LinearMap.rTensor N f.toLinearMap v) =
      LinearMap.rTensor (M ⊗[R] N) f.toLinearMap
        ((AlgebraTensorModule.distribBaseChange R A M N).symm (u ⊗ₜ[A] v)) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, add_tmul, hu₁, hu₂]
  | tmul a m =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, tmul_add, hv₁, hv₂]
    | tmul b n =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        AlgebraTensorModule.distribBaseChange_symm_tmul, map_mul]

/-- The inverse of `distribBaseChange` is compatible with scalar extension in two steps: for
`R → A → B`, the inverses for `A → B` and for `R → A` compose to the inverse for `R → B`, along the
cancellations `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
theorem TensorProduct.AlgebraTensorModule.cancelBaseChange_distribBaseChange_symm_tmul
    {R A B M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (x : B ⊗[A] (A ⊗[R] M)) (y : B ⊗[A] (A ⊗[R] N)) :
    cancelBaseChange R A B B (M ⊗[R] N) ((distribBaseChange R A M N).symm.toLinearMap.baseChange B
        ((distribBaseChange A B (A ⊗[R] M) (A ⊗[R] N)).symm (x ⊗ₜ[B] y))) =
      (distribBaseChange R B M N).symm
        (cancelBaseChange R A B B M x ⊗ₜ[B] cancelBaseChange R A B B N y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul b x =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul c y =>
      simp only [distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
        LinearEquiv.coe_toLinearMap, cancelBaseChange_tmul_eq_smul_rTensor,
        TensorProduct.smul_tmul_smul, map_smul]
      rw [AlgHom.distribBaseChange_symm_rTensor_tmul (IsScalarTower.toAlgHom R A B)]

namespace TensorProduct

section NSMul

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  {T : Type*} [AddCommMonoid T] [Module R T]

/-- A natural multiple maps to scalar multiplication in the scalar extension. -/
theorem one_tmul_nsmul (k : ℕ) (x : T) :
    (1 : A) ⊗ₜ[R] (k • x) = (k : A) • ((1 : A) ⊗ₜ[R] x) := by
  simpa only [mk_apply, Nat.cast_smul_eq_nsmul] using map_nsmul (mk R A T 1) k x

/-- An equality of natural multiples gives an equality of scalar multiples of their images. -/
theorem natCast_smul_one_tmul_eq_of_nsmul_eq {a b : ℕ} {x y : T} (h : a • x = b • y) :
    (a : A) • ((1 : A) ⊗ₜ[R] x) = (b : A) • ((1 : A) ⊗ₜ[R] y) := by
  rw [← one_tmul_nsmul, ← one_tmul_nsmul, h]

end NSMul

section DivisionSemiring

variable {R A : Type*} [CommSemiring R] [DivisionSemiring A] [Algebra R A]
  {T : Type*} [AddCommMonoid T] [Module R T]

/-- A natural number invertible in `A` cancels across the tensor sign:
`(n q)⁻¹ ⊗ n • x = q⁻¹ ⊗ x`. -/
theorem inv_natCast_mul_tmul_nsmul {n : ℕ} (hn : (n : A) ≠ 0) (q : A) (x : T) :
    ((n : A) * q)⁻¹ ⊗ₜ[R] (n • x) = q⁻¹ ⊗ₜ[R] x := by
  rw [← Nat.cast_smul_eq_nsmul R, ← smul_tmul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul', mul_inv_rev,
    inv_mul_cancel_right₀ hn]

/-- A natural number invertible in `A` cancels across the tensor sign: `n⁻¹ ⊗ n • x = 1 ⊗ x`. -/
theorem inv_natCast_tmul_nsmul {n : ℕ} (hn : (n : A) ≠ 0) (x : T) :
    (n : A)⁻¹ ⊗ₜ[R] (n • x) = 1 ⊗ₜ[R] x := by
  simpa using inv_natCast_mul_tmul_nsmul (R := R) hn 1 x

end DivisionSemiring

/-- **Division by a numeral moves across a pure tensor**: `b ⊗ₜ n⁻¹x = ⅟n • (b ⊗ₜ x)` in
`B ⊗[K] V`, for an algebra `B` over a semifield `K` in which `n` is invertible. -/
theorem tmul_inv_ofNat_smul {K B V : Type*} [Semifield K] [Semiring B] [Algebra K B] (n : ℕ)
    [n.AtLeastTwo] [Invertible (ofNat(n) : B)] [AddCommMonoid V] [Module K V] (b : B) (x : V) :
    b ⊗ₜ[K] ((ofNat(n) : K)⁻¹ • x) = ⅟(ofNat(n) : B) • b ⊗ₜ[K] x := by
  rw [tmul_smul, ← algebraMap_smul B (ofNat(n) : K)⁻¹, TauCeti.map_inv_ofNat]

end TensorProduct

/-- In `R ⊗[B] M`, for a subring `B` of `R`, an element `r ∈ B` can be moved across the tensor
sign: `r ⊗ m = 1 ⊗ r • m`. -/
theorem TensorProduct.tmul_eq_one_tmul_smul_of_mem {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] {B : Subring R} {r : R} (hr : r ∈ B) (m : M) :
    r ⊗ₜ[B] m = (1 : R) ⊗ₜ (r • m) := by
  simpa [Subring.smul_def] using smul_tmul (⟨r, hr⟩ : B) (1 : R) m

/-- If `a • x` lies in a submodule `N` and `a` becomes a unit in the algebra `A`, then `1 ⊗ₜ x`
lies in the base change of `N` to `A`. -/
theorem Submodule.one_tmul_mem_baseChange_of_smul_mem {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] (N : Submodule R M) {a : R}
    (ha : IsUnit (algebraMap R A a)) {x : M} (hx : a • x ∈ N) :
    (1 : A) ⊗ₜ x ∈ N.baseChange A := by
  -- `a` acts on `A ⊗[R] M` through the unit `algebraMap R A a`, and `a • (1 ⊗ₜ x) = 1 ⊗ₜ (a • x)`.
  rw [← (N.baseChange A).smul_mem_iff' ha.unit, Units.smul_def, IsUnit.unit_spec, algebraMap_smul,
    ← tmul_smul]
  exact tmul_mem_baseChange_of_mem 1 hx

/-- A semilinear map `f` out of `S ⊗[R] M` sends the base change of a submodule `p` into a submodule
`q` if `f (1 ⊗ₜ x) ∈ q` for every `x ∈ p`. -/
theorem LinearMap.map_mem_of_mem_baseChange {R S T M N : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [Semiring T] {σ : S →+* T} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module T N] (f : S ⊗[R] M →ₛₗ[σ] N) {p : Submodule R M} {q : Submodule T N}
    (h : ∀ x ∈ p, f (1 ⊗ₜ x) ∈ q) {z : S ⊗[R] M} (hz : z ∈ p.baseChange S) : f z ∈ q := by
  rw [← Submodule.mem_comap]
  refine Submodule.baseChange_le_iff_le_comap.mpr (fun x hx ↦ ?_) hz
  rw [Submodule.mem_comap, TensorProduct.mk_apply, Submodule.restrictScalars_mem,
    Submodule.mem_comap]
  exact h x hx

/-- If `e : R ⊗[R] M → M'` sends `1 ⊗ x` to `f x`, it carries the base change of a submodule along
the identity of `R` onto its image under `f`. -/
theorem Submodule.map_baseChange_self {R M M' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] (e : R ⊗[R] M →ₗ[R] M') (f : M →ₗ[R] M')
    (h : ∀ x, e (1 ⊗ₜ x) = f x) (N : Submodule R M) : (N.baseChange R).map e = N.map f := by
  rw [baseChange_eq_span, map_span, map_coe, Set.image_image, ← span_eq (N.map f), map_coe]
  simp only [TensorProduct.mk_apply, h]

/-- **Base change of submodules along a tower** `R → K → A`: if `K`-linear and `A`-linear maps
`e : K ⊗[R] M → M'`, `e' : A ⊗[K] M' → M''` and `e'' : A ⊗[R] M → M''` satisfy
`e' (1 ⊗ e (1 ⊗ x)) = e'' (1 ⊗ x)`, then the iterated base change of a submodule has the same image
in `M''` as its base change to `A`. -/
theorem Submodule.map_baseChange_baseChange {R K A M M' M'' : Type*} [CommSemiring R]
    [CommSemiring K] [CommSemiring A] [Algebra R K] [Algebra R A] [Algebra K A] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module K M'] [AddCommMonoid M''] [Module A M'']
    (e : K ⊗[R] M →ₗ[K] M') (e' : A ⊗[K] M' →ₗ[A] M'') (e'' : A ⊗[R] M →ₗ[A] M'')
    (h : ∀ x, e' (1 ⊗ₜ e (1 ⊗ₜ x)) = e'' (1 ⊗ₜ x)) (N : Submodule R M) :
    (((N.baseChange K).map e).baseChange A).map e' = (N.baseChange A).map e'' := by
  rw [baseChange_eq_span K N, map_span, baseChange_span, map_span, baseChange_eq_span A N, map_span]
  simp only [map_coe, Set.image_image, TensorProduct.mk_apply, h]

/-- Along a tower `R → K → A`, cancelling the base change `A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M` carries
`(N_K)_A` onto `N_A`. -/
@[simp]
theorem Submodule.map_cancelBaseChange_baseChange_baseChange {R K M : Type*} [CommSemiring R]
    [CommSemiring K] [Algebra R K] [AddCommMonoid M] [Module R M] (N : Submodule R M)
    (A : Type*) [CommSemiring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A] :
    ((N.baseChange K).baseChange A).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R K A A M).toLinearMap =
      N.baseChange A := by
  simpa using map_baseChange_baseChange (K := K) (A := A) .id
    (AlgebraTensorModule.cancelBaseChange R K A A M).toLinearMap .id (by simp) N

/-- Along a tower `R → K → A`, cancelling the base change `A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M` carries
the base change of a submodule `N` of `K ⊗[R] M` onto the `A`-span of the image of `N` under
`K ⊗[R] M → A ⊗[R] M`. -/
theorem Submodule.map_cancelBaseChange_baseChange {R K M : Type*} [CommSemiring R]
    [CommSemiring K] [Algebra R K] [AddCommMonoid M] [Module R M] (A : Type*) [CommSemiring A]
    [Algebra R A] [Algebra K A] [IsScalarTower R K A] (N : Submodule K (K ⊗[R] M)) :
    (N.baseChange A).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R K A A M).toLinearMap =
      span A ((IsScalarTower.toAlgHom R K A).toLinearMap.rTensor M '' N) := by
  rw [baseChange_eq_span, map_span, map_coe, ← Set.image_comp]
  refine congrArg (span A) (Set.image_congr fun x _ ↦ ?_)
  simp [AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]

/-- Base change preserves left inverses: if `f ∘ₗ g = id`, then `f.baseChange A` is a left
inverse of `g.baseChange A`. -/
theorem LinearMap.baseChange_leftInverse {R A M N : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : N →ₗ[R] M} {g : M →ₗ[R] N} (h : f ∘ₗ g = .id) :
    Function.LeftInverse (f.baseChange A) (g.baseChange A) := fun z ↦ by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_id,
    LinearMap.id_apply]

namespace TensorProduct.AlgebraTensorModule

section ScalarIsogeny

variable {S : Type*} (K : Type*) [CommSemiring S] [CommSemiring K] [Algebra S K]
  {P Q : Type*} [AddCommMonoid P] [Module S P] [AddCommMonoid Q] [Module S Q]
  (N : Type*) [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N] {s : S}

/-- If `g ∘ₗ f = s • id`, then after tensoring on the left with a `K`-module `N` over `S` the
base changes compose to scalar multiplication by `algebraMap S K s`. -/
theorem lTensor_comp_lTensor_eq_smul_id {f : P →ₗ[S] Q} {g : Q →ₗ[S] P}
    (hgf : g ∘ₗ f = s • LinearMap.id) :
    lTensor K N g ∘ₗ lTensor K N f = algebraMap S K s • LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro n p
  have hcomp := LinearMap.congr_fun hgf p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp ⊢
  rw [lTensor_tmul, lTensor_tmul, hcomp, tmul_smul, ← algebraMap_smul K s]

/-- If `S`-linear maps `f` and `g` compose to `s • id` in both orders and `algebraMap S K s` is a
unit, then tensoring on the left with a `K`-module `N` over `S` turns `f` into a `K`-linear
equivalence `N ⊗[S] P ≃ₗ[K] N ⊗[S] Q`, with inverse `(algebraMap S K s)⁻¹ • lTensor K N g`. -/
noncomputable def lTensorEquivOfCompEqSmul (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) : N ⊗[S] P ≃ₗ[K] N ⊗[S] Q :=
  LinearEquiv.ofLinearMap (lTensor K N f) ((hu.unit⁻¹ : Kˣ) • lTensor K N g)
    (by rw [LinearMap.comp_smul, lTensor_comp_lTensor_eq_smul_id K N hfg, ← smul_assoc, hu.inv_smul,
      one_smul])
    (by rw [LinearMap.smul_comp, lTensor_comp_lTensor_eq_smul_id K N hgf, ← smul_assoc, hu.inv_smul,
      one_smul])

@[simp]
theorem lTensorEquivOfCompEqSmul_toLinearMap (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) :
    (lTensorEquivOfCompEqSmul K N f g hgf hfg hu).toLinearMap = lTensor K N f :=
  (rfl)

@[simp]
theorem lTensorEquivOfCompEqSmul_apply (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) (x : N ⊗[S] P) :
    lTensorEquivOfCompEqSmul K N f g hgf hfg hu x = lTensor K N f x :=
  (rfl)

@[simp]
theorem lTensorEquivOfCompEqSmul_symm_apply (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) (x : N ⊗[S] Q) :
    (lTensorEquivOfCompEqSmul K N f g hgf hfg hu).symm x =
      (hu.unit⁻¹ : Kˣ) • lTensor K N g x :=
  (rfl)

/-- The inverse of `lTensorEquivOfCompEqSmul`, written with any unit `u` whose value is
`algebraMap S K s`. -/
theorem lTensorEquivOfCompEqSmul_symm_apply_of_val_eq (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (hgf : g ∘ₗ f = s • LinearMap.id) (hfg : f ∘ₗ g = s • LinearMap.id)
    (hu : IsUnit (algebraMap S K s)) (u : Kˣ) (hu' : (u : K) = algebraMap S K s)
    (x : N ⊗[S] Q) :
    (lTensorEquivOfCompEqSmul K N f g hgf hfg hu).symm x = u⁻¹ • lTensor K N g x := by
  rw [lTensorEquivOfCompEqSmul_symm_apply,
    show hu.unit = u from Units.ext (hu.unit_spec.trans hu'.symm)]

end ScalarIsogeny

end TensorProduct.AlgebraTensorModule

/-- Base change commutes with finite sums of linear maps. -/
@[simp]
theorem LinearMap.baseChange_sum {R A M N κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (s : Finset κ)
    (f : κ → M →ₗ[R] N) : (∑ i ∈ s, f i).baseChange A = ∑ i ∈ s, (f i).baseChange A :=
  map_sum (LinearMap.baseChangeHom R A M N) f s

section Semilinear

variable {R S T M V : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring T]
  {σ : S →+* T} [AddCommMonoid M] [Module R M] [AddCommMonoid V] [Module T V]

private def liftBaseChangeSemilinearAux (f : M →ₛₗ[σ.comp (algebraMap R S)] V) :
    { g : (S ⊗[R] M) →ₛₗ[σ] V // ∀ s m, g (s ⊗ₜ[R] m) = σ s • f m } :=
  letI : Module S V := Module.compHom V σ
  letI : Module R V := Module.compHom V (algebraMap R S)
  haveI : IsScalarTower R S V := IsScalarTower.of_compHom R S V
  let f' : M →ₗ[R] V :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun r m ↦ (f.map_smulₛₗ r m).trans
        ((MulAction.compHom_smul_def σ.toMonoidHom (algebraMap R S r) (f m)).symm.trans
          (MulAction.compHom_smul_def (algebraMap R S : R →* S) r (f m)).symm) }
  let g : @LinearMap S S _ _ (RingHom.id S) (S ⊗[R] M) V _ _ _ (Module.compHom V σ) :=
    AlgebraTensorModule.lift ((LinearMap.ringLmapEquivSelf S ℕ (M →ₗ[R] V)).symm f')
  ⟨{ toFun := g, map_add' := g.map_add, map_smul' := fun s z ↦ (g.map_smul s z).trans
      (MulAction.compHom_smul_def σ.toMonoidHom s (g z)) },
   fun s m ↦ by
     dsimp only [g, f']
     rw [LinearMap.coe_mk, AddHom.coe_mk, AlgebraTensorModule.lift_tmul,
       LinearMap.ringLmapEquivSelf_symm_apply]
     exact MulAction.compHom_smul_def σ.toMonoidHom s (f m)⟩

/-- Lift `f : M →ₛₗ[σ.comp (algebraMap R S)] V` to `(S ⊗[R] M) →ₛₗ[σ] V` via `s ⊗ₜ m ↦ σ s • f m`,
generalizing Mathlib's linear construction `LinearMap.liftBaseChangeEquiv`. -/
def LinearMap.liftBaseChangeSemilinear (f : M →ₛₗ[σ.comp (algebraMap R S)] V) :
    (S ⊗[R] M) →ₛₗ[σ] V :=
  (liftBaseChangeSemilinearAux f).val

@[simp]
theorem LinearMap.liftBaseChangeSemilinear_tmul (f : M →ₛₗ[σ.comp (algebraMap R S)] V) (s : S)
    (m : M) : f.liftBaseChangeSemilinear (s ⊗ₜ[R] m) = σ s • f m :=
  (liftBaseChangeSemilinearAux f).property s m

/-- Two `σ`-semilinear maps out of `S ⊗[R] M` are equal if they agree on every `1 ⊗ₜ[R] m`. -/
theorem LinearMap.ext_one_tmul {g₁ g₂ : (S ⊗[R] M) →ₛₗ[σ] V}
    (h : ∀ m : M, g₁ (1 ⊗ₜ[R] m) = g₂ (1 ⊗ₜ[R] m)) : g₁ = g₂ := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul s m => rw [TensorProduct.tmul_eq_smul_one_tmul, map_smulₛₗ, map_smulₛₗ, h]
  | add x y hx hy => simp [hx, hy]

/-- Two `σ`-semilinear maps out of `S ⊗[R] M` are equal if they agree after the comparison
`f ⊗ id : A ⊗[R] M → S ⊗[R] M` for an algebra map `f : A →ₐ[R] S`: its image contains every
`1 ⊗ₜ[R] m`. -/
theorem LinearMap.ext_of_comp_rTensor {A : Type*} [Semiring A] [Algebra R A] (f : A →ₐ[R] S)
    {g₁ g₂ : (S ⊗[R] M) →ₛₗ[σ] V}
    (h : ∀ x, g₁ (f.toLinearMap.rTensor M x) = g₂ (f.toLinearMap.rTensor M x)) : g₁ = g₂ :=
  LinearMap.ext_one_tmul fun m ↦ by
    simpa only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using h (1 ⊗ₜ m)

/-- Two `σ`-semilinear maps out of `S ⊗[R] (M ⊗[R] N)` are equal if they agree on every
`1 ⊗ₜ[R] (m ⊗ₜ[R] n)`. -/
theorem LinearMap.ext_one_tmul_tmul {N : Type*} [AddCommMonoid N] [Module R N]
    {g₁ g₂ : (S ⊗[R] (M ⊗[R] N)) →ₛₗ[σ] V}
    (h : ∀ (m : M) (n : N), g₁ (1 ⊗ₜ[R] (m ⊗ₜ[R] n)) = g₂ (1 ⊗ₜ[R] (m ⊗ₜ[R] n))) : g₁ = g₂ :=
  LinearMap.ext_one_tmul fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact h m n
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- Universal property of `LinearMap.liftBaseChangeSemilinear`. -/
theorem LinearMap.eq_liftBaseChangeSemilinear_iff {f : M →ₛₗ[σ.comp (algebraMap R S)] V}
    {g : (S ⊗[R] M) →ₛₗ[σ] V} :
    g = f.liftBaseChangeSemilinear ↔ ∀ m : M, g (1 ⊗ₜ[R] m) = f m :=
  ⟨fun hg m ↦ by simp [hg], fun h ↦ LinearMap.ext_one_tmul fun m ↦ by simp [h]⟩

/-- The semilinear extension of `0` is `0`. -/
@[simp]
theorem LinearMap.liftBaseChangeSemilinear_zero :
    (0 : M →ₛₗ[σ.comp (algebraMap R S)] V).liftBaseChangeSemilinear = 0 :=
  (LinearMap.eq_liftBaseChangeSemilinear_iff.mpr fun _ ↦ by simp).symm

/-- The semilinear extension is additive. -/
@[simp]
theorem LinearMap.liftBaseChangeSemilinear_add (f g : M →ₛₗ[σ.comp (algebraMap R S)] V) :
    (f + g).liftBaseChangeSemilinear = f.liftBaseChangeSemilinear + g.liftBaseChangeSemilinear :=
  (LinearMap.eq_liftBaseChangeSemilinear_iff.mpr fun m ↦ by simp).symm

/-- The semilinear extension of `f ∘ l` is the extension of `f` composed with the scalar extension
of `l`. -/
theorem LinearMap.liftBaseChangeSemilinear_comp {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₛₗ[σ.comp (algebraMap R S)] V) (l : N →ₗ[R] M) :
    (f ∘ₛₗ l).liftBaseChangeSemilinear = f.liftBaseChangeSemilinear ∘ₛₗ l.baseChange S :=
  (LinearMap.eq_liftBaseChangeSemilinear_iff.mpr fun m ↦ by simp).symm

/-- Evaluating `F : V →ₗ[T] T` on `f.liftBaseChangeSemilinear z` agrees with `σ (φ z)` whenever
they agree on every `1 ⊗ₜ[R] m`. -/
theorem LinearMap.apply_liftBaseChangeSemilinear (f : M →ₛₗ[σ.comp (algebraMap R S)] V)
    (F : V →ₗ[T] T) (φ : (S ⊗[R] M) →ₗ[S] S)
    (hF : ∀ m : M, F (f m) = σ (φ (1 ⊗ₜ[R] m))) (z : S ⊗[R] M) :
    F (f.liftBaseChangeSemilinear z) = σ (φ z) := by
  let g₁ : (S ⊗[R] M) →ₛₗ[σ] T := F.comp f.liftBaseChangeSemilinear
  let g₂ : (S ⊗[R] M) →ₛₗ[σ] T := σ.toSemilinearMap.comp φ
  exact LinearMap.congr_fun (LinearMap.ext_one_tmul (g₁ := g₁) (g₂ := g₂) fun m ↦ by
    simpa [g₁, g₂] using hF m) z

end Semilinear

/-- The semilinear extension commutes with scalars of a commutative target ring. -/
@[simp]
theorem LinearMap.liftBaseChangeSemilinear_smul {R S T M V : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [CommSemiring T] {σ : S →+* T} [AddCommMonoid M] [Module R M] [AddCommMonoid V]
    [Module T V] (c : T) (f : M →ₛₗ[σ.comp (algebraMap R S)] V) :
    (c • f).liftBaseChangeSemilinear = c • f.liftBaseChangeSemilinear :=
  (LinearMap.eq_liftBaseChangeSemilinear_iff.mpr fun m ↦ by simp).symm

/-- Two maps `S ⊗[R] M → S ⊗[R] N → P`, semilinear in the first variable and linear in the
second, are equal if they agree on all pairs `1 ⊗ m`, `1 ⊗ n`. -/
theorem LinearMap.ext_one_tmul₂ {R S M N P : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module S P]
    {σ : S →+* S} {g₁ g₂ : (S ⊗[R] M) →ₛₗ[σ] (S ⊗[R] N) →ₗ[S] P}
    (h : ∀ m n, g₁ (1 ⊗ₜ m) (1 ⊗ₜ n) = g₂ (1 ⊗ₜ m) (1 ⊗ₜ n)) : g₁ = g₂ :=
  LinearMap.ext_one_tmul fun m ↦ LinearMap.ext_one_tmul fun n ↦ h m n

section AddMonoidHomSemilinear

variable {S T X V : Type*} [Ring S] [Ring T] [AddCommGroup X] [AddCommGroup V] [Module T V]

/-- Lift `f : X →+ V` across `S ⊗[ℤ] X` along `σ : S →+* T` via `s ⊗ₜ x ↦ σ s • f x`. -/
def AddMonoidHom.liftBaseChangeSemilinear (f : X →+ V) (σ : S →+* T) : (S ⊗[ℤ] X) →ₛₗ[σ] V :=
  LinearMap.liftBaseChangeSemilinear (R := ℤ) (σ := σ)
    { toFun := f.toIntLinearMap
      map_add' := f.toIntLinearMap.map_add
      map_smul' n x := by
        rw [eq_intCast, Int.cast_smul_eq_zsmul]
        exact f.toIntLinearMap.map_smul n x }

@[simp]
theorem AddMonoidHom.liftBaseChangeSemilinear_tmul (f : X →+ V) (σ : S →+* T) (s : S) (x : X) :
    f.liftBaseChangeSemilinear σ (s ⊗ₜ[ℤ] x) = σ s • f x :=
  LinearMap.liftBaseChangeSemilinear_tmul _ _ _

/-- Composing `AddMonoidHom.liftBaseChangeSemilinear` with `x ↦ 1 ⊗ₜ x` recovers `f`. -/
@[simp]
theorem AddMonoidHom.liftBaseChangeSemilinear_comp_mk (f : X →+ V) (σ : S →+* T) :
    (f.liftBaseChangeSemilinear σ).toAddMonoidHom.comp (TensorProduct.mk ℤ S X 1).toAddMonoidHom =
      f := by
  ext x
  simp [TensorProduct.mk_apply]

/-- Evaluating `f.liftBaseChangeSemilinear σ` on `TensorProduct.mk ℤ S X 1 x` recovers `f x`. -/
theorem AddMonoidHom.liftBaseChangeSemilinear_mk_one (f : X →+ V) (σ : S →+* T) (x : X) :
    f.liftBaseChangeSemilinear σ (TensorProduct.mk ℤ S X 1 x) = f x :=
  DFunLike.congr_fun (f.liftBaseChangeSemilinear_comp_mk σ) x

/-- Universal property of `AddMonoidHom.liftBaseChangeSemilinear`. -/
theorem AddMonoidHom.eq_liftBaseChangeSemilinear_iff {f : X →+ V} {σ : S →+* T}
    {g : (S ⊗[ℤ] X) →ₛₗ[σ] V} :
    g = f.liftBaseChangeSemilinear σ ↔ ∀ x : X, g (1 ⊗ₜ[ℤ] x) = f x :=
  LinearMap.eq_liftBaseChangeSemilinear_iff

/-- Additive homomorphisms into an `S`-module are determined by their values on a set whose
images under `x ↦ 1 ⊗ₜ x` span `S ⊗[ℤ] X` over `S`. -/
theorem AddMonoidHom.ext_on_of_span_one_tmul_eq_top [Module S V] {f g : X →+ V} {s : Set X}
    (hspan : Submodule.span S ((fun x : X ↦ (1 : S) ⊗ₜ[ℤ] x) '' s) = ⊤)
    (h : Set.EqOn f g s) : f = g := by
  have hlift : f.liftBaseChangeSemilinear (RingHom.id S) =
      g.liftBaseChangeSemilinear (RingHom.id S) := by
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using h hx
  ext x
  simpa using DFunLike.congr_fun hlift ((1 : S) ⊗ₜ[ℤ] x)

/-- Evaluating `F : V →ₗ[T] T` on `f.liftBaseChangeSemilinear σ z` agrees with `σ (φ z)` whenever
they agree on every `1 ⊗ₜ[ℤ] x`. -/
theorem AddMonoidHom.apply_liftBaseChangeSemilinear (f : X →+ V) (σ : S →+* T)
    (F : V →ₗ[T] T) (φ : (S ⊗[ℤ] X) →ₗ[S] S)
    (hF : ∀ x : X, F (f x) = σ (φ (1 ⊗ₜ[ℤ] x))) (z : S ⊗[ℤ] X) :
    F (f.liftBaseChangeSemilinear σ z) = σ (φ z) :=
  LinearMap.apply_liftBaseChangeSemilinear _ F φ hF z

end AddMonoidHomSemilinear

/-- When the coefficient homomorphism `F → K` is surjective, restricting a linear map
to `F` does not affect injectivity of its scalar extension to `E`. -/
theorem LinearMap.injective_liftBaseChange_restrictScalars_iff {F K E D W : Type*}
    [CommSemiring F] [CommSemiring K] [CommSemiring E] [Algebra F K] [Algebra F E]
    [Algebra K E] [IsScalarTower F K E] [AddCommMonoid D] [Module F D] [Module K D]
    [IsScalarTower F K D] [AddCommMonoid W] [Module F W] [Module K W] [Module E W]
    [IsScalarTower F K W] [IsScalarTower F E W] [IsScalarTower K E W]
    (l : D →ₗ[K] W) (hq : Function.Surjective (algebraMap F K)) :
    Function.Injective ((l.restrictScalars F).liftBaseChange E) ↔
      Function.Injective (l.liftBaseChange E) := by
  have : TensorProduct.CompatibleSMul F K E D := .of_algebraMap_surjective E D hq
  let e := equivOfCompatibleSMul F K E E D
  let i := (l.restrictScalars F).liftBaseChange E
  have he : i.comp e.toLinearMap = l.liftBaseChange E := by
    apply AlgebraTensorModule.ext
    intro a x
    exact (congrArg i (mapOfCompatibleSMul_tmul F K E E D a x)).trans
      (LinearMap.liftBaseChange_tmul ..)
  rw [← he, LinearMap.coe_comp]
  exact (Function.Injective.of_comp_iff' i e.bijective).symm

/-- The `A`-linear map `A ⊗[R] R → M` that sends `1 ⊗ 1` to `x` is zero exactly when `x` is. -/
@[simp]
theorem LinearMap.toSpanSingleton_comp_rid_eq_zero_iff {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module A M] {x : M} :
    LinearMap.toSpanSingleton A M x ∘ₗ (AlgebraTensorModule.rid R A A).toLinearMap = 0 ↔
      x = 0 := by
  refine ⟨fun h ↦ by simpa using LinearMap.congr_fun h (1 ⊗ₜ 1), fun h ↦ ?_⟩
  rw [(LinearMap.toSpanSingleton_eq_zero_iff A M).2 h, LinearMap.zero_comp]

namespace TauCeti

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M] [Module R M] [IsScalarTower R A M]

/-- The action map `A ⊗[R] M →ₗ[A] M`, `a ⊗ m ↦ a • m`, of a module `M` over an `R`-algebra `A`
that need not be commutative. -/
noncomputable def tensorSMul : A ⊗[R] M →ₗ[A] M :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton A (M →ₗ[R] M) LinearMap.id)

variable {R A M}

/-- The action map on a pure tensor. -/
@[simp]
theorem tensorSMul_tmul (a : A) (m : M) : tensorSMul R A M (a ⊗ₜ m) = a • m := by
  simp [tensorSMul]

end TauCeti
