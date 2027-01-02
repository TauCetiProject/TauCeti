/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Logic.Small.Basic
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Functoriality of the forced unitization

A nonunital algebra `A` is a two-sided ideal of its forced unitization: `(r, a) * a'` is
`r • a' + a * a'` in `A`, and `a' * (r, a)` is `r • a' + a' * a`.

A homomorphism of nonunital algebras `f : A →ₙₐ[R] B` induces a unital algebra homomorphism
`Unitization R A →ₐ[R] Unitization R B`, sending `(r, a)` to `(r, f a)`. This is the non-star
counterpart of Mathlib's `Unitization.starMap`, and it is functorial. A linear map `φ : A → B`
and a scalar `t : R` give the linear map `(r, a) ↦ (t r, φ a)` of unitizations.

For a unital algebra `B`, the forced unitization is the product algebra `B × R`, through
`(r, b) ↦ (r • 1 + b, r)`: forcing a new unit onto `B` adds a copy of the scalars.

For a unital algebra `B`, the map `x ↦ 1 + (x - 1_B)` is a unital multiplicative map
`B → Unitization R B` (a star monoid homomorphism when `B` is a star algebra). It acts on
`B ⊆ Unitization R B` by multiplication as `x` does, so it carries unitaries of `B` to unitaries
of the unitization implementing the same conjugation on `B`.

Star projections of a non-unital star algebra `A` that are conjugate by a unitary `u` of its
unitization are Murray–von Neumann equivalent in `A`, through the partial isometry `u * p ∈ A`.

## Main declarations

* `Unitization.mul_inr`, `Unitization.inr_mul_eq_inr`: `A` is a two-sided ideal of
  `Unitization R A`.
* `Unitization.inr_snd_of_fst_eq_zero`: an element with scalar part `0` lies in `A`.
* `Unitization.inr_sum`: the inclusion of `A` commutes with finite sums.
* `Unitization.smul_eq_fst_smul_add`: the action of `(r, a)` on a module over `Unitization R A` is
  the sum of the actions of `r` and `a`.
* `Unitization.addSubgroupClosure_range_inl_union_range_inr`: `R` and `A` generate the unitization
  as an additive group.
* `Unitization.exact_inr_fst`: the unitization extension `0 → A → A⁺ → R → 0` is exact in the
  middle. `Unitization.exact_inrNonUnitalStarAlgHom_fstStarAlgHom` and
  `Unitization.fstStarAlgHom_comp_ofId` say, for the star homomorphisms, that it is exact and split
  by the scalar inclusion.
* `Unitization.instSmall`: the unitization of `w`-small types is `w`-small.
* `Unitization.instModuleFinite`: the unitization of finite modules is a finite module.
* `Unitization.instModuleFree`: the unitization of free modules is free.
* `Unitization.instModuleMulOpposite`: `A` is a right `Unitization R A`-module, by
  `a • x = x.fst • a + a * x.snd` (`Unitization.inr_op_smul`).
* `Unitization.conjStar`: the element `u * x * star u` of `A`, for `u` in the unitization and
  `x : A`, with `Unitization.inr_conjStar`, `Unitization.conjStar_mul`,
  `Unitization.conjStar_smul`, `Unitization.star_conjStar`, `Unitization.map_conjStar`,
  `IsSelfAdjoint.conjStar` and `Unitization.conjStar_nonneg`.
* `Unitization.map`: the unital algebra homomorphism induced on forced unitizations.
* `Unitization.map_id`, `Unitization.map_comp`: functoriality.
* `Unitization.fstHom_comp_map`: the induced map preserves the augmentation.
* `Unitization.map_surjective`: the induced map of a surjective homomorphism is surjective.
* `Unitization.linearMap`: the extension `(r, a) ↦ (t r, φ a)` of a linear map to the
  unitizations.
* `Unitization.mapScalars`: for an algebra `R → S` and an `S`-algebra `A`, the map
  `Unitization R A → Unitization S A`, `(r, a) ↦ (algebraMap R S r, a)`.
* `Unitization.fstHom_comp_mapScalars`, `Unitization.mapScalars_map`: change of scalars lies over
  `algebraMap R S` on the augmentations and commutes with `Unitization.map`.
* `Unitization.eq_of_fst_eq_of_mapScalars_eq`, `Unitization.exists_fst_eq_and_mapScalars_eq`:
  `Unitization R A` is the fibre product of `R` and `Unitization S A` over `S`.
* `Unitization.fstStarAlgHom`: the augmentation `(r, a) ↦ r` as a star algebra homomorphism.
* `Unitization.fstAlgEquivOfSubsingleton`, `Unitization.fstStarAlgEquivOfSubsingleton`: when `A`
  is a subsingleton, the augmentation `Unitization.fstHom` upgrades to an algebra (or `⋆`-algebra)
  equivalence onto `R`.
* `Unitization.traceExtension`: the extension `(r, a) ↦ g r + f a` of an additive map `f` on `A`
  to the unitization, tracial when `f` is (`Unitization.traceExtension_mul_comm`).
* `Unitization.prodAlgEquiv`: for a unital algebra `A`, the splitting
  `Unitization R A ≃ₐ[R] A × R`, `(r, a) ↦ (r • 1 + a, r)`, whose components are the lift of the
  identity and the augmentation (`Unitization.fst_comp_prodAlgEquiv`,
  `Unitization.snd_comp_prodAlgEquiv`).
* `Unitization.starLift_comp_inr`: the lift of a star homomorphism restricts to it on `A`.
* `Unitization.mem_range_starMap_iff`: the image of `Unitization.starMap φ` consists of the
  elements whose component in the nonunital algebra lies in the image of `φ`.
* `Unitization.starMap_zero_apply`: the zero star homomorphism induces the scalar part
  `(r, a) ↦ (r, 0)` on unitizations.
* `Unitization.prodStarAlgEquiv`: for a unital star algebra `A`, the splitting
  `Unitization R A ≃⋆ₐ[R] A × R`, `(r, a) ↦ (r • 1 + a, r)`.
* `Unitization.starMap_comp_starMap_of_comp_eq`: `Unitization.starMap` sends commutative squares
  of star homomorphisms to commutative squares.
* `Unitization.directedSystem_starMap`: the unitizations of a directed system of star algebras
  form a directed system.
* `Unitization.oneAddInrSubOne`: for unital `B`, the star monoid homomorphism
  `x ↦ 1 + (x - 1_B)` from `B` to its unitization.
* `IsStarProjection.exists_star_mul_self_eq_of_star_mul_self_eq_unitization`: a projection `p` and
  an idempotent `q` of a non-unital star algebra with `u⋆u = p` and `uu⋆ = q` for some `u` in its
  unitization are Murray–von Neumann equivalent.
* `IsStarProjection.exists_star_mul_self_eq_of_mem_unitary_unitization`: projections of a
  non-unital star algebra that are conjugate by a unitary of its unitization are Murray–von
  Neumann equivalent.
-/

public section

universe w

namespace Unitization

/-- A nonunital algebra `A` is a left ideal of its unitization: `x * a` lies in `A`, with value
`x.fst • a + x.snd * a`. -/
theorem mul_inr {R A : Type*} [MulZeroClass R] [NonUnitalNonAssocSemiring A]
    [SMulWithZero R A] (x : Unitization R A) (a : A) : x * inr a = inr (x.fst • a + x.snd * a) :=
  Unitization.ext (by simp) (by simp)

/-- A nonunital algebra `A` is a right ideal of its unitization: `a * x` lies in `A`, with value
`x.fst • a + a * x.snd`. This mirrors `Unitization.mul_inr`; the name `Unitization.inr_mul` is
Mathlib's statement that `inr` is multiplicative. -/
theorem inr_mul_eq_inr {R A : Type*} [MulZeroClass R] [NonUnitalNonAssocSemiring A]
    [SMulWithZero R A] (a : A) (x : Unitization R A) :
    (inr a : Unitization R A) * x = inr (x.fst • a + a * x.snd) :=
  Unitization.ext (by simp) (by simp)

/-- An element of the unitization with scalar part `0` is the image of its `A`-part. -/
theorem inr_snd_of_fst_eq_zero {R A : Type*} [Zero R] {w : Unitization R A} (h : w.fst = 0) :
    (inr w.snd : Unitization R A) = w :=
  Unitization.ext (by simp [h]) rfl

/-- The inclusion of `A` into its unitization commutes with finite sums. -/
@[simp, norm_cast]
theorem inr_sum {ι R A : Type*} [AddCommMonoid R] [AddCommMonoid A] (s : Finset ι) (f : ι → A) :
    ((∑ i ∈ s, f i : A) : Unitization R A) = ∑ i ∈ s, (f i : Unitization R A) :=
  map_sum (⟨⟨(↑), inr_zero R⟩, inr_add R⟩ : A →+ Unitization R A) f s

/-- The unitization `R ⊕ A` is generated by `R` and `A` as an additive group. -/
theorem addSubgroupClosure_range_inl_union_range_inr {R A : Type*} [AddGroup R] [AddGroup A] :
    AddSubgroup.closure (Set.range (inl : R → Unitization R A) ∪ Set.range inr) = ⊤ :=
  eq_top_iff.2 fun x _ ↦ inl_fst_add_inr_snd_eq x ▸
    add_mem (AddSubgroup.subset_closure (.inl ⟨_, rfl⟩))
      (AddSubgroup.subset_closure (.inr ⟨_, rfl⟩))

/-- The action of `(r, a)` on a module over the unitization is the sum of the actions of `r` and
`a`. -/
theorem smul_eq_fst_smul_add {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [AddCommMonoid M] [Module R M]
    [Module (Unitization R A) M] [IsScalarTower R (Unitization R A) M] (x : Unitization R A)
    (m : M) : x • m = x.fst • m + (x.snd : Unitization R A) • m := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x, add_smul, ← algebraMap_eq_inl, algebraMap_smul]

/-- The unitization extension `0 → A → Unitization R A → R → 0` is exact in the middle: the
elements with scalar part `0` are those of `A`. -/
theorem exact_inr_fst {R A : Type*} [Zero R] :
    Function.Exact (inr : A → Unitization R A) (fun x ↦ x.fst) := fun x ↦ by
  refine ⟨fun h ↦ ⟨x.snd, inr_snd_of_fst_eq_zero h⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact fst_inr R a

/-- The unitization `R ⊕ A` is `w`-small when `R` and `A` are. -/
instance instSmall {R A : Type*} [Small.{w} R] [Small.{w} A] : Small.{w} (Unitization R A) :=
  small_of_injective toProd_injective

/-- The unitization `R ⊕ A` is a finite `S`-module when `R` and `A` are. -/
instance instModuleFinite {S R A : Type*} [Semiring S] [AddCommMonoid R] [AddCommMonoid A]
    [Module S R] [Module S A] [Module.Finite S R] [Module.Finite S A] :
    Module.Finite S (Unitization R A) :=
  .equiv (linearEquiv S R A).symm

/-- The unitization is free over `S` when both summands are free over `S`. -/
instance instModuleFree {S R A : Type*} [Semiring S] [AddCommMonoid R] [AddCommMonoid A]
    [Module S R] [Module S A] [Module.Free S R] [Module.Free S A] :
    Module.Free S (Unitization R A) :=
  .of_equiv (linearEquiv S R A).symm

section RightModule

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]

/-- The right action of the unitization on `A`, `a • x = x.fst • a + a * x.snd`: right
multiplication on the right ideal `A` of `Unitization R A`. -/
instance instSMulMulOpposite : SMul (Unitization R A)ᵐᵒᵖ A where
  smul x a := x.unop.fst • a + a * x.unop.snd

theorem op_smul_eq (x : Unitization R A) (a : A) :
    MulOpposite.op x • a = x.fst • a + a * x.snd :=
  rfl

/-- The right action of `x` on `A` is right multiplication by `x` in the unitization. -/
theorem inr_op_smul (x : Unitization R A) (a : A) :
    (inr (MulOpposite.op x • a) : Unitization R A) = inr a * x :=
  (inr_mul_eq_inr a x).symm

@[simp]
theorem op_inr_smul (a b : A) : MulOpposite.op (inr b : Unitization R A) • a = a * b := by
  simp [op_smul_eq]

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- A nonunital algebra `A` is a right module over its unitization. -/
instance instModuleMulOpposite : Module (Unitization R A)ᵐᵒᵖ A :=
  inr_injective.module _ (inrHom R R A).toAddMonoidHom fun x a ↦ inr_op_smul x.unop a

end RightModule

section ConjStar

variable {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A]

/-- The element `u * x * star u` of `A`, for `u` in the unitization `Unitization R A` and `x : A`:
the `A`-part of the product computed in the unitization, which lies in the ideal `A`. -/
def conjStar (u : Unitization R A) (x : A) : A :=
  (u * (x : Unitization R A) * star u).snd

/-- `u * x * star u` computed in the unitization is the image of `u.conjStar x`. -/
@[simp]
theorem inr_conjStar (u : Unitization R A) (x : A) :
    (inr (u.conjStar x) : Unitization R A) = u * (x : Unitization R A) * star u :=
  inr_snd_of_fst_eq_zero (by simp)

/-- Conjugation by `1` is the identity. -/
@[simp]
theorem conjStar_one [StarModule R A] (x : A) : (1 : Unitization R A).conjStar x = x :=
  inr_injective (R := R) (by simp)

/-- Conjugation by `0` is zero. -/
@[simp]
theorem zero_conjStar (x : A) : (0 : Unitization R A).conjStar x = 0 :=
  inr_injective (R := R) (by simp)

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Conjugation sends `0` to `0`. -/
@[simp]
theorem conjStar_zero (u : Unitization R A) : u.conjStar 0 = 0 :=
  inr_injective (R := R) (by simp)

/-- Conjugation is additive. -/
@[simp]
theorem conjStar_add (u : Unitization R A) (x y : A) :
    u.conjStar (x + y) = u.conjStar x + u.conjStar y :=
  inr_injective (R := R) (by simp [mul_add, add_mul])

/-- Conjugation commutes with scalar multiplication. -/
@[simp]
theorem conjStar_smul (u : Unitization R A) (r : R) (x : A) :
    u.conjStar (r • x) = r • u.conjStar x :=
  inr_injective (R := R) (by simp [inr_smul])

/-- A `⋆`-homomorphism `q`, extended to the unitizations, carries conjugation by `u` to conjugation
by the image of `u`. -/
theorem map_conjStar {B F : Type*} [NonUnitalSemiring B] [StarRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B] [FunLike F A B]
    [NonUnitalAlgHomClass F R A B] [StarHomClass F A B] (q : F) (u : Unitization R A) (x : A) :
    q (u.conjStar x) =
      (starMap (NonUnitalStarAlgHom.ofClass q : A →⋆ₙₐ[R] B) u).conjStar (q x) := by
  have h := starMap_inr (NonUnitalStarAlgHom.ofClass q : A →⋆ₙₐ[R] B) (u.conjStar x)
  rw [inr_conjStar, map_mul, map_mul, map_star, starMap_inr] at h
  exact inr_injective (R := R) (h.symm.trans (inr_conjStar _ _).symm)

variable [StarModule R A]

/-- Conjugation commutes with `star`. -/
theorem star_conjStar (u : Unitization R A) (x : A) :
    star (u.conjStar x) = u.conjStar (star x) :=
  inr_injective (R := R) (by simp [inr_star, mul_assoc])

/-- Conjugation by an element of the unitization preserves self-adjointness. -/
theorem _root_.IsSelfAdjoint.conjStar {x : A} (hx : IsSelfAdjoint x) (u : Unitization R A) :
    IsSelfAdjoint (u.conjStar x) := by
  rw [IsSelfAdjoint, star_conjStar, hx.star_eq]

/-- Conjugation by a product is the composite of the conjugations. -/
theorem conjStar_mul (u v : Unitization R A) (x : A) :
    (u * v).conjStar x = u.conjStar (v.conjStar x) :=
  inr_injective (R := R) (by simp [mul_assoc])

/-- Conjugation by an element of the unitization preserves nonnegativity in a star-ordered `A`:
it sends `star s * s` to `star w * w` for `w = s * star u ∈ A`. -/
theorem conjStar_nonneg [PartialOrder A] [StarOrderedRing A] (u : Unitization R A) {x : A}
    (hx : 0 ≤ x) : 0 ≤ u.conjStar x := by
  induction hx using StarOrderedRing.induction_on with
  | star_mul_self s =>
    obtain ⟨w, hw⟩ : ∃ w : A, (w : Unitization R A) = s * star u :=
      ⟨_, (inr_mul_eq_inr s (star u)).symm⟩
    convert star_mul_self_nonneg w using 1
    exact inr_injective (R := R) (by simp [hw, mul_assoc])
  | zero => simp
  | add x y _ _ hx hy => simpa using add_nonneg hx hy

end ConjStar

section Map

variable {R A B C : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [NonUnitalSemiring C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]

/-- The unital algebra homomorphism between forced unitizations induced by a homomorphism of
nonunital algebras. -/
def map (f : A →ₙₐ[R] B) : Unitization R A →ₐ[R] Unitization R B :=
  lift ((inrNonUnitalAlgHom R B).comp f)

/-- The induced map of unitizations restricts to the original nonunital algebra homomorphism. -/
@[simp]
theorem map_inr (f : A →ₙₐ[R] B) (a : A) : map f (inr a) = inr (f a) := by simp [map]

/-- The induced map of unitizations is the identity on scalars. -/
@[simp]
theorem map_inl (f : A →ₙₐ[R] B) (r : R) :
    map f (inl r : Unitization R A) = algebraMap R (Unitization R B) r := by simp [map]

/-- The scalar component of the induced map of unitizations is unchanged. -/
@[simp]
theorem fst_map (f : A →ₙₐ[R] B) (x : Unitization R A) : (map f x).fst = x.fst := by
  simp [map, algebraMap_eq_inl]

/-- The nonunital-algebra component of the induced map of unitizations is obtained by applying the
original homomorphism. -/
@[simp]
theorem snd_map (f : A →ₙₐ[R] B) (x : Unitization R A) : (map f x).snd = f x.snd := by
  simp [map, algebraMap_eq_inl]

/-- The induced map of forced unitizations preserves the augmentation `(r, a) ↦ r`. -/
@[simp]
theorem fstHom_comp_map (f : A →ₙₐ[R] B) : (fstHom R B).comp (map f) = fstHom R A :=
  AlgHom.ext fun x ↦ by simp

/-- A surjective homomorphism of nonunital algebras induces a surjective homomorphism of forced
unitizations: `(r, b)` is the image of `(r, a)` for any preimage `a` of `b`. -/
theorem map_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f) :
    Function.Surjective (map f) := fun y ↦ by
  obtain ⟨a, ha⟩ := hf y.snd
  exact ⟨inl y.fst + inr a,
    Unitization.ext (by rw [fst_map]; simp) (by rw [snd_map]; simp [ha])⟩

/-- The identity homomorphism induces the identity homomorphism of forced unitizations. -/
@[simp]
theorem map_id : map (NonUnitalAlgHom.id R A) = AlgHom.id R (Unitization R A) :=
  algHom_ext'' fun _ ↦ by simp

/-- Unitization preserves composition of nonunital algebra homomorphisms. -/
theorem map_comp (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] C) : map (g.comp f) = (map g).comp (map f) :=
  algHom_ext'' fun _ ↦ by simp

end Map

section LinearMap

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B]

/-- The extension `(r, a) ↦ (t r, φ a)` of an `R`-linear map `φ : A → B` to the unitizations,
scaling the unit by `t : R`. -/
def linearMap (t : R) (φ : A →ₗ[R] B) : Unitization R A →ₗ[R] Unitization R B where
  toFun x := inl (t * x.fst) + inr (φ x.snd)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' c x := by ext <;> simp [mul_left_comm]

/-- `linearMap t φ` sends `(r, a)` to `(t r, φ a)`. -/
theorem linearMap_apply (t : R) (φ : A →ₗ[R] B) (x : Unitization R A) :
    linearMap t φ x = inl (t * x.fst) + inr (φ x.snd) :=
  (rfl)

/-- The scalar part of `linearMap t φ x` is `t` times that of `x`. -/
@[simp]
theorem fst_linearMap (t : R) (φ : A →ₗ[R] B) (x : Unitization R A) :
    (linearMap t φ x).fst = t * x.fst := by
  simp [linearMap_apply]

/-- The `B`-part of `linearMap t φ x` is `φ` of the `A`-part of `x`. -/
@[simp]
theorem snd_linearMap (t : R) (φ : A →ₗ[R] B) (x : Unitization R A) :
    (linearMap t φ x).snd = φ x.snd := by
  simp [linearMap_apply]

/-- `linearMap t φ` restricts to `φ` on `A`. -/
@[simp]
theorem linearMap_inr (t : R) (φ : A →ₗ[R] B) (a : A) :
    linearMap t φ (inr a) = inr (φ a) := by
  simp [linearMap_apply]

/-- `linearMap t φ` multiplies scalars by `t`. -/
@[simp]
theorem linearMap_inl (t : R) (φ : A →ₗ[R] B) (r : R) :
    linearMap t φ (inl r) = inl (t * r) := by
  simp [linearMap_apply]

/-- `linearMap t φ` sends `1` to `t`. -/
@[simp]
theorem linearMap_one (t : R) (φ : A →ₗ[R] B) :
    linearMap t φ 1 = inl t := by
  simp [linearMap_apply]

end LinearMap

section MapScalars

variable (R S A : Type*) {B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [NonUnitalSemiring A] [Module S A] [IsScalarTower S A A] [SMulCommClass S A A] [Module R A]
  [IsScalarTower R S A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Change of the scalar ring of a forced unitization: for an algebra `R → S` and an `S`-algebra
`A`, the unital `R`-algebra homomorphism `Unitization R A → Unitization S A` sending `(r, a)` to
`(algebraMap R S r, a)`. -/
def mapScalars : Unitization R A →ₐ[R] Unitization S A :=
  lift ((inrNonUnitalAlgHom S A).restrictScalars R)

variable {R S A}

/-- Change of scalars of forced unitizations is the identity on `A`. -/
@[simp]
theorem mapScalars_inr (a : A) : mapScalars R S A (inr a : Unitization R A) = inr a := by
  simp [mapScalars]

/-- Change of scalars of forced unitizations applies `algebraMap R S` to the scalar component. -/
@[simp]
theorem fst_mapScalars (x : Unitization R A) :
    (mapScalars R S A x).fst = algebraMap R S x.fst := by
  simp [mapScalars, Algebra.algebraMap_eq_smul_one]

/-- Change of scalars of forced unitizations leaves the component in `A` unchanged. -/
@[simp]
theorem snd_mapScalars (x : Unitization R A) : (mapScalars R S A x).snd = x.snd := by
  simp [mapScalars, Algebra.algebraMap_eq_smul_one]

/-- An element of the forced unitization over `R` is determined by its scalar part and its change
of scalars to `S`, which keeps the component in `A`. -/
theorem eq_of_fst_eq_of_mapScalars_eq {x y : Unitization R A} (hfst : x.fst = y.fst)
    (h : mapScalars R S A x = mapScalars R S A y) : x = y :=
  Unitization.ext hfst (by simpa using congrArg (·.snd) h)

/-- An element of the forced unitization over `S` whose scalar part comes from `r : R` is the
change of scalars of an element with scalar part `r`. With
`Unitization.eq_of_fst_eq_of_mapScalars_eq`, this makes `Unitization R A` the fibre product of `R`
and `Unitization S A` over `S`. -/
theorem exists_fst_eq_and_mapScalars_eq {x : Unitization S A} {r : R}
    (h : x.fst = algebraMap R S r) :
    ∃ y : Unitization R A, y.fst = r ∧ mapScalars R S A y = x :=
  ⟨inl r + inr x.snd, by simp, Unitization.ext (by simp [h]) (by simp)⟩

/-- Change of scalars of forced unitizations lies over `algebraMap R S` on the augmentations. -/
@[simp]
theorem fstHom_comp_mapScalars :
    (fstHom S A : Unitization S A →+* S).comp
        (mapScalars R S A : Unitization R A →+* Unitization S A) =
      (algebraMap R S).comp (fstHom R A : Unitization R A →+* R) :=
  RingHom.ext fun x ↦ by simp

/-- Change of scalars of forced unitizations commutes with the maps induced by homomorphisms of
nonunital `S`-algebras. -/
theorem mapScalars_map [NonUnitalSemiring B] [Module S B] [IsScalarTower S B B]
    [SMulCommClass S B B] [Module R B] [IsScalarTower R S B] [IsScalarTower R B B]
    [SMulCommClass R B B] (f : A →ₙₐ[S] B) (x : Unitization R A) :
    mapScalars R S B (map (f.restrictScalars R) x) = map f (mapScalars R S A x) :=
  Unitization.ext (by simp) (by simp)

end MapScalars

section Augmentation

variable (R A : Type*) [CommSemiring R] [Star R] [NonUnitalSemiring A] [Star A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The augmentation `Unitization R A → R`, `(r, a) ↦ r`, as a star algebra homomorphism. -/
def fstStarAlgHom : Unitization R A →⋆ₐ[R] R where
  toAlgHom := fstHom R A
  map_star' := fst_star

/-- The augmentation sends `(r, a)` to `r`. -/
@[simp]
theorem fstStarAlgHom_apply (x : Unitization R A) : fstStarAlgHom R A x = x.fst :=
  (rfl)

/-- **The unitization extension is split**: the scalar inclusion `R → Unitization R A` is a section
of the augmentation, as nonunital star homomorphisms. -/
@[simp]
theorem fstStarAlgHom_comp_ofId (R A : Type*) [CommSemiring R] [StarRing R] [NonUnitalSemiring A]
    [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] :
    (fstStarAlgHom R A).toNonUnitalStarAlgHom.comp
      (StarAlgHom.ofId R (Unitization R A)).toNonUnitalStarAlgHom = .id R R := by
  ext
  simp

/-- The unitization extension `0 → A → Unitization R A → R → 0` of star homomorphisms is exact in
the middle. -/
theorem exact_inrNonUnitalStarAlgHom_fstStarAlgHom (R A : Type*) [CommSemiring R] [StarRing R]
    [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    Function.Exact (inrNonUnitalStarAlgHom R A) (fstStarAlgHom R A).toNonUnitalStarAlgHom :=
  fun x ↦ by simpa using exact_inr_fst x

end Augmentation

section Subsingleton

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Subsingleton A]

variable (R A) in
/-- When `A` is a subsingleton, the augmentation `Unitization.fstHom` upgrades to an algebra
equivalence `Unitization R A ≃ₐ[R] R` with inverse `Unitization.inl`. -/
def fstAlgEquivOfSubsingleton : Unitization R A ≃ₐ[R] R :=
  { fstHom R A with
    invFun := inl
    left_inv := fun _ ↦ Unitization.ext (by simp) (Subsingleton.elim _ _)
    right_inv := fst_inl A }

@[simp]
theorem fstAlgEquivOfSubsingleton_apply (u : Unitization R A) :
    fstAlgEquivOfSubsingleton R A u = u.fst := (rfl)

@[simp]
theorem fstAlgEquivOfSubsingleton_symm_apply (r : R) :
    (fstAlgEquivOfSubsingleton R A).symm r = inl r := (rfl)

variable (R A) in
/-- When `A` is a subsingleton, the augmentation `Unitization.fstHom` upgrades to a `⋆`-algebra
equivalence `Unitization R A ≃⋆ₐ[R] R` with inverse `Unitization.inl`. -/
def fstStarAlgEquivOfSubsingleton [Star R] [Star A] : Unitization R A ≃⋆ₐ[R] R :=
  { fstAlgEquivOfSubsingleton R A with
    map_smul' := map_smul (fstHom R A)
    map_star' := fun _ ↦ by simp }

@[simp]
theorem fstStarAlgEquivOfSubsingleton_apply [Star R] [Star A] (u : Unitization R A) :
    fstStarAlgEquivOfSubsingleton R A u = u.fst := (rfl)

@[simp]
theorem fstStarAlgEquivOfSubsingleton_symm_apply [Star R] [Star A] (r : R) :
    (fstStarAlgEquivOfSubsingleton R A).symm r = inl r := (rfl)

end Subsingleton

section TraceExtension

variable {R A M : Type*} [AddCommMonoid R] [AddCommMonoid A] [AddCommMonoid M]

/-- The extension `f⁺ (r, a) = g r + f a` of an additive map `f : A →+ M` to the unitization,
with value `g` on the scalars. -/
def traceExtension (g : R →+ M) (f : A →+ M) : Unitization R A →+ M :=
  (g.coprod f).comp (addEquiv R A).toAddMonoidHom

@[simp]
theorem traceExtension_apply (g : R →+ M) (f : A →+ M) (x : Unitization R A) :
    traceExtension g f x = g x.fst + f x.snd :=
  (rfl)

end TraceExtension

section TraceExtensionMul

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A] [AddCommMonoid M]

/-- The extension of a tracial map to the unitization is tracial. -/
theorem traceExtension_mul_comm (g : R →+ M) {f : A →+ M}
    (hf : ∀ a b, f (a * b) = f (b * a)) (x y : Unitization R A) :
    traceExtension g f (x * y) = traceExtension g f (y * x) := by
  simp only [traceExtension_apply, fst_mul, snd_mul, map_add, hf x.snd y.snd, mul_comm x.fst y.fst]
  abel

end TraceExtensionMul

section Unital

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- For a unital algebra `A`, the forced unitization splits as a product:
`Unitization R A ≃ₐ[R] A × R`, `(r, a) ↦ (r • 1 + a, r)`, with inverse
`(b, r) ↦ (r, b - r • 1)`. Its components are `Unitization.lift` of the identity and the
augmentation `Unitization.fstHom`. -/
def prodAlgEquiv : Unitization R A ≃ₐ[R] A × R where
  toFun x := (lift (NonUnitalAlgHom.id R A) x, x.fst)
  invFun y := inl y.2 + inr (y.1 - algebraMap R A y.2)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := Prod.ext (map_mul (lift (NonUnitalAlgHom.id R A)) x y) (fst_mul x y)
  map_add' x y := Prod.ext (map_add (lift (NonUnitalAlgHom.id R A)) x y) (fst_add x y)
  map_smul' r x := Prod.ext (by simp) (by simp)

variable {R A}

/-- The splitting `Unitization R A ≃ₐ[R] A × R` sends `(r, a)` to `(r • 1 + a, r)`. -/
@[simp]
theorem prodAlgEquiv_apply (x : Unitization R A) :
    prodAlgEquiv R A x = (algebraMap R A x.fst + x.snd, x.fst) := by
  simp [prodAlgEquiv]

/-- The inverse of the splitting `Unitization R A ≃ₐ[R] A × R` sends `(b, r)` to
`(r, b - r • 1)`. -/
@[simp]
theorem prodAlgEquiv_symm_apply (y : A × R) :
    (prodAlgEquiv R A).symm y = inl y.2 + inr (y.1 - algebraMap R A y.2) :=
  (rfl)

/-- The first component of the splitting `Unitization R A ≃ₐ[R] A × R` is the map
`(r, a) ↦ r • 1 + a`, the lift of the identity of `A`. -/
@[simp]
theorem fst_comp_prodAlgEquiv :
    (RingHom.fst A R).comp (prodAlgEquiv R A : Unitization R A →+* A × R) =
      (lift (NonUnitalAlgHom.id R A) : Unitization R A →+* A) :=
  RingHom.ext fun x ↦ by simp

/-- The second component of the splitting `Unitization R A ≃ₐ[R] A × R` is the augmentation. -/
@[simp]
theorem snd_comp_prodAlgEquiv :
    (RingHom.snd A R).comp (prodAlgEquiv R A : Unitization R A →+* A × R) =
      (fstHom R A : Unitization R A →+* R) :=
  RingHom.ext fun x ↦ by simp

/-- Through the splitting `Unitization R A ≃ₐ[R] A × R`, the lift of the identity of `A` is the
first projection. -/
-- Not `@[simp]`: `Unitization.lift_apply` rewrites the left-hand side.
theorem lift_comp_prodAlgEquiv_symm :
    (lift (NonUnitalAlgHom.id R A) : Unitization R A →+* A).comp
        ((prodAlgEquiv R A).symm : A × R →+* Unitization R A) = RingHom.fst A R :=
  RingHom.ext fun y ↦ by simp

/-- Through the splitting `Unitization R A ≃ₐ[R] A × R`, the augmentation is the second
projection. -/
@[simp]
theorem fstHom_comp_prodAlgEquiv_symm :
    (fstHom R A : Unitization R A →+* R).comp
        ((prodAlgEquiv R A).symm : A × R →+* Unitization R A) = RingHom.snd A R :=
  RingHom.ext fun y ↦ by simp

end Unital

end Unitization

namespace Unitization

variable {R A C : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [Semiring C] [Algebra R C] [StarRing C] [StarModule R C]

/-- The lift of a star homomorphism to the unitization restricts to it on the nonunital
algebra. -/
theorem starLift_comp_inr (φ : A →⋆ₙₐ[R] C) :
    (starLift φ).toNonUnitalStarAlgHom.comp (inrNonUnitalStarAlgHom R A) = φ := by
  rw [← starLift_symm_apply, Equiv.symm_apply_apply]

end Unitization

namespace Unitization

variable {R A B : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [StarModule R B]

/-- An element of `Unitization R B` lies in the image of `Unitization.starMap φ` exactly when its
component in `B` lies in the image of `φ`. -/
theorem mem_range_starMap_iff {φ : A →⋆ₙₐ[R] B} {x : Unitization R B} :
    x ∈ Set.range (starMap φ) ↔ x.snd ∈ Set.range φ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.snd, by rw [← hy, snd_starMap]⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  exact ⟨inl x.fst + (a : Unitization R A), Unitization.ext (by simp) (by simp [ha])⟩

/-- **Naturality of the inclusion.** The inclusions of `A` and `B` into their unitizations commute
with a star homomorphism `φ : A → B` and its unitization. -/
theorem inrNonUnitalStarAlgHom_comp (φ : A →⋆ₙₐ[R] B) :
    (inrNonUnitalStarAlgHom R B).comp φ =
      (starMap φ).toNonUnitalStarAlgHom.comp (inrNonUnitalStarAlgHom R A) :=
  NonUnitalStarAlgHom.ext fun a ↦ by simp

/-- The map of unitizations induced by the zero star homomorphism keeps only the scalar part:
it sends `(r, a)` to `(r, 0)`. -/
theorem starMap_zero_apply (x : Unitization R A) : starMap (0 : A →⋆ₙₐ[R] B) x = inl x.fst := by
  ext <;> simp

variable (R A B) in
/-- The map of unitizations induced by the zero star homomorphism is the augmentation followed by
the scalar inclusion. -/
theorem ofId_comp_fstStarAlgHom :
    (StarAlgHom.ofId R (Unitization R B)).toNonUnitalStarAlgHom.comp
        (fstStarAlgHom R A).toNonUnitalStarAlgHom =
      (starMap (0 : A →⋆ₙₐ[R] B)).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun x ↦ by simp [algebraMap_eq_inl]

end Unitization

namespace Unitization

variable {R A B C D : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [StarModule R B]
  [NonUnitalSemiring C] [StarRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
  [StarModule R C]
  [NonUnitalSemiring D] [StarRing D] [Module R D] [IsScalarTower R D D] [SMulCommClass R D D]
  [StarModule R D]

/-- **Commutative squares of unitizations.** If star homomorphisms satisfy `ψ ∘ φ = ψ' ∘ φ'`, then
so do the induced homomorphisms of the unitizations: `ψ⁺ ∘ φ⁺ = ψ'⁺ ∘ φ'⁺`. -/
theorem starMap_comp_starMap_of_comp_eq {φ : A →⋆ₙₐ[R] B} {ψ : B →⋆ₙₐ[R] D}
    {φ' : A →⋆ₙₐ[R] C} {ψ' : C →⋆ₙₐ[R] D} (h : ψ.comp φ = ψ'.comp φ') :
    ⇑(starMap ψ) ∘ ⇑(starMap φ) = ⇑(starMap ψ') ∘ ⇑(starMap φ') := by
  rw [← StarAlgHom.coe_comp, ← StarAlgHom.coe_comp, ← starMap_comp, ← starMap_comp, h]

end Unitization

namespace Unitization

/-- The unitizations of a directed system of star algebras form a directed system. -/
instance directedSystem_starMap {R ι : Type*} [CommSemiring R] [StarRing R] [Preorder ι]
    {A : ι → Type*} [∀ i, NonUnitalSemiring (A i)] [∀ i, StarRing (A i)] [∀ i, Module R (A i)]
    [∀ i, IsScalarTower R (A i) (A i)] [∀ i, SMulCommClass R (A i) (A i)]
    [∀ i, StarModule R (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
    [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
    [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) R (A i) (A j)]
    [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)] :
    DirectedSystem (fun i ↦ Unitization R (A i))
      (fun i j h ↦ ⇑(starMap (NonUnitalStarAlgHom.ofClass (f i j h))).toNonUnitalStarAlgHom) where
  map_self i x := by
    ext
    · simp
    · simpa using DirectedSystem.map_self (f := (f · · ·)) x.snd
  map_map k j i hij hjk x := by
    ext
    · simp
    · simpa using DirectedSystem.map_map (f := (f · · ·)) hij hjk x.snd

end Unitization

namespace Unitization

variable {R B : Type*} [CommRing R] [StarRing R] [Ring B] [StarRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B]

/-- For a unital algebra `B`, the unital multiplicative map `B → Unitization R B` sending `x` to
`1 + (x - 1_B)`. It maps unitaries of `B` to unitaries of the unitization acting on `B` by the
same conjugation. -/
noncomputable def oneAddInrSubOne : B →⋆* Unitization R B where
  toFun x := 1 + inr (x - 1)
  map_one' := by simp
  map_mul' x y := by
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_one, snd_one, fst_inr, snd_inr]
      simp only [add_zero, zero_add, one_smul]
      noncomm_ring
  map_star' x := by simp [← inr_star]

/-- `Unitization.oneAddInrSubOne` sends `x` to `1 + (x - 1_B)`. -/
@[simp]
theorem oneAddInrSubOne_apply (x : B) :
    oneAddInrSubOne x = (1 + inr (x - 1) : Unitization R B) := by
  rfl

/-- Left multiplication by `oneAddInrSubOne x` acts on `B` as left multiplication by `x`. -/
theorem oneAddInrSubOne_mul_inr (x c : B) :
    (oneAddInrSubOne x : Unitization R B) * inr c = inr (x * c) := by
  simp [add_mul, sub_mul, ← inr_mul]

/-- Right multiplication by `oneAddInrSubOne x` acts on `B` as right multiplication by `x`. -/
theorem inr_mul_oneAddInrSubOne (c x : B) :
    (inr c : Unitization R B) * oneAddInrSubOne x = inr (c * x) := by
  simp [mul_add, mul_sub, ← inr_mul]

end Unitization

namespace IsStarProjection

/-- Let `p` be a star projection and `q` an idempotent of a non-unital star algebra `A`. If an
element `u` of its unitization has `star u * u = p` and `u * star u = q`, then `p` and `q` are
Murray–von Neumann equivalent in `A`: `v = u * p` lies in `A`, with `star v * v = p` and
`v * star v = q`. -/
theorem exists_star_mul_self_eq_of_star_mul_self_eq_unitization {R A : Type*} [CommSemiring R]
    [StarRing R] [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [StarModule R A] {p q : A} (hp : IsStarProjection p)
    (hq : IsIdempotentElem q) {u : Unitization R A} (hu₁ : star u * u = p)
    (hu₂ : u * star u = q) : ∃ v : A, star v * v = p ∧ v * star v = q := by
  have hv := (Unitization.mul_inr u p).symm
  have hps : star (p : Unitization R A) = p := by
    rw [← Unitization.inr_star, hp.isSelfAdjoint.star_eq]
  have hpp : (p : Unitization R A) * p = p := by
    rw [← Unitization.inr_mul, hp.isIdempotentElem.eq]
  refine ⟨u.fst • p + u.snd * p, Unitization.inr_injective (R := R) ?_,
    Unitization.inr_injective (R := R) ?_⟩
  · rw [Unitization.inr_mul, Unitization.inr_star, hv, star_mul, hps, mul_assoc,
      ← mul_assoc (star u), hu₁, hpp, hpp]
  · rw [Unitization.inr_mul, Unitization.inr_star, hv, star_mul, hps, mul_assoc,
      ← mul_assoc _ _ (star u), hpp, ← hu₁]
    simp only [← mul_assoc]
    rw [hu₂, mul_assoc, hu₂, ← Unitization.inr_mul, hq.eq]

/-- Star projections `p` and `q` of a non-unital star algebra `A` that are conjugate by a unitary
of its unitization are Murray–von Neumann equivalent in `A`: `v = u * p` lies in `A`, with
`star v * v = p` and `v * star v = q`. -/
theorem exists_star_mul_self_eq_of_mem_unitary_unitization {R A : Type*} [CommSemiring R]
    [StarRing R] [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [StarModule R A] {p q : A} (hp : IsStarProjection p)
    {u : Unitization R A} (hu : u ∈ unitary (Unitization R A))
    (hupq : u * (p : Unitization R A) * star u = q) :
    ∃ v : A, star v * v = p ∧ v * star v = q := by
  have hps : star (p : Unitization R A) = p := by
    rw [← Unitization.inr_star, hp.isSelfAdjoint.star_eq]
  have hpp : (p : Unitization R A) * p = p := by
    rw [← Unitization.inr_mul, hp.isIdempotentElem.eq]
  refine hp.exists_star_mul_self_eq_of_star_mul_self_eq_unitization (u := u * (p : Unitization R A))
    (Unitization.inr_injective (R := R) ?_) ?_ ?_
  · rw [Unitization.inr_mul, ← hupq]
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, Unitary.star_mul_self_of_mem hu, one_mul,
      ← mul_assoc (p : Unitization R A), hpp]
  · rw [star_mul, hps, mul_assoc, ← mul_assoc (star u), Unitary.star_mul_self_of_mem hu, one_mul,
      hpp]
  · rw [star_mul, hps, mul_assoc, ← mul_assoc (p : Unitization R A), hpp, ← mul_assoc, hupq]

end IsStarProjection

namespace Unitization

section Unital

variable (R A : Type*) [CommSemiring R] [StarRing R] [Ring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- For a unital star algebra `A`, the forced unitization splits as a product:
`Unitization R A ≃⋆ₐ[R] A × R`, `(r, a) ↦ (r • 1 + a, r)`, with inverse
`(b, r) ↦ (r, b - r • 1)`. -/
def prodStarAlgEquiv : Unitization R A ≃⋆ₐ[R] A × R where
  toFun x := (starLift (NonUnitalStarAlgHom.id R A) x, x.fst)
  invFun y := (inl y.2 + inr (y.1 - algebraMap R A y.2) : Unitization R A)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := Prod.ext (map_mul (starLift (NonUnitalStarAlgHom.id R A)) x y) (fst_mul x y)
  map_add' x y := Prod.ext (map_add (starLift (NonUnitalStarAlgHom.id R A)) x y) (fst_add x y)
  map_star' x := Prod.ext (map_star (starLift (NonUnitalStarAlgHom.id R A)) x) (fst_star x)
  map_smul' r x := Prod.ext (map_smul (starLift (NonUnitalStarAlgHom.id R A)) r x) (fst_smul r x)

/-- The splitting `Unitization R A ≃⋆ₐ[R] A × R` sends `(r, a)` to `(r • 1 + a, r)`. -/
@[simp]
theorem prodStarAlgEquiv_apply (x : Unitization R A) :
    prodStarAlgEquiv R A x = (algebraMap R A x.fst + x.snd, x.fst) := by
  simp [prodStarAlgEquiv]

/-- The inverse of the splitting `Unitization R A ≃⋆ₐ[R] A × R` sends `(b, r)` to
`(r, b - r • 1)`. -/
@[simp]
theorem prodStarAlgEquiv_symm_apply (y : A × R) :
    (prodStarAlgEquiv R A).symm y = inl y.2 + inr (y.1 - algebraMap R A y.2) :=
  (rfl)

end Unital

end Unitization
