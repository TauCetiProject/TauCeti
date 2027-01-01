/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Ring

/-!
# Graded algebras from bilinear products

Let `A : ι → Type*` be a family of `R`-modules indexed by an additive monoid. The product of a
graded algebra is often constructed as a family of bilinear maps `mul i j n h : A i → A j → A n`,
one for each proof `h` of `i + j = n`, whose unit and associativity laws are then equations between
elements of a single `A n`, without casts. This file turns such a family into Mathlib's graded
algebra structure, so that `⨁ i, A i` is an `R`-algebra.

It also shows that a family of linear isomorphisms `A i ≃ B i` which preserves the homogeneous
products of two graded algebras is an isomorphism `⨁ i, A i ≃ ⨁ i, B i` of algebras. Such a family
preserves the unit, since it is surjective. The version for additive isomorphisms and rings is
`TauCeti.DirectSum.congrRingEquiv`.

The modules may live in any universe. `TauCeti.ModuleCat.gRingOfHomogeneous` is the analogue for
multiplications given as morphisms out of the tensor products in `ModuleCat R`; the lemmas
`TauCeti.ModuleCat.one_mul_of_bilinear` and its companions give the laws of such morphisms, as
needed for monoid objects and commutative graded rings, when they come from bilinear maps.

## Main definitions

* `TauCeti.DirectSum.gRingOfBilinear`: the `DirectSum.GRing` structure of a family of bilinear
  products.
* `TauCeti.DirectSum.gAlgebraOfBilinear`: its `DirectSum.GAlgebra` structure.
* `TauCeti.DirectSum.congrAlgEquiv`: the isomorphism of direct sums given by linear isomorphisms in
  each degree which preserve products.
-/

public section

open scoped DirectSum

namespace TauCeti.DirectSum

section Bilinear

/-- As an element of the graded monoid, a product does not depend on the name of its degree. -/
theorem gradedMonoid_mk_bilinear {R ι : Type*} [CommSemiring R] [Add ι] {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    (mul : ∀ i j n, i + j = n → A i →ₗ[R] A j →ₗ[R] A n)
    {i j n n' : ι} (h : i + j = n) (h' : i + j = n') (a : A i) (b : A j) :
    GradedMonoid.mk n (mul i j n h a b) = GradedMonoid.mk n' (mul i j n' h' a b) := by
  subst h h'
  rfl

variable {R ι : Type*} [CommSemiring R] [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] (mul : ∀ i j n, i + j = n → A i →ₗ[R] A j →ₗ[R] A n) (one : A 0)

/-- **The graded ring of a family of bilinear products** `mul i j n h : A i → A j → A n`, for
`h : i + j = n`, which is associative with a two-sided unit `one` in degree zero. -/
@[expose, instance_reducible]
def gRingOfBilinear (one_mul : ∀ {i : ι} (a : A i), mul 0 i i (zero_add i) one a = a)
    (mul_one : ∀ {i : ι} (a : A i), mul i 0 i (add_zero i) a one = a)
    (mul_assoc : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
      mul (i + j) k (i + j + k) rfl (mul i j (i + j) rfl a b) c =
        mul i (j + k) (i + j + k) (add_assoc i j k).symm a (mul j k (j + k) rfl b c)) :
    _root_.DirectSum.GRing A :=
  gRingOfMul
    (fun i j ↦ LinearMap.toAddMonoidHom'.comp (mul i j (i + j) rfl).toAddMonoidHom) one
    (fun {i} a ↦ (gradedMonoid_mk_bilinear mul rfl (zero_add i) one a).trans
      (congrArg (GradedMonoid.mk i) (one_mul a)))
    (fun {i} a ↦ (gradedMonoid_mk_bilinear mul rfl (add_zero i) a one).trans
      (congrArg (GradedMonoid.mk i) (mul_one a)))
    (fun {i j k} a b c ↦ (congrArg (GradedMonoid.mk (i + j + k)) (mul_assoc a b c)).trans
      (gradedMonoid_mk_bilinear mul (add_assoc i j k).symm rfl a _))

variable {mul one} {one_mul : ∀ {i : ι} (a : A i), mul 0 i i (zero_add i) one a = a}
  {mul_one : ∀ {i : ι} (a : A i), mul i 0 i (add_zero i) a one = a}
  {mul_assoc : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
    mul (i + j) k (i + j + k) rfl (mul i j (i + j) rfl a b) c =
      mul i (j + k) (i + j + k) (add_assoc i j k).symm a (mul j k (j + k) rfl b c)}

/-- In `TauCeti.DirectSum.gRingOfBilinear`, the product of homogeneous elements is the given
product. -/
@[simp]
theorem gRingOfBilinear_gMul {i j : ι} (a : A i) (b : A j) :
    letI := gRingOfBilinear mul one one_mul mul_one mul_assoc
    GradedMonoid.GMul.mul (A := A) a b = mul i j (i + j) rfl a b :=
  rfl

/-- In `TauCeti.DirectSum.gRingOfBilinear`, the unit is the given unit. -/
@[simp]
theorem gRingOfBilinear_gOne :
    letI := gRingOfBilinear mul one one_mul mul_one mul_assoc
    GradedMonoid.GOne.one (A := A) = one :=
  rfl

variable (mul one one_mul mul_one mul_assoc) in
/-- **The graded algebra of a family of bilinear products**: the structure map of
`TauCeti.DirectSum.gRingOfBilinear` sends `r : R` to `r • one`. -/
@[expose, instance_reducible]
def gAlgebraOfBilinear :
    @_root_.DirectSum.GAlgebra ι R A _ _ _ _
      (gRingOfBilinear mul one one_mul mul_one mul_assoc).toGSemiring :=
  letI := gRingOfBilinear mul one one_mul mul_one mul_assoc
  have smul_one_mul (r : R) {i : ι} (a : A i) :
      GradedMonoid.mk (A := A) 0 (r • one) * GradedMonoid.mk i a = GradedMonoid.mk i (r • a) := by
    rw [GradedMonoid.mk_mul_mk, gRingOfBilinear_gMul,
      gradedMonoid_mk_bilinear mul rfl (zero_add i), map_smul, LinearMap.smul_apply, one_mul]
  have mul_smul_one (r : R) {i : ι} (a : A i) :
      GradedMonoid.mk (A := A) i a * GradedMonoid.mk 0 (r • one) = GradedMonoid.mk i (r • a) := by
    rw [GradedMonoid.mk_mul_mk, gRingOfBilinear_gMul,
      gradedMonoid_mk_bilinear mul rfl (add_zero i), map_smul, mul_one]
  { toFun := (LinearMap.toSpanSingleton R (A 0) one).toAddMonoidHom
    map_one := one_smul R one
    map_mul r s :=
      (congrArg (GradedMonoid.mk 0) (mul_smul r s one)).trans (smul_one_mul r (s • one)).symm
    commutes r x := (smul_one_mul r x.2).trans (mul_smul_one r x.2).symm
    smul_def r x := (smul_one_mul r x.2).symm }

/-- The structure map of `TauCeti.DirectSum.gAlgebraOfBilinear` sends `r` to `r • one`. -/
@[simp]
theorem gAlgebraOfBilinear_toFun (r : R) :
    letI := gRingOfBilinear mul one one_mul mul_one mul_assoc
    (gAlgebraOfBilinear mul one one_mul mul_one mul_assoc).toFun r = r • one :=
  rfl

end Bilinear

section Congr

variable {R ι : Type*} [Semiring R] [DecidableEq ι] [Add ι] {A B : ι → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)] [∀ i, Module R (A i)]
  [∀ i, Module R (B i)]
  [_root_.DirectSum.GNonUnitalNonAssocSemiring A] [_root_.DirectSum.GNonUnitalNonAssocSemiring B]

variable (e : ∀ i, A i ≃ₗ[R] B i)
  (he : ∀ {i j : ι} (a : A i) (b : A j),
    e (i + j) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (e i a) (e j b))

include he in
/-- The isomorphism `DirectSum.congrLinearEquiv` preserves products if its components do. -/
private theorem congrLinearEquiv_mul (x y : ⨁ i, A i) :
    _root_.DirectSum.congrLinearEquiv e (x * y) =
      _root_.DirectSum.congrLinearEquiv e x * _root_.DirectSum.congrLinearEquiv e y :=
  -- the function underlying `DirectSum.congrLinearEquiv e` is `DirectSum.map`, by definition
  map_mul_of_forall_gMul (fun i ↦ (e i).toAddEquiv.toAddMonoidHom) he x y

/-- Linear isomorphisms `e i : A i ≃ₗ[R] B i` which preserve the homogeneous products form an
isomorphism of algebras `⨁ i, A i ≃ₐ[R] ⨁ i, B i`. -/
def congrAlgEquiv : (⨁ i, A i) ≃ₐ[R] ⨁ i, B i :=
  AlgEquiv.ofLinearEquiv (_root_.DirectSum.congrLinearEquiv e) (congrLinearEquiv_mul e he)

/-- The isomorphism `TauCeti.DirectSum.congrAlgEquiv` acts componentwise. -/
@[simp]
theorem congrAlgEquiv_apply (x : ⨁ i, A i) (i : ι) : congrAlgEquiv e he x i = e i (x i) := by
  rw [congrAlgEquiv, AlgEquiv.ofLinearEquiv_apply, _root_.DirectSum.coe_congrLinearEquiv,
    _root_.DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]

/-- The isomorphism `TauCeti.DirectSum.congrAlgEquiv` is the given one in each degree. -/
@[simp]
theorem congrAlgEquiv_of (i : ι) (a : A i) :
    congrAlgEquiv e he (_root_.DirectSum.of A i a) = _root_.DirectSum.of B i (e i a) := by
  rw [congrAlgEquiv, AlgEquiv.ofLinearEquiv_apply, _root_.DirectSum.coe_congrLinearEquiv,
    ← _root_.DirectSum.lof_eq_of R, _root_.DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap,
    _root_.DirectSum.lof_eq_of]

/-- The inverse of `TauCeti.DirectSum.congrAlgEquiv` is the given inverse in each degree. -/
@[simp]
theorem congrAlgEquiv_symm_of (i : ι) (b : B i) :
    (congrAlgEquiv e he).symm (_root_.DirectSum.of B i b) =
      _root_.DirectSum.of A i ((e i).symm b) := by
  rw [AlgEquiv.symm_apply_eq, congrAlgEquiv_of, LinearEquiv.apply_symm_apply]

end Congr

end TauCeti.DirectSum
