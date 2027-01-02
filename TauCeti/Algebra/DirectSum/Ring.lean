/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Graded rings and algebras from bi-additive products

Let `A : ι → Type*` be a family of additive groups indexed by an additive monoid, with bi-additive
products `mul i j : A i →+ A j →+ A (i + j)` and an element `one : A 0` satisfying the graded unit
and associativity laws, as equalities in the graded monoid `GradedMonoid A`, so that the degrees
`0 + i`, `i + 0` and `i + j + k`, `i + (j + k)` need not agree definitionally. The remaining fields
of Mathlib's `DirectSum.GRing` are determined by these: distributivity is the bi-additivity of
`mul`, and the casts of integers are the multiples of `one`. This file builds the graded ring from
the product and the unit alone, so that it depends only on them. If `A` already carries a graded
multiplication, a unit for it gives a graded ring extending that multiplication
(`TauCeti.DirectSum.gRingOfOne`).

For products without a unit, Mathlib's `DirectSum.GNonUnitalNonAssocSemiring` gives the direct sum a
multiplication, and no graded class records its associativity. It is enough to check it on
homogeneous elements (`TauCeti.DirectSum.mul_assoc_of_gradedMonoid_mk`). Likewise a family of
additive maps which preserves the homogeneous products preserves the product of the direct sum
(`TauCeti.DirectSum.map_mul_of_forall_gMul`), and if the maps are isomorphisms `A i ≃+ B i`, they
form an isomorphism of rings `⨁ i, A i ≃+* ⨁ i, B i` (`TauCeti.DirectSum.congrRingEquiv`).

Transporting a homogeneous element along an equality of degrees changes neither the element of the
graded monoid (`TauCeti.DirectSum.gradedMonoid_mk_cast`) nor that of the direct sum
(`TauCeti.DirectSum.of_cast`).

If the `A i` are modules over a commutative semiring `R` and the homogeneous products are
`R`-bilinear, then `A` is a graded `R`-algebra (`TauCeti.DirectSum.gAlgebraOfModule`), as for
Mathlib's `Algebra.ofModule`.

## Main definitions

* `TauCeti.DirectSum.gRingOfOne`: the `DirectSum.GRing` structure extending an associative graded
  multiplication on `A` with a two-sided unit `one`.
* `TauCeti.DirectSum.gRingOfMul`: the `DirectSum.GRing` structure on `A` with homogeneous product
  `mul` and unit `one`.
* `TauCeti.DirectSum.gAlgebraOfModule`: the `DirectSum.GAlgebra` structure on a graded semiring with
  bilinear homogeneous products.
* `TauCeti.DirectSum.congrRingEquiv`: the isomorphism of direct sums given by isomorphisms in each
  degree which preserve products.

## Main results

* `TauCeti.DirectSum.gRingOfMul_congr`: `TauCeti.DirectSum.gRingOfMul` depends only on the product
  and the unit, not on the proofs of the laws.
* `TauCeti.DirectSum.mul_assoc_of_gradedMonoid_mk`: the product of a direct sum is associative if
  it is so on homogeneous elements.
* `TauCeti.DirectSum.gradedMonoid_smul_one_mul`, `TauCeti.DirectSum.gradedMonoid_mul_smul_one`:
  multiplication by `r • 1` in the graded monoid is scalar multiplication by `r`.
* `TauCeti.DirectSum.map_mul_of_forall_gMul`: `DirectSum.map` preserves products if its components
  do.

None of these graded structures is an instance: the product and the unit are data that are not
determined by `A`, and bilinearity is not a class.
-/

public section

open scoped DirectSum

namespace TauCeti.DirectSum

section Cast

variable {R ι : Type*} [Semiring R] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] {i j : ι}

/-- Transporting a homogeneous element along an equality of degrees does not change it as an
element of the graded monoid. -/
-- Not `@[simp]`, like the next lemma: `LinearEquiv.cast_apply` rewrites the left-hand side.
theorem gradedMonoid_mk_cast (h : i = j) (a : A i) :
    GradedMonoid.mk j (LinearEquiv.cast (R := R) h a) = GradedMonoid.mk i a := by
  subst h
  rw [LinearEquiv.cast_apply, cast_eq]

/-- Transporting a homogeneous element along an equality of degrees does not change it as an
element of the direct sum. -/
theorem of_cast [DecidableEq ι] (h : i = j) (a : A i) :
    _root_.DirectSum.of A j (LinearEquiv.cast (R := R) h a) = _root_.DirectSum.of A i a :=
  _root_.DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_mk_cast h a)

end Cast

section OfOne

variable {ι : Type*} [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
  [_root_.DirectSum.GNonUnitalNonAssocSemiring A] (one : A 0)

/-- **The graded ring of a unit.** If the homogeneous products of `A` are associative with a
two-sided unit `one` in degree zero, as elements of the graded monoid, then `A` is a graded ring.
Its products are the given ones, so that this graded ring extends the given
`DirectSum.GNonUnitalNonAssocSemiring` structure. -/
@[expose, instance_reducible]
def gRingOfOne
    (one_mul : ∀ {i : ι} (a : A i),
      GradedMonoid.mk (A := A) (0 + i) (GradedMonoid.GMul.mul one a) = ⟨i, a⟩)
    (mul_one : ∀ {i : ι} (a : A i),
      GradedMonoid.mk (A := A) (i + 0) (GradedMonoid.GMul.mul a one) = ⟨i, a⟩)
    (mul_assoc : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
      GradedMonoid.mk (A := A) (i + j + k) (GradedMonoid.GMul.mul (GradedMonoid.GMul.mul a b) c) =
        ⟨i + (j + k), GradedMonoid.GMul.mul a (GradedMonoid.GMul.mul b c)⟩) :
    _root_.DirectSum.GRing A :=
  letI : GradedMonoid.GOne A := ⟨one⟩
  { one_mul a := one_mul a.2
    mul_one a := mul_one a.2
    mul_assoc a b c := mul_assoc a.2 b.2 c.2
    natCast n := n • one
    natCast_zero := zero_smul _ _
    natCast_succ n := succ_nsmul _ n
    intCast n := n • one
    intCast_ofNat n := natCast_zsmul _ n
    intCast_negSucc_ofNat n := negSucc_zsmul _ n }

/-- In `TauCeti.DirectSum.gRingOfOne`, the product of homogeneous elements is the given
product. -/
-- Not `@[simp]`: the two sides agree up to unfolding of instances.
theorem gRingOfOne_gMul {one_mul mul_one mul_assoc} {i j : ι} (a : A i) (b : A j) :
    (gRingOfOne (A := A) one one_mul mul_one mul_assoc).toGMul.mul a b =
      GradedMonoid.GMul.mul a b :=
  rfl

/-- In `TauCeti.DirectSum.gRingOfOne`, the unit is the given unit. -/
@[simp]
theorem gRingOfOne_gOne {one_mul mul_one mul_assoc} :
    letI := gRingOfOne (A := A) one one_mul mul_one mul_assoc
    GradedMonoid.GOne.one (A := A) = one :=
  rfl

end OfOne

variable {ι : Type*} [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
  (mul : ∀ i j, A i →+ A j →+ A (i + j)) (one : A 0)

/-- **The graded ring of a bi-additive product.** A family of bi-additive products
`mul i j : A i →+ A j →+ A (i + j)` which is associative, with a two-sided unit `one` in degree
zero, as elements of the graded monoid, makes `A` a graded ring. Its data are `mul` and `one`
alone, so that it is determined by them (`TauCeti.DirectSum.gRingOfMul_congr`). -/
@[expose, instance_reducible]
def gRingOfMul
    (one_mul : ∀ {i : ι} (a : A i), GradedMonoid.mk (A := A) (0 + i) (mul 0 i one a) = ⟨i, a⟩)
    (mul_one : ∀ {i : ι} (a : A i), GradedMonoid.mk (A := A) (i + 0) (mul i 0 a one) = ⟨i, a⟩)
    (mul_assoc : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
      GradedMonoid.mk (A := A) (i + j + k) (mul (i + j) k (mul i j a b) c) =
        ⟨i + (j + k), mul i (j + k) a (mul j k b c)⟩) :
    _root_.DirectSum.GRing A :=
  letI : _root_.DirectSum.GNonUnitalNonAssocSemiring A :=
    { mul a b := mul _ _ a b
      mul_zero a := map_zero (mul _ _ a)
      zero_mul b := DFunLike.congr_fun (map_zero (mul _ _)) b
      mul_add a b c := map_add (mul _ _ a) b c
      add_mul a b c := DFunLike.congr_fun (map_add (mul _ _) a b) c }
  gRingOfOne one one_mul mul_one mul_assoc

section

variable {mul one}
  {one_mul : ∀ {i : ι} (a : A i), GradedMonoid.mk (A := A) (0 + i) (mul 0 i one a) = ⟨i, a⟩}
  {mul_one : ∀ {i : ι} (a : A i), GradedMonoid.mk (A := A) (i + 0) (mul i 0 a one) = ⟨i, a⟩}
  {mul_assoc : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
    GradedMonoid.mk (A := A) (i + j + k) (mul (i + j) k (mul i j a b) c) =
      ⟨i + (j + k), mul i (j + k) a (mul j k b c)⟩}

/-- In `TauCeti.DirectSum.gRingOfMul`, the product of homogeneous elements is the given
product. -/
-- Not `@[simp]`: the product passed to `TauCeti.DirectSum.gRingOfMul` is often a composite such
-- as `LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom`, and the graded rings built from it state
-- their own simp lemmas in terms of `f`, such as `LinearMap.cohomologyGRing_gMul`.
theorem gRingOfMul_gMul {i j : ι} (a : A i) (b : A j) :
    letI := gRingOfMul mul one one_mul mul_one mul_assoc
    GradedMonoid.GMul.mul (A := A) a b = mul i j a b :=
  rfl

/-- In `TauCeti.DirectSum.gRingOfMul`, the unit is the given unit. -/
@[simp]
theorem gRingOfMul_gOne :
    letI := gRingOfMul mul one one_mul mul_one mul_assoc
    GradedMonoid.GOne.one (A := A) = one :=
  rfl

/-- `TauCeti.DirectSum.gRingOfMul` depends only on the product and the unit. -/
theorem gRingOfMul_congr {mul' : ∀ i j, A i →+ A j →+ A (i + j)} {one' : A 0}
    (hmul : mul = mul') (hone : one = one') {one_mul' mul_one' mul_assoc'} :
    gRingOfMul mul one one_mul mul_one mul_assoc =
      gRingOfMul mul' one' one_mul' mul_one' mul_assoc' := by
  subst hmul hone
  rfl

end

section SMulOne

variable {S ι : Type*} [AddMonoid ι] {A : ι → Type*} [∀ i, SMul S (A i)] [GradedMonoid.GMonoid A]
  (r : S)

/-- If the scalar `r` can be taken out of the products `(r • 1) a`, then left multiplication by
`r • 1` in the graded monoid is scalar multiplication by `r`. -/
theorem gradedMonoid_smul_one_mul
    (smul_mul : ∀ {i : ι} (a : A i), GradedMonoid.GMul.mul (r • GradedMonoid.GOne.one) a =
      r • GradedMonoid.GMul.mul GradedMonoid.GOne.one a) :
    ∀ x : GradedMonoid A, GradedMonoid.mk 0 (r • GradedMonoid.GOne.one) * x = r • x
  | .mk i a => by
    rw [GradedMonoid.mk_mul_mk, smul_mul, ← GradedMonoid.smul_mk, ← GradedMonoid.mk_mul_mk]
    exact congrArg (r • ·) (one_mul (GradedMonoid.mk i a))

/-- If the scalar `r` can be taken out of the products `a (r • 1)`, then right multiplication by
`r • 1` in the graded monoid is scalar multiplication by `r`. -/
theorem gradedMonoid_mul_smul_one
    (mul_smul : ∀ {i : ι} (a : A i), GradedMonoid.GMul.mul a (r • GradedMonoid.GOne.one) =
      r • GradedMonoid.GMul.mul a GradedMonoid.GOne.one) :
    ∀ x : GradedMonoid A, x * GradedMonoid.mk 0 (r • GradedMonoid.GOne.one) = r • x
  | .mk i a => by
    rw [GradedMonoid.mk_mul_mk, mul_smul, ← GradedMonoid.smul_mk, ← GradedMonoid.mk_mul_mk]
    exact congrArg (r • ·) (mul_one (GradedMonoid.mk i a))

end SMulOne

section OfModule

variable {R ι : Type*} [CommSemiring R] [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] [_root_.DirectSum.GSemiring A]

/-- **The graded algebra of a bilinear product.** A graded semiring whose homogeneous products are
bilinear over `R` is a graded `R`-algebra, with structure map `r ↦ r • 1` into degree zero. This is
the graded version of `Algebra.ofModule`. -/
@[instance_reducible]
def gAlgebraOfModule
    (smul_mul : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul (r • a) b = r • GradedMonoid.GMul.mul a b)
    (mul_smul : ∀ (r : R) {i j : ι} (a : A i) (b : A j),
      GradedMonoid.GMul.mul a (r • b) = r • GradedMonoid.GMul.mul a b) :
    _root_.DirectSum.GAlgebra R A where
  toFun := (LinearMap.toSpanSingleton R (A 0) GradedMonoid.GOne.one).toAddMonoidHom
  map_one := by rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply_one]
  map_mul r s := by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    rw [← GradedMonoid.mk_mul_mk, gradedMonoid_smul_one_mul r (smul_mul r _), GradedMonoid.smul_mk,
      SemigroupAction.mul_smul]
  commutes r x := by
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      gradedMonoid_smul_one_mul r (smul_mul r _),
      gradedMonoid_mul_smul_one (A := A) r (mul_smul r · _)]
  smul_def r x := by
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply,
      gradedMonoid_smul_one_mul r (smul_mul r _)]

/-- The structure map of `TauCeti.DirectSum.gAlgebraOfModule` is `r ↦ r • 1`. -/
-- Not `@[simp]`, like `TauCeti.DirectSum.gRingOfMul_gMul`: the graded algebras built from it state
-- their own simp lemmas in terms of their unit.
theorem gAlgebraOfModule_toFun {smul_mul mul_smul} (r : R) :
    (gAlgebraOfModule (A := A) smul_mul mul_smul).toFun r = r • GradedMonoid.GOne.one :=
  LinearMap.toSpanSingleton_apply ..

end OfModule

section NonUnital

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]

/-- **Associativity on homogeneous elements.** If the homogeneous products of a family `A` are
associative, as elements of the graded monoid, then the product of `⨁ i, A i` is associative. No
unit is required. -/
theorem mul_assoc_of_gradedMonoid_mk [AddSemigroup ι]
    [_root_.DirectSum.GNonUnitalNonAssocSemiring A]
    (h : ∀ {i j k : ι} (a : A i) (b : A j) (c : A k),
      GradedMonoid.mk (A := A) (i + j + k) (GradedMonoid.GMul.mul (GradedMonoid.GMul.mul a b) c) =
        ⟨i + (j + k), GradedMonoid.GMul.mul a (GradedMonoid.GMul.mul b c)⟩)
    (x y z : ⨁ i, A i) : x * y * z = x * (y * z) := by
  induction x using _root_.DirectSum.induction_on with
  | zero => simp only [zero_mul]
  | add x x' hx hx' => simp only [add_mul, hx, hx']
  | of i a =>
    induction y using _root_.DirectSum.induction_on with
    | zero => simp only [zero_mul, mul_zero]
    | add y y' hy hy' => simp only [add_mul, mul_add, hy, hy']
    | of j b =>
      induction z using _root_.DirectSum.induction_on with
      | zero => simp only [mul_zero]
      | add z z' hz hz' => simp only [mul_add, hz, hz']
      | of k c =>
        simp only [_root_.DirectSum.of_mul_of]
        exact _root_.DirectSum.of_eq_of_gradedMonoid_eq (h a b c)

/-- **Multiplicativity on homogeneous elements.** A family of additive maps `f i : A i →+ B i` which
preserves the homogeneous products induces a multiplicative map `⨁ i, A i → ⨁ i, B i`. -/
theorem map_mul_of_forall_gMul [Add ι] [_root_.DirectSum.GNonUnitalNonAssocSemiring A]
    {B : ι → Type*} [∀ i, AddCommMonoid (B i)] [_root_.DirectSum.GNonUnitalNonAssocSemiring B]
    (f : ∀ i, A i →+ B i)
    (h : ∀ {i j : ι} (a : A i) (b : A j),
      f (i + j) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (f i a) (f j b))
    (x y : ⨁ i, A i) :
    _root_.DirectSum.map f (x * y) = _root_.DirectSum.map f x * _root_.DirectSum.map f y := by
  induction x using _root_.DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | of i a =>
    induction y using _root_.DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | of j b => simp only [_root_.DirectSum.of_mul_of, _root_.DirectSum.map_of, h]

section CongrRingEquiv

variable [Add ι] {B : ι → Type*} [∀ i, AddCommMonoid (B i)]
  [_root_.DirectSum.GNonUnitalNonAssocSemiring A] [_root_.DirectSum.GNonUnitalNonAssocSemiring B]

/-- Additive isomorphisms `e i : A i ≃+ B i` which preserve the homogeneous products form an
isomorphism of rings `⨁ i, A i ≃+* ⨁ i, B i`. -/
def congrRingEquiv (e : ∀ i, A i ≃+ B i)
    (he : ∀ {i j : ι} (a : A i) (b : A j),
      e (i + j) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (e i a) (e j b)) :
    (⨁ i, A i) ≃+* ⨁ i, B i where
  __ := _root_.DirectSum.congrAddEquiv e
  map_mul' := map_mul_of_forall_gMul (fun i ↦ (e i).toAddMonoidHom) he

variable (e : ∀ i, A i ≃+ B i)
  (he : ∀ {i j : ι} (a : A i) (b : A j),
    e (i + j) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (e i a) (e j b))

/-- The function underlying `TauCeti.DirectSum.congrRingEquiv` is `DirectSum.map`. -/
-- Not `@[simp]`: `TauCeti.DirectSum.congrRingEquiv_apply` and its companions are stated for
-- `TauCeti.DirectSum.congrRingEquiv` itself.
theorem coe_congrRingEquiv :
    ⇑(congrRingEquiv e he) = _root_.DirectSum.map fun i ↦ (e i).toAddMonoidHom :=
  _root_.DirectSum.coe_congrAddEquiv e

/-- The isomorphism `TauCeti.DirectSum.congrRingEquiv` acts componentwise. -/
@[simp]
theorem congrRingEquiv_apply (x : ⨁ i, A i) (i : ι) : congrRingEquiv e he x i = e i (x i) := by
  rw [coe_congrRingEquiv, _root_.DirectSum.map_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass]

/-- The isomorphism `TauCeti.DirectSum.congrRingEquiv` is the given one in each degree. -/
@[simp]
theorem congrRingEquiv_of (i : ι) (a : A i) :
    congrRingEquiv e he (_root_.DirectSum.of A i a) = _root_.DirectSum.of B i (e i a) := by
  rw [coe_congrRingEquiv, _root_.DirectSum.map_of, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass]

/-- The inverse of `TauCeti.DirectSum.congrRingEquiv` is the given inverse in each degree. -/
@[simp]
theorem congrRingEquiv_symm_of (i : ι) (b : B i) :
    (congrRingEquiv e he).symm (_root_.DirectSum.of B i b) =
      _root_.DirectSum.of A i ((e i).symm b) := by
  rw [RingEquiv.symm_apply_eq, congrRingEquiv_of, AddEquiv.apply_symm_apply]

/-- The identities in each degree form the identity of the direct sum. -/
@[simp]
theorem congrRingEquiv_refl :
    congrRingEquiv (fun i ↦ AddEquiv.refl (A i)) (fun _ _ ↦ by simp only [AddEquiv.refl_apply]) =
      RingEquiv.refl (⨁ i, A i) :=
  RingEquiv.ext fun x ↦ _root_.DirectSum.ext fun i ↦ by
    rw [congrRingEquiv_apply, AddEquiv.refl_apply, RingEquiv.refl_apply]

/-- The isomorphism of direct sums given by composites is the composite of the isomorphisms. -/
theorem congrRingEquiv_trans {C : ι → Type*} [∀ i, AddCommMonoid (C i)]
    [_root_.DirectSum.GNonUnitalNonAssocSemiring C] (e' : ∀ i, B i ≃+ C i)
    (he' : ∀ {i j : ι} (a : B i) (b : B j),
      e' (i + j) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (e' i a) (e' j b)) :
    congrRingEquiv (fun i ↦ (e i).trans (e' i))
        (fun a b ↦ by simp only [AddEquiv.trans_apply, he, he']) =
      (congrRingEquiv e he).trans (congrRingEquiv e' he') :=
  RingEquiv.ext fun x ↦ _root_.DirectSum.ext fun i ↦ by
    rw [RingEquiv.trans_apply, congrRingEquiv_apply, congrRingEquiv_apply, congrRingEquiv_apply,
      AddEquiv.trans_apply]

/-- The inverse of `TauCeti.DirectSum.congrRingEquiv` is given by the inverses in each degree. -/
-- Not `@[simp]`: on homogeneous elements, `TauCeti.DirectSum.congrRingEquiv_symm_of` evaluates the
-- inverse directly.
theorem congrRingEquiv_symm :
    (congrRingEquiv e he).symm = congrRingEquiv (fun i ↦ (e i).symm)
      (fun a b ↦ by simp only [AddEquiv.symm_apply_eq, he, AddEquiv.apply_symm_apply]) :=
  RingEquiv.ext fun x ↦ (RingEquiv.symm_apply_eq _).2 <| _root_.DirectSum.ext fun i ↦ by
    rw [congrRingEquiv_apply, congrRingEquiv_apply, AddEquiv.apply_symm_apply]

end CongrRingEquiv

end NonUnital

end TauCeti.DirectSum
