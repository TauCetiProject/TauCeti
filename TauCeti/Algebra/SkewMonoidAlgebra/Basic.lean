/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Basic lemmas on the skew monoid algebra

This file records `SkewMonoidAlgebra.liftNCRingHom_single`, the value of the ring homomorphism
`SkewMonoidAlgebra.liftNCRingHom f g h : SkewMonoidAlgebra k G →+* R` on `single a b`. It is the
skew counterpart of Mathlib's `MonoidAlgebra.liftNCRingHom_single`.
The lemma `SkewMonoidAlgebra.mapDomainRingHom_apply` computes `SkewMonoidAlgebra.mapDomainRingHom`.

It also provides ring-homomorphism extensionality with an arbitrary target semiring,
coefficient-support filtering (`SkewMonoidAlgebra.filter`,
`SkewMonoidAlgebra.filter_add_filter_not`), and the instances saying that scalars `R` acting on the
coefficients commute with, and form a scalar tower over, multiplication in
`SkewMonoidAlgebra k G` (`SkewMonoidAlgebra.smulCommClass_self` and
`SkewMonoidAlgebra.isScalarTower_self_of_isScalarTower`), generalizing Mathlib's
`SkewMonoidAlgebra.isScalarTower_self` from `R = k`. For a `k`-algebra `A` with an action of `G`
commuting with scalars, they are the hypotheses on the module structure of `A ⋊ G` under which a
corner of `A ⋊ G` is a `k`-algebra (`IsIdempotentElem.Corner.instAlgebra`).
Monomials with unit exponent and unit coefficient are units (`SkewMonoidAlgebra.isUnit_single`),
and equivariant coefficient ring homomorphisms lift entrywise
(`SkewMonoidAlgebra.mapRingHom`); an injective one lifts to an injective one
(`SkewMonoidAlgebra.mapRingHom_injective`). The inclusion of the coefficients is an algebra
homomorphism (`SkewMonoidAlgebra.singleOneAlgHom`).
A skew monoid algebra over an infinite monoid is infinite-dimensional over its coefficients, so
its `Module.finrank` is zero (`SkewMonoidAlgebra.finrank_eq_zero_of_infinite`).
-/

public section

namespace SkewMonoidAlgebra

/-- A nonzero coefficient witnesses a nonzero skew monoid algebra element. -/
theorem ne_zero_of_coeff_ne_zero {K G : Type*} [AddCommMonoid K] {P : SkewMonoidAlgebra K G}
    {a : G} (h : P.coeff a ≠ 0) : P ≠ 0 :=
  fun hp ↦ h (by rw [hp, coeff_zero, zero_apply])

variable {k G R : Type*} [Semiring k] [Monoid G] [MulSemiringAction G k] [Semiring R]

/-- Ring homomorphisms from a skew monoid algebra to any semiring agree if they agree
on all `single 1 b` and all `single a 1`. -/
theorem ringHom_ext_of {f g : SkewMonoidAlgebra k G →+* R}
    (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
    (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g := by
  apply RingHom.toAddMonoidHom_injective
  apply addHom_ext
  intro a b
  have hs : single a b = single 1 b * single a (1 : k) := by
    simp [single_mul_single]
  simp only [AddMonoidHom.coe_ofClass, hs, map_mul, h₁, h_of]

/-- `SkewMonoidAlgebra.liftNCRingHom f g h` sends `single a b` to `f b * g a`. -/
@[simp]
theorem liftNCRingHom_single (f : k →+* R) (g : G →* R)
    (h_comm : ∀ {x y}, f (y • x) * g y = g y * f x) (a : G) (b : k) :
    liftNCRingHom f g h_comm (single a b) = f b * g a :=
  liftNC_single _ _ _ _

/-- `SkewMonoidAlgebra.mapDomainRingHom` is `SkewMonoidAlgebra.mapDomain` on elements. -/
@[simp]
theorem mapDomainRingHom_apply {H F : Type*} [Monoid H] [MulSemiringAction H k] [FunLike F G H]
    [MonoidHomClass F G H] {φ : F} (hφ : ∀ (g : G) (a : k), g • a = φ g • a)
    (f : SkewMonoidAlgebra k G) : mapDomainRingHom hφ f = mapDomain φ f :=
  (rfl)

/-- Restrict a skew monoid algebra element to the exponents satisfying `p`. -/
def filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) : SkewMonoidAlgebra k G :=
  ofCoeff (f.coeff.filter p)

/-- The coefficient of a filtered skew monoid algebra element agrees with `f.coeff` where `p`
holds and vanishes elsewhere. -/
@[simp]
theorem coeff_filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) (a : G) :
    (f.filter p).coeff a = if p a then f.coeff a else 0 :=
  Finsupp.filter_apply p f.coeff a

/-- Splitting a skew monoid algebra element along a predicate `p` and its negation recovers the
original element. -/
theorem filter_add_filter_not {k G : Type*} [AddCommMonoid k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) :
    f.filter p + f.filter (fun a ↦ ¬ p a) = f := by
  apply coeffAddEquiv.injective
  rw [map_add, coeffAddEquiv_apply, coeffAddEquiv_apply, coeffAddEquiv_apply]
  exact Finsupp.filter_add_filter_not f.coeff p

/-- A skew monoid algebra over an infinite monoid is infinite-dimensional over its coefficients,
so its `Module.finrank` is zero. -/
theorem finrank_eq_zero_of_infinite {k G : Type*} [Semiring k] [Nontrivial k] [Infinite G] :
    Module.finrank k (SkewMonoidAlgebra k G) = 0 :=
  (basisSingleOne (k := k) (G := G)).linearIndependent.finrank_eq_zero_of_infinite

section ScalarTower

variable {R : Type*} [DistribSMul R k]

/-- If scalars `R` form a scalar tower over multiplication in the coefficient semiring `k`, they
form one over multiplication in `SkewMonoidAlgebra k G`: `(r • x) * y = r • (x * y)`. -/
instance isScalarTower_self_of_isScalarTower [IsScalarTower R k k] :
    IsScalarTower R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_assoc r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_mul_assoc]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

/-- If scalars `R` commute with multiplication in the coefficient semiring `k` and with the action
of `G` on `k`, they commute with multiplication in `SkewMonoidAlgebra k G`:
`x * (r • y) = r • (x * y)`. -/
instance smulCommClass_self [SMulCommClass R k k] [SMulCommClass G R k] :
    SMulCommClass R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_comm r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_comm g r b, mul_smul_comm]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

end ScalarTower

/-- A monomial whose exponent and coefficient are units is a unit. -/
theorem isUnit_single {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R] {a : G}
    {c : R} (ha : IsUnit a) (hc : IsUnit c) : IsUnit (single a c) := by
  have hmul : single a c = single (1 : G) c * single a (1 : R) := by
    rw [single_mul_single, one_mul, one_smul, mul_one]
  rw [hmul, ← of_apply]
  exact (hc.map (singleOneRingHom (k := R) (G := G))).mul (ha.map (of R G))

/-- Apply an equivariant ring homomorphism to the coefficients of a skew monoid algebra. -/
noncomputable def mapRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S) :
    SkewMonoidAlgebra R G →+* SkewMonoidAlgebra S G :=
  liftNCRingHom (singleOneRingHom.comp (f : R →+* S)) (of S G) fun {x y} ↦ by
    simp [singleOneRingHom, single_mul_single]

/-- `SkewMonoidAlgebra.mapRingHom` applies the coefficient map to a monomial. -/
@[simp]
theorem mapRingHom_single {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S) (g : G) (r : R) :
    mapRingHom f (single g r) = single g (f r) := by
  rw [mapRingHom, liftNCRingHom_single]
  · simp [singleOneRingHom, single_mul_single]
  · intro x y
    simp [singleOneRingHom, single_mul_single]

/-- `SkewMonoidAlgebra.mapRingHom` acts entrywise on coefficients. -/
@[simp]
theorem coeff_mapRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S)
    (P : SkewMonoidAlgebra R G) (g : G) :
    (mapRingHom f P).coeff g = f (P.coeff g) := by
  classical
  induction P using induction_on with
  | zero => simp
  | single h r =>
    rw [mapRingHom_single, coeff_single_apply, coeff_single_apply]
    split_ifs <;> simp
  | add P Q hP hQ => simp [hP, hQ]

/-- An injective equivariant ring homomorphism induces an injective homomorphism of skew monoid
algebras. -/
theorem mapRingHom_injective {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S] {f : R →+*[G] S}
    (hf : Function.Injective f) : Function.Injective (mapRingHom f) := fun P Q h ↦
  ext fun g ↦ hf (by rw [← coeff_mapRingHom, ← coeff_mapRingHom, h])

/-- The inclusion `a ↦ single 1 a` of a `k`-algebra `A` in its skew monoid algebra, as a
homomorphism of `k`-algebras. -/
noncomputable def singleOneAlgHom {k A G : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A] : A →ₐ[k] SkewMonoidAlgebra A G where
  __ := singleOneRingHom
  commutes' r := by simp [singleOneRingHom]

@[simp]
theorem singleOneAlgHom_apply {k A G : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A] (a : A) :
    (singleOneAlgHom (k := k) a : SkewMonoidAlgebra A G) = single 1 a := by
  rfl

end SkewMonoidAlgebra
