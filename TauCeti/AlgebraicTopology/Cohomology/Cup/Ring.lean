/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
public import TauCeti.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The singular cohomology ring

Let `k` be a commutative ring and write `Hⁿ(X)` for the singular cohomology of a space `X` with
coefficients in `k`, with the cup product `⌣ : Hᵖ(X) × H^q(X) → Hᵖ⁺^q(X)` along `k ≅ k ⊗ k`
(`TopCat.singularCup`). The cup product is bilinear, associative (`TopCat.singularCup_assoc_unit`)
and unital, with unit the class `1 ∈ H⁰(X)` of the constant cocycle
(`TopCat.singularCohomologyZeroOne`). This file packages these laws as Mathlib's graded ring
structures, so that the direct sums of the cohomology groups become `k`-algebras whose product is
the cup product:

* the **cohomology ring** `H*(X) = ⨁ n, Hⁿ(X)`, a graded ring
  (`TopCat.singularCohomologyGRing`) and graded `k`-algebra
  (`TopCat.singularCohomologyGAlgebra`), in which
  `of n a * of m b = of (n + m) (a ⌣ b)` (`TopCat.of_mul_of_singularCohomology`);
* the **even cohomology ring** `⨁ i, H²ⁱ(X)`, graded by `i`, a graded commutative ring
  (`TopCat.evenSingularCohomologyGCommRing`) and graded `k`-algebra
  (`TopCat.evenSingularCohomologyGAlgebra`). It is commutative because the cup product is graded
  commutative, `b ⌣ a = (-1)^(p q) a ⌣ b` (`TopCat.singularCup_gradedComm_tensorUnit`), and the
  sign is `1` when `p` and `q` are even. The whole cohomology ring is not commutative in general:
  for the classes `α` and `β` of degree one on the two-torus pulled back from the two circle
  factors, `β ⌣ α = -(α ⌣ β) ≠ α ⌣ β` when `2 ≠ 0` in `k`
  (`TauCeti.singularCup_singularCohomologyTorusSnd_singularCohomologyTorusFst_ne`).

The even cohomology ring is the commutative ring on which divided powers of even-degree classes
live, such as the classes `uᵏ / k!` of a class `u` of degree two in the integral cohomology of a
torus.

For `k = ℤ` these structures concern the cohomology formed with the `ℤ`-linear structure
`ModuleCat.instLinear` of the category of `ℤ`-modules, as for `TopCat.singularCupExteriorPower`
and the cohomology of tori. Instance search would otherwise find the structure
`Linear.preadditiveIntLinear` of a preadditive category, which gives isomorphic but not
definitionally equal cohomology modules; files working with integral classes in this convention
declare `attribute [local instance 1100] ModuleCat.instLinear`.

A continuous map `f : X ⟶ Y` induces `k`-algebra homomorphisms of both rings, given in each degree
by the pullback `f^*` (`TopCat.singularCohomologyAlgHom`,
`TopCat.evenSingularCohomologyAlgHom`), since pullback commutes with cup products
(`TopCat.singularCup_naturality`) and preserves the unit class. Both are functorial.

The cup power `aᵈ` of a class `a` of degree `m` is recorded in any degree `n` given with a proof
of `d * m = n` (`TopCat.singularCohomologyPow`), as the component of degree `n` of the power of
`a` in the cohomology ring: that power has degree `d • m`, which is `n` only up to a rewriting
(`DirectSum.of_pow_eq_of_apply`); for a class of degree one, `aᵈ` thus lies in degree `d` itself.
It satisfies `a⁰ = 1`, `a¹ = a`, `aᵈ⁺¹ = aᵈ ⌣ a` and `(c • a)ᵈ = cᵈ • aᵈ`, in particular
`(-a)ᵈ = (-1)ᵈ • aᵈ`, and pullback commutes with cup powers
(`TopCat.singularCohomologyMap_singularCohomologyPow`). For a class of degree two, `aⁱ` is also the
`i`-th power of `a` in the even cohomology ring
(`TopCat.singularCohomologyPow_eq_of_one_pow_apply`).

## Main definitions

* `TopCat.singularCohomologyGRing`, `TopCat.singularCohomologyGAlgebra`: the cohomology ring.
* `TopCat.evenSingularCohomologyGCommRing`, `TopCat.evenSingularCohomologyGAlgebra`: the even
  cohomology ring, which is commutative.
* `TopCat.singularCohomologyAlgHom`, `TopCat.evenSingularCohomologyAlgHom`: the pullbacks along a
  continuous map, as `k`-algebra homomorphisms.
* `TopCat.evenSingularCohomologyAlgEquiv`: the isomorphism of even cohomology rings induced by an
  isomorphism of spaces.
* `TopCat.singularCohomologyPow a d h`: the cup power `aᵈ ∈ Hⁿ(X; k)` of `a ∈ Hᵐ(X; k)`, for
  `h : d * m = n`.

## Main results

* `TopCat.of_mul_of_singularCohomology`, `TopCat.one_singularCohomology`: the product of the
  cohomology ring is the cup product, and its unit is the unit class.
* `TopCat.of_singularCup`: the cup product `a ⌣ b` in any degree `n = p + q` is
  `of p a * of q b`.
* `TopCat.of_mul_of_eq_neg_one_pow_smul_singularCohomology`: homogeneous classes commute up to the
  sign `(-1)^(p q)`.
* `TopCat.mul_of_singularCohomology_apply`, `TopCat.of_mul_singularCohomology_apply`: the
  components of the product of any class with a homogeneous class, on the right and on the left.
* `TopCat.singularCohomology_mul_comm_of_two_eq_zero`: the cohomology ring is commutative when
  `2 = 0` in `k`, as for coefficients in `𝔽₂`.
* `TopCat.singularCohomologyCommRingOfTwoEqZero`: the cohomology ring as a commutative ring
  when `2 = 0` in `k`.
* `TauCeti.ModTwoCohomology X n`: the mod `2` cohomology `Hⁿ(X; 𝔽₂)`, as a type.
* `TopCat.subsingleton_singularCohomology_of_isEmpty`: the cohomology ring of the empty space is
  trivial.
* `TopCat.of_mul_of_evenSingularCohomology`, `TopCat.one_evenSingularCohomology`,
  `TopCat.of_singularCup_evenSingularCohomology`,
  `TopCat.subsingleton_evenSingularCohomology_of_isEmpty`: the same for the even cohomology ring.
* `TopCat.singularCohomologyAlgHom_apply`, `TopCat.evenSingularCohomologyAlgHom_apply`: the
  pullbacks on the cohomology rings are the pullback `f^*` in each degree.
* `TopCat.singularCohomologyAlgHom_comp`, `TopCat.evenSingularCohomologyAlgHom_comp`:
  functoriality of the pullbacks.
* `TopCat.singularCohomologyAlgHom_const`: the pullback of a class `x` along the constant map at
  `y` is the constant `x₀(y)`, where `x₀` is the component of degree zero of `x`; in particular
  classes of positive degree pull back to zero.
* `TopCat.bijective_singularCohomologyAlgHom`: a map inducing isomorphisms on cohomology in every
  degree induces a bijection of cohomology rings.
* `TopCat.of_singularCohomologyPow`, `TopCat.singularCohomologyMap_singularCohomologyPow`:
  the cup power `aᵈ` is the power of `a` in the cohomology ring, and pullback commutes with it.
* `TopCat.singularCohomologyPow_zero`, `TopCat.singularCohomologyPow_one`,
  `TopCat.singularCohomologyPow_succ`, `TopCat.singularCohomologyPow_succ'`: `a⁰ = 1`, `a¹ = a`
  and `aᵈ⁺¹ = aᵈ ⌣ a = a ⌣ aᵈ`.
* `TopCat.singularCup_singularCohomologyPow`: `a ⌣ aᵈ = aᵈ⁺¹`, in any degree `p = m + n`.
* `TopCat.singularCohomologyPow_eq_of_one_pow_apply`: for a class of degree two, `aⁱ` is the
  `i`-th power of `a` in the even cohomology ring.
* `TopCat.of_singularCohomologyPow_evenSingularCohomology`: the same equality in the even
  cohomology ring, `of i aⁱ = (of 1 a)ⁱ`.
* `TopCat.singularCohomologyPow_smul`, `TopCat.singularCohomologyPow_neg`: `(c • a)ᵈ = cᵈ • aᵈ`
  and `(-a)ᵈ = (-1)ᵈ • aᵈ`.
* `TopCat.singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul`,
  `TopCat.singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul`: if `f^* a' = -a`, then
  `f^*(a'ᵈ) = (-1)ᵈ • aᵈ` and `⟨a'ᵈ, f_* z⟩ = (-1)ᵈ • ⟨aᵈ, z⟩`.
* `TopCat.smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul`,
  `TopCat.singularKronecker_singularCohomologyPow_ne_zero_iff`: if moreover `f_* z = ε • z'`, then
  `ε • ⟨a'ᵈ, z'⟩ = (-1)ᵈ • ⟨aᵈ, z⟩`, and for `ε` regular on `k` one pairing vanishes exactly when
  the other does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring, Theorem 3.11 on graded commutativity, and Example 3.16 on the
  cohomology ring of a torus).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum AlgebraicTopology

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

section Laws

/-- The unit class `1 ∈ H⁰(X; k)`, as the morphism `k ⟶ H⁰(X; k)` sending `r` to `r • 1`. -/
private abbrev singularCohomologyOne :
    𝟙_ (ModuleCat.{w} k) ⟶
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne)

/-- The cup product `Hᵖ(X; k) ⊗ H^q(X; k) ⟶ Hⁿ(X; k)`, for `p + q = n`, as a morphism out of the
tensor product. -/
private abbrev singularCupHom (p q n : ℕ) (h : p + q = n) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p ⊗
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q ⟶
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  ModuleCat.ofHom (TensorProduct.lift (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h))

/-- The morphism `k ⟶ H⁰(X; k)` of the unit class sends `r` to `r • 1`. -/
private theorem singularCohomologyOne_apply (r : k) :
    X.singularCohomologyOne r = r • X.singularCohomologyZeroOne :=
  rfl

end Laws

section Ring

/-- **The singular cohomology ring** `H*(X; k) = ⨁ n, Hⁿ(X; k)`: the cup product makes the
singular cohomology groups with coefficients in a commutative ring `k` a graded ring, with unit
the class `1 ∈ H⁰(X; k)` of the constant cocycle. -/
instance singularCohomologyGRing :
    GRing fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  TauCeti.DirectSum.gRingOfBilinear
    (A := fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
    (X.singularCup k (λ_ _).inv (λ_ _).hom) X.singularCohomologyZeroOne
    (fun _ ↦ by simp) (fun _ ↦ by simp) (X.singularCup_assoc_unit k _ _ _ _)

/-- In the cohomology ring the product of homogeneous classes is their cup product. -/
@[simp]
theorem singularCohomologyGRing_gMul {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    GradedMonoid.GMul.mul
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
        a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b :=
  (rfl)

/-- In the cohomology ring the unit is the unit class `1 ∈ H⁰(X; k)`. -/
@[simp]
theorem singularCohomologyGRing_gOne :
    GradedMonoid.GOne.one
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) =
      X.singularCohomologyZeroOne :=
  (rfl)

/-- **The singular cohomology ring is a `k`-algebra**: the structure map `k → H⁰(X; k)` sends `r`
to `r • 1`, so that the scalar multiplication of `H*(X; k)` is the product with `r • 1`. -/
instance singularCohomologyGAlgebra :
    GAlgebra k fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  TauCeti.DirectSum.gAlgebraOfBilinear
    (A := fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
    (X.singularCup k (λ_ _).inv (λ_ _).hom) X.singularCohomologyZeroOne
    (fun _ ↦ by simp) (fun _ ↦ by simp) (X.singularCup_assoc_unit k _ _ _ _)

/-- The structure map `k → H⁰(X; k)` of the cohomology ring sends `r` to `r • 1`. -/
@[simp]
theorem singularCohomologyGAlgebra_toFun (r : k) :
    GAlgebra.toFun (R := k)
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) r =
      r • X.singularCohomologyZeroOne :=
  (rfl)

/-- **The structure map of the cohomology ring** sends `r ∈ k` to `r • 1`, for the unit class
`1 ∈ H⁰(X; k)`. -/
@[simp]
theorem algebraMap_singularCohomology (r : k) :
    algebraMap k (⨁ n,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) r =
      DirectSum.of _ 0 (r • X.singularCohomologyZeroOne) :=
  (DirectSum.algebraMap_apply k _ r).trans (congrArg _ (X.singularCohomologyGAlgebra_toFun r))

/-- **The product of the cohomology ring is the cup product**:
`of p a * of q b = of (p + q) (a ⌣ b)`. -/
@[simp]
theorem of_mul_of_singularCohomology {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        p a * DirectSum.of _ q b =
      DirectSum.of _ (p + q) (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) := by
  rw [of_mul_of, singularCohomologyGRing_gMul]

/-- **The unit of the cohomology ring** is the unit class `1 ∈ H⁰(X; k)`. -/
theorem one_singularCohomology :
    (1 : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) =
      DirectSum.of _ 0 X.singularCohomologyZeroOne := by
  rw [one_def, singularCohomologyGRing_gOne]

/-- **A cup product in the cohomology ring**, in any degree `n = p + q`: the class
`a ⌣ b ∈ Hⁿ(X; k)` is the product `of p a * of q b`. -/
theorem of_singularCup {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        n (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b) =
      DirectSum.of _ p a * DirectSum.of _ q b := by
  subst h
  exact (of_mul_of_singularCohomology X a b).symm

/-- **Homogeneous classes commute up to sign** in the cohomology ring: `b a = (-1)^(p q) a b` for
`a` of degree `p` and `b` of degree `q`. -/
theorem of_mul_of_eq_neg_one_pow_smul_singularCohomology {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        q b * DirectSum.of _ p a =
      ((-1 : ℤ) ^ (p * q)) • (DirectSum.of _ p a * DirectSum.of _ q b) := by
  rw [← X.of_singularCup (add_comm q p) b a, ← X.of_singularCup (rfl : p + q = p + q) a b,
    X.singularCup_gradedComm_tensorUnit k (by simp [unitors_inv_equal]) rfl a b, map_zsmul]

/-- **Multiplication by a homogeneous class on the right, in degrees**: the component of degree
`n + m` of the product of a class `x` of the cohomology ring with a class `c` of degree `m` is the
cup product with `c` of the component of degree `n` of `x`. -/
theorem mul_of_singularCohomology_apply {m : ℕ}
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (n : ℕ) :
    (x * DirectSum.of (fun n ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c :
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        (n + m) =
      X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (x n) c := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add x y hx hy => rw [add_mul, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of p a =>
    rw [of_mul_of_singularCohomology]
    by_cases h : p = n
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero, LinearMap.zero_apply]

/-- **Multiplication by a homogeneous class on the left, in degrees**: the component of degree
`n + m` of the product of a class `c` of degree `m` with a class `x` of the cohomology ring is
`(-1)^(n m)` times the cup product with `c` on the right of the component of degree `n` of `x`. -/
theorem of_mul_singularCohomology_apply {m : ℕ}
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m)
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (n : ℕ) :
    (DirectSum.of (fun n ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m c * x :
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        (n + m) =
      ((-1 : ℤ) ^ (n * m)) •
        X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (x n) c := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply, smul_zero]
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add,
      LinearMap.add_apply, smul_add]
  | of p a =>
    rw [of_mul_of_eq_neg_one_pow_smul_singularCohomology, DirectSum.smul_apply,
      mul_of_singularCohomology_apply]
    by_cases h : p = n
    · subst h
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, LinearMap.zero_apply, smul_zero,
        smul_zero]

/-- **The cohomology ring is commutative when `2 = 0` in `k`**, as for coefficients in `𝔽₂`: the
sign `(-1)^(p q)` of the graded commutativity `b ⌣ a = (-1)^(p q) a ⌣ b`
(`TopCat.singularCup_gradedComm_tensorUnit`) is then `1`. -/
theorem singularCohomology_mul_comm_of_two_eq_zero (h2 : (2 : k) = 0)
    (x y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    x * y = y * x := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add y y' hy hy' => rw [add_mul, mul_add, hy, hy']
    | of q b =>
      rw [X.of_mul_of_eq_neg_one_pow_smul_singularCohomology a b]
      -- In characteristic `2` every sign `±1` acts trivially.
      rcases neg_one_pow_eq_or ℤ (p * q) with h | h
      · rw [h, one_smul]
      · rw [h, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul k, h2, zero_smul]

/-- **The cohomology ring as a commutative ring when `2 = 0` in `k`**, as for coefficients in
`𝔽₂`: its product is commutative (`TopCat.singularCohomology_mul_comm_of_two_eq_zero`). It is not
an instance, since it depends on the hypothesis `h2`. -/
abbrev singularCohomologyCommRingOfTwoEqZero (h2 : (2 : k) = 0) :
    CommRing (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)) :=
  { (inferInstance : Ring (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w))) with
    mul_comm := X.singularCohomology_mul_comm_of_two_eq_zero h2 }

/-- **The cohomology ring of the empty space is trivial**: every cohomology group of the empty
space vanishes (`TauCeti.isZero_singularCohomology_of_isEmpty`). -/
instance subsingleton_singularCohomology_of_isEmpty [IsEmpty X] :
    Subsingleton (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)) :=
  ⟨fun _ _ ↦ DirectSum.ext fun n ↦
    have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) X n)
    Subsingleton.elim _ _⟩

end Ring

section EvenRing

/-- **The even singular cohomology ring** `⨁ i, H²ⁱ(X; k)`, graded by `i`, is a graded commutative
ring: the cup product makes the singular cohomology groups of even degree with coefficients in a
commutative ring `k` a graded ring, with unit the class `1 ∈ H⁰(X; k)` of the constant cocycle. It
is commutative because for classes `a` and `b` of degrees `p` and `q`,
`b ⌣ a = (-1)^(p q) a ⌣ b` (`TopCat.singularCup_gradedComm_tensorUnit`), and the sign is `1` when
`p` and `q` are even. -/
instance evenSingularCohomologyGCommRing :
    GCommRing fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :=
  -- `2 * 0` reduces to `0`, so the unit class lies in the summand of index `0`.
  TauCeti.ModuleCat.gCommRingOfHomogeneous _
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift
      (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm)))
    (fun _ ↦ TauCeti.ModuleCat.one_mul_of_bilinear _
      (fun i j n h ↦ X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) (by omega))
      fun b ↦ by simp [singularCohomologyOne_apply])
    (fun _ ↦ TauCeti.ModuleCat.mul_one_of_bilinear _
      (fun i j n h ↦ X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) (by omega))
      fun a ↦ by simp [singularCohomologyOne_apply])
    (fun _ _ _ ↦ TauCeti.ModuleCat.mul_assoc_of_bilinear
      (fun i j n h ↦ X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) (by omega))
      (X.singularCup_assoc_unit k _ _ _ _))
    (fun i j ↦ TauCeti.ModuleCat.mul_comm_of_bilinear
      (fun i j n h ↦ X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) (by omega))
      fun a b ↦ by
        simp [X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom)
          (by simp [unitors_inv_equal]) (by omega : 2 * i + 2 * j = 2 * (j + i)) a b,
          (even_two_mul i).mul_right (2 * j)])

/-- In the even cohomology ring the product of homogeneous classes is their cup product. -/
@[simp]
theorem evenSingularCohomologyGCommRing_gMul {i j : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    GradedMonoid.GMul.mul (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm
        a b :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gMul
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _ a b).trans
    (ModuleCat.MonoidalCategory.ofHom_lift_hom_tmul _ a b)

/-- In the even cohomology ring the unit is the unit class `1 ∈ H⁰(X; k)`. -/
@[simp]
theorem evenSingularCohomologyGCommRing_gOne :
    GradedMonoid.GOne.one (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) =
      X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gOne
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _).trans
    ((X.singularCohomologyOne_apply 1).trans (one_smul k _))

/-- **The even singular cohomology ring is a commutative `k`-algebra**: the structure map
`k → H⁰(X; k)` sends `r` to `r • 1`. -/
instance evenSingularCohomologyGAlgebra :
    GAlgebra k fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :=
  TauCeti.ModuleCat.gAlgebraOfHomogeneous
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift
      (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm)))
    _ _ _

/-- The structure map `k → H⁰(X; k)` of the even cohomology ring sends `r` to `r • 1`. -/
theorem evenSingularCohomologyGAlgebra_toFun (r : k) :
    GAlgebra.toFun (R := k) (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) r =
      r • X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gAlgebraOfHomogeneous_toFun
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _ r).trans
    (X.singularCohomologyOne_apply r)

/-- **The structure map of the even cohomology ring** sends `r ∈ k` to `r • 1`, for the unit class
`1 ∈ H⁰(X; k)`. Unlike `evenSingularCohomologyGAlgebra_toFun`, whose left-hand side mentions the
degree `2 * 0`, this is stated where `simp` can use it. -/
@[simp]
theorem algebraMap_evenSingularCohomology (r : k) :
    algebraMap k (⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) r =
      DirectSum.of _ 0 (r • X.singularCohomologyZeroOne) :=
  (DirectSum.algebraMap_apply k _ r).trans
    (congrArg _ (X.evenSingularCohomologyGAlgebra_toFun r))

/-- **The product of the even cohomology ring is the cup product**:
`of i a * of j b = of (i + j) (a ⌣ b)`, for classes `a` and `b` of degrees `2 i` and `2 j`. -/
@[simp]
theorem of_mul_of_evenSingularCohomology {i j : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    DirectSum.of (fun i ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
        i a * DirectSum.of _ j b =
      DirectSum.of _ (i + j) (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j))
        (mul_add 2 i j).symm a b) := by
  rw [of_mul_of, evenSingularCohomologyGCommRing_gMul]

/-- **A cup product in the even cohomology ring**, in any degree `2 n = 2 i + 2 j`: the class
`a ⌣ b ∈ H²ⁿ(X; k)` of classes `a` and `b` of degrees `2 i` and `2 j` is the product
`of i a * of j b`. -/
theorem of_singularCup_evenSingularCohomology {i j n : ℕ} (h : 2 * i + 2 * j = 2 * n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    DirectSum.of (fun i ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
        n (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * n) h a b) =
      DirectSum.of _ i a * DirectSum.of _ j b := by
  obtain rfl : i + j = n := by omega
  exact (of_mul_of_evenSingularCohomology X a b).symm

/-- **The unit of the even cohomology ring** is the unit class `1 ∈ H⁰(X; k)`. -/
theorem one_evenSingularCohomology :
    (1 : ⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) =
      DirectSum.of _ 0 X.singularCohomologyZeroOne := by
  rw [one_def, evenSingularCohomologyGCommRing_gOne]

/-- **The even cohomology ring of the empty space is trivial**: every cohomology group of the empty
space vanishes (`TauCeti.isZero_singularCohomology_of_isEmpty`). -/
instance subsingleton_evenSingularCohomology_of_isEmpty [IsEmpty X] :
    Subsingleton (⨁ i,
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) :=
  ⟨fun _ _ ↦ DirectSum.ext fun i ↦
    have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) X (2 * i))
    Subsingleton.elim _ _⟩

end EvenRing

section Naturality

variable {X} {Y Z : TopCat.{w}}

/-- **Pullback on the cohomology ring**: a continuous map `f : X ⟶ Y` induces a homomorphism of
`k`-algebras `H*(Y; k) → H*(X; k)`, given in each degree by the pullback `f^*`, since pullback
commutes with cup products and preserves the unit class. -/
def singularCohomologyAlgHom (f : X ⟶ Y) :
    (⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) →ₐ[k]
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w) :=
  toAlgebra k _ (fun n ↦ (lof k ℕ _ n).comp (TopCat.singularCohomologyMap f n).hom)
    (by
      rw [singularCohomologyGRing_gOne, LinearMap.comp_apply,
        TauCeti.singularCohomologyMap_singularCohomologyZeroOne, lof_eq_of]
      exact (one_singularCohomology X).symm)
    (fun {p q} a b ↦ by
      simp only [singularCohomologyGRing_gMul, LinearMap.comp_apply, lof_eq_of,
        of_mul_of_singularCohomology, singularCup_naturality])

/-- The pullback on cohomology rings sends a homogeneous class `a` of degree `n` to `f^* a`. -/
@[simp]
theorem singularCohomologyAlgHom_of (f : X ⟶ Y) {n : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    singularCohomologyAlgHom f (DirectSum.of _ n a) =
      DirectSum.of _ n (TopCat.singularCohomologyMap f n a) := by
  rw [singularCohomologyAlgHom, toAlgebra_apply]
  refine (toSemiring_of (A := fun n ↦
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    _ _ _ n a).trans ?_
  exact lof_eq_of k ℕ _ n _

/-- The component of degree `n` of the pullback of a class `x` of the cohomology ring is the
pullback `f^*` of its component of degree `n`. -/
@[simp]
theorem singularCohomologyAlgHom_apply (f : X ⟶ Y)
    (x : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (n : ℕ) :
    singularCohomologyAlgHom f x n = TopCat.singularCohomologyMap f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]
  | of p a =>
    rw [singularCohomologyAlgHom_of]
    by_cases h : p = n
    · subst h
      rw [of_eq_same, of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

/-- The pullback along the identity is the identity of the cohomology ring. -/
@[simp]
theorem singularCohomologyAlgHom_id :
    singularCohomologyAlgHom (k := k) (𝟙 X) = AlgHom.id k _ := by
  ext n a : 2
  simp [lof_eq_of]

/-- **Functoriality of the pullback on cohomology rings**: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem singularCohomologyAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCohomologyAlgHom (k := k) (f ≫ g) =
      (singularCohomologyAlgHom f).comp (singularCohomologyAlgHom g) := by
  ext n a : 2
  simp [lof_eq_of, singularCohomologyMap_comp]

/-- **The pullback along a constant map**: a class `x ∈ H^*(Y; k)` pulls back along the constant map
`X → Y` at `y` to the constant given by the value at `y` of its component of degree zero. In
particular classes of positive degree pull back to zero. -/
@[simp]
theorem singularCohomologyAlgHom_const (y : Y)
    (x : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    singularCohomologyAlgHom (TopCat.const (X := X) y) x =
      algebraMap k _ (TauCeti.singularCohomologyZeroEval y (x 0)) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, DirectSum.zero_apply]
  | add x x' hx hx' => simp only [map_add, DirectSum.add_apply, hx, hx']
  | of n a =>
    rw [singularCohomologyAlgHom_of]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [DirectSum.of_eq_same, algebraMap_singularCohomology,
        TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul]
    · have h0 : TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
          (M := 𝟙_ (ModuleCat.{w} k)) (TopCat.const (X := X) y) n = 0 :=
        singularCohomologyMap_eq_zero_of_nullhomotopic (by
          rw [show (TopCat.const (X := X) y).hom = ContinuousMap.const X y from
            ContinuousMap.ext fun _ ↦ TopCat.const_apply _ _]
          exact ContinuousMap.nullhomotopic_of_constant y) hn
      rw [h0, DirectSum.of_eq_of_ne _ _ _ hn.symm, map_zero, map_zero]
      -- The zero morphism of `ModuleCat` is the zero function.
      exact map_zero _

/-- **Cohomology isomorphisms give ring isomorphisms.** If a continuous map `f : X ⟶ Y` induces
isomorphisms `Hⁿ(Y; k) ≅ Hⁿ(X; k)` in every degree, then its pullback on the cohomology rings
`H*(Y; k) → H*(X; k)` is bijective. -/
theorem bijective_singularCohomologyAlgHom (f : X ⟶ Y)
    (hf : ∀ n, IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{w} k)) f n)) :
    Function.Bijective (singularCohomologyAlgHom (k := k) f) := by
  -- The pullback is the direct sum of the pullbacks in each degree.
  have h : ⇑(singularCohomologyAlgHom (k := k) f) =
      DirectSum.lmap (fun n ↦ (TopCat.singularCohomologyMap f n).hom) :=
    funext fun x ↦ DirectSum.ext fun n ↦ singularCohomologyAlgHom_apply f x n
  rw [h]
  exact ⟨(DirectSum.lmap_injective _).2 fun n ↦ (ConcreteCategory.bijective_of_isIso _).1,
    (DirectSum.lmap_surjective _).2 fun n ↦ (ConcreteCategory.bijective_of_isIso _).2⟩

/-- **Pullback on the even cohomology ring**: a continuous map `f : X ⟶ Y` induces a
homomorphism of commutative `k`-algebras `⨁ i, H²ⁱ(Y; k) → ⨁ i, H²ⁱ(X; k)`, given in each degree
by the pullback `f^*`. -/
def evenSingularCohomologyAlgHom (f : X ⟶ Y) :
    (⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) →ₐ[k]
      ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w) :=
  toAlgebra k _ (fun i ↦ (lof k ℕ _ i).comp (TopCat.singularCohomologyMap f (2 * i)).hom)
    (by
      rw [evenSingularCohomologyGCommRing_gOne, LinearMap.comp_apply, lof_eq_of,
        one_evenSingularCohomology]
      -- `2 * 0` reduces to `0`, the degree of the unit class.
      exact congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne f))
    (fun {i j} a b ↦ by
      simp only [evenSingularCohomologyGCommRing_gMul, LinearMap.comp_apply, lof_eq_of,
        of_mul_of_evenSingularCohomology, singularCup_naturality])

/-- The pullback on even cohomology rings sends a homogeneous class `a` of degree `2 i` to
`f^* a`. -/
@[simp]
theorem evenSingularCohomologyAlgHom_of (f : X ⟶ Y) {i : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) :
    evenSingularCohomologyAlgHom f (DirectSum.of _ i a) =
      DirectSum.of _ i (TopCat.singularCohomologyMap f (2 * i) a) := by
  rw [evenSingularCohomologyAlgHom, toAlgebra_apply]
  refine (toSemiring_of (A := fun i ↦
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
    _ _ _ i a).trans ?_
  exact lof_eq_of k ℕ _ i _

/-- The component of index `i` of the pullback of a class `x` of the even cohomology ring is the
pullback `f^*` of its component of index `i`, of degree `2 i`. -/
@[simp]
theorem evenSingularCohomologyAlgHom_apply (f : X ⟶ Y)
    (x : ⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w))
    (i : ℕ) :
    evenSingularCohomologyAlgHom f x i = TopCat.singularCohomologyMap f (2 * i) (x i) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]
  | of p a =>
    rw [evenSingularCohomologyAlgHom_of]
    by_cases h : p = i
    · subst h
      rw [of_eq_same, of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

/-- The pullback along the identity is the identity of the even cohomology ring. -/
@[simp]
theorem evenSingularCohomologyAlgHom_id :
    evenSingularCohomologyAlgHom (k := k) (𝟙 X) = AlgHom.id k _ := by
  ext i a : 2
  simp [lof_eq_of]

/-- **Functoriality of the pullback on even cohomology rings**: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem evenSingularCohomologyAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    evenSingularCohomologyAlgHom (k := k) (f ≫ g) =
      (evenSingularCohomologyAlgHom f).comp (evenSingularCohomologyAlgHom g) := by
  ext i a : 2
  simp [lof_eq_of, singularCohomologyMap_comp]

/-- **An isomorphism of spaces induces an isomorphism of even cohomology rings**: for
`e : X ≅ Y`, the pullbacks along `e.hom` and `e.inv` are inverse isomorphisms of commutative
`k`-algebras `⨁ i, H²ⁱ(Y; k) ≃ ⨁ i, H²ⁱ(X; k)`. -/
def evenSingularCohomologyAlgEquiv (e : X ≅ Y) :
    (⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) ≃ₐ[k]
      ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w) :=
  AlgEquiv.ofAlgHom (evenSingularCohomologyAlgHom e.hom) (evenSingularCohomologyAlgHom e.inv)
    (by rw [← evenSingularCohomologyAlgHom_comp, e.hom_inv_id, evenSingularCohomologyAlgHom_id])
    (by rw [← evenSingularCohomologyAlgHom_comp, e.inv_hom_id, evenSingularCohomologyAlgHom_id])

/-- The isomorphism of even cohomology rings induced by `e : X ≅ Y` is the pullback along
`e.hom`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_apply (e : X ≅ Y)
    (y : ⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w)) :
    evenSingularCohomologyAlgEquiv e y = evenSingularCohomologyAlgHom e.hom y :=
  (rfl)

/-- The inverse of the isomorphism of even cohomology rings induced by `e : X ≅ Y` is the pullback
along `e.inv`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_symm_apply (e : X ≅ Y)
    (x : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w)) :
    (evenSingularCohomologyAlgEquiv e).symm x = evenSingularCohomologyAlgHom e.inv x :=
  (rfl)

end Naturality

section Pow

variable {X} {Y : TopCat.{w}}

/-- The **cup power** `aᵈ ∈ Hⁿ(X; k)` of a class `a ∈ Hᵐ(X; k)`, in the degree `n = d * m`: the
component of degree `n` of the `d`-th power of `a` in the cohomology ring `H*(X; k)`
(`TopCat.singularCohomologyGRing`), which is homogeneous of degree `n`
(`TopCat.of_singularCohomologyPow`). The degree is a parameter `n` with a proof of `d * m = n`
so that, for instance, the powers of a class of degree one lie in degree `d` itself (with
`mul_one d`), rather than in degree `d * 1`. -/
def singularCohomologyPow {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (_h : d * m = n) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  (DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) m a ^ d) n

/-- In the cohomology ring, the class `aᵈ` of degree `n = d * m` is the `d`-th power of `a`. -/
theorem of_singularCohomologyPow {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) n : Type w)) n (singularCohomologyPow a d h) =
      DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) n : Type w)) m a ^ d := by
  subst h
  have h := DirectSum.of_pow_eq_of_apply (A := fun n ↦ (X.singularCohomology
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) a d
  rw [smul_eq_mul] at h
  exact h.symm

/-- **Pullback commutes with cup powers**: `f^*(aᵈ) = (f^* a)ᵈ`, since pullback is a ring
homomorphism of cohomology rings (`TopCat.singularCohomologyAlgHom`). -/
theorem singularCohomologyMap_singularCohomologyPow (f : X ⟶ Y) {m : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    TopCat.singularCohomologyMap f n (singularCohomologyPow a d h) =
      singularCohomologyPow (TopCat.singularCohomologyMap f m a) d h := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) n
  rw [← singularCohomologyAlgHom_of, of_singularCohomologyPow, of_singularCohomologyPow,
    map_pow, singularCohomologyAlgHom_of]

/-- The cup power `a⁰` is the unit class `1 ∈ H⁰(X; k)`. -/
@[simp]
theorem singularCohomologyPow_zero {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) :
    singularCohomologyPow a 0 (zero_mul m) = X.singularCohomologyZeroOne := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) 0
  rw [of_singularCohomologyPow, pow_zero, one_singularCohomology]

/-- The cup power `a¹` is `a`. -/
@[simp]
theorem singularCohomologyPow_one {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) :
    singularCohomologyPow a 1 (one_mul m) = a := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) m
  rw [of_singularCohomologyPow, pow_one]

/-- The cup power `aᵈ⁺¹` is the cup product `aᵈ ⌣ a`. -/
theorem singularCohomologyPow_succ {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow a (d + 1) (h ▸ Nat.add_one_mul d m) =
      X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (singularCohomologyPow a d h) a := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) (n + m)
  rw [of_singularCohomologyPow, ← of_mul_of_singularCohomology, of_singularCohomologyPow,
    pow_succ]

/-- The cup power `aᵈ⁺¹` is the cup product `a ⌣ aᵈ`. -/
theorem singularCohomologyPow_succ' {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow a (d + 1) (by rw [← h, Nat.add_one_mul, Nat.add_comm]) =
      X.singularCup k (λ_ _).inv (λ_ _).hom m n (m + n) rfl a (singularCohomologyPow a d h) := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) (m + n)
  rw [of_singularCohomologyPow, ← of_mul_of_singularCohomology, of_singularCohomologyPow,
    pow_succ']

/-- The cup product `a ⌣ aᵈ` is the cup power `aᵈ⁺¹`, in any degree `p = m + n`, where `m` is the
degree of `a` and `n` that of `aᵈ`. -/
theorem singularCup_singularCohomologyPow {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n p : ℕ}
    (h : d * m = n) (hp : m + n = p) :
    X.singularCup k (λ_ _).inv (λ_ _).hom m n p hp a (singularCohomologyPow a d h) =
      singularCohomologyPow a (d + 1) (by rw [← hp, ← h, Nat.add_one_mul, Nat.add_comm]) := by
  subst hp
  exact (singularCohomologyPow_succ' a d h).symm

/-- **The cup powers of a class of degree two in the even cohomology ring.** For `a ∈ H²(X; k)`,
the cup power `aⁱ ∈ H²ⁱ(X; k)` is the component of index `i` of the `i`-th power of `a` in the even
cohomology ring `⨁ i, H²ⁱ(X; k)` (`TopCat.evenSingularCohomologyGCommRing`), where `a` has index
one. -/
theorem singularCohomologyPow_eq_of_one_pow_apply
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2) (i : ℕ) :
    singularCohomologyPow a i (mul_comm i 2) =
      (DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) 1 a ^ i) i := by
  -- The degrees `2 * 0` and `0`, and `2 * (i + 1)` and `2 * i + 2`, agree by evaluating `Nat.mul`,
  -- so the closing `exact`s compare classes of the same group.
  induction i with
  | zero =>
    rw [pow_zero, one_evenSingularCohomology, DirectSum.of_eq_same]
    exact singularCohomologyPow_zero a
  | succ i ih =>
    rw [pow_succ, DirectSum.of_one_pow_eq_of_apply, ← ih, of_mul_of_evenSingularCohomology,
      DirectSum.of_eq_same]
    exact singularCohomologyPow_succ a i (mul_comm i 2)

/-- In the even cohomology ring, the cup power `cⁱ ∈ H²ⁱ(X; k)` of a class `c` of degree two is the
`i`-th power of `c`. -/
theorem of_singularCohomologyPow_evenSingularCohomology
    (c : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2) (i : ℕ) :
    DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) i (singularCohomologyPow c i (mul_comm i 2)) =
      DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) 1 c ^ i := by
  rw [singularCohomologyPow_eq_of_one_pow_apply]
  exact (DirectSum.of_one_pow_eq_of_apply (A := fun i ↦ (X.singularCohomology
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) c i).symm

/-- The cup power of a multiple is the multiple of the cup power: `(c • a)ᵈ = cᵈ • aᵈ`. -/
theorem singularCohomologyPow_smul {m : ℕ} (c : k)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow (c • a) d h = c ^ d • singularCohomologyPow a d h := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) n
  rw [of_singularCohomologyPow, DirectSum.of_smul, DirectSum.of_smul, of_singularCohomologyPow,
    smul_pow]

/-- **The cup power of the negative**: `(-a)ᵈ = (-1)ᵈ • aᵈ`. -/
theorem singularCohomologyPow_neg {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow (-a) d h = (-1 : k) ^ d • singularCohomologyPow a d h := by
  rw [← singularCohomologyPow_smul, neg_one_smul]

/-- **Cup powers of a class that pulls back to a negative**: if `f^* a' = -a`, then
`f^*(a'ᵈ) = (-1)ᵈ • aᵈ`. -/
theorem singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul {f : X ⟶ Y} {m : ℕ}
    {a' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    (h : TopCat.singularCohomologyMap f m a' = -a) (d : ℕ) {n : ℕ} (hn : d * m = n) :
    TopCat.singularCohomologyMap f n (singularCohomologyPow a' d hn) =
      (-1 : ℤ) ^ d • singularCohomologyPow a d hn := by
  rw [singularCohomologyMap_singularCohomologyPow, h, singularCohomologyPow_neg,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Pairings of cup powers of a class that pulls back to a negative**: if `f^* a' = -a`, then
`⟨a'ᵈ, f_* z⟩ = (-1)ᵈ • ⟨aᵈ, z⟩` for every homology class `z` of degree `n = d * m`. -/
theorem singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul {f : X ⟶ Y} {m : ℕ}
    {a' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    (h : TopCat.singularCohomologyMap f m a' = -a) (d : ℕ) {n : ℕ} (hn : d * m = n)
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    (Y.singularKronecker k n (singularCohomologyPow a' d hn)).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).map f).hom
          z) =
      (-1 : ℤ) ^ d • (X.singularKronecker k n (singularCohomologyPow a d hn)).hom z := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← singularKronecker_naturality,
    singularCohomologyMap_singularCohomologyPow_eq_neg_one_pow_smul h, map_zsmul,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- **Comparison of the pairings of cup powers**: if `f^* a' = -a` and homology classes `z` and
`z'` of degree `n = d * m` satisfy `f_* z = ε • z'`, then `ε • ⟨a'ᵈ, z'⟩ = (-1)ᵈ • ⟨aᵈ, z⟩`. For
fundamental classes of compact oriented manifolds with `Y` preconnected, `ε` is the degree of `f`
(`TauCeti.HomologicalOrientation.map_fundamentalClassOver_eq_degree_smul`). -/
theorem smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul {f : X ⟶ Y} {m : ℕ}
    {a' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    (h : TopCat.singularCohomologyMap f m a' = -a) (d : ℕ) {n : ℕ} (hn : d * m = n) {ε : ℤ}
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X}
    {z' : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj Y}
    (hz : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).map f).hom
      z = ε • z') :
    ε • (Y.singularKronecker k n (singularCohomologyPow a' d hn)).hom z' =
      (-1 : ℤ) ^ d • (X.singularKronecker k n (singularCohomologyPow a d hn)).hom z := by
  rw [← map_zsmul, ← hz, singularKronecker_singularCohomologyPow_map_eq_neg_one_pow_smul h]

/-- **Nonvanishing of the pairings of cup powers**: if `f^* a' = -a` and homology classes `z` and
`z'` of degree `n = d * m` satisfy `f_* z = ε • z'`, where multiplication by the integer `ε` is
injective on `k` (for `k = ℤ`, where `ε ≠ 0`), then `⟨a'ᵈ, z'⟩ ≠ 0` if and only if
`⟨aᵈ, z⟩ ≠ 0`. -/
theorem singularKronecker_singularCohomologyPow_ne_zero_iff {f : X ⟶ Y} {m : ℕ}
    {a' : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m}
    (h : TopCat.singularCohomologyMap f m a' = -a) (d : ℕ) {n : ℕ} (hn : d * m = n) {ε : ℤ}
    (hε : IsSMulRegular k ε)
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X}
    {z' : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj Y}
    (hz : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).map f).hom
      z = ε • z') :
    (Y.singularKronecker k n (singularCohomologyPow a' d hn)).hom z' ≠ 0 ↔
      (X.singularKronecker k n (singularCohomologyPow a d hn)).hom z ≠ 0 := by
  -- Both sides of the pairing formula are regular integer multiples of one of the two pairings.
  -- The pairings take values in `𝟙_ (ModuleCat k)`, which is `ModuleCat.of k k` by definition, with
  -- the same action of `ℤ`, so `hε` applies to them.
  have hε' : IsSMulRegular (𝟙_ (ModuleCat.{w} k) : ModuleCat.{w} k) ε := hε
  have hd : IsSMulRegular (𝟙_ (ModuleCat.{w} k) : ModuleCat.{w} k) ((-1 : ℤ) ^ d) :=
    (isUnit_one.neg.pow d).isSMulRegular _
  have hεd := smul_singularKronecker_singularCohomologyPow_eq_neg_one_pow_smul h d hn hz
  exact (hε'.ne_iff' (smul_zero ε)).symm.trans
    (hεd.congr_left.not.trans (hd.ne_iff' (smul_zero _)))

end Pow

end TopCat

namespace TauCeti

/-- The mod `2` cohomology `Hⁿ(X; 𝔽₂)`, as a type. The direct sum of these groups is the
commutative ring `TopCat.singularCohomologyCommRingOfTwoEqZero`. -/
abbrev ModTwoCohomology (X : TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n

end TauCeti
