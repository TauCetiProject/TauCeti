/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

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

## Main definitions

* `TopCat.singularCohomologyGRing`, `TopCat.singularCohomologyGAlgebra`: the cohomology ring.
* `TopCat.evenSingularCohomologyGCommRing`, `TopCat.evenSingularCohomologyGAlgebra`: the even
  cohomology ring, which is commutative.
* `TopCat.singularCohomologyAlgHom`, `TopCat.evenSingularCohomologyAlgHom`: the pullbacks along a
  continuous map, as `k`-algebra homomorphisms.

## Main results

* `TopCat.of_mul_of_singularCohomology`, `TopCat.one_singularCohomology`: the product of the
  cohomology ring is the cup product, and its unit is the unit class.
* `TopCat.of_mul_of_evenSingularCohomology`, `TopCat.one_evenSingularCohomology`: the same for the
  even cohomology ring.
* `TopCat.singularCohomologyAlgHom_comp`, `TopCat.evenSingularCohomologyAlgHom_comp`:
  functoriality of the pullbacks.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring, Theorem 3.11 on graded commutativity, and Example 3.16 on the
  cohomology ring of a torus).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

section Laws

/-- A cup product does not change, as an element of the graded monoid of cohomology classes, when
its target degree `n` is replaced by an equal degree `n'`. -/
theorem gradedMonoid_mk_singularCup {p q n n' : ℕ} (h : p + q = n) (h' : p + q = n')
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    GradedMonoid.mk
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) n
        (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b) =
      GradedMonoid.mk n' (X.singularCup k (λ_ _).inv (λ_ _).hom p q n' h' a b) := by
  subst h h'
  rfl

end Laws

section Ring

/-- **The singular cohomology ring** `H*(X; k) = ⨁ n, Hⁿ(X; k)`: the cup product makes the
singular cohomology groups with coefficients in a commutative ring `k` a graded ring, with unit
the class `1 ∈ H⁰(X; k)` of the constant cocycle. -/
instance singularCohomologyGRing :
    GRing fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  TauCeti.DirectSum.gRingOfMul
    (fun p q ↦ LinearMap.toAddMonoidHom'.comp
      (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl).toAddMonoidHom)
    X.singularCohomologyZeroOne
    (fun {q} b ↦ (X.gradedMonoid_mk_singularCup rfl (zero_add q) _ b).trans
      (congrArg _ (X.singularCup_singularCohomologyZeroOne_left _ b)))
    (fun {p} a ↦ (X.gradedMonoid_mk_singularCup rfl (add_zero p) a _).trans
      (congrArg _ (X.singularCup_singularCohomologyZeroOne_right _ a)))
    (fun {p q r} a b c ↦
      (congrArg _ (X.singularCup_assoc_unit k rfl rfl rfl (add_assoc p q r).symm a b c)).trans
        (X.gradedMonoid_mk_singularCup _ _ _ _))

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

/-- Multiplying a class `b` on the left by `r • 1`, for the unit class `1 ∈ H⁰(X; k)`, gives
`r • b`, as elements of the graded monoid of cohomology classes. -/
private theorem gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk (r : k) {q : ℕ}
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    GradedMonoid.mk
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
        0 (r • X.singularCohomologyZeroOne) * GradedMonoid.mk q b =
      GradedMonoid.mk q (r • b) := by
  rw [GradedMonoid.mk_mul_mk, singularCohomologyGRing_gMul,
    X.gradedMonoid_mk_singularCup _ (zero_add q), map_smul, LinearMap.smul_apply,
    singularCup_singularCohomologyZeroOne_left]

/-- Multiplying a class `a` on the right by `r • 1`, for the unit class `1 ∈ H⁰(X; k)`, gives
`r • a`, as elements of the graded monoid of cohomology classes. -/
private theorem gradedMonoid_mk_mul_mk_smul_singularCohomologyZeroOne (r : k) {p : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    GradedMonoid.mk
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
        p a * GradedMonoid.mk 0 (r • X.singularCohomologyZeroOne) =
      GradedMonoid.mk p (r • a) := by
  rw [GradedMonoid.mk_mul_mk, singularCohomologyGRing_gMul,
    X.gradedMonoid_mk_singularCup _ (add_zero p), map_smul,
    singularCup_singularCohomologyZeroOne_right]

/-- **The singular cohomology ring is a `k`-algebra**: the structure map `k → H⁰(X; k)` sends `r`
to `r • 1`, so that the scalar multiplication of `H*(X; k)` is the product with `r • 1`. -/
instance singularCohomologyGAlgebra :
    GAlgebra k fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n
    where
  toFun := (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne).toAddMonoidHom
  map_one := one_smul k _
  -- The proof fields are tactic blocks so that they may use this file's private lemmas.
  map_mul r s := by
    exact (congrArg (GradedMonoid.mk 0) (mul_smul r s _)).trans
      (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk r
        (s • X.singularCohomologyZeroOne)).symm
  commutes r := fun ⟨_, b⟩ ↦ by
    exact (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk r b).trans
      (X.gradedMonoid_mk_mul_mk_smul_singularCohomologyZeroOne r b).symm
  smul_def r := fun ⟨_, b⟩ ↦ by
    exact (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk r b).symm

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
  (rfl)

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

end Ring

section EvenRing

/-- A cup product landing in degree `2 i` does not change, as an element of the graded monoid of
even-degree cohomology classes, when `i` is replaced by `i'` with `2 i = 2 i'`. -/
theorem gradedMonoid_mk_singularCup_two_mul {p q i i' : ℕ} (h : p + q = 2 * i)
    (h' : p + q = 2 * i')
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    GradedMonoid.mk (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
        i (X.singularCup k (λ_ _).inv (λ_ _).hom p q (2 * i) h a b) =
      GradedMonoid.mk i' (X.singularCup k (λ_ _).inv (λ_ _).hom p q (2 * i') h' a b) := by
  obtain rfl : i = i' := by omega
  rfl

/-- **The even singular cohomology ring** `⨁ i, H²ⁱ(X; k)`, graded by `i`: the cup product makes
the singular cohomology groups of even degree with coefficients in a commutative ring `k` a graded
ring, with unit the class `1 ∈ H⁰(X; k)` of the constant cocycle. It is commutative
(`TopCat.evenSingularCohomologyGCommRing`). -/
instance evenSingularCohomologyGRing :
    GRing fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :=
  TauCeti.DirectSum.gRingOfMul
    (fun i j ↦ LinearMap.toAddMonoidHom'.comp
      (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j))
        (mul_add 2 i j).symm).toAddMonoidHom)
    -- `2 * 0` reduces to `0`, so the unit class lies in the summand of index `0`.
    X.singularCohomologyZeroOne
    (fun {j} b ↦ (X.gradedMonoid_mk_singularCup_two_mul _ (zero_add (2 * j)) _ b).trans
      (congrArg _ (X.singularCup_singularCohomologyZeroOne_left _ b)))
    (fun {i} a ↦ (X.gradedMonoid_mk_singularCup_two_mul _ (add_zero (2 * i)) a _).trans
      (congrArg _ (X.singularCup_singularCohomologyZeroOne_right _ a)))
    (fun {i j l} a b c ↦
      (congrArg _ (X.singularCup_assoc_unit k (mul_add 2 i j).symm (mul_add 2 (i + j) l).symm
        (mul_add 2 j l).symm (by ring) a b c)).trans
        (X.gradedMonoid_mk_singularCup_two_mul _ _ _ _))

/-- In the even cohomology ring the product of homogeneous classes is their cup product. -/
@[simp]
theorem evenSingularCohomologyGRing_gMul {i j : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    GradedMonoid.GMul.mul (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm
        a b :=
  (rfl)

/-- In the even cohomology ring the unit is the unit class `1 ∈ H⁰(X; k)`. -/
@[simp]
theorem evenSingularCohomologyGRing_gOne :
    GradedMonoid.GOne.one (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) =
      X.singularCohomologyZeroOne :=
  (rfl)

/-- **The even singular cohomology ring is commutative**: for classes `a` and `b` of degrees `p`
and `q`, `b ⌣ a = (-1)^(p q) a ⌣ b` (`TopCat.singularCup_gradedComm_tensorUnit`), and the sign is
`1` when `p` and `q` are even. -/
instance evenSingularCohomologyGCommRing :
    GCommRing fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) where
  __ := X.evenSingularCohomologyGRing
  mul_comm := fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
    have hba := X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom)
      (by simp [unitors_inv_equal]) (mul_add 2 i j).symm a b
    rw [Even.neg_one_pow ⟨2 * i * j, by ring⟩, one_smul] at hba
    exact (congrArg _ hba.symm).trans (X.gradedMonoid_mk_singularCup_two_mul _ _ _ _)

/-- Multiplying a class `b` on the left by `r • 1`, for the unit class `1 ∈ H⁰(X; k)`, gives
`r • b`, as elements of the graded monoid of even-degree cohomology classes. -/
private theorem gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk_two_mul (r : k) {j : ℕ}
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    GradedMonoid.mk (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
        0 (r • X.singularCohomologyZeroOne) * GradedMonoid.mk j b =
      GradedMonoid.mk j (r • b) := by
  rw [GradedMonoid.mk_mul_mk, evenSingularCohomologyGRing_gMul,
    X.gradedMonoid_mk_singularCup_two_mul _ (by omega : 2 * 0 + 2 * j = 2 * j), map_smul,
    LinearMap.smul_apply]
  -- `2 * 0` reduces to `0`, the degree of the unit class.
  exact congrArg (GradedMonoid.mk j <| r • ·) (X.singularCup_singularCohomologyZeroOne_left _ b)

/-- Multiplying a class `a` on the right by `r • 1`, for the unit class `1 ∈ H⁰(X; k)`, gives
`r • a`, as elements of the graded monoid of even-degree cohomology classes. -/
private theorem gradedMonoid_mk_mul_mk_smul_singularCohomologyZeroOne_two_mul (r : k) {i : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) :
    GradedMonoid.mk (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
        i a * GradedMonoid.mk 0 (r • X.singularCohomologyZeroOne) =
      GradedMonoid.mk i (r • a) := by
  rw [GradedMonoid.mk_mul_mk, evenSingularCohomologyGRing_gMul,
    X.gradedMonoid_mk_singularCup_two_mul _ (by omega : 2 * i + 2 * 0 = 2 * i), map_smul]
  -- `2 * 0` reduces to `0`, the degree of the unit class.
  exact congrArg (GradedMonoid.mk i <| r • ·) (X.singularCup_singularCohomologyZeroOne_right _ a)

/-- **The even singular cohomology ring is a commutative `k`-algebra**: the structure map
`k → H⁰(X; k)` sends `r` to `r • 1`. -/
instance evenSingularCohomologyGAlgebra :
    GAlgebra k fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) where
  toFun := (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne).toAddMonoidHom
  map_one := one_smul k _
  -- The proof fields are tactic blocks so that they may use this file's private lemmas.
  map_mul r s := by
    exact (congrArg (GradedMonoid.mk 0) (mul_smul r s _)).trans
      (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk_two_mul r (j := 0)
        (s • X.singularCohomologyZeroOne)).symm
  commutes r := fun ⟨_, b⟩ ↦ by
    exact (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk_two_mul r b).trans
      (X.gradedMonoid_mk_mul_mk_smul_singularCohomologyZeroOne_two_mul r b).symm
  smul_def r := fun ⟨_, b⟩ ↦ by
    exact (X.gradedMonoid_mk_smul_singularCohomologyZeroOne_mul_mk_two_mul r b).symm

/-- The structure map `k → H⁰(X; k)` of the even cohomology ring sends `r` to `r • 1`. -/
theorem evenSingularCohomologyGAlgebra_toFun (r : k) :
    GAlgebra.toFun (R := k) (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) r =
      r • X.singularCohomologyZeroOne :=
  (rfl)

/-- **The structure map of the even cohomology ring** sends `r ∈ k` to `r • 1`, for the unit class
`1 ∈ H⁰(X; k)`. Unlike `evenSingularCohomologyGAlgebra_toFun`, whose left-hand side mentions the
degree `2 * 0`, this is stated where `simp` can use it. -/
@[simp]
theorem algebraMap_evenSingularCohomology (r : k) :
    algebraMap k (⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) r =
      DirectSum.of _ 0 (r • X.singularCohomologyZeroOne) :=
  (rfl)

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
  rw [of_mul_of, evenSingularCohomologyGRing_gMul]

/-- **The unit of the even cohomology ring** is the unit class `1 ∈ H⁰(X; k)`. -/
theorem one_evenSingularCohomology :
    (1 : ⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) =
      DirectSum.of _ 0 X.singularCohomologyZeroOne := by
  rw [one_def, evenSingularCohomologyGRing_gOne]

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
      rw [evenSingularCohomologyGRing_gOne, LinearMap.comp_apply, lof_eq_of,
        one_evenSingularCohomology]
      -- `2 * 0` reduces to `0`, the degree of the unit class.
      exact congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne f))
    (fun {i j} a b ↦ by
      simp only [evenSingularCohomologyGRing_gMul, LinearMap.comp_apply, lof_eq_of,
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

end Naturality

end TopCat
