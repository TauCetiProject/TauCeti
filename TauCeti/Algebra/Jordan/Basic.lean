/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
public import TauCeti.Algebra.Regular.SMul
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Linearized Jordan identity

The four-variable Jordan identity follows from Mathlib's operator linearization
`two_nsmul_lie_lmul_lmul_add_add_eq_zero` after cancelling `2`. It requires only absence of
`2`-torsion, and supplies the common algebraic identity used for Peirce products and inner
derivations.

The commutation and annihilation laws at an idempotent,
`mul_left_comm_of_mul_eq_self_or_zero`, `mul_eq_zero_of_mul_eq_self_of_mul_eq_zero` and
`mul_left_comm_of_mul_eq_self_of_mul_eq_zero`, are adapted from Bryan Ehrlich's
euclidean-jordan (https://github.com/ehrlich-b/euclidean-jordan),
`EuclideanJordan/PeirceMul.lean` at a83407e4.

The multiplication of a non-unital subsemiring of a commutative Jordan semiring is again
commutative Jordan (`NonUnitalSubsemiringClass.instIsCommJordan`). The subsemiring need not
contain the unit of the ambient semiring, if there is one.

In a formally real Jordan ring, an element with `x ∘ (x ∘ x) = x ∘ x` is idempotent
(`isIdempotentElem_of_mul_mul_self_eq_mul_self`): by the Jordan identity `(x² - x)²` vanishes.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
* McCrimmon, *A Taste of Jordan Algebras*, §II.8.

A family of commutative Jordan magmas, finite or infinite, has a Jordan product
with pointwise multiplication (`Pi.instIsCommJordan`). This includes the binary product
of two such magmas (`Prod.instIsCommJordan`).
-/

public section

/-- The multiplication of a non-unital subsemiring of a commutative Jordan semiring is again
commutative Jordan (satisfies `IsCommJordan`). -/
instance NonUnitalSubsemiringClass.instIsCommJordan {S J : Type*}
    [NonUnitalNonAssocCommSemiring J] [IsCommJordan J] [SetLike S J]
    [NonUnitalSubsemiringClass S J] (s : S) : IsCommJordan s where
  lmul_comm_rmul_rmul a b := Subtype.ext (IsCommJordan.lmul_comm_rmul_rmul (a : J) b)

namespace TauCeti.Jordan

/-- The evaluated four-variable linearized Jordan identity, with no `2`-torsion. -/
theorem mul_mul_mul_sub_add_add_eq_zero {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] (h2 : IsSMulRegular J (2 : ℕ)) (a b c d : J) :
    a * (b * c * d) - b * c * (a * d) + (b * (c * a * d) - c * a * (b * d)) +
      (c * (a * b * d) - a * b * (c * d)) = 0 := by
  apply h2
  have h := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c) d
  simp only [Ring.lie_def] at h
  -- Evaluation of AddMonoid.End respects its pointwise operations and composition by definition.
  exact h.trans (smul_zero _).symm

/-- Left multiplication by an element in the `1`- or `0`-space commutes with an idempotent. -/
theorem mul_left_comm_of_mul_eq_self_or_zero {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] (h2 : IsSMulRegular J (2 : ℕ)) {c x : J} (hc : c * c = c)
    (hx : c * x = x ∨ c * x = 0) (w : J) : c * (x * w) = x * (c * w) := by
  have h := mul_mul_mul_sub_add_add_eq_zero h2 c c x w
  rcases hx with hx | hx
  · simp only [hc, mul_comm x c, hx] at h
    apply sub_eq_zero.mp
    convert h using 1; abel
  · simpa only [hc, mul_comm x c, hx, zero_mul, mul_zero, sub_self, zero_add,
      sub_eq_zero, eq_comm] using h

/-- The `1`- and `0`-eigenspaces of multiplication by an idempotent annihilate one another. -/
theorem mul_eq_zero_of_mul_eq_self_of_mul_eq_zero {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] (h2 : IsSMulRegular J (2 : ℕ)) {c x y : J} (hc : c * c = c)
    (hx : c * x = x) (hy : c * y = 0) : x * y = 0 := by
  have h₀ : c * (x * y) = 0 := by
    rw [mul_left_comm_of_mul_eq_self_or_zero h2 hc (Or.inl hx), hy, mul_zero]
  have h₁ : c * (x * y) = x * y := by
    rw [mul_comm x y, mul_left_comm_of_mul_eq_self_or_zero h2 hc (Or.inr hy), hx, mul_comm y x]
  exact h₁.symm.trans h₀

/-- The multiplication operators of `1`- and `0`-eigenvectors at an idempotent commute. -/
theorem mul_left_comm_of_mul_eq_self_of_mul_eq_zero {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] (h2 : IsSMulRegular J (2 : ℕ)) {c x y : J} (hc : c * c = c)
    (hx : c * x = x) (hy : c * y = 0) (w : J) : x * (y * w) = y * (x * w) := by
  have h := mul_mul_mul_sub_add_add_eq_zero h2 x y c w
  simp only [mul_eq_zero_of_mul_eq_self_of_mul_eq_zero h2 hc hx hy, mul_comm y c, hx, hy,
    zero_mul, mul_zero, sub_self, zero_add, add_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- **In a formally real Jordan ring, `x³ = x²` forces `x² = x`.** By the Jordan identity,
`x² ∘ x² = x ∘ (x ∘ x²) = x²`, so `(x² - x) ∘ (x² - x) = x² - 2 x³ + x² = 0`, and in a formally
real ring a square vanishes only at zero. -/
theorem isIdempotentElem_of_mul_mul_self_eq_mul_self {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] [IsFormallyReal J] {x : J} (h : x * (x * x) = x * x) :
    IsIdempotentElem x := by
  have h₂ : x * x * (x * x) = x * x := by rw [IsCommJordan.lmul_comm_rmul_rmul, h, h]
  refine sub_eq_zero.mp (IsFormallyReal.eq_zero_of_mul_self_eq_zero ?_)
  rw [sub_mul, mul_sub, mul_sub, h₂, mul_comm (x * x) x, h, sub_self]

end TauCeti.Jordan

/-- A dependent product of commutative Jordan magmas is Jordan. -/
instance Pi.instIsCommJordan {ι : Type*} {A : ι → Type*}
    [∀ i, CommMagma (A i)] [∀ i, IsCommJordan (A i)] : IsCommJordan (∀ i, A i) where
  lmul_comm_rmul_rmul x y := funext fun i ↦ IsCommJordan.lmul_comm_rmul_rmul (x i) (y i)

/-- A binary product of commutative Jordan magmas is Jordan. -/
instance Prod.instIsCommJordan {A B : Type*} [CommMagma A] [CommMagma B]
    [IsCommJordan A] [IsCommJordan B] : IsCommJordan (A × B) where
  lmul_comm_rmul_rmul x y :=
    Prod.ext (IsCommJordan.lmul_comm_rmul_rmul x.1 y.1)
      (IsCommJordan.lmul_comm_rmul_rmul x.2 y.2)
