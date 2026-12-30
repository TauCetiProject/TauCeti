/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.IsFormallyReal
public import TauCeti.Algebra.Group.Subsemigroup.Defs
public import TauCeti.Algebra.Regular.SMul
import TauCeti.Algebra.Ring.Idempotent.Basic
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

If `c * d = d` for an idempotent `d`, then `c * x = x` whenever `d * x = x`
(`IsIdempotentElem.mul_eq_self_of_mul_eq_self`), so the elements fixed by `d` are fixed by `c`.

The Jordan identity on a commutative magma restricts to any multiplicatively closed subset
(`MulMemClass.instIsCommJordan`). In particular, a subsemiring inherits the identity even
when it does not contain the ambient unit.

Pointwise multiplication makes any dependent product of commutative Jordan magmas a
commutative Jordan magma (`Pi.instIsCommJordan`). The same holds for the binary product
of two such magmas (`Prod.instIsCommJordan`).

In a formally real Jordan ring, an element with `x ∘ (x ∘ x) = x ∘ x` is idempotent
(`isIdempotentElem_of_mul_mul_self_eq_mul_self`): by the Jordan identity `(x² - x)²` vanishes.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapters I–II and Proposition IV.1.1.
* McCrimmon, *A Taste of Jordan Algebras*, §II.8.
-/

public section

/-- The commutative Jordan identity restricts to every multiplicatively closed subset. -/
instance MulMemClass.instIsCommJordan {S A : Type*} [CommMagma A]
    [IsCommJordan A] [SetLike S A] [MulMemClass S A] (s : S) : IsCommJordan s where
  lmul_comm_rmul_rmul x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul, IsCommJordan.lmul_comm_rmul_rmul])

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

/-- An element `c` that fixes an idempotent `d` fixes every `x` that `d` fixes: `c - d` lies in the
`0`-eigenspace of `d`, which annihilates `x`. Idempotence of `c` is not required. -/
theorem _root_.IsIdempotentElem.mul_eq_self_of_mul_eq_self {J : Type*}
    [NonUnitalNonAssocCommRing J] [IsCommJordan J] {c d x : J} (hd : IsIdempotentElem d)
    (h2 : IsSMulRegular J (2 : ℕ)) (hcd : c * d = d) (hx : d * x = x) : c * x = x := by
  have h0 : (c - d) * x = 0 := by
    rw [mul_comm]
    exact mul_eq_zero_of_mul_eq_self_of_mul_eq_zero h2 hd.eq hx
      (hd.mul_sub_eq_zero_of_mul_eq_self ((mul_comm d c).trans hcd))
  calc c * x = (d + (c - d)) * x := by rw [add_sub_cancel]
    _ = d * x + (c - d) * x := add_mul d (c - d) x
    _ = x := by rw [hx, h0, add_zero]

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
