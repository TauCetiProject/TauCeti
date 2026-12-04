/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Rational two-torsion of an elliptic curve

Let `W` be an elliptic curve over a field `F`, and let `E(F)[2]` be the subgroup of its points
over `F` killed by `2`. A nonzero point `(x, y)` of `E(F)[2]` satisfies `2y + a₁x + a₃ = 0`, its
`x`-coordinate is a root of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆`
(`WeierstrassCurve.twoTorsionPolynomial`), and two such points with the same `x`-coordinate are
equal or opposite, hence equal. So `E(F)[2]` has at most `1 + 3 = 4` elements; every nonzero
element has order two, so by Lagrange's theorem the count is `1`, `2` or `4`. Away from
characteristic `2` every root `x` of the cubic gives the point `(x, -(a₁x + a₃) / 2)`, and the
count is exactly one more than the number of roots of the cubic in `F`.

This file defines the two predicates that record how much of the two-torsion is rational:

* `WeierstrassCurve.FullRationalTwo W`: all four points of order dividing two are rational, that
  is `E(F)[2]` has four elements; over `F = ℚ` this says `E(ℚ)[2] ≅ (ℤ/2)²`;
* `WeierstrassCurve.RationalTwo W`: there is a rational point of order two.

Over `ℚ` they are the hypotheses under which the mod `ℓ` representation `E[ℓ]` is irreducible
for all large primes `ℓ`, as used by Bennett and Siksek (Lemmas 3.3 and 3.5): a reducible `E[ℓ]`
together with a rational point of order two gives a rational cyclic isogeny of degree `2ℓ`, and
together with full rational two-torsion one of degree `4ℓ` on an isogenous curve, which the
Mazur–Kenku classification excludes for `ℓ ≥ 11`, respectively `ℓ ≥ 5`. Neither implication is
proved here. Both predicates are invariant under a change of variables.

## Main definitions

* `WeierstrassCurve.FullRationalTwo`: `E(F)[2]` has four elements.
* `WeierstrassCurve.RationalTwo`: `E(F)` has a point of order two.

## Main results

* `WeierstrassCurve.natCard_torsionBy_two_le`: `#E(F)[2] ≤ 1 + #{rational roots of the cubic}`,
  in every characteristic, and `WeierstrassCurve.natCard_torsionBy_two`: equality away from
  characteristic `2`.
* `WeierstrassCurve.natCard_torsionBy_two_eq_one_or_two_or_four`: `#E(F)[2]` is `1`, `2` or `4`.
* `WeierstrassCurve.fullRationalTwo_iff_card_roots_toFinset` and
  `WeierstrassCurve.fullRationalTwo_iff_splits`: full rational two-torsion holds exactly when the
  two-division cubic has three roots in `F`, and away from characteristic `2` exactly when it
  splits over `F`.
* `WeierstrassCurve.rationalTwo_iff_one_lt_natCard` and
  `WeierstrassCurve.rationalTwo_iff_exists_isRoot`: a rational point of order two exists exactly
  when `E(F)[2]` has at least two elements, and away from characteristic `2` exactly when the
  two-division cubic has a root in `F`.
* `WeierstrassCurve.FullRationalTwo.rationalTwo`: full rational two-torsion gives a rational
  point of order two.
* `WeierstrassCurve.fullRationalTwo_smul` and
  `WeierstrassCurve.rationalTwo_smul`: both predicates are invariant under a change of
  variables.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.
* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, Lemmas 3.3 and 3.5.
-/

public section

open Finset Polynomial

namespace WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

variable {W}

/-- The `x`-coordinate of a nonzero point of `E(F)[2]` is a root of the two-division cubic. -/
theorem xCoord_mem_roots_twoTorsionPolynomial [W.IsElliptic] {P : W.toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy W.toAffine.Point 2) (h0 : P ≠ 0) :
    Affine.Point.xCoord P ∈ W.twoTorsionPolynomial.roots := by
  obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero h0
  have h0 := W.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero W.isUnit_Δ.ne_zero
  rw [Cubic.roots, mem_roots h0, Affine.Point.xCoord_some]
  exact Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h
    (AddSubgroup.mem_torsionBy_two_iff.mp hP)

/-- **Nonzero points of `E(F)[2]` are determined by their `x`-coordinate**: two points with the
same `x`-coordinate are equal or opposite, and a point of order two is its own opposite. -/
theorem eq_of_xCoord_eq_of_mem_torsionBy_two {P Q : W.toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy W.toAffine.Point 2) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (h : Affine.Point.xCoord P = Affine.Point.xCoord Q) : P = Q := by
  rcases (Affine.Point.xCoord_eq_xCoord_iff hP0 hQ0).mp h with h | h
  · exact h
  · rw [h, neg_eq_iff_add_eq_zero, ← neg_eq_zero, neg_add, ← h]
    exact AddSubgroup.mem_torsionBy_two_iff.mp hP

variable (W)

/-- The map sending `0` to `none` and a nonzero point of `E(F)[2]` to its `x`-coordinate, a root
of the two-division cubic. -/
private noncomputable def twoTorsionToRoots [W.IsElliptic] :
    AddSubgroup.torsionBy W.toAffine.Point 2 → Option W.twoTorsionPolynomial.roots.toFinset :=
  fun P ↦ if h : (P : W.toAffine.Point) = 0 then none else
    some ⟨Affine.Point.xCoord (P : W.toAffine.Point),
      Multiset.mem_toFinset.mpr (xCoord_mem_roots_twoTorsionPolynomial P.property h)⟩

private theorem twoTorsionToRoots_injective [W.IsElliptic] :
    Function.Injective W.twoTorsionToRoots := by
  intro P Q h
  by_cases hP : (P : W.toAffine.Point) = 0 <;> by_cases hQ : (Q : W.toAffine.Point) = 0 <;>
    simp only [twoTorsionToRoots, hP, hQ, dite_true, dite_false, reduceCtorEq, Option.some.injEq,
      Subtype.mk.injEq] at h
  · exact Subtype.ext (hP.trans hQ.symm)
  · exact Subtype.ext (eq_of_xCoord_eq_of_mem_torsionBy_two P.property hP hQ h)

/-- Away from characteristic `2`, every root of the two-division cubic is the `x`-coordinate of a
point of order two, so the map to the roots is surjective. -/
private theorem twoTorsionToRoots_surjective [NeZero (2 : F)] [W.IsElliptic] :
    Function.Surjective W.twoTorsionToRoots := by
  rintro (_ | ⟨x, hx⟩)
  · exact ⟨0, by simp [twoTorsionToRoots]⟩
  · rw [Multiset.mem_toFinset, Cubic.roots,
      mem_roots (W.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero W.isUnit_Δ.ne_zero),
      Affine.Point.isRoot_twoTorsionPolynomial_iff inferInstance W.isUnit_Δ.ne_zero] at hx
    obtain ⟨y, h, hP⟩ := hx
    refine ⟨⟨_, AddSubgroup.mem_torsionBy_two_iff.mpr hP⟩, ?_⟩
    simp [twoTorsionToRoots, Affine.Point.some_ne_zero]

/-- **`E(F)[2]` has at most one more element than the two-division cubic has roots in `F`**, in
every characteristic: the nonzero points of order dividing two are determined by their
`x`-coordinates, which are roots. -/
theorem natCard_torsionBy_two_le [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≤
      #W.twoTorsionPolynomial.roots.toFinset + 1 := by
  rw [← Nat.card_eq_finsetCard, ← Finite.card_option]
  exact Nat.card_le_card_of_injective _ W.twoTorsionToRoots_injective

/-- **`E(F)[2]` has one more element than the two-division cubic has roots in `F`**, away from
characteristic `2`: the nonzero points of order two are the points `(x, -(a₁x + a₃) / 2)` over
the roots `x` of the cubic. -/
theorem natCard_torsionBy_two [NeZero (2 : F)] [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) =
      #W.twoTorsionPolynomial.roots.toFinset + 1 := by
  rw [← Nat.card_eq_finsetCard, ← Finite.card_option]
  exact Nat.card_eq_of_bijective _
    ⟨W.twoTorsionToRoots_injective, W.twoTorsionToRoots_surjective⟩

/-- **`E(F)[2]` has at most four elements.** -/
theorem natCard_torsionBy_two_le_four [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≤ 4 :=
  W.natCard_torsionBy_two_le.trans (Nat.add_le_add_right Cubic.card_roots_le 1)

/-- **`E(F)[2]` has `1`, `2` or `4` elements**, in every characteristic: it has at most four
elements, and three is excluded since every nonzero element has order two, which divides the
order of the group. -/
theorem natCard_torsionBy_two_eq_one_or_two_or_four [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 1 ∨
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 2 ∨
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4 := by
  have := Finite.of_injective _ W.twoTorsionToRoots_injective
  have hle := W.natCard_torsionBy_two_le_four
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) := Nat.card_pos
  have h3 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≠ 3 := by
    intro h3
    have : Nontrivial (AddSubgroup.torsionBy W.toAffine.Point 2) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨P, hP⟩ := exists_ne (0 : AddSubgroup.torsionBy W.toAffine.Point 2)
    have := addOrderOf_dvd_natCard P
    rw [h3, addOrderOf_eq_prime (p := 2) (by simp [Subtype.ext_iff, two_nsmul,
      ← AddSubgroup.mem_torsionBy_two_iff]) hP] at this
    norm_num at this
  omega

/-- **Full rational two-torsion**: all four points of order dividing two of `W` are defined over
the base field `F`, that is, the subgroup `E(F)[2]` of points over `F` killed by `2` has four
elements. Away from characteristic `2` this means that the two-division cubic
`4x³ + b₂x² + 2b₄x + b₆` splits over `F` (`WeierstrassCurve.fullRationalTwo_iff_splits`). -/
def FullRationalTwo : Prop :=
  Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4

/-- **A rational point of order two**: `W` has a nonzero point over the base field `F` killed by
`2`. Away from characteristic `2` this means that the two-division cubic
`4x³ + b₂x² + 2b₄x + b₆` has a root in `F` (`WeierstrassCurve.rationalTwo_iff_exists_isRoot`). -/
def RationalTwo : Prop :=
  ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0

theorem fullRationalTwo_def :
    W.FullRationalTwo ↔ Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4 :=
  Iff.rfl

theorem rationalTwo_def : W.RationalTwo ↔ ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0 :=
  Iff.rfl

/-- **A rational point of order two exists exactly when `E(F)[2]` is nontrivial.** -/
theorem rationalTwo_iff_torsionBy_two_ne_bot :
    W.RationalTwo ↔ AddSubgroup.torsionBy W.toAffine.Point 2 ≠ ⊥ := by
  simp [rationalTwo_def, AddSubgroup.ne_bot_iff_exists_ne_zero, two_nsmul, two_zsmul, and_comm]

/-- **A rational point of order two exists exactly when `E(F)[2]` has at least two elements.** -/
theorem rationalTwo_iff_one_lt_natCard [W.IsElliptic] :
    W.RationalTwo ↔ 1 < Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) := by
  have := Finite.of_injective _ W.twoTorsionToRoots_injective
  rw [rationalTwo_iff_torsionBy_two_ne_bot, Finite.one_lt_card_iff_nontrivial,
    AddSubgroup.nontrivial_iff_ne_bot]

/-- **Full rational two-torsion gives a rational point of order two.** -/
theorem FullRationalTwo.rationalTwo (h : W.FullRationalTwo) : W.RationalTwo := by
  have h4 := (fullRationalTwo_def W).mp h
  have := Nat.finite_of_card_ne_zero (h4.trans_ne four_ne_zero)
  rw [rationalTwo_iff_torsionBy_two_ne_bot, ← AddSubgroup.nontrivial_iff_ne_bot,
    ← Finite.one_lt_card_iff_nontrivial, h4]
  norm_num

/-- **Full rational two-torsion is three rational roots of the two-division cubic.** In
characteristic `2` neither holds: the cubic has degree at most two, and `E(F)[2]` has at most one
more element than it has roots. -/
theorem fullRationalTwo_iff_card_roots_toFinset [W.IsElliptic] :
    W.FullRationalTwo ↔ #W.twoTorsionPolynomial.roots.toFinset = 3 := by
  rw [fullRationalTwo_def]
  by_cases h2 : (2 : F) = 0
  · have ha : W.twoTorsionPolynomial.a = 0 := by
      rw [twoTorsionPolynomial, show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]
    have hroots : #W.twoTorsionPolynomial.roots.toFinset ≤ 2 :=
      (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (Cubic.natDegree_of_a_eq_zero ha))
    have := W.natCard_torsionBy_two_le
    omega
  · have : NeZero (2 : F) := ⟨h2⟩
    rw [natCard_torsionBy_two]
    omega

/-- **Full rational two-torsion is the splitting of the two-division cubic over the base field**,
away from characteristic `2`: the cubic `4x³ + b₂x² + 2b₄x + b₆` is then a product of linear
factors over `F`. -/
theorem fullRationalTwo_iff_splits [NeZero (2 : F)] [W.IsElliptic] :
    W.FullRationalTwo ↔ W.twoTorsionPolynomial.toPoly.Splits := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    rw [twoTorsionPolynomial, show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 (NeZero.ne 2)
  have hdeg := Cubic.natDegree_of_a_ne_zero ha
  rw [fullRationalTwo_iff_card_roots_toFinset, splits_iff_card_roots, hdeg, Cubic.roots]
  refine ⟨fun h ↦ le_antisymm (hdeg ▸ card_roots' _) (h ▸ Multiset.toFinset_card_le _),
    fun h ↦ ?_⟩
  -- The cubic splits, and its discriminant `16Δ` is nonzero, so its three roots are distinct.
  have hsplit : (W.twoTorsionPolynomial.toPoly.map (RingHom.id F)).Splits := by
    rwa [Polynomial.map_id, splits_iff_card_roots, hdeg]
  have hnodup := (Cubic.discr_ne_zero_iff_roots_nodup ha hsplit).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (Ne.isUnit (NeZero.ne 2)))
  rw [Cubic.map_roots, Polynomial.map_id] at hnodup
  rw [Multiset.toFinset_card_of_nodup hnodup, h]

/-- **A rational point of order two is a rational root of the two-division cubic**, away from
characteristic `2`. -/
theorem rationalTwo_iff_exists_isRoot [NeZero (2 : F)] [W.IsElliptic] :
    W.RationalTwo ↔ ∃ x, W.twoTorsionPolynomial.toPoly.IsRoot x := by
  rw [rationalTwo_iff_one_lt_natCard, natCard_torsionBy_two, Nat.lt_add_left_iff_pos,
    Finset.card_pos, Multiset.toFinset_nonempty]
  simp only [Multiset.ne_zero_iff_exists_mem, Cubic.roots,
    mem_roots (W.twoTorsionPolynomial_toPoly_ne_zero_of_Δ_ne_zero W.isUnit_Δ.ne_zero)]

/-- **Full rational two-torsion is invariant under a change of variables.** -/
@[simp]
theorem fullRationalTwo_smul (C : VariableChange F) :
    (C • W).FullRationalTwo ↔ W.FullRationalTwo := by
  let e := Affine.Point.addEquivVariableChange W C
  rw [fullRationalTwo_def, fullRationalTwo_def,
    Nat.card_congr (e.toEquiv.subtypeEquiv fun P ↦ ?_)]
  simp only [AddSubgroup.mem_torsionBy_two_iff, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    ← map_add, map_eq_zero_iff e e.injective]

/-- **A rational point of order two persists under a change of variables.** -/
@[simp]
theorem rationalTwo_smul (C : VariableChange F) :
    (C • W).RationalTwo ↔ W.RationalTwo := by
  let e := Affine.Point.addEquivVariableChange W C
  refine ⟨fun ⟨P, hP, h2⟩ ↦ ⟨e P, (map_ne_zero_iff e e.injective).mpr hP, ?_⟩,
    fun ⟨P, hP, h2⟩ ↦ ⟨e.symm P, (map_ne_zero_iff e.symm e.symm.injective).mpr hP, ?_⟩⟩
  · rw [← map_nsmul, h2, map_zero]
  · rw [← map_nsmul, h2, map_zero]

end WeierstrassCurve
