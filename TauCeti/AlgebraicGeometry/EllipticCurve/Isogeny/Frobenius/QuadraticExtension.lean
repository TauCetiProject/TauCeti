/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
-- Proof-only: the Hasse bound `a_q² ≤ 4q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
-- Proof-only: the trace of the square of Frobenius.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
-- Proof-only: two powers of a number with sum `2q + 2`.
import TauCeti.Data.Nat.Pow

/-!
# The point group of an elliptic curve over a quadratic extension

Let `W` be an elliptic curve over a finite field `F` with `q` elements and characteristic `p`,
let `a` be its Frobenius trace, and let `E/F` have degree `2`. Then
`#W(E) = #W(F) * (q + 1 + a)`, and `W(E)` is a `p`-group if and only if `p = 2` and
`|a| = q - 1`. In particular `W(E)` is never a `p`-group in odd characteristic, and by the Hasse
bound it is one only if `q = 2` or `q = 4`.

As `W(F)` is a subgroup of `W(E)`, the same conditions decide whether `W(F)` and `W(E)` are both
`p`-groups, which is the form of the statement in the reference.

## Main results

* `WeierstrassCurve.pointCount_baseChange_of_finrank_eq_two`: `#W(E) = #W(F) * (q + 1 + a)`.
* `WeierstrassCurve.isAddPGroup_point_baseChange_iff`: `W(E)` is a `p`-group if and only if `p = 2`
  and `|a| = q - 1`.
* `WeierstrassCurve.not_isAddPGroup_point_baseChange_of_ne_two`: in odd characteristic `W(E)` is
  not a `p`-group.
* `WeierstrassCurve.isAddPGroup_point_baseChange_iff_of_card_eq_two`: over a field `F` with two
  elements the condition is `a = 1` or `a = -1`.
* `WeierstrassCurve.card_eq_two_or_four_of_isAddPGroup_point_baseChange`: if `W(E)` is a `p`-group,
  then `F` has `2` or `4` elements.

## References

* [M. Lipnowski and J. Tsimerman, *How large is `A_g(F_q)`?*, Duke Math. J. 167 (2018)],
  Lemma 5.19.
-/

public section

open WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] (W : WeierstrassCurve F)
  [W.IsElliptic]

/-- **The point count over a quadratic extension**: if `E/F` has degree `2`, then
`#W(E) = #W(F) * (q + 1 + a)`, where `q = #F` and `a` is the Frobenius trace of `W`. -/
theorem pointCount_baseChange_of_finrank_eq_two (h : Module.finrank F E = 2) :
    ((W⁄E).pointCount : ℤ) = W.pointCount * (Nat.card F + 1 + W.frobeniusTrace) := by
  have : Module.Finite F E := Module.finite_of_finrank_eq_succ h
  have : Finite E := Module.finite_of_finite F
  have htwo := W.frobeniusPowTrace_add_two 0
  simp only [zero_add, frobeniusPowTrace_one, frobeniusPowTrace_zero] at htwo
  have hE := (W⁄E).frobeniusTrace_def
  rw [← W.frobeniusPowTrace_finrank E, Module.natCard_eq_pow_finrank (K := F) (V := E), h,
    htwo] at hE
  push_cast at hE
  linear_combination hE - (Nat.card F + 1 + W.frobeniusTrace : ℤ) * W.frobeniusTrace_def

variable [DecidableEq E]

/-- Let `W` be an elliptic curve over a finite field `F` of characteristic `p` with `q` elements,
and let `E/F` have degree `2`. The group `W(E)` is a `p`-group if and only if `p = 2` and the
Frobenius trace of `W` has absolute value `q - 1`. -/
theorem isAddPGroup_point_baseChange_iff (p : ℕ) [CharP F p] (h : Module.finrank F E = 2) :
    IsAddPGroup p (W⁄E).toAffine.Point ↔ p = 2 ∧ |W.frobeniusTrace| = Nat.card F - 1 := by
  have : Module.Finite F E := Module.finite_of_finrank_eq_succ h
  have : Finite E := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_eq_fintype_card] at hn
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hE := W.pointCount_baseChange_of_finrank_eq_two h
  have ha := W.frobeniusTrace_def
  rw [IsAddPGroup.iff_card, ← pointCount_eq_card_point]
  constructor
  · rintro ⟨k, hk⟩
    -- `#W(F)` and `q + 1 + a` divide a power of `p`, so they are powers of `p`.
    have hpos : (0 : ℤ) < W.pointCount * (Nat.card F + 1 + W.frobeniusTrace) := by
      rw [← hE, hk]
      exact_mod_cast pow_pos hp.pos k
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (pos_of_mul_pos_right hpos (Int.natCast_nonneg _)).le
    rw [hk, hm] at hE
    have hE' : p ^ k = W.pointCount * m := by exact_mod_cast hE
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ hE'.symm)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ hE'.symm)
    have hsum : p ^ i + p ^ j = 2 * Nat.card F + 2 := by omega
    have hpq : p ∣ Nat.card F := hn ▸ dvd_pow_self p n.ne_zero
    obtain ⟨h2, hcases⟩ := (Nat.pow_add_pow_eq_two_mul_add_two_iff hpq (by omega)).1 hsum
    exact ⟨h2, (abs_eq (by omega)).2 (by omega)⟩
  · rintro ⟨rfl, habs⟩
    have hsq := sq_abs W.frobeniusTrace
    rw [habs] at hsq
    have h4 : ((W⁄E).pointCount : ℤ) = 4 * Nat.card F := by
      linear_combination hE + (Nat.card F + 1 + W.frobeniusTrace : ℤ) * ha + hsq
    refine ⟨n + 2, ?_⟩
    rw [pow_add, ← hn, mul_comm]
    exact_mod_cast h4

/-- In odd characteristic `p`, the group of points of an elliptic curve over a quadratic extension
of its finite base field is not a `p`-group. So the groups of points over the base field and over
the quadratic extension are not both `p`-groups. -/
theorem not_isAddPGroup_point_baseChange_of_ne_two {p : ℕ} [CharP F p] (hp : p ≠ 2)
    (h : Module.finrank F E = 2) : ¬ IsAddPGroup p (W⁄E).toAffine.Point :=
  fun hW ↦ hp ((W.isAddPGroup_point_baseChange_iff p h).1 hW).1

/-- Over a field with two elements, the group of points over the quadratic extension is a
`2`-group if and only if the Frobenius trace is `1` or `-1`. -/
theorem isAddPGroup_point_baseChange_iff_of_card_eq_two (hq : Nat.card F = 2)
    (h : Module.finrank F E = 2) :
    IsAddPGroup 2 (W⁄E).toAffine.Point ↔ W.frobeniusTrace = 1 ∨ W.frobeniusTrace = -1 := by
  have : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := charP_of_card_eq_prime (by rwa [← Nat.card_eq_fintype_card])
  rw [W.isAddPGroup_point_baseChange_iff 2 h, and_iff_right rfl, hq]
  exact abs_eq zero_le_one

/-- If the group of points of an elliptic curve over the quadratic extension of a finite field `F`
of characteristic `p` is a `p`-group, then `F` has `2` or `4` elements. -/
theorem card_eq_two_or_four_of_isAddPGroup_point_baseChange (p : ℕ) [CharP F p]
    (h : Module.finrank F E = 2) (hE : IsAddPGroup p (W⁄E).toAffine.Point) :
    Nat.card F = 2 ∨ Nat.card F = 4 := by
  obtain ⟨rfl, habs⟩ := (W.isAddPGroup_point_baseChange_iff p h).1 hE
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  rw [← Nat.card_eq_fintype_card] at hn
  have hasse := W.frobeniusTrace_sq_le_four_mul_card
  rw [← sq_abs, habs] at hasse
  -- `(q - 1)² ≤ 4q` gives `q ≤ 5`, and `q` is a power of `2`.
  have h5 : Nat.card F ≤ 5 := by
    by_contra! h6
    have : (6 : ℤ) ≤ Nat.card F := by exact_mod_cast h6
    nlinarith
  have h3 : (n : ℕ) < 3 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega : 2 ^ (n : ℕ) < 2 ^ 3)
  have hn0 := n.pos
  obtain hn1 | hn2 : (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by omega
  · exact Or.inl (by rw [hn, hn1, pow_one])
  · exact Or.inr (by rw [hn, hn2]; norm_num)

end WeierstrassCurve
