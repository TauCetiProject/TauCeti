/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute values of products in linearly ordered rings

If `x` and `y` are each within `e` of a nonnegative `q` with `q e ≤ e q` (for instance when `q`
and `e` commute), their product is within `e (2q + e)` of `q²`: the quantitative form of
continuity of multiplication used when a measure is compared with its own square. When
`|b| ≤ 1` and `|c| ≤ 1`, the products `a c` and `b d` differ by at most `|a - b| + |c - d|`. When
`|d| ≤ 1`, replacing `b` by `c` inside `|a - d b|` costs at most `|b - c|`, and a factor `t` with
`|t| ≤ 1` keeps any bound on `|c|`, strict or not, for `t c`; for `t, u ∈ [0, 1]` the weight
`1 - t u` has absolute value at most `1` (`TauCeti.abs_one_sub_mul_le_one`). The bound `|a| ≤ a b`
with `0 ≤ b` forces `0 ≤ a`, and a factor `u` with `|u| = 1` and `0 ≤ u y` gives `|y| = u y`, as
for the signs `u = (-1) ^ k`. If `|d| ≤ |c| * x`, the sign of `c` determines whether `|c * x - d|`
equals `c * x - d` or its negation. With strict inequality, `c * x - d` is nonzero. If
`|q| < |p|`, then `p - q` has the sign of `p` (`TauCeti.mul_sub_pos_of_abs_lt`).

Two integers whose casts into a strictly ordered ring are closer than
`1` are equal (`TauCeti.eq_of_abs_intCast_sub_lt_one`), so two shifts closer than `1` from a common
base point cannot land on distinct integers (`TauCeti.eq_of_add_eq_intCast_of_abs_sub_lt_one`).

Bounds `|a| ≤ Ma`, `|c| ≤ Mc` and `|d| ≤ Md` give `|a + c d| ≤ Ma + Mc Md`
(`TauCeti.abs_add_mul_le`). Every element `c` has a sign `ε` with `ε² = 1` and `ε c = |c|`
(`TauCeti.exists_sq_eq_one_mul_eq_abs`), and an element `x` with `|x| = c` is `ε c` for an integer
sign `ε = ±1` (`TauCeti.exists_eq_intCast_mul_of_abs_eq`). In a commutative
ring, a symmetric `2 × 2` matrix with diagonal entries bounded by `m` and off-diagonal entry bounded
by `M` satisfies
`(a u + b v)² + (b u + d v)² ≤ (m + M)² (u² + v²)` (`TauCeti.mul_add_mul_sq_add_mul_add_mul_sq_le`),
since it is its diagonal part plus `b` times the swap of the two coordinates. For any two elements
`a, b` of a commutative strictly ordered ring,
`(a |a| + b |b|)² ≤ (a + b)² (|a| + |b|)²` (`TauCeti.sq_mul_abs_add_mul_abs_le`). Also in a
commutative ring, a comparison bound `|x - y| ≤ δ (|a| + |b|) E` with `δ ≥ 0` survives scaling `x`,
`y`, `a` and `b` by `c ≥ 0` and enlarging `E` (`TauCeti.abs_mul_sub_mul_le_of_abs_sub_le`).
The product of two perturbed factors has an error bound from the two factor bounds and
the two shift bounds (`TauCeti.abs_add_mul_add_sub_mul_le_of_abs_le`).
The remaining inequalities hold for any linearly ordered ring, commutative or not.
-/

public section

namespace TauCeti

/-- Separate bounds on two factors and their shifts give a bound on the product error. -/
theorem abs_add_mul_add_sub_mul_le_of_abs_le {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] {x y s t X Y S T : R}
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hs : |s| ≤ S) (ht : |t| ≤ T) :
    |(x + s) * (y + t) - x * y| ≤ (X + S) * T + S * Y := by
  have hxs : |x + s| ≤ X + S := (abs_add_le _ _).trans (add_le_add hx hs)
  calc
    _ = |(x + s) * t + s * y| := by congr 1; noncomm_ring
    _ ≤ |(x + s) * t| + |s * y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hxs ht (abs_nonneg _) ((abs_nonneg _).trans hxs))
        (mul_le_mul hs hy (abs_nonneg _) ((abs_nonneg _).trans hs))

/-- Every element of a linearly ordered ring has a sign whose product with it is its
absolute value, including at zero. -/
theorem exists_sq_eq_one_mul_eq_abs {R : Type*} [Ring R] [LinearOrder R] (c : R) :
    ∃ ε : R, ε ^ 2 = 1 ∧ ε * c = |c| := by
  rcases abs_choice c with h | h
  · exact ⟨1, by simp, by simpa using h.symm⟩
  · exact ⟨-1, by simp, by simpa using h.symm⟩

/-- An element `x` with `|x| = c` is `ε * c` for an integer sign `ε = ±1`. -/
theorem exists_eq_intCast_mul_of_abs_eq {R : Type*} [Ring R] [LinearOrder R] {x c : R}
    (h : |x| = c) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * c := by
  rcases eq_or_eq_neg_of_abs_eq h with h | h
  · exact ⟨1, .inl rfl, by rw [h, Int.cast_one, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]⟩

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- An element `a` with `|a| ≤ a * b` for some `b ≥ 0` is nonnegative. -/
theorem nonneg_of_abs_le_mul {a b : R} (h : |a| ≤ a * b) (hb : 0 ≤ b) : 0 ≤ a := by
  by_contra! ha
  exact (abs_pos.2 ha.ne).not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg ha.le hb))

/-- A factor `u` of absolute value `1` with `0 ≤ u * y` gives `|y| = u * y`; for instance
`u = (-1) ^ k` is the sign of `y`. -/
theorem abs_eq_mul_of_abs_eq_one {u y : R} (hu : |u| = 1) (h : 0 ≤ u * y) : |y| = u * y := by
  rw [← abs_of_nonneg h, abs_mul, hu, one_mul]

/-- When two terms have nonpositive product, the absolute value of their sum is the
absolute difference of their magnitudes. -/
theorem abs_add_eq_abs_abs_sub_abs_of_mul_nonpos {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {x y : R} (h : x * y ≤ 0) : |x + y| = |(|x| - |y|)| := by
  rcases mul_nonpos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, sub_neg_eq_add]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, ← neg_add', abs_neg]

/-- If `|d| ≤ |c| * x`, the absolute value of `c * x - d` is determined by the sign of `c`. -/
theorem abs_mul_sub_eq_of_abs_le {c d x : R} (h : |d| ≤ |c| * x) :
    |c * x - d| = |c| * x - (if 0 < c then d else -d) := by
  split_ifs with hc
  · rw [abs_of_pos hc] at h ⊢
    exact abs_of_nonneg (sub_nonneg.mpr ((le_abs_self d).trans h))
  · rw [abs_of_nonpos (le_of_not_gt hc), neg_mul] at h ⊢
    have hneg : c * x ≤ -|d| := by simpa only [neg_neg] using neg_le_neg h
    rw [abs_of_nonpos (sub_nonpos.mpr (hneg.trans (neg_abs_le d))), neg_sub, sub_neg_eq_add,
      add_comm, sub_eq_add_neg]

/-- If `|d| < |c| * x`, the affine expression `c * x - d` is nonzero. -/
theorem mul_sub_ne_zero_of_abs_lt {c d x : R} (h : |d| < |c| * x) : c * x - d ≠ 0 := by
  have hcx : |c| * x ≤ |c * x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self x) (abs_nonneg c)
  exact sub_ne_zero.mpr (ne_of_apply_ne abs (h.trans_le hcx).ne')

/-- If `|q| < |p|`, then `p - q` has the sign of `p`: `0 < p * (p - q)`. -/
theorem mul_sub_pos_of_abs_lt {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : R} (h : |q| < |p|) : 0 < p * (p - q) := by
  rw [mul_sub, sub_pos, ← abs_mul_abs_self p]
  calc p * q ≤ |p| * |q| := (le_abs_self _).trans_eq (abs_mul p q)
    _ < |p| * |p| := mul_lt_mul_of_pos_left h ((abs_nonneg q).trans_lt h)

/-- `|x y - q²| ≤ e (2q + e)` when `x` and `y` are each within `e` of `q ≥ 0` and `q e ≤ e q`
(for instance when `q` and `e` commute); neither `x` nor `y` need be nonnegative. -/
theorem abs_mul_sub_mul_self_le {x y q e : R} (hx : |x - q| ≤ e) (hy : |y - q| ≤ e)
    (hq0 : 0 ≤ q) (hqe : q * e ≤ e * q) :
    |x * y - q * q| ≤ e * (2 * q + e) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  calc |x * y - q * q| = |(x - q) * (y - q) + ((x - q) * q + q * (y - q))| := by noncomm_ring
    _ ≤ |(x - q) * (y - q)| + (|(x - q) * q| + |q * (y - q)|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ = |x - q| * |y - q| + (|x - q| * q + q * |y - q|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0]
    _ ≤ e * e + (e * q + e * q) :=
      add_le_add (mul_le_mul hx hy (abs_nonneg _) he)
        (add_le_add (mul_le_mul_of_nonneg_right hx hq0)
          ((mul_le_mul_of_nonneg_left hy hq0).trans hqe))
    _ = e * (2 * q + e) := by rw [mul_add, two_mul, mul_add, add_comm]

/-- `|a c - b d| ≤ |a - b| + |c - d|` when `|b| ≤ 1` and `|c| ≤ 1`. -/
theorem abs_mul_sub_mul_le {a b c d : R} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * c - b * d| ≤ |a - b| + |c - d| :=
  calc |a * c - b * d| = |(a - b) * c + b * (c - d)| := by noncomm_ring
    _ ≤ |a - b| * |c| + |b| * |c - d| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |a - b| + |c - d| :=
      add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
        (mul_le_of_le_one_left (abs_nonneg _) hb)

/-- Replacing `b` by `c` inside `|a - d * b|` costs at most `|b - c|` when `|d| ≤ 1`. -/
theorem abs_sub_mul_le_of_abs_le_one {a b c d : R} (hd : |d| ≤ 1) :
    |a - d * c| ≤ |a - d * b| + |b - c| :=
  calc |a - d * c| = |(a - d * b) + d * (b - c)| := by congr 1; noncomm_ring
    _ ≤ |a - d * b| + |d * (b - c)| := abs_add_le _ _
    _ ≤ |a - d * b| + |b - c| := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hd) _

/-- A factor `t` with `|t| ≤ 1` keeps a bound on `|c|`: `|t c| ≤ γ` whenever `|c| ≤ γ`. -/
theorem abs_mul_le_of_abs_le_one {t c γ : R} (ht : |t| ≤ 1) (hc : |c| ≤ γ) : |t * c| ≤ γ :=
  (abs_mul t c).trans_le ((mul_le_of_le_one_left (abs_nonneg c) ht).trans hc)

/-- A factor `t` with `|t| ≤ 1` keeps a strict bound on `|c|`: `|t c| < γ` whenever `|c| < γ`. -/
theorem abs_mul_lt_of_abs_le_one {t c γ : R} (ht : |t| ≤ 1) (hc : |c| < γ) : |t * c| < γ :=
  (abs_mul t c).trans_lt ((mul_le_of_le_one_left (abs_nonneg c) ht).trans_lt hc)

/-- The weight `1 - t u` has absolute value at most `1` for `t, u ∈ [0, 1]`. -/
theorem abs_one_sub_mul_le_one {t u : R} (ht : t ∈ Set.Icc (0 : R) 1)
    (hu : u ∈ Set.Icc (0 : R) 1) : |1 - t * u| ≤ 1 := by
  have h₁ : t * u ≤ 1 := (mul_le_of_le_one_left hu.1 ht.2).trans hu.2
  exact abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (sub_nonneg.2 h₁),
    sub_le_self _ (mul_nonneg ht.1 hu.1)⟩

/-- Two integers whose casts into a strictly ordered ring are closer than `1` are equal. -/
theorem eq_of_abs_intCast_sub_lt_one {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {m₁ m₂ : ℤ} (h : |(m₁ : R) - m₂| < 1) : m₁ = m₂ := by
  by_contra hne
  have h1le : (1 : R) ≤ |((m₁ - m₂ : ℤ) : R)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  rw [Int.cast_sub] at h1le
  exact h.not_ge h1le

/-- Two shifts closer than `1` from a common base point `a` cannot land on distinct integers:
if `|x₁ - x₂| < 1`, `a + x₁ = m₁`, and `a + x₂ = m₂` with `m₁, m₂ : ℤ`, then `x₁ = x₂`. -/
theorem eq_of_add_eq_intCast_of_abs_sub_lt_one {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a x₁ x₂ : R} {m₁ m₂ : ℤ}
    (hdist : |x₁ - x₂| < 1) (h1 : a + x₁ = m₁) (h2 : a + x₂ = m₂) : x₁ = x₂ := by
  have hmeq : m₁ = m₂ := eq_of_abs_intCast_sub_lt_one (R := R) <| by
    rwa [← h1, ← h2, add_sub_add_left_eq_sub]
  subst hmeq
  exact add_left_cancel (h1.trans h2.symm)

/-- The bound of `a + c * d` from bounds of `a`, `c` and `d`. -/
theorem abs_add_mul_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {a c d Ma Mc Md : R} (ha : |a| ≤ Ma) (hc : |c| ≤ Mc) (hd : |d| ≤ Md) :
    |a + c * d| ≤ Ma + Mc * Md :=
  (abs_add_le _ _).trans (add_le_add ha (by
    rw [abs_mul]
    exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)))

/-- **The norm of a symmetric `2 × 2` matrix.** If the diagonal entries `a`, `d` are bounded by `m`
and the off-diagonal entry `b` by `M` in absolute value, the matrix has norm at most `m + M`: it is
its diagonal part plus `b` times the swap of the two coordinates. -/
theorem mul_add_mul_sq_add_mul_add_mul_sq_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b d m M : α} (ha : |a| ≤ m) (hb : |b| ≤ M) (hd : |d| ≤ m)
    (u v : α) : (a * u + b * v) ^ 2 + (b * u + d * v) ^ 2 ≤ (m + M) ^ 2 * (u ^ 2 + v ^ 2) := by
  have hm : 0 ≤ m := (abs_nonneg a).trans ha
  have hM : 0 ≤ M := (abs_nonneg b).trans hb
  have ha2 : a ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans ha)
  have hd2 : d ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [neg_abs_le d]) ((le_abs_self d).trans hd)
  have hb2 : b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [neg_abs_le b]) ((le_abs_self b).trans hb)
  have hcross : |b * (a + d)| ≤ M * (2 * m) := by
    rw [abs_mul]
    exact mul_le_mul hb ((abs_add_le a d).trans (by linarith)) (abs_nonneg _) hM
  have huv : |2 * (u * v)| ≤ u ^ 2 + v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  have hmixed : b * (a + d) * (2 * (u * v)) ≤ M * (2 * m) * (u ^ 2 + v ^ 2) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul hcross huv (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg u),
    mul_le_mul_of_nonneg_right hd2 (sq_nonneg v),
    mul_le_mul_of_nonneg_right hb2 (add_nonneg (sq_nonneg u) (sq_nonneg v))]


/-- For any two elements `a` and `b` of a commutative strictly ordered ring,
`(a |a| + b |b|)² ≤ (a + b)² (|a| + |b|)²`, with equality when `a` and `b` have opposite signs. -/
theorem sq_mul_abs_add_mul_abs_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) : (a * |a| + b * |b|) ^ 2 ≤ (a + b) ^ 2 * (|a| + |b|) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg a)
      (sq_nonneg b))]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb, mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos ha hb) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- A comparison bound `|x - y| ≤ δ (|a| + |b|) E` survives scaling `x`, `y`, `a` and `b` by
`c ≥ 0` and enlarging `E`: `|c x - c y| ≤ δ (|c a| + |c b|) E'` whenever `E ≤ E'`. -/
theorem abs_mul_sub_mul_le_of_abs_sub_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsOrderedRing α] {c x y δ a b E E' : α} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hE : E ≤ E')
    (h : |x - y| ≤ δ * (|a| + |b|) * E) : |c * x - c * y| ≤ δ * (|c * a| + |c * b|) * E' := by
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  calc c * |x - y| ≤ c * (δ * (|a| + |b|) * E') := by
        gcongr
        exact h.trans (by gcongr)
    _ = δ * (c * |a| + c * |b|) * E' := by ring

/-- If `|x| ≥ 2d`, either `x` is at least `d` away from `y` or `y² > d²`. -/
theorem le_abs_sub_or_lt_sq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d x y : R} (hx : 2 * d ≤ |x|) : d ≤ |x - y| ∨ d ^ 2 < y ^ 2 := by
  by_contra! h
  have hy : |y| ≤ d := abs_le_of_sq_le_sq h.2 ((abs_nonneg _).trans h.1.le)
  have ht : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y
  linarith

end TauCeti
