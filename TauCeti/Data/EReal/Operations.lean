/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv

/-!
# Operations on extended real numbers

This file supplements Mathlib's API for arithmetic operations on `EReal`. The common theme is
subtraction in which one operand is a *real* number: both `a - (r : EReal)` and `(r : EReal) - a`
are defined for every extended real `a`, are never of the form `∞ - ∞`, and behave like real
subtraction in the ways recorded here. The file also records that adding a finite extended
nonnegative real to a real number is real addition, that the positive part `EReal.toENNReal` is
left adjoint to the coercion from `ℝ≥0∞`, so that this coercion commutes with infima, that a
nonnegative real bound on the image of `x : ℝ≥0∞` is the bound `x ≤ ENNReal.ofReal r`, that a
real function bounded above minus an `ℝ≥0∞`-valued function finite somewhere has a real
supremum, how combinations `s a + t b - r` with real weights and subtrahend behave, and that
negation distributes over a nonnegative combination in `ℝ≥0∞` read in `EReal`. The named
inclusion `WithTop.toEReal` embeds real heights with a possible top value into `EReal` without
installing a coercion; it is additive. Finally, the adjunction `a + b ≤ c ↔ b ≤ c - a` is
recorded for arbitrary operands, with `c - a` replaced by `⊤` in the cases `c = ⊤` or `a = ⊥`, a
positive finite multiple of an infimum or supremum is the corresponding extremum of the multiples,
a nonzero real factor cancels against the same factor of a real denominator, and `x ≤ y` follows
from `x ≤ y + δ` for every positive real `δ`.

## Main results

* `EReal.iInf_sub_coe` — subtracting a real constant commutes with an infimum in `EReal`;
* `EReal.coe_sub_add_coe` — subtracting a sum whose final term is real can be reassociated when
  the minuend is real;
* `EReal.coe_sub_le_comm` — the two subtrahends of a real minuend can be exchanged across an
  inequality, as in `sub_le_comm` for groups;
* `EReal.sub_iInf` — subtracting an infimum gives the supremum of the differences;
* `EReal.neg_sub_coe` and `EReal.neg_coe_sub` — negating a difference with one real operand
  exchanges the operands, with no finiteness hypothesis on the other;
* `EReal.sub_sub_coe_eq_add_coe_sub` and `EReal.sub_coe_add_eq_add_sub` — a real subtrahend
  moves freely through sums and differences, as in `sub_sub_eq_add_sub` and `sub_add_eq_add_sub`
  for groups;
* `EReal.sub_coe_eq_sub_coe_add` and `EReal.coe_ennreal_add_ofReal_sub_add` — changing a real
  subtrahend or summand from `a` to `b` adds `b - a`;
* `EReal.sub_le_self` — subtracting a nonnegative extended real does not increase an extended
  real;
* `EReal.sub_coe_eq_iff_eq_add_coe` — a real subtrahend can be moved across an equation, as in
  `sub_eq_iff_eq_add` for groups;
* `EReal.add_eq_coe_iff_neg_add_neg_eq` — an equation between a sum and a real number can be
  negated term by term;
* `EReal.add_coe_eq_iff_neg_eq_neg_add_coe` — an equation `x + r = y` with a real summand
  holds exactly when `-x = -y + r`;
* `EReal.coe_le_coe_add_coe_ennreal_iff` — an inequality `x ≤ y + I` with `x`, `y` real and `I` a
  finite extended nonnegative real is the corresponding inequality between reals;
* `EReal.coe_add_coe_ennreal_le_coe_add_coe_ennreal_iff` — likewise for an inequality
  `x + I ≤ y + J` with `I`, `J` finite extended nonnegative reals;
* `EReal.coe_ennreal_sub_le_coe_ennreal_sub_iff` — an inequality `p - q ≤ r - s` between
  differences of extended nonnegative reals, with `s` or `r` finite, is `p + s ≤ r + q`;
* `EReal.coe_add_le_coe_add_add_coe_of_toReal` — a bound `a + b ≤ a' + b' + c` with `a`, `a'`,
  `c` real follows from the bound on real parts when `b ≠ ⊤` and `b' ≠ ⊥`;
* `EReal.toENNReal_le_iff` and `EReal.gc_toENNReal_coe` — an extended real is at most
  `a : ℝ≥0∞` exactly when its positive part `EReal.toENNReal` is at most `a`, so `EReal.toENNReal`
  is left adjoint to the coercion from `ℝ≥0∞`;
* `EReal.eq_coe_add_toENNReal_sub` — an extended real bounded below by a real `c` is `c` plus
  its positive excess `(e - c).toENNReal`;
* `EReal.toENNReal_sub_coe_lt_top`, `EReal.coe_add_le_of_le_toENNReal_sub` and
  `EReal.toReal_eq_add_toReal_toENNReal_sub` — the excess `(e - c).toENNReal` of `e ≠ ⊤` over a
  real level `c` is finite, `c + g ≤ e` when `g` is at most that excess, and for `c ≤ e ≠ ⊤` the
  real part of `e` is `c` plus the real part of the excess;
* `EReal.coe_ennreal_iInf` — the coercion from `ℝ≥0∞` to `EReal` commutes with infima;
* `TauCeti.EReal.neg_coe_ennreal_biInf_le_iff` — a bound `-(⨅ x ∈ s, f x) ≤ b` holds exactly
  when `-(f x) ≤ b` for every `x ∈ s`, the form of a large deviation lower bound over an open set;
* `TauCeti.EReal.add_neg_coe_ennreal_biInf_le_iff` — for an extended real `c`, a bound
  `c + -(⨅ x ∈ s, f x) ≤ b` holds exactly when `c - f x ≤ b` for every `x ∈ s`;
* `TauCeti.EReal.coe_sub_coe_ennreal_of_ne_top` and
  `TauCeti.EReal.coe_sub_coe_ennreal_le_of_coe_sub_toReal_le` — for a real `a` and a finite
  `x : ℝ≥0∞`, `a - x` is the real number `a - x.toReal`, and a bound on it reduces to a real
  bound;
* `TauCeti.EReal.coe_ennreal_le_coe_iff_le_ofReal` — a nonnegative real bound `(x : EReal) ≤ r` on
  `x : ℝ≥0∞` is the bound `x ≤ ENNReal.ofReal r`;
* `TauCeti.EReal.coe_ennreal_eq_coe_iff` — the `EReal` image of `x : ℝ≥0∞` is a real number `t`
  exactly when `0 ≤ t` and `x = ENNReal.ofReal t`;
* `TauCeti.EReal.le_neg_coe_ennreal_of_forall_ofReal_le` — a bound `a ≤ -d` by an extended
  nonnegative real `d` follows from the bounds `a ≤ -s` at the real thresholds `s` with
  `ofReal s ≤ d`;
* `TauCeti.EReal.exists_iSup_coe_sub_coe_ennreal_eq_coe` — the supremum `⨆ y, f y - g y` of a
  real function `f` bounded above minus an `ℝ≥0∞`-valued function `g` finite somewhere is a real
  number;
* `EReal.coe_mul_add_coe_mul_eq_top` — a combination `s a + t b` with positive real weights is `⊤`
  when neither `a` nor `b` is `⊥` and one of them is `⊤`;
* `EReal.coe_mul_add_coe_mul_eq_top_of_ne_or_ne` — the same conclusion when one of `a` and `b`
  is `⊤` and the indeterminate sum `⊤ + ⊥` is excluded;
* `EReal.coe_mul_add_coe_mul_sub_coe_ne_top` — a combination `s a + t b - r` with nonnegative
  real weights and a real subtrahend is `≠ ⊤` when `a` and `b` are;
* `EReal.coe_mul_add_coe_mul_sub_le_of_le` — such weighted combinations are monotone in their
  endpoint values;
* `EReal.coe_mul_add_coe_mul_sub_add_sub_comm` — two such combinations with the same weights add
  termwise;
* `EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul` — negating a nonnegative combination
  `a x + b y` of extended nonnegative reals gives the same combination of `-x` and `-y`;
* `EReal.coe_mul_coe_mul_add_coe_mul_sub` — nonnegative real scaling distributes through a
  weighted sum with a real subtrahend;
* `EReal.ne_top_of_coe_mul_ne_top` — a positive real multiple can be `≠ ⊤` only if its operand is;
* `EReal.coe_add_add_eq_of_add_add_eq` — an equation `A + a + b = B + a' + b'` with
  `A B : ℝ≥0∞` and real `a`, `b`, `a'`, `b'` follows from an equation `A + px + py = B + nx + ny`
  in `ℝ≥0∞` and an equation of real differences, provided `px`, `nx`, `py`, `ny` are finite;
  `A` and `B` may be infinite;
* `EReal.toENNReal_add_toENNReal_neg_le_of_le_add` — an inequality `x ≤ y + z` in terms of the
  positive and negative parts of `x`, `y` and `z`, as an inequality in `ℝ≥0∞`;
* `EReal.coe_mul_le_coe_mul_iff` — multiplication by a positive real preserves and reflects `≤`;
* `EReal.coe_inv_mul_cancel_left` — a nonzero real factor cancels against its inverse;
* `EReal.coe_mul_le_iff_le_coe_inv_mul` and `EReal.le_coe_mul_iff_coe_inv_mul_le` — a positive
  real factor moves across `≤` as its inverse, from either side;
* `EReal.add_le_iff_le_ite` — `a + b ≤ c` is equivalent to `b ≤ c - a` with no finiteness
  hypothesis, once `c - a` is replaced by `⊤` when `c = ⊤` or `a = ⊥`;
* `EReal.mul_iSup_le` — a positive finite multiple of a supremum is bounded termwise;
* `EReal.mul_iSup` and `EReal.mul_iInf` — multiplication by a positive finite extended real
  commutes with suprema and infima;
* `EReal.mul_div_coe_mul_cancel` — `c * (x / (c * t)) = x / t` for real `c ≠ 0` and `t`;
* `EReal.le_of_forall_pos_le_add` — a bound `x ≤ y + δ` for every positive real `δ` gives
  `x ≤ y`;
* `WithTop.toEReal_add` and `WithTop.toEReal_add_sub_coe_add` — the inclusion of `WithTop ℝ` into
  `EReal` is additive, and subtracting a real sum from the image of a sum splits termwise.
-/

public section

open scoped ENNReal NNReal

namespace WithTop

/-- Regard a real number with a possible top value as an extended real. This inclusion
preserves `⊤` and never takes the value `⊥`. -/
def toEReal (x : WithTop ℝ) : EReal := WithBot.some x

/-- The inclusion into `EReal` agrees with the real coercion at finite values. -/
@[simp]
theorem toEReal_coe (r : ℝ) : (r : WithTop ℝ).toEReal = (r : EReal) := (rfl)

/-- The inclusion into `EReal` preserves `⊤`. -/
@[simp]
theorem toEReal_top : (⊤ : WithTop ℝ).toEReal = ⊤ := (rfl)

/-- The inclusion into `EReal` never takes the value `⊥`. -/
@[simp]
theorem toEReal_ne_bot (x : WithTop ℝ) : x.toEReal ≠ ⊥ := WithBot.coe_ne_bot

/-- The inclusion into `EReal` preserves and reflects order. -/
@[simp]
theorem toEReal_le_toEReal_iff {x y : WithTop ℝ} :
    x.toEReal ≤ y.toEReal ↔ x ≤ y := WithBot.coe_le_coe

/-- The inclusion into `EReal` preserves and reflects strict order. -/
@[simp]
theorem toEReal_lt_toEReal_iff {x y : WithTop ℝ} :
    x.toEReal < y.toEReal ↔ x < y := WithBot.coe_lt_coe

/-- The inclusion from `WithTop ℝ` into `EReal` is injective. -/
theorem toEReal_injective : Function.Injective toEReal :=
  WithBot.coe_injective

/-- A height maps to `⊤` in `EReal` exactly when it was already `⊤`. -/
@[simp]
theorem toEReal_eq_top_iff {x : WithTop ℝ} :
    x.toEReal = ⊤ ↔ x = ⊤ := WithBot.coe_eq_top

/-- The inclusion into `EReal` is additive. -/
@[simp]
theorem toEReal_add (x y : WithTop ℝ) :
    (x + y).toEReal = x.toEReal + y.toEReal := by
  induction x using recTopCoe <;> induction y using recTopCoe <;>
    simp [← coe_add, ← EReal.coe_add]

/-- Subtracting a sum of two reals from the image of a sum of two heights gives the sum of the
two separate differences. -/
theorem toEReal_add_sub_coe_add (x y : WithTop ℝ) (a b : ℝ) :
    (x + y).toEReal - ((a + b : ℝ) : EReal) = (x.toEReal - a) + (y.toEReal - b) := by
  induction x using recTopCoe <;> induction y using recTopCoe
  case coe.coe r s =>
    simp only [toEReal_add, toEReal_coe]
    norm_cast
    ring
  all_goals simp [← EReal.coe_sub]

end WithTop

namespace EReal

/-- Subtracting a real constant commutes with an infimum in `EReal`; both sides are `⊤` when the
index type is empty. -/
theorem iInf_sub_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, (f i - (a : EReal))) = (⨅ i, f i) - (a : EReal) :=
  -- subtracting `a` is right adjoint to adding `a`
  (GaloisConnection.u_iInf (l := (· + (a : EReal))) (u := (· - (a : EReal))) fun _ _ ↦
    (le_sub_iff_add_le (.inl (coe_ne_bot a)) (.inl (coe_ne_top a))).symm).symm

/-- Subtracting a sum whose final term is real can be reassociated when the minuend is real. -/
theorem coe_sub_add_coe (b : EReal) (d a : ℝ) :
    (d : EReal) - (b + (a : EReal)) = (d : EReal) - b - (a : EReal) := by
  induction b with
  | bot => simp
  | coe b => norm_cast; ring
  | top => simp

/-- With a real minuend, the subtrahend and the right-hand side of an inequality can be
exchanged: `r - a ≤ b ↔ r - b ≤ a`. This is `sub_le_comm` for `EReal`, and it holds with no
finiteness hypothesis on `a` or `b`. -/
theorem coe_sub_le_comm {r : ℝ} {a b : EReal} :
    (r : EReal) - a ≤ b ↔ (r : EReal) - b ≤ a := by
  induction a <;> induction b <;> simp [← coe_sub, add_comm]

/-- Subtracting an infimum gives the supremum of the differences, for every extended-real
minuend and with no finiteness hypothesis; both sides are `⊥` when the index type is empty. -/
theorem sub_iInf {ι : Sort*} (a : EReal) (f : ι → EReal) : a - ⨅ i, f i = ⨆ i, (a - f i) := by
  induction a with
  | bot => simp
  | coe r =>
    exact le_antisymm (coe_sub_le_comm.1 <| le_iInf fun i =>
        coe_sub_le_comm.1 <| le_iSup (fun i => (r : EReal) - f i) i)
      (iSup_le fun i => sub_le_sub le_rfl (iInf_le f i))
  | top =>
    by_cases h : ∀ i, f i = ⊤
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [top_sub (ne_top_of_le_ne_top hi (iInf_le f i))]
      exact (top_le_iff.1 <| (top_sub hi).ge.trans <| le_iSup (fun i => ⊤ - f i) i).symm

/-- Negating a difference with a real subtrahend exchanges the operands, for every extended-real
minuend. -/
theorem neg_sub_coe (b : EReal) (r : ℝ) : -(b - (r : EReal)) = (r : EReal) - b := by
  rw [neg_sub (.inr (coe_ne_bot r)) (.inr (coe_ne_top r)), add_comm,
    sub_eq_add_neg]

/-- Negating a difference with a real minuend exchanges the operands, for every extended-real
subtrahend. -/
theorem neg_coe_sub (r : ℝ) (b : EReal) : -((r : EReal) - b) = b - (r : EReal) := by
  rw [← neg_sub_coe, neg_neg]

/-- A real subtrahend inside a subtrahend can be pulled out as a summand, for all extended-real
`x` and `y`: this is `sub_sub_eq_add_sub` for `EReal`, with no finiteness hypothesis. -/
theorem sub_sub_coe_eq_add_coe_sub (x y : EReal) (a : ℝ) :
    x - (y - (a : EReal)) = x + (a : EReal) - y := by
  rw [sub_eq_add_neg x, neg_sub_coe, sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]

/-- A real subtrahend commutes past a summand, for all extended-real `x` and `y`: this is
`sub_add_eq_add_sub` for `EReal`, with no finiteness hypothesis. -/
theorem sub_coe_add_eq_add_sub (x y : EReal) (a : ℝ) :
    x - (a : EReal) + y = x + y - (a : EReal) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]

/-- Changing a real subtrahend from `b` to `a` adds `b - a`, for every extended-real minuend:
`x - a = (x - b) + (b - a)`. -/
theorem sub_coe_eq_sub_coe_add (x : EReal) (a b : ℝ) :
    x - (a : EReal) = (x - (b : EReal)) + ((b - a : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | coe x => norm_cast; ring
  | top => rw [top_sub_coe, top_sub_coe, top_add_coe]

/-- Subtracting a nonnegative extended real does not increase an extended real, with no finiteness
hypothesis: this is `sub_le_self` for `EReal`. -/
protected theorem sub_le_self (x : EReal) {y : EReal} (hy : 0 ≤ y) : x - y ≤ x :=
  EReal.sub_le_of_le_add (le_add_of_nonneg_right hy)

/-- For `a ≤ b` and an extended nonnegative real `L`, adding `ENNReal.ofReal (b - a)` to `L` and
then `a` is adding `b`. -/
theorem coe_ennreal_add_ofReal_sub_add (L : ℝ≥0∞) {a b : ℝ} (hab : a ≤ b) :
    ((L + ENNReal.ofReal (b - a) : ℝ≥0∞) : EReal) + (a : EReal) = (L : EReal) + (b : EReal) := by
  rw [coe_ennreal_add, coe_ennreal_ofReal, max_eq_left (_root_.sub_nonneg.mpr hab), add_assoc,
    coe_sub, sub_add_cancel]

/-- A real subtrahend can be moved across an equation in `EReal`, for all extended-real `x` and
`y`: this is `sub_eq_iff_eq_add` for `EReal`, with no finiteness hypothesis. -/
theorem sub_coe_eq_iff_eq_add_coe {x y : EReal} {a : ℝ} :
    x - (a : EReal) = y ↔ x = y + (a : EReal) :=
  ⟨fun h => by rw [← h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩

/-- An equation between a sum of extended reals and a real number can be negated term by term.
Both sides force `x` and `y` to be real, so no finiteness hypothesis is needed, even though
`-(x + y) = -x + -y` fails in `EReal` when `x` and `y` are opposite infinities. -/
theorem add_eq_coe_iff_neg_add_neg_eq {x y : EReal} {r : ℝ} :
    x + y = (r : EReal) ↔ -x + -y = ((-r : ℝ) : EReal) := by
  induction x <;> induction y <;>
    simp [← coe_add, ← coe_neg, ← _root_.neg_add, -neg_add_rev]

/-- Adding a real number to `x` gives `y` exactly when `-x = -y + r`, for all extended-real `x`
and `y`: an equation with a real summand can be negated, with no finiteness hypothesis. -/
theorem add_coe_eq_iff_neg_eq_neg_add_coe {x y : EReal} {r : ℝ} :
    x + (r : EReal) = y ↔ -x = -y + (r : EReal) := by
  rw [eq_comm, ← sub_coe_eq_iff_eq_add_coe, ← neg_inj, neg_sub_coe, eq_comm, sub_eq_add_neg,
    add_comm]

/-- Adding a finite `I : ℝ≥0∞` to a real number in `EReal` is real addition: the inequality
`x ≤ y + I` between extended reals is `x ≤ y + I.toReal` between reals. -/
theorem coe_le_coe_add_coe_ennreal_iff {x y : ℝ} {I : ℝ≥0∞} (hI : I ≠ ∞) :
    (x : EReal) ≤ y + I ↔ x ≤ y + I.toReal := by
  rw [← coe_ennreal_toReal hI, ← coe_add, EReal.coe_le_coe_iff]

/-- Adding finite elements of `ℝ≥0∞` to real numbers in `EReal` is real addition: the inequality
`x + I ≤ y + J` between extended reals is `x + I.toReal ≤ y + J.toReal` between reals. -/
theorem coe_add_coe_ennreal_le_coe_add_coe_ennreal_iff {x y : ℝ} {I J : ℝ≥0∞}
    (hI : I ≠ ∞) (hJ : J ≠ ∞) :
    (x : EReal) + I ≤ y + J ↔ x + I.toReal ≤ y + J.toReal := by
  rw [← coe_ennreal_toReal hI, ← coe_ennreal_toReal hJ, ← coe_add,
    ← coe_add, EReal.coe_le_coe_iff]

/-- For `s` or `r` finite, the inequality `p - q ≤ r - s` between differences of extended
nonnegative reals, computed in `EReal`, is the inequality `p + s ≤ r + q` in `ℝ≥0∞`. For
`r = s = ∞` the right side is true, and the left side is false unless `q = ∞`. -/
theorem coe_ennreal_sub_le_coe_ennreal_sub_iff {p q r s : ℝ≥0∞} (h : s ≠ ∞ ∨ r ≠ ∞) :
    (p : EReal) - q ≤ (r : EReal) - s ↔ p + s ≤ r + q := by
  have h' : (s : EReal) ≠ ⊤ ∨ (r : EReal) ≠ ⊤ := by simpa
  rw [le_sub_iff_add_le (.inl (coe_ennreal_ne_bot _)) h', sub_eq_add_neg,
    add_right_comm, ← sub_eq_add_neg,
    sub_le_iff_le_add (.inl (coe_ennreal_ne_bot _)) (.inr (coe_ennreal_ne_bot _))]
  norm_cast

/-- A bound on real parts lifts to sums of a real and an extended real: if `b ≠ ⊤`, `b' ≠ ⊥` and
`a + b.toReal - (a' + b'.toReal) ≤ c` whenever `b' ≠ ⊤`, then `a + b ≤ a' + b' + c` in `EReal`.
When `b' = ⊤` the right side is `⊤`, and when `b = ⊥` the left side is `⊥`. -/
theorem coe_add_le_coe_add_add_coe_of_toReal {a a' c : ℝ} {b b' : EReal} (hb : b ≠ ⊤)
    (hb' : b' ≠ ⊥) (h : b' ≠ ⊤ → a + b.toReal - (a' + b'.toReal) ≤ c) :
    (a : EReal) + b ≤ a' + b' + c := by
  by_cases htop : b' = ⊤
  · simp [htop]
  by_cases hbot : b = ⊥
  · simp [hbot]
  rw [← coe_toReal hb hbot, ← coe_toReal htop hb']
  norm_cast
  linarith [h htop]

/-- The positive part `x.toENNReal` of an extended real is at most `a : ℝ≥0∞` exactly when `x` is
at most `a` in `EReal`. For a real `x`, `x.toENNReal` is `ENNReal.ofReal x` by
`EReal.real_coe_toENNReal`. -/
@[simp]
theorem toENNReal_le_iff {x : EReal} {a : ℝ≥0∞} : x.toENNReal ≤ a ↔ x ≤ (a : EReal) := by
  rw [← coe_ennreal_le_coe_ennreal_iff, coe_toENNReal_eq_max, max_le_iff,
    and_iff_right (coe_ennreal_nonneg a)]

/-- An extended real bounded below by a real `c` is `c` plus its excess `(e - c).toENNReal`
over `c`. -/
theorem eq_coe_add_toENNReal_sub {e : EReal} {c : ℝ} (hc : (c : EReal) ≤ e) :
    e = c + ((e - c).toENNReal : EReal) := by
  rw [coe_toENNReal ((EReal.sub_nonneg (.inr (coe_ne_top c)) (.inr (coe_ne_bot c))).2 hc),
    add_comm, EReal.sub_add_cancel]

/-- The excess `(e - c).toENNReal` of an extended real `e ≠ ⊤` over a real level `c` is finite. -/
theorem toENNReal_sub_coe_lt_top {e : EReal} (he : e ≠ ⊤) (c : ℝ) :
    (e - c).toENNReal < ⊤ := by
  induction e using EReal.rec with
  | bot => simp
  | top => exact absurd rfl he
  | coe r =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_lt_top

/-- Above a real level `c`, a value `c + g` with `g` at most the excess `(e - c).toENNReal` lies
below `e`. -/
theorem coe_add_le_of_le_toENNReal_sub {e : EReal} {c : ℝ} {g : ℝ≥0}
    (hce : (c : EReal) ≤ e) (hg : (g : ℝ≥0∞) ≤ (e - c).toENNReal) :
    ((c + g : ℝ) : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd hce (EReal.coe_ne_bot c ∘ le_bot_iff.1)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hce
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (_root_.sub_nonneg.2 hce)] at hg
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- An extended real `e ≠ ⊤` above a real level `c` has real part `c` plus the real part of its
excess `(e - c).toENNReal`. -/
theorem toReal_eq_add_toReal_toENNReal_sub {e : EReal} {c : ℝ} (hce : (c : EReal) ≤ e)
    (he : e ≠ ⊤) : e.toReal = c + (e - c).toENNReal.toReal := by
  rw [EReal.toReal_toENNReal ((EReal.sub_nonneg (.inr (EReal.coe_ne_top c))
      (.inr (EReal.coe_ne_bot c))).2 hce),
    EReal.toReal_sub he (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hce) (EReal.coe_ne_top c)
      (EReal.coe_ne_bot c), EReal.toReal_coe, add_sub_cancel]

/-- The positive part `EReal.toENNReal` is left adjoint to the coercion from `ℝ≥0∞` to `EReal`. -/
theorem gc_toENNReal_coe : GaloisConnection toENNReal ((↑) : ℝ≥0∞ → EReal) :=
  fun _ _ ↦ toENNReal_le_iff

/-- The coercion from `ℝ≥0∞` to `EReal` commutes with infima; both sides are `⊤` when the index
type is empty. -/
@[norm_cast]
theorem coe_ennreal_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) :=
  gc_toENNReal_coe.u_iInf

/-- A combination `s a + t b` with positive real weights `s`, `t` is `⊤` when neither `a` nor `b`
is `⊥` and one of them is `⊤`. -/
theorem coe_mul_add_coe_mul_eq_top {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {a b : EReal}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (h : a = ⊤ ∨ b = ⊤) : (s : EReal) * a + (t : EReal) * b = ⊤ := by
  rcases h with rfl | rfl
  · rw [coe_mul_top_of_pos hs]
    exact top_add_of_ne_bot (by simp [mul_ne_bot, hb, ht.le])
  · rw [coe_mul_top_of_pos ht]
    exact add_top_of_ne_bot (by simp [mul_ne_bot, ha, hs.le])

/-- A combination `s a + t b` with positive real weights `s`, `t` is `⊤` when one of `a` and `b`
is `⊤` and the indeterminate sum `⊤ + ⊥` is excluded. -/
theorem coe_mul_add_coe_mul_eq_top_of_ne_or_ne {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {a b : EReal}
    (h : a ≠ ⊤ ∨ b ≠ ⊥) (h' : a ≠ ⊥ ∨ b ≠ ⊤) (hT : a = ⊤ ∨ b = ⊤) :
    (s : EReal) * a + (t : EReal) * b = ⊤ := by
  rcases hT with rfl | rfl
  · exact coe_mul_add_coe_mul_eq_top hs ht top_ne_bot (h.resolve_left (not_not_intro rfl))
      (.inl rfl)
  · exact coe_mul_add_coe_mul_eq_top hs ht (h'.resolve_right (not_not_intro rfl)) top_ne_bot
      (.inr rfl)

/-- A combination `s a + t b - r` with nonnegative real weights `s`, `t` and a real subtrahend
`r` is `≠ ⊤` when `a` and `b` are. -/
theorem coe_mul_add_coe_mul_sub_coe_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s : EReal) * a + (t : EReal) * b - (r : EReal) ≠ ⊤ := by
  rw [sub_eq_add_neg, ← coe_neg]
  exact add_ne_top (add_ne_top (by simp [mul_ne_top, hs, ha])
    (by simp [mul_ne_top, ht, hb])) (coe_ne_top _)

/-- A weighted sum with nonnegative real weights and a fixed subtrahend is monotone in both
endpoint values. -/
theorem coe_mul_add_coe_mul_sub_le_of_le {a b a' b' : EReal}
    (ha : a ≤ a') (hb : b ≤ b') {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (r : EReal) :
    (s : EReal) * a + (t : EReal) * b - r ≤ (s : EReal) * a' + (t : EReal) * b' - r :=
  sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left ha (EReal.coe_nonneg.2 hs))
    (mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.2 ht))) le_rfl

/-- Two combinations `s a + t b - r` with the same nonnegative real weights `s`, `t` and real
subtrahends add termwise, as in `sub_add_sub_comm` for groups. -/
theorem coe_mul_add_coe_mul_sub_add_sub_comm (a b a' b' : EReal) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (r r' : ℝ) :
    (s : EReal) * a + (t : EReal) * b - (r : EReal) + ((s : EReal) * a' + (t : EReal) * b' - r') =
      (s : EReal) * (a + a') + (t : EReal) * (b + b') - ((r + r' : ℝ) : EReal) := by
  rw [left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hs) (coe_ne_top _),
    left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht) (coe_ne_top _)]
  simp only [sub_eq_add_neg, ← coe_neg]
  rw [_root_.neg_add, coe_add]
  abel

/-- The negative of a nonnegative combination `a x + b y` in `ℝ≥0∞`, read in `EReal`, is the
same combination of `-x` and `-y`. -/
theorem neg_coe_ennreal_ofReal_mul_add_ofReal_mul {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (x y : ℝ≥0∞) :
    -((ENNReal.ofReal a * x + ENNReal.ofReal b * y : ℝ≥0∞) : EReal) =
      (a : EReal) * -(x : EReal) + (b : EReal) * -(y : EReal) := by
  rw [coe_ennreal_add,
    neg_add (.inl (coe_ennreal_ne_bot _)) (.inr (coe_ennreal_ne_bot _))]
  simp [coe_ennreal_ofReal, ha, hb, sub_eq_add_neg]

/-- Nonnegative real scaling distributes through a weighted sum with a real subtrahend. -/
theorem coe_mul_coe_mul_add_coe_mul_sub (a b : EReal) {c : ℝ} (hc : 0 ≤ c)
    (s t r : ℝ) :
    (c : EReal) * ((s : EReal) * a + (t : EReal) * b - (r : EReal)) =
      (s : EReal) * ((c : EReal) * a) + (t : EReal) * ((c : EReal) * b) -
        ((c * r : ℝ) : EReal) := by
  rw [mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (coe_ne_top _),
    left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (coe_ne_top _),
    mul_left_comm, mul_left_comm (c : EReal) (t : EReal), ← coe_mul]

/-- If a positive real multiple is not `⊤`, neither is the original extended real. -/
theorem ne_top_of_coe_mul_ne_top {c : ℝ} (hc : 0 < c) {d : EReal}
    (hd : (c : EReal) * d ≠ ⊤) : d ≠ ⊤ := by
  rintro rfl
  exact hd (coe_mul_top_of_pos hc)

/-- If two sums `A + px + py` and `B + nx + ny` of extended nonnegative reals agree, with all
summands but `A` and `B` finite, and the real differences `px - nx + (py - ny)` and
`a + b - (a' + b')` agree, then `A + a + b = B + a' + b'` in `EReal`. -/
theorem coe_add_add_eq_of_add_add_eq {A B px nx py ny : ℝ≥0∞}
    (hpx : px ≠ ⊤) (hnx : nx ≠ ⊤) (hpy : py ≠ ⊤) (hny : ny ≠ ⊤)
    (hres : A + px + py = B + nx + ny) {a b a' b' : ℝ}
    (hdiff : px.toReal - nx.toReal + (py.toReal - ny.toReal) = a + b - (a' + b')) :
    (A : EReal) + (a : EReal) + (b : EReal) = (B : EReal) + (a' : EReal) + (b' : EReal) := by
  have hres' : (A : EReal) + ((px.toReal + py.toReal : ℝ) : EReal) =
      (B : EReal) + ((nx.toReal + ny.toReal : ℝ) : EReal) := by
    simpa [coe_ennreal_add, coe_add, coe_ennreal_toReal, hpx, hnx, hpy, hny,
      add_assoc] using congrArg (fun t : ℝ≥0∞ ↦ (t : EReal)) hres
  calc
    (A : EReal) + (a : EReal) + (b : EReal) =
        ((A : EReal) + ((px.toReal + py.toReal : ℝ) : EReal)) +
          ((a + b - (px.toReal + py.toReal) : ℝ) : EReal) := by
      simp only [← coe_add, add_assoc]
      ring_nf
    _ = ((B : EReal) + ((nx.toReal + ny.toReal : ℝ) : EReal)) +
          ((a + b - (px.toReal + py.toReal) : ℝ) : EReal) := by
      rw [hres']
    _ = (B : EReal) + (a' : EReal) + (b' : EReal) := by
      simp only [← coe_add, add_assoc]
      congr 1
      norm_cast
      linarith

/-- An inequality `x ≤ y + z` between extended reals, in terms of the positive and negative parts
`x⁺ = x.toENNReal` and `x⁻ = (-x).toENNReal`: `x⁺ + y⁻ + z⁻ ≤ y⁺ + z⁺ + x⁻` in `ℝ≥0∞`. No sum is
undefined there, so the inequality can be integrated term by term. -/
theorem toENNReal_add_toENNReal_neg_le_of_le_add {x y z : EReal} (h : x ≤ y + z) :
    x.toENNReal + (-y).toENNReal + (-z).toENNReal ≤
      y.toENNReal + z.toENNReal + (-x).toENNReal := by
  induction x <;> induction y <;> induction z <;> try {· simp_all}
  rename_i x y z
  norm_cast at h
  simp only [← EReal.coe_neg, real_coe_toENNReal, ENNReal.ofReal]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast [Real.coe_toNNReal']
  linarith [max_zero_sub_eq_self x, max_zero_sub_eq_self y, max_zero_sub_eq_self z]

/-- Multiplication by a positive real number `c` preserves and reflects the order of `EReal`. -/
@[simp]
theorem coe_mul_le_coe_mul_iff {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  have hc' : 0 < (c : EReal) := EReal.coe_pos.2 hc
  rw [← div_le_iff_le_mul hc' (coe_ne_top c), ← mul_div,
    mul_div_cancel (coe_ne_bot c) (coe_ne_top c) hc'.ne']

/-- A nonzero real factor `c` cancels against its inverse: `c⁻¹ * (c * a) = a`. -/
theorem coe_inv_mul_cancel_left {c : ℝ} (hc : c ≠ 0) (a : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * a) = a := by
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ hc, coe_one, one_mul]

/-- A positive real factor `c` moves across `≤` as its inverse: `c * a ≤ b ↔ a ≤ c⁻¹ * b`. -/
theorem coe_mul_le_iff_le_coe_inv_mul {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ b ↔ a ≤ (c⁻¹ : ℝ) * b := by
  rw [← coe_mul_le_coe_mul_iff (inv_pos.2 hc), coe_inv_mul_cancel_left hc.ne']

/-- A positive real factor `c` moves across `≤` as its inverse: `a ≤ c * b ↔ c⁻¹ * a ≤ b`. -/
theorem le_coe_mul_iff_coe_inv_mul_le {c : ℝ} (hc : 0 < c) {a b : EReal} :
    a ≤ (c : EReal) * b ↔ ((c⁻¹ : ℝ) : EReal) * a ≤ b := by
  rw [← coe_mul_le_coe_mul_iff (inv_pos.2 hc), coe_inv_mul_cancel_left hc.ne']

/-- Unconditional form of `EReal.le_sub_iff_add_le`: `a + b ≤ c` bounds `b` by `c - a`, except
that there is no bound when `c = ⊤` or `a = ⊥`. For each `a` this is a Galois connection between
`(a + ·)` and the right-hand side. -/
theorem add_le_iff_le_ite {a b c : EReal} :
    a + b ≤ c ↔ b ≤ if c = ⊤ ∨ a = ⊥ then ⊤ else c - a := by
  by_cases h : c = ⊤ ∨ a = ⊥
  · rcases h with rfl | rfl <;> simp
  · rw [ite_eq_right h, le_sub_iff_add_le (.inl (not_or.mp h).2) (.inr (not_or.mp h).1), add_comm]

/-- A positive finite multiple of a supremum is at most `c` when the same multiple of every term
is. -/
theorem mul_iSup_le {a : EReal} (ha : 0 < a) (ha' : a ≠ ⊤) {ι : Sort*} {f : ι → EReal}
    {c : EReal} (h : ∀ i, a * f i ≤ c) : a * ⨆ i, f i ≤ c := by
  rw [mul_comm, ← le_div_iff_mul_le ha ha']
  exact iSup_le fun i ↦ (le_div_iff_mul_le ha ha').2 (mul_comm a (f i) ▸ h i)

/-- Multiplication by a positive finite extended real commutes with suprema. -/
theorem mul_iSup {a : EReal} (ha : 0 < a) (ha' : a ≠ ⊤) {ι : Sort*} (f : ι → EReal) :
    a * ⨆ i, f i = ⨆ i, a * f i :=
  le_antisymm (mul_iSup_le ha ha' fun i ↦ le_iSup_of_le i le_rfl)
    (iSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_iSup f i) ha.le)

/-- Multiplication by a positive finite extended real commutes with infima. -/
theorem mul_iInf {a : EReal} (ha : 0 < a) (ha' : a ≠ ⊤) {ι : Sort*} (f : ι → EReal) :
    a * ⨅ i, f i = ⨅ i, a * f i :=
  GaloisConnection.u_iInf (l := (· / a)) (u := (a * ·))
    (fun _ _ ↦ EReal.div_le_iff_le_mul ha ha')

/-- A nonzero real factor `c` cancels against the same factor of a real denominator:
`c * (x / (c * t)) = x / t`. -/
theorem mul_div_coe_mul_cancel {c : ℝ} (hc : c ≠ 0) (x : EReal) (t : ℝ) :
    (c : EReal) * (x / ((c * t : ℝ) : EReal)) = x / t := by
  rw [mul_div, coe_mul, mul_comm (c : EReal) x, mul_comm (c : EReal) (t : EReal),
    mul_div_mul_cancel (coe_ne_bot c) (coe_ne_top c) (coe_ne_zero.2 hc)]

/-- An extended real `x` that is at most `y + δ` for every positive real `δ` is at most `y`. The
general `_root_.le_of_forall_pos_le_add` does not apply, since `EReal` has no `ExistsAddOfLE`
(`⊥ + c = ⊥`). -/
theorem le_of_forall_pos_le_add {x y : EReal} (h : ∀ δ : ℝ, 0 < δ → x ≤ y + δ) : x ≤ y := by
  refine le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  obtain ⟨w, hw, hwz⟩ := lt_iff_exists_real_btwn.1 hz
  refine (h (z - w) (_root_.sub_pos.2 (EReal.coe_lt_coe_iff.1 hwz))).trans ?_
  calc y + ((z - w : ℝ) : EReal) ≤ (w : EReal) + ((z - w : ℝ) : EReal) := add_le_add hw.le le_rfl
    _ = z := by rw [← coe_add, add_sub_cancel]

end EReal

namespace TauCeti.EReal

/-- The negated infimum over a set of an `ℝ≥0∞`-valued function is at most `b` in `EReal`
exactly when the negated value at every point of the set is. -/
theorem neg_coe_ennreal_biInf_le_iff {α : Type*} {s : Set α} {f : α → ℝ≥0∞} {b : EReal} :
    -((⨅ x ∈ s, f x : ℝ≥0∞) : EReal) ≤ b ↔ ∀ x ∈ s, -(f x : EReal) ≤ b := by
  simp_rw [EReal.neg_le (b := b), EReal.coe_ennreal_iInf, le_iInf_iff]

/-- A bound `c - ⨅ x ∈ s, f x ≤ b` in `EReal`, written `c + -(⨅ x ∈ s, f x)`, holds exactly when
`c - f x ≤ b` for every `x ∈ s`, for every extended real `c` (with `⊤ + ⊥ = ⊥` on both sides). -/
theorem add_neg_coe_ennreal_biInf_le_iff {α : Type*} {s : Set α} {f : α → ℝ≥0∞} {c b : EReal} :
    c + -((⨅ x ∈ s, f x : ℝ≥0∞) : EReal) ≤ b ↔ ∀ x ∈ s, c - f x ≤ b := by
  induction c with
  | bot => simp
  | coe c =>
    rw [add_comm, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
      (.inl (EReal.coe_ne_top c)), neg_coe_ennreal_biInf_le_iff]
    simp_rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
      add_comm _ (c : EReal), sub_eq_add_neg]
  | top =>
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp
    -- below `b ≠ ⊤`, a sum `⊤ + y` fits exactly when `y = ⊥`
    have key (y : EReal) : ⊤ + y ≤ b ↔ y = ⊥ := by
      rcases eq_or_ne y ⊥ with rfl | hy
      · simp
      · simp [EReal.top_add_of_ne_bot hy, hb, hy]
    simp_rw [sub_eq_add_neg, key, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff,
      iInf₂_eq_top]

/-- For a real `a` and a finite `x : ℝ≥0∞`, the extended real `a - x` is the real number
`a - x.toReal`. -/
theorem coe_sub_coe_ennreal_of_ne_top {a : ℝ} {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (a : EReal) - x = ((a - x.toReal : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal hx]

/-- For a real `a` and `x : ℝ≥0∞`, a bound `a - x ≤ b` in `EReal` follows from the real bound
`a - x.toReal ≤ b` when `x` is finite; for `x = ∞` the left side is `⊥` and nothing is needed. -/
theorem coe_sub_coe_ennreal_le_of_coe_sub_toReal_le {a : ℝ} {x : ℝ≥0∞} {b : EReal}
    (h : x ≠ ∞ → ((a - x.toReal : ℝ) : EReal) ≤ b) : (a : EReal) - x ≤ b := by
  by_cases hx : x = ∞
  · simp [hx]
  · exact (coe_sub_coe_ennreal_of_ne_top hx).trans_le (h hx)

/-- A nonnegative real bound on the `EReal` image of `x : ℝ≥0∞` is the bound `ENNReal.ofReal r`
in `ℝ≥0∞`. -/
theorem coe_ennreal_le_coe_iff_le_ofReal {x : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    (x : EReal) ≤ r ↔ x ≤ ENNReal.ofReal r := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr]

/-- The `EReal` image of `x : ℝ≥0∞` is a real number `t` exactly when `t` is nonnegative and
`x = ENNReal.ofReal t`. -/
theorem coe_ennreal_eq_coe_iff {x : ℝ≥0∞} {t : ℝ} :
    (x : EReal) = t ↔ 0 ≤ t ∧ x = ENNReal.ofReal t := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hx⟩ ↦ ?_⟩
  · have ht : 0 ≤ t := by exact_mod_cast h ▸ EReal.coe_ennreal_nonneg x
    refine ⟨ht, ?_⟩
    rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h, EReal.coe_ennreal_ofReal, max_eq_left ht]
  · rw [hx, EReal.coe_ennreal_ofReal, max_eq_left ht]

/-- An extended real that is at most `-s` for every real `s` with `ENNReal.ofReal s ≤ d` is at
most `-d`. For `d = ∞` the hypothesis covers every real `s`, and the conclusion is `a = ⊥`. -/
theorem le_neg_coe_ennreal_of_forall_ofReal_le {a : EReal} {d : ℝ≥0∞}
    (h : ∀ s : ℝ, ENNReal.ofReal s ≤ d → a ≤ -(s : EReal)) : a ≤ -(d : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  -- A real `z > -d` gives the threshold `-z < d`, and `ENNReal.ofReal (-z) = max (-z) 0 ≤ d`.
  have hzd : ((-z : ℝ) : EReal) < d := by
    rw [EReal.coe_neg]
    exact EReal.neg_lt_comm.1 hz
  have hle : ENNReal.ofReal (-z) ≤ d := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact max_le hzd.le (EReal.coe_ennreal_nonneg d)
  simpa using h (-z) hle

/-- If `f` is bounded above and `g` is finite somewhere, then `⨆ y, f y - g y` is a real number. -/
theorem exists_iSup_coe_sub_coe_ennreal_eq_coe {α : Type*} {f : α → ℝ} {g : α → ℝ≥0∞} {M : ℝ}
    (hf : ∀ x, f x ≤ M) (hg : ∃ x, g x ≠ ∞) : ∃ c : ℝ, ⨆ y, ((f y : EReal) - g y) = c := by
  obtain ⟨x₀, hx₀⟩ := hg
  have hbot : ⨆ y, ((f y : EReal) - g y) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by rw [coe_sub_coe_ennreal_of_ne_top hx₀]; exact EReal.coe_ne_bot _)
      (le_iSup (fun y => (f y : EReal) - g y) x₀)
  have htop : ⨆ y, ((f y : EReal) - g y) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M) <| iSup_le fun y =>
      coe_sub_coe_ennreal_le_of_coe_sub_toReal_le fun _ => EReal.coe_le_coe_iff.2
        ((sub_le_self _ ENNReal.toReal_nonneg).trans (hf y))
  exact ⟨_, (EReal.coe_toReal htop hbot).symm⟩

end TauCeti.EReal

end
