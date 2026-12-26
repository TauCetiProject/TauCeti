/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# Separability and splitting criteria for quadratic polynomials

Mathlib's `Mathlib/Algebra/QuadraticDiscriminant.lean` works with the *equation*
`a x² + b x + c = 0` and relates its solutions to `discrim a b c = b² - 4 a c`. This file reads
those facts back as statements about the *polynomial* `C a * X ^ 2 + C b * X + C c`. Wherever a
statement mentions the discriminant it uses Mathlib's `discrim` rather than its expansion, so
that Mathlib's discriminant API applies to it directly; the two criteria phrased by a root or by
an Artin-Schreier condition mention no discriminant at all.

Over an ordered commutative ring, `TauCeti.quadratic_pos_iff_of_discrim_neg` and
`TauCeti.quadratic_neg_iff_of_discrim_neg` identify the sign of a quadratic with negative
discriminant from its leading coefficient.

Over a field, with `a ≠ 0`:

* `Polynomial.separable_quadratic_iff_discrim_ne_zero`: separable exactly when `discrim a b c ≠ 0`;
* `Polynomial.splits_quadratic_iff_exists_root`: splits exactly when it has a root — the
  characteristic-free core the other splitting criteria are read off from;
* `Polynomial.exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero`: over a perfect
  field, if `discrim a b c = 0` then some `x` is a root of the quadratic and of its derivative;
* `Polynomial.card_rootSet_quadratic_of_discrim_eq_zero`: if it splits and `discrim a b c = 0`, it
  has exactly one root.

The three splitting criteria below need no hypothesis `a ≠ 0`, since for `a = 0` the quadratic is
linear and splits (`Polynomial.Splits.of_degree_le_one`):

* `Polynomial.splits_quadratic_iff_isSquare`: over a field away from characteristic two, splits
  exactly when `discrim a b c` is a square;
* `Polynomial.splits_quadratic_of_discrim_eq_zero`: over a perfect field, splits as soon as
  `discrim a b c = 0`;
* `Polynomial.splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero`: in characteristic two,
  where the discriminant degenerates to `b²` (`discrim_eq_sq_of_two_eq_zero`) and the square-class
  criterion says nothing, splits exactly when the
  Artin-Schreier invariant `a c / b²` lies in the image of `z ↦ z² + z`, written division-free.
  Here `b ≠ 0` is required when `a ≠ 0`, where by `separable_quadratic_iff_discrim_ne_zero` it is
  separability.

`Polynomial.map_add_div_roots_X_sq_sub_C_mul_X_add_C`: over a field, for `q ≠ 0`, if
`X ^ 2 - u X + q` splits, then its two roots `α` satisfy `α + q / α = u`.

Three statements need neither a field nor `a ≠ 0`, and are stated over a commutative (semi)ring:
`Polynomial.derivative_quadratic`, computing the derivative as `2 a X + b`; the Bézout-type
`Polynomial.sq_derivative_quadratic_sub_mul_eq_C_discrim`, `(P')² - 4 a P = C (discrim a b c)`; and
its consequence `Polynomial.separable_quadratic_of_isUnit_discrim`, that the quadratic is separable
whenever its discriminant is a unit. Over a field that last statement is one direction of
`Polynomial.separable_quadratic_iff_discrim_ne_zero`, in every characteristic.

A monic quadratic whose roots have a prescribed nonzero ratio `q` is recognised by its
coefficients, with no discriminant: `Polynomial.exists_X_sub_C_mul_X_sub_C_mul_eq_iff` says that
`X ^ 2 - t X + q s` is `(X - a) (X - q a)` for some `a` exactly when `t ^ 2 = (q + 1) ^ 2 s` and `s`
is a square. This criterion is not part of the FLT material described below.

The two splitting criteria are consumed by the node-polynomial criteria of
`TauCeti/AlgebraicGeometry/EllipticCurve/NodePolynomial.lean`: whether the node polynomial of a
multiplicative reduction splits over the residue field is exactly whether that reduction is split.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/Algebra/Polynomial/QuadraticDiscriminant.lean` at commit `bc2fe8ff7396`,
FLT PR #1088, Apache 2.0). That file's own header reads `Authors: Kevin Buzzard, Claude`;
following this repository's convention for adapted material, the upstream authorship is credited
here rather than in the copyright header. Ported with the source's `@[expose]` dropped, and
without its companion `FLT/Mathlib/Algebra/Polynomial/Splits.lean`: that file's
`Splits.of_natDegree_le_two_of_isRoot` is superseded here by Mathlib's own
`Polynomial.Splits.of_natDegree_eq_two`, which the one consumer can use directly since it knows
the degree is exactly two.
-/

public section

/-- In characteristic two the discriminant degenerates to `b²`, since `4 = 0` kills the `a c`
term. This is why `splits_quadratic_iff_isSquare` says nothing there: `discrim a b c` is
automatically a square. -/
theorem discrim_eq_sq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b c : R) :
    discrim a b c = b ^ 2 := by
  have h4 : (4 : R) = 0 := by linear_combination (2 : R) * h2
  rw [discrim]
  linear_combination -(a * c) * h4

namespace Polynomial

/-- The derivative of the quadratic `a X² + b X + c` is `2 a X + b`. -/
-- Deliberately not `@[simp]`: Mathlib's simp set already rewrites this left-hand side to
-- `C a * ((1 + 1) * X) + C b`, so the lemma is not in simp normal form and `simpNF` rejects it.
theorem derivative_quadratic {R : Type*} [CommSemiring R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) = 2 * C a * X + C b := by
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
  ring

/-- The Bézout-type identity `(P')² - 4 a · P = C (discrim a b c)` for the quadratic
`P = a X² + b X + c`: the discriminant is an explicit `R[X]`-combination of `P` and its
derivative, which is what makes it a coprimality witness in
`separable_quadratic_of_isUnit_discrim`. -/
theorem sq_derivative_quadratic_sub_mul_eq_C_discrim {R : Type*} [CommRing R] (a b c : R) :
    derivative (C a * X ^ 2 + C b * X + C c) ^ 2
      - 4 * C a * (C a * X ^ 2 + C b * X + C c) = C (discrim a b c) := by
  rw [derivative_quadratic, discrim]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- A quadratic `a X² + b X + c` over any commutative ring is separable as soon as `discrim a b c`
is a unit. No hypothesis on `a` is needed: once the discriminant is inverted, the Bézout-type
identity `sq_derivative_quadratic_sub_mul_eq_C_discrim` writes `1` as an `R[X]`-combination of the
polynomial and its derivative. -/
theorem separable_quadratic_of_isUnit_discrim {R : Type*} [CommRing R] {a b c : R}
    (h : IsUnit (discrim a b c)) : (C a * X ^ 2 + C b * X + C c).Separable := by
  set P := C a * X ^ 2 + C b * X + C c
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  have hinv : C ((h.unit⁻¹ : Rˣ) : R) * C (discrim a b c) = 1 := by
    rw [← C_mul, h.val_inv_mul, C_1]
  rw [separable_def]
  exact ⟨-(C ((h.unit⁻¹ : Rˣ) : R) * 4 * C a), C ((h.unit⁻¹ : Rˣ) : R) * derivative P,
    by linear_combination C ((h.unit⁻¹ : Rˣ) : R) * hid + hinv⟩

/-- A quadratic polynomial `a X² + b X + c` (with `a ≠ 0`) over a field is separable exactly when
`discrim a b c` is nonzero. This holds in every characteristic; contrast
`splits_quadratic_iff_isSquare`, which asks for the discriminant to be a square rather than
nonzero, and only away from characteristic two. The reverse direction needs neither a field nor
`a ≠ 0`: it is `separable_quadratic_of_isUnit_discrim`. -/
theorem separable_quadratic_iff_discrim_ne_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Separable ↔ discrim a b c ≠ 0 := by
  set P := C a * X ^ 2 + C b * X + C c with hP
  have hid : derivative P ^ 2 - 4 * C a * P = C (discrim a b c) :=
    sq_derivative_quadratic_sub_mul_eq_C_discrim a b c
  constructor
  · intro hsep hdisc
    rw [hdisc, map_zero] at hid
    have hdvd : P ∣ derivative P ^ 2 := ⟨4 * C a, by linear_combination hid⟩
    exact not_isUnit_of_natDegree_pos P (by rw [hP, natDegree_quadratic ha]; norm_num)
      (((separable_def P).mp hsep).pow_right.isUnit_of_dvd' dvd_rfl hdvd)
  · exact fun hdisc ↦ separable_quadratic_of_isUnit_discrim (isUnit_iff_ne_zero.mpr hdisc)

/-- A quadratic `a X² + b X + c` (`a ≠ 0`) over a field splits exactly when it has a root. This is
the characteristic-free core of the two split criteria below, which for `a ≠ 0` only restate
"has a root":
`splits_quadratic_iff_isSquare` in terms of the discriminant, and
`splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero` in terms of the Artin-Schreier
invariant `a c / b²`. -/
theorem splits_quadratic_iff_exists_root {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ x, a * x ^ 2 + b * x + c = 0 := by
  set p := C a * X ^ 2 + C b * X + C c with hp
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
    refine ⟨x, ?_⟩
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    linear_combination hx
  · rintro ⟨x, hx⟩
    refine Splits.of_natDegree_eq_two hdeg (x := x) ?_
    simp only [hp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination hx

/-- Over a field of characteristic `≠ 2`, a quadratic `a X² + b X + c` *splits*
exactly when `discrim a b c` is a square. Compare `separable_quadratic_iff_discrim_ne_zero`,
which asks for the discriminant to be nonzero rather than square, and holds in every
characteristic. -/
theorem splits_quadratic_iff_isSquare {k : Type*} [Field k] [NeZero (2 : k)] {a b c : k} :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ IsSquare (discrim a b c) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact iff_of_true (by simpa using Splits.of_degree_le_one (degree_linear_le (a := b) (b := c)))
      ⟨b, by simp [discrim, sq]⟩
  rw [splits_quadratic_iff_exists_root ha]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨2 * a * x + b, by rw [discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c)
      (x := x) (by linear_combination hx)]; ring⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨s, by rw [hs]⟩
    exact ⟨x, by linear_combination hx⟩

/-- Over a field of characteristic `2`, a quadratic `a X² + b X + c` with `b ≠ 0` whenever
`a ≠ 0` splits exactly when its Artin-Schreier invariant `a c / b²` lies in the image of
`z ↦ z² + z`, written division-free as `∃ z, b² (z² + z) = a c`. Here the square-class criterion
`splits_quadratic_iff_isSquare` says nothing, since `discrim a b c = b²` is automatically a
square. For `a = 0` the quadratic is linear and both sides hold; for `a ≠ 0` the hypothesis
`b ≠ 0` is exactly separability, by `separable_quadratic_iff_discrim_ne_zero`, and cannot be
dropped: over `ZMod 2`, `X² + 1 = (X + 1)²` splits, while its right-hand side reads `∃ z, 0 = 1`. -/
theorem splits_quadratic_iff_exists_artinSchreier_of_two_eq_zero {k : Type*} [Field k]
    (h2 : (2 : k) = 0) {a b c : k} (hb : a ≠ 0 → b ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).Splits ↔ ∃ z, b ^ 2 * (z ^ 2 + z) = a * c := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact iff_of_true (by simpa using Splits.of_degree_le_one (degree_linear_le (a := b) (b := c)))
      ⟨0, by simp⟩
  have hb := hb ha
  rw [splits_quadratic_iff_exists_root ha]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a * x / b, ?_⟩
    field_simp
    linear_combination hx - c * h2
  · rintro ⟨z, hz⟩
    refine ⟨b * z / a, ?_⟩
    field_simp
    linear_combination hz + a * c * h2

/-- Over a perfect field, a quadratic `a X² + b X + c` whose discriminant vanishes splits.
Perfectness is needed in characteristic two, where `X² - c` can have vanishing discriminant
without a root. -/
theorem splits_quadratic_of_discrim_eq_zero {k : Type*} [Field k] [PerfectField k] {a b c : k}
    (hd : discrim a b c = 0) : (C a * X ^ 2 + C b * X + C c).Splits := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Splits.of_degree_le_one (degree_linear_le (a := b) (b := c))
  set p := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  have hsep : ¬ p.Separable := by
    rw [separable_quadratic_iff_discrim_ne_zero ha, not_not]
    exact hd
  have hroots : p.roots ≠ 0 := fun h0 ↦ hsep (PerfectField.separable_of_irreducible
    ((irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 h0))
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hroots
  exact Splits.of_natDegree_eq_two hdeg (mem_roots'.1 hx).2

/-- Over a perfect field, a quadratic `a X² + b X + c` (with `a ≠ 0`) whose discriminant vanishes
has a double root: some `x` is a root of the quadratic and of its derivative `2 a X + b`. Away from
characteristic two this is `x = -b / (2 a)`; in characteristic two `b = 0` and `x` is the square
root of `c / a`, which is where perfectness is needed. -/
theorem exists_quadratic_eq_zero_and_two_mul_add_eq_zero_of_discrim_eq_zero {k : Type*} [Field k]
    [PerfectField k] {a b c : k} (ha : a ≠ 0) (hd : discrim a b c = 0) :
    ∃ x, a * x ^ 2 + b * x + c = 0 ∧ 2 * a * x + b = 0 := by
  obtain ⟨x, hx⟩ := (splits_quadratic_iff_exists_root ha).1
    (splits_quadratic_of_discrim_eq_zero hd)
  refine ⟨x, hx, pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
  rw [← discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c) (by linear_combination hx),
    hd]

/-- A split quadratic `a X² + b X + c` (with `a ≠ 0`) whose discriminant vanishes has exactly one
root. -/
theorem card_rootSet_quadratic_of_discrim_eq_zero {k : Type*} [Field k] {a b c : k} (ha : a ≠ 0)
    (hs : (C a * X ^ 2 + C b * X + C c).Splits) (hd : discrim a b c = 0) :
    Fintype.card ((C a * X ^ 2 + C b * X + C c).rootSet k) = 1 := by
  set p := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := natDegree_quadratic ha
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hs' : (p.map (algebraMap k k)).Splits := by rwa [Algebra.algebraMap_self, map_id]
  have hne : Fintype.card (p.rootSet k) ≠ 2 := by
    rw [← hdeg, Ne, card_rootSet_eq_natDegree_iff_of_splits hp0 hs',
      separable_quadratic_iff_discrim_ne_zero ha, not_not]
    exact hd
  have hle : Fintype.card (p.rootSet k) ≤ 2 := by
    rw [← hdeg, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_rootSet_le p k
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hp0, hdeg]; decide)
  have hpos : 0 < Fintype.card (p.rootSet k) :=
    Fintype.card_pos_iff.2 ⟨⟨x, mem_rootSet.2 ⟨hp0, by simpa using hx⟩⟩⟩
  omega

/-- Over a field and for `q ≠ 0`, the quadratic `X ^ 2 - t X + q s` factors as `(X - a) (X - q a)`
for some `a`, that is, has roots of ratio `q`, exactly when `t ^ 2 = (q + 1) ^ 2 s` and `s` is a
square. When `q + 1 ≠ 0` the first condition implies the second. -/
theorem exists_X_sub_C_mul_X_sub_C_mul_eq_iff {k : Type*} [Field k] {t q s : k} (hq : q ≠ 0) :
    (∃ a, (X - C a) * (X - C (q * a)) = X ^ 2 - C t * X + C (q * s)) ↔
      t ^ 2 = (q + 1) ^ 2 * s ∧ IsSquare s := by
  have hfac (a : k) :
      (X - C a) * (X - C (q * a)) = X ^ 2 - C ((q + 1) * a) * X + C (q * (a * a)) := by
    simp only [map_mul, map_add, map_one]
    ring
  constructor
  · rintro ⟨a, ha⟩
    rw [hfac] at ha
    have h1 : (q + 1) * a = t := by simpa using congrArg (fun p : k[X] => p.coeff 1) ha
    have h0 : q * (a * a) = q * s := by simpa using congrArg (eval 0) ha
    have hs : s = a * a := (mul_left_cancel₀ hq h0).symm
    exact ⟨by rw [← h1, hs]; ring, ⟨a, hs⟩⟩
  · rintro ⟨ht, b, rfl⟩
    by_cases hq1 : q + 1 = 0
    · have ht0 : t = 0 := by simpa [hq1] using ht
      refine ⟨b, ?_⟩
      rw [hfac, hq1, ht0]
      simp
    · refine ⟨t / (q + 1), ?_⟩
      have ha : t / (q + 1) * (t / (q + 1)) = b * b := by
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hq1 hq1)]
        linear_combination ht
      rw [hfac, mul_div_cancel₀ t hq1, ha]

/-- For `q ≠ 0`, if `X ^ 2 - u X + q` splits, then its two roots `α` satisfy `α + q / α = u`. -/
theorem map_add_div_roots_X_sq_sub_C_mul_X_add_C {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {u : K} (hs : (X ^ 2 - C u * X + C q).Splits) :
    (X ^ 2 - C u * X + C q).roots.map (fun α ↦ α + q / α) = Multiset.replicate 2 u := by
  have hdeg : (X ^ 2 - C u * X + C q).natDegree = 2 :=
    (isMonicOfDegree_sub_add_two u q).natDegree_eq
  rw [Multiset.eq_replicate, Multiset.card_map, ← hs.natDegree_eq_card_roots]
  refine ⟨hdeg, fun v hv ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hv
  exact (((TauCeti.sq_sub_mul_add_eq_zero_iff hq).1 (by simpa using isRoot_of_mem_roots hα)).2).symm

end Polynomial

namespace TauCeti

open _root_.Polynomial

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A quadratic with negative discriminant is positive at every argument exactly when its
leading coefficient is positive. -/
theorem quadratic_pos_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    0 < (C a * X ^ 2 + C b * X + C c).eval x ↔ 0 < a := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    simp only [discrim, zero_mul, mul_zero, sub_zero] at hd
    nlinarith [sq_nonneg b]
  have hsq : ∀ s : R, discrim a b c ≠ s ^ 2 := by
    intro s hs
    exact (not_le.mpr hd) (by rw [hs]; exact sq_nonneg s)
  have hne : a * x ^ 2 + b * x + c ≠ 0 := by
    simpa only [sq] using quadratic_ne_zero_of_discrim_ne_sq hsq x
  constructor
  · intro hx
    rcases lt_or_gt_of_ne ha0 with ha | ha
    · have hnonneg := nonneg_of_discrim_le_zero (a := -a) (b := -b) (c := -c)
        (by simpa only [neg_pos] using ha)
        (by simpa only [discrim_neg] using hd.le) x 1
      simp only [one_pow, mul_one] at hnonneg
      nlinarith
    · exact ha
  · intro ha
    have hnonneg := nonneg_of_discrim_le_zero ha hd.le x 1
    simp only [one_pow, mul_one] at hnonneg
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- With negative discriminant, a quadratic is negative everywhere exactly when its
leading coefficient is negative. -/
theorem quadratic_neg_iff_of_discrim_neg {a b c : R} (hd : discrim a b c < 0) (x : R) :
    (C a * X ^ 2 + C b * X + C c).eval x < 0 ↔ a < 0 := by
  have h := quadratic_pos_iff_of_discrim_neg (a := -a) (b := -b) (c := -c)
    (by simpa only [discrim_neg] using hd) x
  have heq : (C (-a) * X ^ 2 + C (-b) * X + C (-c)).eval x =
      -(C a * X ^ 2 + C b * X + C c).eval x := by
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  simpa only [heq, neg_pos] using h

end TauCeti

end
