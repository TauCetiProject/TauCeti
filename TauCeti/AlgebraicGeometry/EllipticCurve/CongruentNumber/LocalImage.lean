/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.Squares

/-!
# The local Kummer image of the congruent-number curves

Let `K` be a field with `char K ≠ 2` and let `n ≠ 0` in `K`. The curve `E′_n : Y² = X³ + 4n²X` is
the target of the 2-isogeny from `E_n : y² = x³ - n²x` whose kernel is `{O, (0, 0)}`. Its
coboundary sends a point `(X, Y)` of `E′_n` with `X ≠ 0` to the square class of `X`, and it sends
`O` and `(0, 0)` to the trivial class, because `(0, 0)` goes to the class of `4n²`. This formula
is the descent by a 2-isogeny in [silverman2009], X.4. The set of these square classes is
`TauCeti.congruentLocalKummerImage K n`. The definition makes sense for every field `K` and
every `n`; when `n = 0` or `char K = 2` it is only a set of square classes, without the isogeny
interpretation. This file computes the set over `ℝ`, and over `ℚ_p` for an odd prime `p` at which
`n` has odd valuation.

## Main definitions

* `TauCeti.congruentLocalKummerImage`: the square classes `0` and `[X]` of the points `(X, Y)`,
  `X ≠ 0`, of `Y² = X³ + 4n²X`.

## Main results

* `TauCeti.congruentLocalKummerImage_real`: over `ℝ` the image is trivial.
* `TauCeti.congruentLocalKummerImage_padic_eq_singleton_of_odd_valuation`: over `ℚ_p`, `p` odd,
  `p % 4 ≠ 1` and `v(n)` odd, the image is trivial.
* `TauCeti.congruentLocalKummerImage_padic_eq_pair_of_odd_valuation`: over `ℚ_p` with `v(n)` odd,
  the image is `{0, [2in]}` for each `i` with `i² = -1`.
* `TauCeti.ncard_congruentLocalKummerImage_padic_of_odd_valuation`: over `ℚ_p`, `p` odd and `v(n)`
  odd, the image has `2` elements if `p % 4 = 1` and `1` element otherwise.
* `TauCeti.ncard_congruentLocalKummerImage_intCast_of_dvd`: the same count for a squarefree
  integer `n` that `p` divides.
* `TauCeti.CongruentNumber.isSquare_of_equation_of_norm_ne`: at an odd prime, a point `(X, Y)` of
  `Y² = X³ + 4n²X` over `ℚ_p` with `‖X‖ ≠ ‖n‖` has a square `X`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.4.
-/

public section

namespace TauCeti.CongruentNumber

variable {p : ℕ} [Fact p.Prime]

open _root_.Padic

/-- If some `i : ℚ_p` has `i² = -1`, then `p` is odd. -/
private theorem ne_two_of_sq_eq_neg_one {i : ℚ_[p]} (hi : i ^ 2 = -1) : p ≠ 2 := by
  rintro rfl
  exact Padic.not_isSquare_neg_one_of_mod_four_ne_one 2 (by decide) ⟨i, by rw [← sq, hi]⟩

/-- At an odd prime `p`, let `(X, Y)` lie on `Y² = X³ + 4n²X` over `ℚ_p`. If `‖X‖ ≠ ‖n‖`, then
`X` is a square. -/
theorem isSquare_of_equation_of_norm_ne (hp : p ≠ 2) {n X Y : ℚ_[p]}
    (h : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hn : ‖X‖ ≠ ‖n‖) : IsSquare X := by
  obtain ⟨d, z, hd, hz, hdz⟩ : ∃ d z : ℚ_[p], d ≠ 0 ∧ ‖z‖ < 1 ∧
      X ^ 2 + 4 * n ^ 2 = d ^ 2 * (1 + z) := by
    rcases hn.lt_or_gt with hlt | hlt
    · have hn0 : n ≠ 0 := norm_pos_iff.mp ((norm_nonneg X).trans_lt hlt)
      refine ⟨2 * n, (X / (2 * n)) ^ 2, by simp [hn0], ?_, by field_simp; ring⟩
      rw [norm_pow, norm_div, norm_mul, norm_two_eq_one hp, one_mul]
      exact pow_lt_one₀ (by positivity) ((div_lt_one (norm_pos_iff.mpr hn0)).mpr hlt) two_ne_zero
    · have hX : X ≠ 0 := norm_pos_iff.mp ((norm_nonneg n).trans_lt hlt)
      refine ⟨X, (2 * n / X) ^ 2, hX, ?_, by field_simp; ring⟩
      rw [norm_pow, norm_div, norm_mul, norm_two_eq_one hp, one_mul]
      exact pow_lt_one₀ (by positivity) ((div_lt_one (norm_pos_iff.mpr hX)).mpr hlt) two_ne_zero
  obtain ⟨r, hr⟩ := isSquare_one_add_of_norm_lt_one hp hz
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hz1 : z = -1 := by linear_combination hr
    rw [hz1, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  refine ⟨Y / (d * r), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (by positivity)]
  linear_combination -h - X * hdz - X * d ^ 2 * hr

/-- At an odd prime `p`, let `n : ℚ_p` have odd valuation and let `(X, Y)` lie on
`Y² = X³ + 4n²X` with `‖X‖ = ‖n‖`. Then `‖(X² + 4n²) / (2n)²‖ < 1`. -/
private theorem norm_sq_add_four_mul_sq_div_lt_one_of_norm_eq (hp : p ≠ 2) {n X Y : ℚ_[p]}
    (hn : Odd n.valuation) (h : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hX : ‖X‖ = ‖n‖) :
    ‖(X ^ 2 + 4 * n ^ 2) / (2 * n) ^ 2‖ < 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
    rw [(by norm_num : (4 : ℚ_[p]) = 2 * 2), norm_mul, norm_two_eq_one hp, one_mul]
  have hle : ‖X ^ 2 + 4 * n ^ 2‖ ≤ ‖n‖ ^ 2 :=
    (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_pow, hX])
      (by rw [norm_mul, h4, one_mul, norm_pow]))
  rw [norm_div, norm_pow, norm_mul, norm_two_eq_one hp, one_mul,
    div_lt_one (pow_pos (norm_pos_iff.mpr hn0) 2)]
  refine hle.lt_of_ne fun heq ↦
    not_isSquare_of_odd_valuation_of_norm_eq (x := Y ^ 2) (y := n ^ 3) ?_ ?_ (IsSquare.sq Y)
  · rw [valuation_pow]
    exact Odd.mul (by decide) hn
  · rw [h, (by ring : X ^ 3 + 4 * n ^ 2 * X = X * (X ^ 2 + 4 * n ^ 2)), norm_mul, heq, hX,
      norm_pow]
    ring

/-- At an odd prime `p`, let `n : ℚ_p` have odd valuation. If some point `(X, Y)` of
`Y² = X³ + 4n²X` has `‖X‖ = ‖n‖`, then `-1` is a square in `ℚ_p`. -/
private theorem isSquare_neg_one_of_equation_of_norm_eq (hp : p ≠ 2) {n X Y : ℚ_[p]}
    (hn : Odd n.valuation) (h : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hX : ‖X‖ = ‖n‖) :
    IsSquare (-1 : ℚ_[p]) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hX0 : X ≠ 0 := norm_ne_zero_iff.mp (hX ▸ norm_ne_zero_iff.mpr hn0)
  obtain ⟨r, hr⟩ := isSquare_one_add_of_norm_lt_one hp (z := -((X ^ 2 + 4 * n ^ 2) / (2 * n) ^ 2))
    (by rw [norm_neg]; exact norm_sq_add_four_mul_sq_div_lt_one_of_norm_eq hp hn h hX)
  refine ⟨2 * n / X * r, ?_⟩
  rw [mul_mul_mul_comm, ← hr]
  field_simp
  ring

/-- Let `n : ℚ_p` have odd valuation and let `i² = -1`, so that `p` is odd. If `(X, Y)` lies on
`Y² = X³ + 4n²X` with `‖X‖ = ‖n‖`, then `X / (2in)` is a square. -/
private theorem isSquare_div_of_equation_of_norm_eq {n X Y i : ℚ_[p]} (hn : Odd n.valuation)
    (hi : i ^ 2 = -1) (h : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hX : ‖X‖ = ‖n‖) :
    IsSquare (X / (2 * i * n)) := by
  have hp : p ≠ 2 := ne_two_of_sq_eq_neg_one hi
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hi1 : ‖i‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).mp (by
    rw [← norm_pow, hi, norm_neg, norm_one])
  have hi0 : i ≠ 0 := norm_ne_zero_iff.mp (by rw [hi1]; exact one_ne_zero)
  have hprod : ‖X / (2 * n) - i‖ * ‖X / (2 * n) + i‖ < 1 := by
    rw [← norm_mul, (by field_simp; linear_combination (-4 * n ^ 2) * hi :
      (X / (2 * n) - i) * (X / (2 * n) + i) = (X ^ 2 + 4 * n ^ 2) / (2 * n) ^ 2)]
    exact norm_sq_add_four_mul_sq_div_lt_one_of_norm_eq hp hn h hX
  obtain hlt | hlt : ‖X / (2 * n) - i‖ < 1 ∨ ‖X / (2 * n) + i‖ < 1 := by
    by_contra! hge
    exact (one_le_mul_of_one_le_of_one_le hge.1 hge.2).not_gt hprod
  · obtain ⟨r, hr⟩ := isSquare_one_add_of_norm_lt_one hp (z := (X / (2 * n) - i) / i)
      (by rw [norm_div, hi1, div_one]; exact hlt)
    refine ⟨r, ?_⟩
    rw [← hr]
    field_simp
    ring
  · obtain ⟨r, hr⟩ := isSquare_one_add_of_norm_lt_one hp (z := -(X / (2 * n) + i) / i)
      (by rw [norm_div, norm_neg, hi1, div_one]; exact hlt)
    refine ⟨i * r, ?_⟩
    rw [mul_mul_mul_comm, ← hr, ← sq, hi]
    field_simp
    ring

end TauCeti.CongruentNumber

namespace TauCeti

variable {K : Type*} [Field K]

/-- The **local Kummer image** over a field `K` of the 2-isogeny
`E_n : y² = x³ - n²x → E′_n : Y² = X³ + 4n²X`: the set of square classes that consists of `0` (the
class of `O` and of `(0, 0)`) and of the classes `[X]` of the points `(X, Y)` of `E′_n` with
`X ≠ 0`. -/
def congruentLocalKummerImage (K : Type*) [Field K] (n : K) : Set (SquareClassGroup K) :=
  insert 0 {c | ∃ (X : Kˣ) (Y : K), Y ^ 2 = (X : K) ^ 3 + 4 * n ^ 2 * X ∧ squareClass X = c}

/-- A class lies in the local Kummer image when it is `0` or the class of the first coordinate of
a point with `X ≠ 0`. -/
@[simp]
theorem mem_congruentLocalKummerImage {n : K} {c : SquareClassGroup K} :
    c ∈ congruentLocalKummerImage K n ↔
      c = 0 ∨ ∃ (X : Kˣ) (Y : K), Y ^ 2 = (X : K) ^ 3 + 4 * n ^ 2 * X ∧ squareClass X = c :=
  Iff.rfl

/-- The trivial class lies in the local Kummer image. -/
theorem zero_mem_congruentLocalKummerImage (n : K) : 0 ∈ congruentLocalKummerImage K n :=
  Set.mem_insert _ _

/-- The class of the first coordinate of a point `(X, Y)`, `X ≠ 0`, of `Y² = X³ + 4n²X` lies in
the local Kummer image. -/
theorem squareClass_mem_congruentLocalKummerImage {n : K} {X : Kˣ} {Y : K}
    (h : Y ^ 2 = (X : K) ^ 3 + 4 * n ^ 2 * X) :
    squareClass X ∈ congruentLocalKummerImage K n :=
  Set.mem_insert_of_mem _ ⟨X, Y, h, rfl⟩

/-- The local Kummer image is trivial exactly when the first coordinate `X ≠ 0` of each point of
`Y² = X³ + 4n²X` is a square. -/
theorem congruentLocalKummerImage_eq_singleton_zero_iff {n : K} :
    congruentLocalKummerImage K n = {0} ↔
      ∀ (X : Kˣ) (Y : K), Y ^ 2 = (X : K) ^ 3 + 4 * n ^ 2 * X → IsSquare (X : K) := by
  refine ⟨fun himg X Y h ↦ ?_, fun hsq ↦ ?_⟩
  · have hmem := squareClass_mem_congruentLocalKummerImage h
    rw [himg, Set.mem_singleton_iff, squareClass_eq_zero_iff] at hmem
    exact Units.isSquare_coe_iff.mpr hmem
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_congruentLocalKummerImage n, ?_⟩
  rintro _ (rfl | ⟨X, Y, h, rfl⟩)
  · rfl
  · exact (squareClass_eq_zero_iff X).mpr (Units.isSquare_coe_iff.mp (hsq X Y h))

/-- **The image over `ℝ`.** Over `ℝ` the local Kummer image is trivial, for every `n`. -/
@[simp]
theorem congruentLocalKummerImage_real (n : ℝ) : congruentLocalKummerImage ℝ n = {0} := by
  refine congruentLocalKummerImage_eq_singleton_zero_iff.mpr fun X Y h ↦ ?_
  rw [Units.isSquare_coe_iff, Units.isSquare_iff_pos]
  have hq : 0 < (X : ℝ) ^ 2 + 4 * n ^ 2 :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 X.ne_zero).symm)
      (by positivity)
  have hle : 0 ≤ (X : ℝ) * ((X : ℝ) ^ 2 + 4 * n ^ 2) := by nlinarith [sq_nonneg Y]
  exact ((mul_nonneg_iff_of_pos_right hq).mp hle).lt_of_ne' X.ne_zero

variable {p : ℕ} [Fact p.Prime]

/-- **Trivial image when `p % 4 ≠ 1`.** For an odd prime `p` with `p % 4 ≠ 1` and `n : ℚ_p` of
odd valuation, the local Kummer image over `ℚ_p` is trivial. -/
theorem congruentLocalKummerImage_padic_eq_singleton_of_odd_valuation (hp : p ≠ 2) (hp4 : p % 4 ≠ 1)
    {n : ℚ_[p]} (hn : Odd n.valuation) : congruentLocalKummerImage ℚ_[p] n = {0} := by
  refine congruentLocalKummerImage_eq_singleton_zero_iff.mpr fun X Y h ↦ ?_
  by_cases hX : ‖(X : ℚ_[p])‖ = ‖n‖
  · exact absurd (CongruentNumber.isSquare_neg_one_of_equation_of_norm_eq hp hn h hX)
      (Padic.not_isSquare_neg_one_of_mod_four_ne_one p hp4)
  · exact CongruentNumber.isSquare_of_equation_of_norm_ne hp h hX

/-- **The image at a prime of odd valuation.** For `n : ℚ_p` of odd valuation, `i : ℚ_p` with
`i² = -1` (so `p` is odd), and a unit `c = 2in`, the local Kummer image over `ℚ_p` is
`{0, [c]}`. -/
theorem congruentLocalKummerImage_padic_eq_pair_of_odd_valuation {n i : ℚ_[p]}
    (hn : Odd n.valuation) (hi : i ^ 2 = -1) {c : ℚ_[p]ˣ} (hc : (c : ℚ_[p]) = 2 * i * n) :
    congruentLocalKummerImage ℚ_[p] n = {0, squareClass c} := by
  have hp : p ≠ 2 := CongruentNumber.ne_two_of_sq_eq_neg_one hi
  ext a
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨X, Y, h, rfl⟩)
    · exact Set.mem_insert _ _
    by_cases hX : ‖(X : ℚ_[p])‖ = ‖n‖
    · have hsq := CongruentNumber.isSquare_div_of_equation_of_norm_eq hn hi h hX
      rw [← hc, isSquare_div_iff_squareClass_eq X.ne_zero c.ne_zero] at hsq
      simp only [Units.mk0_val] at hsq
      exact Set.mem_insert_of_mem _ hsq
    · rw [(squareClass_eq_zero_iff X).mpr
        (Units.isSquare_coe_iff.mp (CongruentNumber.isSquare_of_equation_of_norm_ne hp h hX))]
      exact Set.mem_insert _ _
  · rintro (rfl | rfl)
    · exact zero_mem_congruentLocalKummerImage n
    · exact squareClass_mem_congruentLocalKummerImage (Y := 0)
        (by rw [hc]; linear_combination (-8 * i * n ^ 3) * hi)

/-- **Counting the image.** For an odd prime `p` and `n : ℚ_p` of odd valuation, the local Kummer
image over `ℚ_p` has `2` elements if `p % 4 = 1` and `1` element otherwise. -/
theorem ncard_congruentLocalKummerImage_padic_of_odd_valuation (hp : p ≠ 2) {n : ℚ_[p]}
    (hn : Odd n.valuation) :
    (congruentLocalKummerImage ℚ_[p] n).ncard = if p % 4 = 1 then 2 else 1 := by
  split_ifs with hp4
  · obtain ⟨r, hr⟩ := (PadicInt.isSquare_iff_isSquare_toZMod hp isUnit_one.neg).mpr (by
      rw [map_neg, map_one]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
    have hi : (r : ℚ_[p]) ^ 2 = -1 := by
      rw [sq, ← PadicInt.coe_mul, ← hr, PadicInt.coe_neg, PadicInt.coe_one]
    have hr1 : ‖(r : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
      exact (IsUnit.mul_iff.mp (by rw [← hr]; exact isUnit_one.neg)).1
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have hc : 2 * (r : ℚ_[p]) * n ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by simp [hr1]))) hn0
    rw [congruentLocalKummerImage_padic_eq_pair_of_odd_valuation hn hi (c := Units.mk0 _ hc) rfl,
      Set.ncard_pair]
    rw [ne_comm, Ne, squareClass_eq_zero_iff, ← Units.isSquare_coe_iff, Units.val_mk0]
    exact Padic.not_isSquare_of_odd_valuation_of_norm_eq hn (by
      rw [norm_mul, norm_mul, Padic.norm_two_eq_one hp, hr1, one_mul, one_mul])
  · rw [congruentLocalKummerImage_padic_eq_singleton_of_odd_valuation hp hp4 hn,
      Set.ncard_singleton]

/-- **Counting the image for a squarefree integer.** For an odd prime `p` and a squarefree integer
`n` with `p ∣ n`, the local Kummer image of `n` over `ℚ_p` has `2` elements if `p % 4 = 1` and
`1` element otherwise. -/
theorem ncard_congruentLocalKummerImage_intCast_of_dvd (hp : p ≠ 2) {n : ℤ} (hn : Squarefree n)
    (hpn : (p : ℤ) ∣ n) :
    (congruentLocalKummerImage ℚ_[p] (n : ℚ_[p])).ncard = if p % 4 = 1 then 2 else 1 := by
  obtain ⟨m, rfl⟩ := hpn
  have hm : ¬(p : ℤ) ∣ m := fun hd ↦
    (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit (hn p (mul_dvd_mul_left (p : ℤ) hd))
  refine ncard_congruentLocalKummerImage_padic_of_odd_valuation hp ?_
  have := Padic.valuation_p_pow_mul_intCast (p := p) 1 hm
  push_cast
  rw [← pow_one (p : ℚ_[p]), this]
  exact odd_one

end TauCeti
