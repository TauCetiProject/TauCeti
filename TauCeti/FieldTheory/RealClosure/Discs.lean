/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import TauCeti.Algebra.Ring.Semireal
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.RealClosure.Sqrt

/-!
# The discs of the theorem of three circles

For `a, b` in an ordered field `R`, this file defines two closed regions of
`R[i] = QuadraticAlgebra R (-1) 0`:

* `TauCeti.diameterDisc a b`, the closed disc with diameter the segment between `a` and `b`;
* `TauCeti.circumscribedDiscs a b`, the union of the two closed discs whose boundary circles
  pass through `a`, `b` and the apex of one of the two equilateral triangles on that segment.

These are the regions of the theorem of three circles (Basu–Pollack–Roy, Theorem 10.44), which
reads the sign variations of `(1 + y)ⁿ f((a + by)/(1 + y))` off the roots of `f` in them. The
roots of that transform are the images of the roots `z ≠ b` of `f` under the Möbius map
`z ↦ (z - a)/(b - z)`, and the main results locate these images:

* `TauCeti.notMem_diameterDisc_iff_re_div_neg`: `z` lies outside the diameter disc exactly when
  its image has negative real part;
* `TauCeti.notMem_circumscribedDiscs_iff`: over a real closed field, `z` lies outside the
  circumscribed discs exactly when its image `w` satisfies `Re w < 0` and `(Im w)² < 3 (Re w)²`,
  that is, lies in the interior of the sector of half-angle `π/3` about the negative real axis.

Both regions are described without square roots through the power
`D(z) = (Re z - a)(Re z - b) + (Im z)²` of `z` with respect to the circle on the diameter:
`z` is in the diameter disc exactly when `D(z) ≤ 0`
(`TauCeti.mem_diameterDisc_iff_mul_add_sq_nonpos`), and in the circumscribed discs exactly when
`D(z) ≤ 0` or `3 D(z)² ≤ ((b - a) Im z)²`
(`TauCeti.mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le`). The file also shows that both
regions are symmetric in `a, b` and under conjugation, that they meet the real line in the
segment between `a` and `b`, and that the circumscribed discs lie in the disc of radius
`(√3/2)|b - a|` about the midpoint, so that two of their points are at distance at most
`√3 |b - a|`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Theorem 10.44 and its proof, pp. 371–372, and Remark 10.46, p. 372.
-/

public section

namespace TauCeti

open QuadraticAlgebra

section Defs

variable {R : Type*} [Field R] [LinearOrder R]

/-- The closed disc of `R[i]` with diameter the segment between `a` and `b`: its centre is
`(a + b)/2` and its radius `|b - a|/2`. -/
def diameterDisc (a b : R) : Set (QuadraticAlgebra R (-1) 0) :=
  {z | (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 ≤ ((b - a) / 2) ^ 2}

/-- The union of the two closed discs of `R[i]` of radius `|b - a|/√3` centred at
`(a + b)/2 ± (b - a)/(2√3) i`. Their boundary circles pass through `a`, `b` and the apex of one of
the two equilateral triangles on the segment between `a` and `b`. Here `√3` is the positive square
root of `3` in `R`; the set is empty when `R` has none. -/
def circumscribedDiscs (a b : R) : Set (QuadraticAlgebra R (-1) 0) :=
  {z | ∃ s : R, 0 < s ∧ s ^ 2 = 3 ∧
    ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
      (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3)}

variable {a b : R} {z : QuadraticAlgebra R (-1) 0}

/-- Membership in the diameter disc, in coordinates. -/
theorem mem_diameterDisc :
    z ∈ diameterDisc a b ↔ (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 ≤ ((b - a) / 2) ^ 2 :=
  Iff.rfl

/-- Membership in the circumscribed discs, in coordinates. -/
theorem mem_circumscribedDiscs :
    z ∈ circumscribedDiscs a b ↔ ∃ s : R, 0 < s ∧ s ^ 2 = 3 ∧
      ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
        (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3) :=
  Iff.rfl

/-- The diameter disc does not depend on the order of the ends of the segment. -/
theorem diameterDisc_comm (a b : R) : diameterDisc b a = diameterDisc a b := by
  ext z
  rw [mem_diameterDisc, mem_diameterDisc, add_comm b a, ← neg_sub b a, neg_div, neg_sq]

/-- Exchanging the ends of the segment exchanges the two circumscribed discs, so their union does
not depend on the order of the ends. -/
theorem circumscribedDiscs_comm (a b : R) : circumscribedDiscs b a = circumscribedDiscs a b := by
  ext z
  simp only [mem_circumscribedDiscs, add_comm b a, ← neg_sub b a, neg_div, neg_sq, sub_neg_eq_add,
    ← sub_eq_add_neg]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => or_comm

/-- The diameter disc is invariant under conjugation. -/
@[simp]
theorem star_mem_diameterDisc_iff : star z ∈ diameterDisc a b ↔ z ∈ diameterDisc a b := by
  simp [mem_diameterDisc]

/-- Conjugation exchanges the two circumscribed discs, so their union is invariant under it. -/
@[simp]
theorem star_mem_circumscribedDiscs_iff :
    star z ∈ circumscribedDiscs a b ↔ z ∈ circumscribedDiscs a b := by
  simp only [mem_circumscribedDiscs, re_star, im_star, zero_mul, add_zero]
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [show (-z.im - (b - a) / (2 * s)) ^ 2 = (z.im + (b - a) / (2 * s)) ^ 2 by ring,
    show (-z.im + (b - a) / (2 * s)) ^ 2 = (z.im - (b - a) / (2 * s)) ^ 2 by ring]
  exact or_comm

omit [LinearOrder R] in
/-- The real part of the image of `z` under the Möbius map `z ↦ (z - a)/(b - z)`, in
coordinates. Both sides are `0` at `z = b`. -/
private theorem re_div_sub (a b : R) (z : QuadraticAlgebra R (-1) 0) :
    ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re =
      -((z.re - a) * (z.re - b) + z.im ^ 2) / ((b - z.re) ^ 2 + z.im ^ 2) := by
  simp only [re_div, im_sub, re_sub, algebraMap_re, algebraMap_im, norm_def]
  ring

omit [LinearOrder R] in
/-- The imaginary part of the image of `z` under the Möbius map `z ↦ (z - a)/(b - z)`, in
coordinates. Both sides are `0` at `z = b`. -/
private theorem im_div_sub (a b : R) (z : QuadraticAlgebra R (-1) 0) :
    ((z - algebraMap R _ a) / (algebraMap R _ b - z)).im =
      z.im * (b - a) / ((b - z.re) ^ 2 + z.im ^ 2) := by
  simp only [im_div, im_sub, re_sub, algebraMap_re, algebraMap_im, norm_def]
  ring

end Defs

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b : R} {z : QuadraticAlgebra R (-1) 0}

/-- A point is in the diameter disc exactly when its power `(Re z - a)(Re z - b) + (Im z)²` with
respect to the boundary circle is nonpositive. -/
theorem mem_diameterDisc_iff_mul_add_sq_nonpos :
    z ∈ diameterDisc a b ↔ (z.re - a) * (z.re - b) + z.im ^ 2 ≤ 0 := by
  have h : (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 - ((b - a) / 2) ^ 2 =
      (z.re - a) * (z.re - b) + z.im ^ 2 := by ring
  rw [mem_diameterDisc, ← sub_nonpos, h]

/-- `(x - a)(x - b) ≤ 0` exactly when `x` lies between `a` and `b`. -/
private theorem mul_sub_nonpos_iff_mem_uIcc {x : R} :
    (x - a) * (x - b) ≤ 0 ↔ x ∈ Set.uIcc a b := by
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h, Set.mem_Icc, sub_mul_sub_nonpos_iff x h]
  · rw [Set.uIcc_of_ge h, Set.mem_Icc, mul_comm, sub_mul_sub_nonpos_iff x h]

/-- The diameter disc meets the real line in the segment between `a` and `b`. -/
@[simp]
theorem algebraMap_mem_diameterDisc_iff {x : R} :
    algebraMap R (QuadraticAlgebra R (-1) 0) x ∈ diameterDisc a b ↔ x ∈ Set.uIcc a b := by
  rw [mem_diameterDisc_iff_mul_add_sq_nonpos, algebraMap_re, algebraMap_im, sq, mul_zero,
    add_zero, mul_sub_nonpos_iff_mem_uIcc]

/-- A point of positive power with respect to the circle on the diameter is not `b`, so its
distance to `b` is positive. -/
private theorem sq_add_sq_pos_of_pos (h : 0 < (z.re - a) * (z.re - b) + z.im ^ 2) :
    0 < (b - z.re) ^ 2 + z.im ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 => h.ne' ?_
  have hx : b - z.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (b - z.re), sq_nonneg z.im])
  have hy : z.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg (b - z.re), sq_nonneg z.im])
  rw [show z.re - b = 0 by linarith, hy]
  ring

/-- The image of `z` under the Möbius map `z ↦ (z - a)/(b - z)` has negative real part exactly
when the power of `z` with respect to the circle on the diameter is positive. -/
private theorem re_div_sub_neg_iff :
    ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re < 0 ↔
      0 < (z.re - a) * (z.re - b) + z.im ^ 2 := by
  rw [re_div_sub, neg_div, neg_lt_zero]
  refine ⟨fun h => ?_, fun h => div_pos h (sq_add_sq_pos_of_pos h)⟩
  exact (div_pos_iff.mp h).elim And.left fun h' => absurd h'.2 (not_lt.mpr (by positivity))

/-- **The diameter disc under the Möbius map.** A point `z` of `R[i]` lies outside the closed
disc with diameter the segment between `a` and `b` exactly when its image under the Möbius map
`z ↦ (z - a)/(b - z)` has negative real part. -/
theorem notMem_diameterDisc_iff_re_div_neg :
    z ∉ diameterDisc a b ↔ ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re < 0 := by
  rw [mem_diameterDisc_iff_mul_add_sq_nonpos, not_le, re_div_sub_neg_iff]

/-- The image `w` of `z` under the Möbius map `z ↦ (z - a)/(b - z)` satisfies `Re w < 0` and
`(Im w)² < 3 (Re w)²` exactly when the power `D` of `z` with respect to the circle on the diameter
is positive and `((b - a) Im z)² < 3 D²`. -/
private theorem div_sub_mem_sector_iff :
    (((z - algebraMap R _ a) / (algebraMap R _ b - z)).re < 0 ∧
      ((z - algebraMap R _ a) / (algebraMap R _ b - z)).im ^ 2 <
        3 * ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re ^ 2) ↔
      0 < (z.re - a) * (z.re - b) + z.im ^ 2 ∧
        (z.im * (b - a)) ^ 2 < 3 * ((z.re - a) * (z.re - b) + z.im ^ 2) ^ 2 := by
  rw [re_div_sub_neg_iff]
  refine and_congr_right fun hD => ?_
  rw [re_div_sub, im_div_sub, div_pow, div_pow, neg_sq, mul_div_assoc',
    div_lt_div_iff_of_pos_right (pow_pos (sq_add_sq_pos_of_pos hD) 2)]

/-- For a positive square root `s` of `3`, a point lies in one of the two discs of radius
`|b - a|/s` centred at `(a + b)/2 ± (b - a)/(2s) i` exactly when its power `D` with respect to the
circle on the diameter satisfies `D ≤ 0` or `3 D² ≤ ((b - a) Im z)²`. -/
private theorem circumscribed_or_iff {s : R} (hs : 0 < s) (hs3 : s ^ 2 = 3) :
    ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
      (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3) ↔
      (z.re - a) * (z.re - b) + z.im ^ 2 ≤ 0 ∨
        3 * ((z.re - a) * (z.re - b) + z.im ^ 2) ^ 2 ≤ (z.im * (b - a)) ^ 2 := by
  have hc : ((b - a) / (2 * s)) ^ 2 = (b - a) ^ 2 / 12 := by
    rw [div_pow, mul_pow, hs3]
    ring
  have hd : z.im * ((b - a) / (2 * s)) = z.im * (b - a) / s / 2 := by
    field_simp
  have e₁ : (z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 - (b - a) ^ 2 / 3 =
      (z.re - a) * (z.re - b) + z.im ^ 2 - z.im * (b - a) / s := by
    linear_combination hc - 2 * hd
  have e₂ : (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 - (b - a) ^ 2 / 3 =
      (z.re - a) * (z.re - b) + z.im ^ 2 + z.im * (b - a) / s := by
    linear_combination hc + 2 * hd
  -- First: one of the two discs exactly when `D s ≤ |(b - a) Im z|`.
  have h₁ : ((z.re - (a + b) / 2) ^ 2 + (z.im - (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3 ∨
      (z.re - (a + b) / 2) ^ 2 + (z.im + (b - a) / (2 * s)) ^ 2 ≤ (b - a) ^ 2 / 3) ↔
      ((z.re - a) * (z.re - b) + z.im ^ 2) * s ≤ |z.im * (b - a)| := by
    rw [← sub_nonpos, e₁, ← sub_nonpos (a := _ + _), e₂, le_abs, ← le_div_iff₀ hs,
      ← le_div_iff₀ hs, neg_div]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  -- Then square both sides when `D > 0`, using `s² = 3`.
  rw [h₁]
  rcases le_or_gt ((z.re - a) * (z.re - b) + z.im ^ 2) 0 with hD | hD
  · exact iff_of_true ((mul_nonpos_of_nonpos_of_nonneg hD hs.le).trans (abs_nonneg _))
      (Or.inl hD)
  · rw [or_iff_right (not_le.mpr hD), ← sq_le_sq₀ (by positivity) (abs_nonneg _), sq_abs,
      mul_pow, hs3, mul_comm]

/-- A point `z` of the circumscribed discs has power `D = (Re z - a)(Re z - b) + (Im z)²` with
respect to the circle on the diameter satisfying `D ≤ 0` or `3 D² ≤ ((b - a) Im z)²`. Over a real
closed field this characterizes the circumscribed discs
(`mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le`). -/
theorem nonpos_or_three_mul_sq_le_of_mem_circumscribedDiscs (hz : z ∈ circumscribedDiscs a b) :
    (z.re - a) * (z.re - b) + z.im ^ 2 ≤ 0 ∨
      3 * ((z.re - a) * (z.re - b) + z.im ^ 2) ^ 2 ≤ (z.im * (b - a)) ^ 2 :=
  let ⟨_, hs, hs3, h⟩ := hz
  (circumscribed_or_iff hs hs3).mp h

/-- The circumscribed discs lie in the closed disc of radius `(√3/2)|b - a|` about the midpoint
`(a + b)/2`, the distance from the midpoint to the apices of the equilateral triangles on the
segment between `a` and `b`. -/
theorem sq_add_sq_le_of_mem_circumscribedDiscs (hz : z ∈ circumscribedDiscs a b) :
    (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 ≤ 3 * ((b - a) / 2) ^ 2 := by
  have e : (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 =
      (z.re - a) * (z.re - b) + z.im ^ 2 + ((b - a) / 2) ^ 2 := by ring
  rw [e]
  rcases nonpos_or_three_mul_sq_le_of_mem_circumscribedDiscs hz with h | h
  · nlinarith [sq_nonneg ((b - a) / 2)]
  · -- `3 D² ≤ ((b - a) Im z)² ≤ 4 r² (D + r²)` with `r = (b - a)/2` forces `D ≤ 2 r²`.
    have hy : z.im ^ 2 ≤ (z.re - a) * (z.re - b) + z.im ^ 2 + ((b - a) / 2) ^ 2 := by
      nlinarith [sq_nonneg (z.re - (a + b) / 2)]
    nlinarith [sq_nonneg ((b - a) / 2), sq_nonneg (z.re - (a + b) / 2),
      mul_le_mul_of_nonneg_left hy (sq_nonneg (b - a))]

/-- Two points of the circumscribed discs on the segment between `a` and `b` are at distance at
most `√3 |b - a|`. -/
theorem sub_sq_add_sub_sq_le_of_mem_circumscribedDiscs {w : QuadraticAlgebra R (-1) 0}
    (hz : z ∈ circumscribedDiscs a b) (hw : w ∈ circumscribedDiscs a b) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ 3 * (b - a) ^ 2 := by
  have hz' := sq_add_sq_le_of_mem_circumscribedDiscs hz
  have hw' := sq_add_sq_le_of_mem_circumscribedDiscs hw
  nlinarith [sq_nonneg (z.re + w.re - (a + b)), sq_nonneg (z.im + w.im)]

end OrderedField

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
variable {a b : R} {z : QuadraticAlgebra R (-1) 0}

/-- **Circumscribed discs without square roots.** Over a real closed field, a point `z` lies in
the circumscribed discs exactly when its power `D = (Re z - a)(Re z - b) + (Im z)²` with respect
to the circle on the diameter satisfies `D ≤ 0` or `3 D² ≤ ((b - a) Im z)²`. -/
theorem mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le :
    z ∈ circumscribedDiscs a b ↔ (z.re - a) * (z.re - b) + z.im ^ 2 ≤ 0 ∨
      3 * ((z.re - a) * (z.re - b) + z.im ^ 2) ^ 2 ≤ (z.im * (b - a)) ^ 2 := by
  refine ⟨nonpos_or_three_mul_sq_le_of_mem_circumscribedDiscs, fun h => ?_⟩
  have h3 : (0 : R) ≤ 3 := by norm_num
  have hs3 : RealClosure.nonnegSqrt h3 ^ 2 = 3 := RealClosure.sq_nonnegSqrt h3
  have hs : 0 < RealClosure.nonnegSqrt h3 :=
    (RealClosure.nonnegSqrt_nonneg h3).lt_of_ne fun h0 => by
      rw [← h0] at hs3
      norm_num at hs3
  exact ⟨_, hs, hs3, (circumscribed_or_iff hs hs3).mpr h⟩

/-- **The circumscribed discs under the Möbius map.** Over a real closed field, a point `z` of
`R[i]` lies outside the circumscribed discs on the segment between `a` and `b` exactly when its
image `w` under the Möbius map `z ↦ (z - a)/(b - z)` satisfies `Re w < 0` and
`(Im w)² < 3 (Re w)²`, that is, lies in the interior of the closed sector of half-angle `π/3`
about the negative real axis. -/
theorem notMem_circumscribedDiscs_iff :
    z ∉ circumscribedDiscs a b ↔
      ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re < 0 ∧
        ((z - algebraMap R _ a) / (algebraMap R _ b - z)).im ^ 2 <
          3 * ((z - algebraMap R _ a) / (algebraMap R _ b - z)).re ^ 2 := by
  rw [div_sub_mem_sector_iff, mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le, not_or,
    not_le, not_le]

/-- Over a real closed field, the diameter disc lies in the circumscribed discs. -/
theorem diameterDisc_subset_circumscribedDiscs : diameterDisc a b ⊆ circumscribedDiscs a b :=
  fun _ hz => mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le.mpr
    (Or.inl (mem_diameterDisc_iff_mul_add_sq_nonpos.mp hz))

/-- Over a real closed field, the circumscribed discs meet the real line in the segment between
`a` and `b`. -/
@[simp]
theorem algebraMap_mem_circumscribedDiscs_iff {x : R} :
    algebraMap R (QuadraticAlgebra R (-1) 0) x ∈ circumscribedDiscs a b ↔ x ∈ Set.uIcc a b := by
  rw [mem_circumscribedDiscs_iff_nonpos_or_three_mul_sq_le, algebraMap_re, algebraMap_im,
    ← mul_sub_nonpos_iff_mem_uIcc]
  constructor
  · rintro (h | h)
    · simpa using h
    · nlinarith [sq_nonneg ((x - a) * (x - b))]
  · exact fun h => Or.inl (by simpa using h)

end RealClosed

end TauCeti
