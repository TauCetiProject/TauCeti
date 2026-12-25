/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.FieldTheory.ConstructibleField

/-!
# Constructions with ruler and compass

The points of the plane are the complex numbers. `TauCeti.IsRulerCompassConstructible z` says that
`z` can be constructed with ruler and compass from the points `0` and `1`: each new point is an
intersection of two distinct lines through constructed points, of such a line with a circle, or of
two distinct circles, where the circles have a constructed centre and the distance of two distinct
constructed points as radius.

The main result, `TauCeti.isRulerCompassConstructible_iff`, says that the constructible points are
the elements of `TauCeti.constructibleField`, the smallest subfield of `ℂ` that contains a square
root of each of its elements.

## Implementation notes

That the constructible points form a field closed under square roots is proved by few and short
constructions. The compass alone gives `z + w`, the fourth vertex of the parallelogram on `0`, `z`
and `w`, and `conj z`. For real `x ≠ 0`, `y` and `w`, the parallel through `w` to the line through
`x` and `y * I` meets the imaginary axis in `w * y / x * I`, which gives products and inverses of
real numbers. The circle with diameter from `-1` to `x ^ 2` meets the imaginary axis in `x * I`, the
mean proportional, which gives real square roots. The complex operations reduce to real ones through
real and imaginary parts.

Conversely, an intersection point is a root of a linear or quadratic equation whose coefficients are
rational expressions in the given points and their conjugates, so it stays in `constructibleField`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Definitions 7.2 and 7.4, Theorem 7.7.
* J.-P. Escofier, *Galois Theory*, Graduate Texts in Mathematics 204, Springer, 2001, §§5.1, 5.5,
  5.7.
-/

public section

open Complex ComplexConjugate

namespace TauCeti

/-- **Points constructible with ruler and compass** from `0` and `1`: a new point is an
intersection of two distinct lines through constructed points, of such a line with a circle centred
at a constructed point whose radius is the distance of two distinct constructed points, or of two
distinct such circles. -/
inductive IsRulerCompassConstructible : ℂ → Prop
  /-- The point `0` is given. -/
  | zero : IsRulerCompassConstructible 0
  /-- The point `1` is given. -/
  | one : IsRulerCompassConstructible 1
  /-- An intersection point of two distinct lines through constructed points. -/
  | lineLine {a b c d z : ℂ} :
      IsRulerCompassConstructible a → IsRulerCompassConstructible b →
      IsRulerCompassConstructible c → IsRulerCompassConstructible d → a ≠ b → c ≠ d →
      line[ℝ, a, b] ≠ line[ℝ, c, d] → z ∈ line[ℝ, a, b] → z ∈ line[ℝ, c, d] →
      IsRulerCompassConstructible z
  /-- An intersection point of a line and a circle. -/
  | lineCircle {a b c d e z : ℂ} :
      IsRulerCompassConstructible a → IsRulerCompassConstructible b →
      IsRulerCompassConstructible c → IsRulerCompassConstructible d →
      IsRulerCompassConstructible e → a ≠ b → d ≠ e → z ∈ line[ℝ, a, b] →
      z ∈ Metric.sphere c (dist d e) → IsRulerCompassConstructible z
  /-- An intersection point of two distinct circles. -/
  | circleCircle {c d e c' d' e' z : ℂ} :
      IsRulerCompassConstructible c → IsRulerCompassConstructible d →
      IsRulerCompassConstructible e → IsRulerCompassConstructible c' →
      IsRulerCompassConstructible d' → IsRulerCompassConstructible e' → d ≠ e → d' ≠ e' →
      (c, dist d e) ≠ (c', dist d' e') → z ∈ Metric.sphere c (dist d e) →
      z ∈ Metric.sphere c' (dist d' e') → IsRulerCompassConstructible z

/-! ### Intersection points are in `constructibleField` -/

section Algebra

variable {a b c d e c' d' e' z : ℂ}

/-- A point of a line, in complex coordinates. -/
private theorem exists_eq_add_mul_of_mem_line (h : z ∈ line[ℝ, a, b]) :
    ∃ r : ℝ, z = a + r * (b - a) := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨r, by simp [AffineMap.lineMap_apply, add_comm]⟩

private theorem add_mul_mem_line (a b : ℂ) (r : ℝ) : a + r * (b - a) ∈ line[ℝ, a, b] := by
  simpa [AffineMap.lineMap_apply, add_comm] using AffineMap.lineMap_mem_affineSpan_pair r a b

/-- The equation of a circle, in complex coordinates. -/
private theorem sub_mul_conj_sub_of_mem_sphere (h : z ∈ Metric.sphere c (dist d e)) :
    (z - c) * (conj z - conj c) = (d - e) * (conj d - conj e) := by
  rw [mem_sphere_iff_norm, dist_eq_norm] at h
  rw [← map_sub, ← map_sub, mul_conj', mul_conj', h]

private theorem conj_sub_conj_mem (ha : a ∈ constructibleField) (hb : b ∈ constructibleField) :
    conj a - conj b ∈ constructibleField :=
  sub_mem (conj_mem_constructibleField_iff.2 ha) (conj_mem_constructibleField_iff.2 hb)

private theorem mem_constructibleField_of_mem_line_of_mem_line (ha : a ∈ constructibleField)
    (hb : b ∈ constructibleField) (hc : c ∈ constructibleField) (hd : d ∈ constructibleField)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) (hz : z ∈ line[ℝ, a, b])
    (hz' : z ∈ line[ℝ, c, d]) : z ∈ constructibleField := by
  obtain ⟨r, hr⟩ := exists_eq_add_mul_of_mem_line hz
  obtain ⟨s, hs⟩ := exists_eq_add_mul_of_mem_line hz'
  -- The determinant of the two directions vanishes only if the lines are parallel.
  have hD : (b - a) * (conj d - conj c) - (conj b - conj a) * (d - c) ≠ 0 := by
    intro hD
    have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (b - a) / (d - c) = t := by
      refine conj_eq_iff_real.1 ?_
      rw [map_div₀, map_sub, map_sub, div_eq_div_iff ?_ hdc]
      · linear_combination -hD
      · rwa [← map_sub, map_ne_zero]
    have hba : b - a = t * (d - c) := by rw [← ht, div_mul_cancel₀ _ hdc]
    refine hne (affineSpan_pair_eq_of_mem_of_mem_of_ne ?_ ?_ hab)
    · convert add_mul_mem_line c d (s - r * t) using 1
      push_cast
      linear_combination hs - hr - r * hba
    · convert add_mul_mem_line c d (s - r * t + t) using 1
      push_cast
      linear_combination hs - hr + (1 - r) * hba
  have hr' : (r : ℂ) = ((c - a) * (conj d - conj c) - (conj c - conj a) * (d - c)) /
      ((b - a) * (conj d - conj c) - (conj b - conj a) * (d - c)) := by
    have h₁ : a + r * (b - a) = c + s * (d - c) := hr.symm.trans hs
    have h₂ := congrArg conj h₁
    simp only [map_add, map_mul, map_sub, conj_ofReal] at h₂
    rw [eq_div_iff hD]
    linear_combination (conj d - conj c) * h₁ - (d - c) * h₂
  have hba := sub_mem hb ha
  have hdc := sub_mem hd hc
  have hdc' := conj_sub_conj_mem hd hc
  rw [hr, hr']
  exact add_mem ha (mul_mem (div_mem
    (sub_mem (mul_mem (sub_mem hc ha) hdc') (mul_mem (conj_sub_conj_mem hc ha) hdc))
    (sub_mem (mul_mem hba hdc') (mul_mem (conj_sub_conj_mem hb ha) hdc))) hba)

private theorem mem_constructibleField_of_mem_line_of_mem_sphere (ha : a ∈ constructibleField)
    (hb : b ∈ constructibleField) (hc : c ∈ constructibleField) (hd : d ∈ constructibleField)
    (he : e ∈ constructibleField) (hab : a ≠ b) (hz : z ∈ line[ℝ, a, b])
    (hz' : z ∈ Metric.sphere c (dist d e)) : z ∈ constructibleField := by
  obtain ⟨r, hr⟩ := exists_eq_add_mul_of_mem_line hz
  have hba0 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hba := sub_mem hb ha
  have hba' := conj_sub_conj_mem hb ha
  suffices (r : ℂ) ∈ constructibleField by
    rw [hr]
    exact add_mem ha (mul_mem this hba)
  have h := sub_mul_conj_sub_of_mem_sphere hz'
  rw [hr] at h
  simp only [map_add, map_mul, map_sub, conj_ofReal] at h
  refine mem_constructibleField_of_quadratic_eq_zero
    (a := (b - a) * (conj b - conj a))
    (b := (b - a) * (conj a - conj c) + (a - c) * (conj b - conj a))
    (c := (a - c) * (conj a - conj c) - (d - e) * (conj d - conj e))
    (mul_mem hba hba')
    (add_mem (mul_mem hba (conj_sub_conj_mem ha hc)) (mul_mem (sub_mem ha hc) hba'))
    (sub_mem (mul_mem (sub_mem ha hc) (conj_sub_conj_mem ha hc))
      (mul_mem (sub_mem hd he) (conj_sub_conj_mem hd he)))
    (mul_ne_zero hba0 ?_) ?_
  · rwa [← map_sub, map_ne_zero]
  · linear_combination h

private theorem mem_constructibleField_of_mem_sphere_of_mem_sphere (hc : c ∈ constructibleField)
    (hd : d ∈ constructibleField) (he : e ∈ constructibleField) (hc' : c' ∈ constructibleField)
    (hd' : d' ∈ constructibleField) (he' : e' ∈ constructibleField)
    (hne : (c, dist d e) ≠ (c', dist d' e')) (hz : z ∈ Metric.sphere c (dist d e))
    (hz' : z ∈ Metric.sphere c' (dist d' e')) : z ∈ constructibleField := by
  have hcc : c' - c ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hne (Prod.ext rfl (hz.symm.trans hz'))
  have hcc' : conj c' - conj c ≠ 0 := by rwa [← map_sub, map_ne_zero]
  have hcm := conj_mem_constructibleField_iff.2 hc
  have hR := mul_mem (sub_mem hd he) (conj_sub_conj_mem hd he)
  have hR' := mul_mem (sub_mem hd' he') (conj_sub_conj_mem hd' he')
  have h := sub_mul_conj_sub_of_mem_sphere hz
  have h' := sub_mul_conj_sub_of_mem_sphere hz'
  -- The difference of the two equations is the equation `z * (conj c' - conj c) + conj z * (c' - c)
  -- = S` of the radical axis, which determines `conj z`.
  obtain ⟨S, hS⟩ : ∃ S, S = (d - e) * (conj d - conj e) - (d' - e') * (conj d' - conj e')
      + c' * conj c' - c * conj c := ⟨_, rfl⟩
  have hSmem : S ∈ constructibleField := by
    rw [hS]
    exact sub_mem (add_mem (sub_mem hR hR') (mul_mem hc' (conj_mem_constructibleField_iff.2 hc')))
      (mul_mem hc hcm)
  have hrad : z * (conj c' - conj c) + conj z * (c' - c) = S := by
    linear_combination h - h' - hS
  refine mem_constructibleField_of_quadratic_eq_zero
    (a := conj c' - conj c)
    (b := conj c * (c' - c) - S - c * (conj c' - conj c))
    (c := c * S + ((d - e) * (conj d - conj e) - c * conj c) * (c' - c))
    (conj_sub_conj_mem hc' hc)
    (sub_mem (sub_mem (mul_mem hcm (sub_mem hc' hc)) hSmem)
      (mul_mem hc (conj_sub_conj_mem hc' hc)))
    (add_mem (mul_mem hc hSmem) (mul_mem (sub_mem hR (mul_mem hc hcm)) (sub_mem hc' hc)))
    hcc' ?_
  linear_combination (z - c) * hrad - (c' - c) * h

private theorem IsRulerCompassConstructible.mem_constructibleField
    (h : IsRulerCompassConstructible z) : z ∈ constructibleField := by
  induction h with
  | zero => exact zero_mem _
  | one => exact one_mem _
  | lineLine _ _ _ _ hab hcd hne hz hz' ha hb hc hd =>
    exact mem_constructibleField_of_mem_line_of_mem_line ha hb hc hd hab hcd hne hz hz'
  | lineCircle _ _ _ _ _ hab _ hz hz' ha hb hc hd he =>
    exact mem_constructibleField_of_mem_line_of_mem_sphere ha hb hc hd he hab hz hz'
  | circleCircle _ _ _ _ _ _ _ _ hne hz hz' hc hd he hc' hd' he' =>
    exact mem_constructibleField_of_mem_sphere_of_mem_sphere hc hd he hc' hd' he' hne hz hz'

end Algebra

/-! ### The constructible points form a field closed under square roots -/

namespace IsRulerCompassConstructible

variable {z w : ℂ} {x y t : ℝ}

/-- The reflection of `w` in the point `z`. -/
private theorem two_mul_sub (hz : IsRulerCompassConstructible z)
    (hw : IsRulerCompassConstructible w) : IsRulerCompassConstructible (2 * z - w) := by
  rcases eq_or_ne z w with rfl | hne
  · rwa [two_mul, add_sub_cancel_right]
  · refine lineCircle hz hw hz hz hw hne hne ?_ ?_
    · convert add_mul_mem_line z w (-1) using 1
      push_cast
      ring
    · rw [mem_sphere_iff_norm, dist_eq_norm]
      congr 1
      ring

private theorem neg (hz : IsRulerCompassConstructible z) : IsRulerCompassConstructible (-z) := by
  simpa using two_mul_sub zero hz

/-- The fourth vertex of the parallelogram on `0`, `z` and `w`. -/
private theorem add (hz : IsRulerCompassConstructible z) (hw : IsRulerCompassConstructible w) :
    IsRulerCompassConstructible (z + w) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rwa [zero_add]
  rcases eq_or_ne w 0 with rfl | hw0
  · rwa [add_zero]
  rcases eq_or_ne z w with rfl | hne
  · simpa [two_mul] using two_mul_sub hz zero
  · exact circleCircle hz hw zero hw hz zero hw0 hz0 (fun h ↦ hne (Prod.ext_iff.1 h).1)
      (by simp [dist_eq_norm]) (by simp [dist_eq_norm])

/-- The second intersection point of the circles around `0` and `1` through `z`. -/
private theorem map_conj (hz : IsRulerCompassConstructible z) :
    IsRulerCompassConstructible (conj z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using zero
  rcases eq_or_ne z 1 with rfl | hz1
  · simpa using one
  refine circleCircle zero hz zero one hz one hz0 hz1 (fun h ↦ zero_ne_one (Prod.ext_iff.1 h).1)
    (by simp [dist_eq_norm]) ?_
  rw [mem_sphere_iff_norm, dist_eq_norm, ← norm_conj]
  simp

/-- `I` is on the circle of radius `1` around `0` and on the line through `0` and `√3 * I`, an
intersection point of the circles of radius `2` around `-1` and `1`. -/
private theorem I : IsRulerCompassConstructible I := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hI : IsRulerCompassConstructible (√3 * Complex.I) := by
    have hnorm (s : ℝ) (hs : s ^ 2 = 1) : ‖√3 * Complex.I - s‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm, normSq_apply]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have h12 : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
    refine circleCircle one one one.neg one.neg one one.neg (by norm_num) (by norm_num)
      (fun h ↦ absurd (Prod.ext_iff.1 h).1 (by norm_num)) ?_ ?_
    · rw [mem_sphere_iff_norm, dist_eq_norm, h12]
      simpa using hnorm 1 (by norm_num)
    · rw [mem_sphere_iff_norm, dist_eq_norm, h12]
      simpa using hnorm (-1) (by norm_num)
  refine lineCircle zero hI zero one zero ?_ one_ne_zero ?_ (by simp)
  · simp
  · convert add_mul_mem_line 0 (√3 * Complex.I) (√3)⁻¹ using 1
    push_cast
    have : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    field_simp
    ring

/-- A real number is constructible if its product with `I` is. -/
private theorem of_mul_I (h : IsRulerCompassConstructible (x * Complex.I)) :
    IsRulerCompassConstructible x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using zero
  · refine lineCircle zero one zero h zero zero_ne_one (by simpa using hx) ?_ (by simp)
    simpa using add_mul_mem_line 0 1 x

/-- The parallel through `y` to the line through `x` and `t * I` meets the imaginary axis in
`y * t / x * I`. -/
private theorem mul_div_ofReal (hx0 : x ≠ 0) (hy : IsRulerCompassConstructible y)
    (ht : IsRulerCompassConstructible (t * Complex.I)) (hx : IsRulerCompassConstructible x) :
    IsRulerCompassConstructible ((y * t / x : ℝ) : ℂ) := by
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hq : IsRulerCompassConstructible (y + (t * Complex.I + -x)) := hy.add (ht.add hx.neg)
  refine of_mul_I (lineLine (c := 0) (d := Complex.I) hy hq zero I ?_ I_ne_zero.symm ?_ ?_ ?_)
  · intro h
    simpa [hx0] using congrArg re h
  · intro h
    have key {v : ℂ} (hv : v ∈ line[ℝ, 0, Complex.I]) : v.re = 0 := by
      obtain ⟨r, rfl⟩ := exists_eq_add_mul_of_mem_line hv
      simp
    have h₁ := key (h ▸ left_mem_affineSpan_pair ℝ (y : ℂ) _)
    have h₂ := key (h ▸ right_mem_affineSpan_pair ℝ (y : ℂ) _)
    simp only [ofReal_re, add_re, mul_re, neg_re, I_re, ofReal_im, I_im] at h₁ h₂
    exact hx0 (by linarith)
  · convert add_mul_mem_line (y : ℂ) (y + (t * Complex.I + -x)) (y / x) using 1
    push_cast
    field_simp
    ring
  · simpa using add_mul_mem_line 0 Complex.I (y * t / x)

private theorem mul_I (hx : IsRulerCompassConstructible x) :
    IsRulerCompassConstructible (x * Complex.I) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using zero
  · refine lineCircle zero I zero hx zero I_ne_zero.symm (by simpa using hx0) ?_ (by simp)
    simpa using add_mul_mem_line 0 Complex.I x

private theorem mul_ofReal (hx : IsRulerCompassConstructible x)
    (hy : IsRulerCompassConstructible y) : IsRulerCompassConstructible ((x * y : ℝ) : ℂ) := by
  simpa using mul_div_ofReal one_ne_zero hx hy.mul_I (by simpa using one)

private theorem div_ofReal (hx : IsRulerCompassConstructible x)
    (hy : IsRulerCompassConstructible y) : IsRulerCompassConstructible ((x / y : ℝ) : ℂ) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa using zero
  · simpa using mul_div_ofReal hy0 hx (t := 1) (by simpa using I) hy

private theorem add_ofReal (hx : IsRulerCompassConstructible x)
    (hy : IsRulerCompassConstructible y) : IsRulerCompassConstructible ((x + y : ℝ) : ℂ) := by
  simpa using hx.add hy

private theorem sub_ofReal (hx : IsRulerCompassConstructible x)
    (hy : IsRulerCompassConstructible y) : IsRulerCompassConstructible ((x - y : ℝ) : ℂ) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

private theorem two : IsRulerCompassConstructible ((2 : ℝ) : ℂ) := by
  simpa [one_add_one_eq_two] using one.add one

private theorem of_re_im (hre : IsRulerCompassConstructible z.re)
    (him : IsRulerCompassConstructible z.im) : IsRulerCompassConstructible z := by
  simpa only [re_add_im] using hre.add him.mul_I

private theorem ofReal_re (hz : IsRulerCompassConstructible z) :
    IsRulerCompassConstructible z.re := by
  have h : IsRulerCompassConstructible ((2 * z.re : ℝ) : ℂ) := by
    simpa [add_conj] using hz.add hz.map_conj
  simpa using h.div_ofReal two

private theorem ofReal_im (hz : IsRulerCompassConstructible z) :
    IsRulerCompassConstructible z.im := by
  refine of_mul_I ?_
  have h := hz.add hz.ofReal_re.neg
  rwa [show z + -(z.re : ℂ) = z.im * Complex.I by linear_combination -(re_add_im z)] at h

private theorem mul (hz : IsRulerCompassConstructible z) (hw : IsRulerCompassConstructible w) :
    IsRulerCompassConstructible (z * w) := by
  refine of_re_im ?_ ?_
  · rw [mul_re]
    exact (hz.ofReal_re.mul_ofReal hw.ofReal_re).sub_ofReal (hz.ofReal_im.mul_ofReal hw.ofReal_im)
  · rw [mul_im]
    exact (hz.ofReal_re.mul_ofReal hw.ofReal_im).add_ofReal (hz.ofReal_im.mul_ofReal hw.ofReal_re)

private theorem inv (hz : IsRulerCompassConstructible z) : IsRulerCompassConstructible z⁻¹ := by
  have hn : IsRulerCompassConstructible (normSq z) := by
    simpa only [mul_conj] using hz.mul hz.map_conj
  refine of_re_im ?_ ?_
  · rw [inv_re]
    exact hz.ofReal_re.div_ofReal hn
  · rw [inv_im]
    exact IsRulerCompassConstructible.div_ofReal (by simpa using hz.ofReal_im.neg) hn

/-- The mean proportional: `x * I` is on the circle with diameter from `-1` to `x ^ 2`. -/
private theorem of_sq_ofReal (h : IsRulerCompassConstructible ((x ^ 2 : ℝ) : ℂ)) :
    IsRulerCompassConstructible x := by
  have hone : IsRulerCompassConstructible ((1 : ℝ) : ℂ) := by simpa using one
  have hc := (h.sub_ofReal hone).div_ofReal two
  have hr := (h.add_ofReal hone).div_ofReal two
  have hpos : 0 < (x ^ 2 + 1) / 2 := by positivity
  refine of_mul_I (lineCircle zero I hc hr zero I_ne_zero.symm (by exact_mod_cast hpos.ne') ?_ ?_)
  · simpa using add_mul_mem_line 0 Complex.I x
  · rw [mem_sphere_iff_norm, dist_zero_right, norm_real, Real.norm_of_nonneg hpos.le,
      ← sq_eq_sq₀ (norm_nonneg _) hpos.le, Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
    ring

private theorem of_sq (h : IsRulerCompassConstructible (z ^ 2)) :
    IsRulerCompassConstructible z := by
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, mul_re]
  have hn : IsRulerCompassConstructible ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    refine of_sq_ofReal ?_
    have h' := h.mul h.map_conj
    rwa [mul_conj, map_pow, normSq_apply, ← sq, ← sq] at h'
  have hd := hre ▸ h.ofReal_re
  refine of_re_im (of_sq_ofReal ?_) (of_sq_ofReal ?_)
  · convert (hn.add_ofReal hd).div_ofReal two using 2
    ring
  · convert (hn.sub_ofReal hd).div_ofReal two using 2
    ring

end IsRulerCompassConstructible

/-- **Ruler-and-compass constructibility is membership in `constructibleField`**: the points that
can be constructed with ruler and compass from `0` and `1` are the elements of the smallest subfield
of `ℂ` that contains a square root of each of its elements. -/
theorem isRulerCompassConstructible_iff {z : ℂ} :
    IsRulerCompassConstructible z ↔ z ∈ constructibleField := by
  refine ⟨IsRulerCompassConstructible.mem_constructibleField, fun hz ↦ ?_⟩
  let K : Subfield ℂ :=
    { carrier := {w | IsRulerCompassConstructible w}
      zero_mem' := .zero
      one_mem' := .one
      add_mem' := .add
      neg_mem' := .neg
      mul_mem' := .mul
      inv_mem' := fun _ ↦ .inv }
  exact constructibleField_le (K := K) (fun _ ↦ .of_sq) hz

end TauCeti
