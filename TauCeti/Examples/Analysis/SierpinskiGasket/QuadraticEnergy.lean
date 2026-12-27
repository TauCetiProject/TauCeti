/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Barycentric
public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.SierpinskiGasket.Renormalisation

/-!
# The level energies of quadratic functions on the Sierpiński gasket

Let `a`, `b` be the barycentric coordinates of a point of the plane at the corners `p₁`, `p₂` of
the Sierpiński gasket, so that the point is `a p₁ + b p₂`. Up to a constant, which does not change
the energies, a quadratic function of the plane is
`f = r a^2 + s a b + t b^2 + u a + v b`.

Its restriction to a cell of level `1` is again of this form up to a constant, with coefficients
that are linear in those of `f`. So the renormalised level energies
`E_m(f) = (5/3)^m ∑ (f(x) - f(y))^2` satisfy a linear recursion on the quadratic forms in
`(r, s, t, u, v)`, which is solved here:
`E_m(f) = A (5/4)^m + C (5/8)^m + B (5/16)^m` with explicit quadratic forms `A`, `B`, `C`
(`energy_quadratic`). The form `A` is positive definite, so a quadratic function whose
coefficients do not all vanish has infinite energy (`tendsto_energy_quadratic`,
`energyLimit_quadratic`). This contains the case of the affine functions, `r = s = t = 0`.

For `f = a^2 - 3 b + 5 a b` the formula is
`E_m(f) = (248/9) (5/4)^m + (2/3) (5/8)^m - (20/9) (5/16)^m` (`energy_example`). The first values
are `26, 205/6, 8275/192, 165625/3072, 3310625/49152, 22059375/262144` (`energy_example_values`),
and the sequence is strictly increasing (`strictMono_energy_example`), as it must be at least
weakly by Kigami's Corollary 6.14.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (3)–(5).
-/

public section

open Filter Topology

namespace TauCeti.Examples.SierpinskiGasketQuadraticEnergy

open TauCeti SierpinskiGasket

/-- The quadratic function `r a^2 + s a b + t b^2 + u a + v b` of the plane, where `a` and `b` are
the barycentric coordinates at the corners `p₁` and `p₂`. -/
noncomputable def quadratic (r s t u v : ℝ) (x : Plane) : ℝ :=
  r * cornerBasis.coord 1 x ^ 2 + s * (cornerBasis.coord 1 x * cornerBasis.coord 2 x) +
    t * cornerBasis.coord 2 x ^ 2 + u * cornerBasis.coord 1 x + v * cornerBasis.coord 2 x

/-- The value of `quadratic r s t u v` at a point, in barycentric coordinates. -/
theorem quadratic_apply (r s t u v : ℝ) (x : Plane) :
    quadratic r s t u v x =
      r * cornerBasis.coord 1 x ^ 2 + s * (cornerBasis.coord 1 x * cornerBasis.coord 2 x) +
        t * cornerBasis.coord 2 x ^ 2 + u * cornerBasis.coord 1 x + v * cornerBasis.coord 2 x :=
  (rfl)

/-- The restriction of a quadratic function to the cell `i` of level `1` is quadratic up to a
constant. Here `α` and `β` are the barycentric coordinates of the corner `pᵢ`. -/
private theorem energy_quadratic_comp_cellMap (r s t u v : ℝ) (m : ℕ) (i : Fin 3) {α β : ℝ}
    (hα : cornerBasis.coord 1 (corner i) = α) (hβ : cornerBasis.coord 2 (corner i) = β) :
    energy m (quadratic r s t u v ∘ cellMap i) =
      energy m (quadratic (r / 4) (s / 4) (t / 4) ((2 * r * α + s * β) / 4 + u / 2)
        ((2 * t * β + s * α) / 4 + v / 2)) := by
  refine (congrArg (energy m) (funext fun x ↦ ?_)).trans (energy_add_const m _
    ((r * α ^ 2 + s * (α * β) + t * β ^ 2) / 4 + (u * α + v * β) / 2))
  simp only [Function.comp_apply, quadratic_apply, cellMap_apply, AffineMap.map_midpoint,
    midpoint_eq_add_div_two, hα, hβ]
  ring

/-- **The level energies of a quadratic function.** The level energies of
`r a^2 + s a b + t b^2 + u a + v b` are a combination of `(5/4)^m`, `(5/8)^m` and `(5/16)^m` whose
coefficients are quadratic forms in `(r, s, t, u, v)`. -/
theorem energy_quadratic (r s t u v : ℝ) (m : ℕ) :
    energy m (quadratic r s t u v) =
      (40 * r ^ 2 + 16 * s ^ 2 + 40 * t ^ 2 - 4 * r * s - 16 * r * t - 4 * s * t + 54 * u ^ 2 +
          54 * v ^ 2 - 54 * u * v + 72 * r * u + 18 * s * u - 36 * t * u - 36 * r * v +
          18 * s * v + 72 * t * v) / 27 * (5 / 4) ^ m +
        2 * (4 * r ^ 2 - 2 * s ^ 2 + 4 * t ^ 2 - r * s - 4 * r * t - s * t + 6 * r * u -
          3 * s * u - 3 * t * u - 3 * r * v - 3 * s * v + 6 * t * v) / 9 * (5 / 8) ^ m -
        2 * (5 * r ^ 2 + 2 * s ^ 2 + 5 * t ^ 2 - 5 * r * s + 7 * r * t - 5 * s * t) / 27 *
          (5 / 16) ^ m := by
  induction m generalizing r s t u v with
  | zero =>
    simp [energy_zero, Fin.sum_univ_three, quadratic_apply, coord_cornerBasis_corner]
    ring
  | succ m ih =>
    rw [energy_succ, Fin.sum_univ_three,
      energy_quadratic_comp_cellMap (i := 0) (α := 0) (β := 0) (hα := by simp) (hβ := by simp),
      energy_quadratic_comp_cellMap (i := 1) (α := 1) (β := 0) (hα := by simp) (hβ := by simp),
      energy_quadratic_comp_cellMap (i := 2) (α := 0) (β := 1) (hα := by simp) (hβ := by simp),
      ih, ih, ih]
    simp only [pow_succ]
    ring

/-- The coefficient of `(5/4)^m` in `energy_quadratic`, times `27`, is positive unless the
coefficients of the function all vanish. -/
private theorem leadingCoeff_pos {r s t u v : ℝ} (h : (r, s, t, u, v) ≠ 0) :
    0 < 40 * r ^ 2 + 16 * s ^ 2 + 40 * t ^ 2 - 4 * r * s - 16 * r * t - 4 * s * t + 54 * u ^ 2 +
      54 * v ^ 2 - 54 * u * v + 72 * r * u + 18 * s * u - 36 * t * u - 36 * r * v +
      18 * s * v + 72 * t * v := by
  -- The form is a sum of squares, coming from the slopes of the function along the three
  -- directions of the sides: their squared means and their variances.
  have key : 40 * r ^ 2 + 16 * s ^ 2 + 40 * t ^ 2 - 4 * r * s - 16 * r * t - 4 * s * t +
      54 * u ^ 2 + 54 * v ^ 2 - 54 * u * v + 72 * r * u + 18 * s * u - 36 * t * u - 36 * r * v +
      18 * s * v + 72 * t * v =
      3 * ((2 * r + s + 3 * u) ^ 2 + (s + 2 * t + 3 * v) ^ 2 +
        (2 * r - 2 * t + 3 * u - 3 * v) ^ 2) + 2 * (2 * r - s / 2) ^ 2 +
        2 * (2 * t - s / 2) ^ 2 + 3 * s ^ 2 + (s - 2 * r) ^ 2 + (2 * t - s) ^ 2 +
        (2 * s - 2 * r - 2 * t) ^ 2 := by ring
  rw [key]
  rcases eq_or_ne s 0 with rfl | hs
  · rcases eq_or_ne r 0 with rfl | hr
    · rcases eq_or_ne t 0 with rfl | ht
      · rcases eq_or_ne u 0 with rfl | hu
        · have hv : v ≠ 0 := by rintro rfl; exact h rfl
          linarith [pow_pos (abs_pos.2 hv) 2, sq_abs v]
        · linarith [pow_pos (abs_pos.2 hu) 2, sq_abs u, sq_nonneg v, sq_nonneg (u - v)]
      · have : 0 < (2 * t - 0) ^ 2 := by rw [sub_zero]; positivity
        positivity
    · have : 0 < (0 - 2 * r) ^ 2 := by rw [zero_sub, neg_sq]; positivity
      positivity
  · positivity

/-- **A nonconstant quadratic function has unbounded level energies.** If the coefficients do not
all vanish, the level energies of `r a^2 + s a b + t b^2 + u a + v b` tend to infinity. -/
theorem tendsto_energy_quadratic {r s t u v : ℝ} (h : (r, s, t, u, v) ≠ 0) :
    Tendsto (fun m ↦ energy m (quadratic r s t u v)) atTop atTop := by
  have hA := leadingCoeff_pos h
  have h₂ : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₄ : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₅ : Tendsto (fun m : ℕ ↦ (5 / 4 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simp only [energy_quadratic]
  generalize 40 * r ^ 2 + 16 * s ^ 2 + 40 * t ^ 2 - 4 * r * s - 16 * r * t - 4 * s * t +
    54 * u ^ 2 + 54 * v ^ 2 - 54 * u * v + 72 * r * u + 18 * s * u - 36 * t * u - 36 * r * v +
    18 * s * v + 72 * t * v = A at hA ⊢
  generalize 2 * (4 * r ^ 2 - 2 * s ^ 2 + 4 * t ^ 2 - r * s - 4 * r * t - s * t + 6 * r * u -
    3 * s * u - 3 * t * u - 3 * r * v - 3 * s * v + 6 * t * v) / 9 = C
  generalize 2 * (5 * r ^ 2 + 2 * s ^ 2 + 5 * t ^ 2 - 5 * r * s + 7 * r * t - 5 * s * t) / 27 = B
  have hlim : Tendsto (fun m : ℕ ↦ A / 27 + C * (1 / 2) ^ m - B * (1 / 4) ^ m) atTop
      (𝓝 (A / 27)) := by
    simpa using ((h₂.const_mul C).const_add (A / 27)).sub (h₄.const_mul B)
  refine (h₅.atTop_mul_pos (div_pos hA (by norm_num)) hlim).congr fun m ↦ ?_
  rw [show (5 / 8 : ℝ) = 5 / 4 * (1 / 2) by norm_num,
    show (5 / 16 : ℝ) = 5 / 4 * (1 / 4) by norm_num, mul_pow, mul_pow]
  ring

/-- **A nonconstant quadratic function has infinite energy.** The function
`r a^2 + s a b + t b^2 + u a + v b` has infinite energy unless all its coefficients vanish. -/
theorem energyLimit_quadratic {r s t u v : ℝ} (h : (r, s, t, u, v) ≠ 0) :
    energyLimit (quadratic r s t u v) = ⊤ :=
  energyLimit_eq_top_of_tendsto (tendsto_energy_quadratic h)

/-! ### The function `a^2 - 3 b + 5 a b` -/

/-- The level energies of `a^2 - 3 b + 5 a b`. -/
theorem energy_example (m : ℕ) :
    energy m (quadratic 1 5 0 0 (-3)) =
      248 / 9 * (5 / 4) ^ m + 2 / 3 * (5 / 8) ^ m - 20 / 9 * (5 / 16) ^ m := by
  rw [energy_quadratic]
  norm_num

/-- The level energies of `a^2 - 3 b + 5 a b` at the levels `0` to `5`. -/
theorem energy_example_values :
    (fun m : Fin 6 ↦ energy m (quadratic 1 5 0 0 (-3))) =
      ![26, 205 / 6, 8275 / 192, 165625 / 3072, 3310625 / 49152, 22059375 / 262144] := by
  ext m
  rw [energy_example]
  fin_cases m <;> norm_num

/-- The level energies of `a^2 - 3 b + 5 a b` are strictly increasing in the level. -/
theorem strictMono_energy_example :
    StrictMono fun m ↦ energy m (quadratic 1 5 0 0 (-3)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have h₁ : (5 / 8 : ℝ) ^ m ≤ (5 / 4) ^ m := by gcongr; norm_num
  have h₂ : (0 : ℝ) < (5 / 4) ^ m := by positivity
  have h₃ : (0 : ℝ) < (5 / 16) ^ m := by positivity
  simp only [energy_example, pow_succ]
  linarith

end TauCeti.Examples.SierpinskiGasketQuadraticEnergy
