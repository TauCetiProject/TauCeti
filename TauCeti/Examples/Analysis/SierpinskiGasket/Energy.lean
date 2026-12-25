/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition

/-!
# The level energies of the Sierpiński gasket at levels `0` and `1`, and on affine functions

Worked checks of the renormalised level energies `E_m(f) = (5/3)^m ∑ (f(x) - f(y))^2` of the
Sierpiński gasket, with corners `p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1/2, √3/2)` and side
midpoints `qᵢ = midpoint(pᵢ₊₁, pᵢ₊₂)`.

* *Affine functions.* For an affine function `f` of the plane, `f(Fᵢ x) - f(Fᵢ y)` is half of
  `f(x) - f(y)`; since the edges of level `m + 1` are the images of those of level `m` under the
  three maps `Fᵢ`, the unrenormalised sum over the edges is multiplied by `3/4` at each level, so
  `E_m(f) = (5/4)^m E₀(f)` (`energy_affineMap`). Unless `f` is constant on the corners, the level
  energies tend to infinity (`tendsto_energy_affineMap`): a nonconstant affine function has
  unbounded level energies on the gasket. For the first coordinate
  `E_m = (3/2) (5/4)^m`, that is `3/2, 15/8, 75/32, …` (`energy_coord_zero`).
* *Corner values `(1, 0, 0)`.* A function with these corner values has `E₀ = 2`
  (`energy_zero_eq_two`). Among such functions the least value of the unrenormalised level-`1`
  energy `∑ᵢ E₀(g ∘ Fᵢ)` is `6/5 = (3/5) · 2` (`isLeast_sum_energy_zero_comp_cellMap`). It is
  attained by `minimizer`, the quadratic interpolant of the values `1, 0, 0` at the corners and
  `1/5, 2/5, 2/5` at `q₀, q₁, q₂` (the `(2/5, 2/5, 1/5)` rule), and `E₁ = 2` exactly when `g` takes
  these values at the midpoints (`energy_one_eq_two_iff`). The renormalisation factor is forced:
  `c` times the least value equals `E₀ = 2` only for `c = 5/3`
  (`isLeast_mul_sum_energy_zero_comp_cellMap_iff`).
* *Linear interpolation is the wrong rule.* The corners form an affine basis `cornerBasis` of the
  plane. Its barycentric coordinate `cornerBasis.coord 0` has corner values `(1, 0, 0)` and takes
  the values `1/2, 1/2, 0` at `q₂, q₁, q₀`, the average of the two ends of each side. Being affine,
  it has `E₁ = (5/4) · 2 = 5/2 > 2` (`energy_coord_cornerBasis_zero`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (3)–(5) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketEnergy

open TauCeti SierpinskiGasket Finset Filter

/-- The level-`(m + 1)` energy is `5/3` times the sum of the level-`m` energies on the three
cells of level `1`. This local copy of the self-similar identity is to be replaced by the public
library theorem of roadmap target 2.1 once that lands. -/
private theorem energy_succ (m : ℕ) (g : Plane → ℝ) :
    energy (m + 1) g = 5 / 3 * ∑ i, energy m (g ∘ cellMap i) := by
  simp only [energy_eq_sum_edges, sum_edges_succ, mul_sum, pow_succ]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.lift_mk, Function.comp_apply]
    ring

/-! ### Affine functions -/

/-- **The level energies of an affine function.** For an affine function `f` of the plane,
`E_m(f) = (5/4)^m E₀(f)`. -/
theorem energy_affineMap (f : Plane →ᵃ[ℝ] ℝ) (m : ℕ) :
    energy m f = (5 / 4) ^ m * energy 0 f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key (i : Fin 3) : energy m (f ∘ cellMap i) = energy m f / 4 := by
      have h : f ∘ cellMap i = fun x ↦ ((1 / 2 : ℝ) • ⇑f) x + f (corner i) / 2 := by
        ext x
        simp only [Function.comp_apply, cellMap_apply, AffineMap.map_midpoint,
          midpoint_eq_add_div_two, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h, energy_add_const, energy_smul]
      ring
    rw [energy_succ, Fin.sum_univ_three, key, key, key, pow_succ, mul_comm _ (5 / 4 : ℝ),
      mul_assoc, ← ih]
    ring

/-- **A nonconstant affine function has unbounded level energies.** If the affine function `f`
is not constant on the corners, that is `E₀(f) ≠ 0`, then `E_m(f)` tends to infinity. -/
theorem tendsto_energy_affineMap (f : Plane →ᵃ[ℝ] ℝ) (hf : energy 0 f ≠ 0) :
    Tendsto (fun m ↦ energy m f) atTop atTop := by
  have h : (fun m ↦ energy m f) = fun m ↦ energy 0 f * (5 / 4) ^ m :=
    funext fun m ↦ by rw [energy_affineMap, mul_comm]
  rw [h]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop
    ((energy_nonneg 0 f).lt_of_ne' hf)

/-- **The level energies of the first coordinate.** `E_m(x ↦ x₀) = (3/2) (5/4)^m`. -/
theorem energy_coord_zero (m : ℕ) :
    energy m (fun x : Plane ↦ x 0) = 3 / 2 * (5 / 4) ^ m := by
  have h := energy_affineMap (EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap m
  have hc : ⇑(EuclideanSpace.projₗ (0 : Fin 2) : Plane →ₗ[ℝ] ℝ).toAffineMap =
      fun x : Plane ↦ x 0 := by
    ext x
    simp
  rw [hc] at h
  rw [h, energy_zero]
  simp only [Fin.sum_univ_three, corner_apply_zero]
  norm_num [mul_comm]

/-- The level energies of the first coordinate tend to infinity. -/
theorem tendsto_energy_coord_zero :
    Tendsto (fun m ↦ energy m (fun x : Plane ↦ x 0)) atTop atTop := by
  simp only [energy_coord_zero]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)

/-! ### Corner values `(1, 0, 0)` -/

/-- A function with corner values `(1, 0, 0)` has level-`0` energy `2`. -/
theorem energy_zero_eq_two {g : Plane → ℝ} (h₀ : g (corner 0) = 1) (h₁ : g (corner 1) = 0)
    (h₂ : g (corner 2) = 0) : energy 0 g = 2 := by
  rw [energy_zero, Fin.sum_univ_three]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, h₀, h₁, h₂]
  norm_num

/-- The three corners of the gasket are affinely independent. -/
theorem affineIndependent_corner : AffineIndependent ℝ corner := by
  rw [show corner = ![corner 0, corner 1, corner 2] from by ext i : 1; fin_cases i <;> rfl,
    affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := corner 0) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (corner 1) (by simp)
  obtain ⟨s, hs⟩ := hv (corner 2) (by simp)
  have h₁ := congrArg (· 0) hr
  have h₂ := congrArg (· 1) hr
  have h₃ := congrArg (· 1) hs
  simp only [corner_zero, corner_one, corner_two, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.toLp_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h₁ h₂ h₃
  rcases mul_eq_zero.1 h₂.symm with rfl | h₂
  · simp at h₁
  · simp [h₂] at h₃

/-- The corners of the gasket, as an affine basis of the plane. Its coordinates
`cornerBasis.coord i` are the barycentric coordinates with respect to the corners. -/
def cornerBasis : AffineBasis (Fin 3) ℝ Plane :=
  ⟨corner, affineIndependent_corner,
    affineIndependent_corner.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- The points of `cornerBasis` are the corners. -/
@[simp]
theorem cornerBasis_apply (i : Fin 3) : cornerBasis i = corner i := by
  rfl

/-- The barycentric coordinate `cornerBasis.coord i` is `1` at the corner `pᵢ` and `0` at the
other two. -/
@[simp]
theorem coord_cornerBasis_corner (i j : Fin 3) :
    cornerBasis.coord i (corner j) = if i = j then 1 else 0 := by
  rw [← cornerBasis_apply, AffineBasis.coord_apply]

/-- The quadratic interpolant of the values `1, 0, 0` at the corners `p₀, p₁, p₂` and
`1/5, 2/5, 2/5` at the side midpoints `q₀, q₁, q₂`, written in the barycentric coordinates
`λᵢ = cornerBasis.coord i` as `λ₀ (2 λ₀ - 1) + (8/5) λ₀ λ₁ + (8/5) λ₀ λ₂ + (4/5) λ₁ λ₂`
(`minimizer_def`). -/
def minimizer (x : Plane) : ℝ :=
  cornerBasis.coord 0 x * (2 * cornerBasis.coord 0 x - 1) +
    8 / 5 * cornerBasis.coord 0 x * cornerBasis.coord 1 x +
    8 / 5 * cornerBasis.coord 0 x * cornerBasis.coord 2 x +
    4 / 5 * cornerBasis.coord 1 x * cornerBasis.coord 2 x

/-- The formula for `minimizer` in the barycentric coordinates `λᵢ = cornerBasis.coord i`. -/
theorem minimizer_def (x : Plane) :
    minimizer x = cornerBasis.coord 0 x * (2 * cornerBasis.coord 0 x - 1) +
      8 / 5 * cornerBasis.coord 0 x * cornerBasis.coord 1 x +
      8 / 5 * cornerBasis.coord 0 x * cornerBasis.coord 2 x +
      4 / 5 * cornerBasis.coord 1 x * cornerBasis.coord 2 x := by
  rfl

/-- The corner values of `minimizer` are `(1, 0, 0)`. -/
@[simp]
theorem minimizer_corner (j : Fin 3) : minimizer (corner j) = if j = 0 then 1 else 0 := by
  fin_cases j <;> norm_num [minimizer_def, coord_cornerBasis_corner, -corner_zero, -corner_one,
    -corner_two]

/-- `minimizer` follows the `(2/5, 2/5, 1/5)` rule at the three side midpoints. -/
theorem minimizer_midpoint (i : Fin 3) :
    minimizer (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      2 / 5 * (minimizer (corner (i + 1)) + minimizer (corner (i + 2))) +
        1 / 5 * minimizer (corner i) := by
  fin_cases i <;>
    simp only [minimizer_def, AffineMap.map_midpoint, midpoint_eq_add_div_two,
      coord_cornerBasis_corner] <;> norm_num

/-- The unrenormalised level-`1` energy of `minimizer` is `6/5`. -/
theorem sum_energy_zero_comp_cellMap_minimizer :
    ∑ i, energy 0 (minimizer ∘ cellMap i) = 6 / 5 := by
  rw [(sum_energy_zero_comp_cellMap_eq_iff minimizer).2 minimizer_midpoint,
    energy_zero_eq_two (minimizer_corner 0) (minimizer_corner 1) (minimizer_corner 2)]
  norm_num

/-- **The unrenormalised level-`1` minimum.** Among the functions with corner values
`(1, 0, 0)`, the least value of `∑ᵢ E₀(g ∘ Fᵢ)` is `6/5 = (3/5) E₀`. -/
theorem isLeast_sum_energy_zero_comp_cellMap :
    IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧ g (corner 2) = 0 ∧
      ∑ i, energy 0 (g ∘ cellMap i) = s} (6 / 5) := by
  refine ⟨⟨minimizer, minimizer_corner 0, minimizer_corner 1, minimizer_corner 2,
    sum_energy_zero_comp_cellMap_minimizer⟩, ?_⟩
  rintro s ⟨g, h₀, h₁, h₂, rfl⟩
  have h := mul_energy_zero_le_sum_energy_zero_comp_cellMap g
  rw [energy_zero_eq_two h₀ h₁ h₂] at h
  linarith

/-- **The renormalisation factor is forced.** The least value of `c ∑ᵢ E₀(g ∘ Fᵢ)` over the
functions with corner values `(1, 0, 0)` equals their level-`0` energy `2` exactly when
`c = 5/3`. -/
theorem isLeast_mul_sum_energy_zero_comp_cellMap_iff {c : ℝ} :
    IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧ g (corner 2) = 0 ∧
      c * ∑ i, energy 0 (g ∘ cellMap i) = s} 2 ↔ c = 5 / 3 := by
  obtain ⟨⟨g, h₀, h₁, h₂, hg⟩, hlb⟩ := isLeast_sum_energy_zero_comp_cellMap
  have hl (hc : 0 ≤ c) : IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧
      g (corner 2) = 0 ∧ c * ∑ i, energy 0 (g ∘ cellMap i) = s} (c * (6 / 5)) := by
    refine ⟨⟨g, h₀, h₁, h₂, by rw [hg]⟩, ?_⟩
    rintro s ⟨g', h₀', h₁', h₂', rfl⟩
    exact mul_le_mul_of_nonneg_left (hlb ⟨g', h₀', h₁', h₂', rfl⟩) hc
  constructor
  · intro h
    obtain ⟨g', h₀', h₁', h₂', hg'⟩ := h.1
    have hs : 6 / 5 ≤ ∑ i, energy 0 (g' ∘ cellMap i) := hlb ⟨g', h₀', h₁', h₂', rfl⟩
    have hc : 0 ≤ c := by nlinarith
    have := h.unique (hl hc)
    linarith
  · rintro rfl
    convert hl (by norm_num) using 1
    norm_num

/-- The level-`1` energy of `minimizer` is `2`, its level-`0` energy. -/
theorem energy_one_minimizer : energy 1 minimizer = 2 := by
  rw [energy_succ, sum_energy_zero_comp_cellMap_minimizer]
  norm_num

/-- **Level-`1` energy `2` forces the rule values.** A function with corner values `(1, 0, 0)`
has `E₁ = 2` exactly when it takes the values `1/5, 2/5, 2/5` at the side midpoints
`q₀, q₁, q₂`. That `2` is the least value of `E₁` on such functions is
`isLeast_mul_sum_energy_zero_comp_cellMap_iff`. -/
theorem energy_one_eq_two_iff {g : Plane → ℝ} (h₀ : g (corner 0) = 1) (h₁ : g (corner 1) = 0)
    (h₂ : g (corner 2) = 0) :
    energy 1 g = 2 ↔ g (midpoint ℝ (corner 1) (corner 2)) = 1 / 5 ∧
      g (midpoint ℝ (corner 2) (corner 0)) = 2 / 5 ∧
      g (midpoint ℝ (corner 0) (corner 1)) = 2 / 5 := by
  have hE : energy 1 g = 2 ↔ ∑ i, energy 0 (g ∘ cellMap i) = 3 / 5 * energy 0 g := by
    rw [energy_succ, energy_zero_eq_two h₀ h₁ h₂]
    constructor <;> intro h <;> linarith
  rw [hE, sum_energy_zero_comp_cellMap_eq_iff]
  constructor
  · intro h
    have e₀ := h 0
    have e₁ := h 1
    have e₂ := h 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h₀, h₁, h₂] at e₀ e₁ e₂
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e₀, e₁, e₂⟩ i
    fin_cases i <;> simp [h₀, h₁, h₂, e₀, e₁, e₂, -corner_zero, -corner_one, -corner_two]

/-! ### Linear interpolation -/

/-- **Linear interpolation has too much energy.** The barycentric coordinate
`cornerBasis.coord 0`, the affine function with corner values `(1, 0, 0)`, has `E_m = 2 (5/4)^m`;
at level `1` this is `5/2`, more than `2`, the least value of `(5/3) ∑ᵢ E₀(g ∘ Fᵢ)` by
`isLeast_mul_sum_energy_zero_comp_cellMap_iff`. -/
theorem energy_coord_cornerBasis_zero (m : ℕ) :
    energy m (cornerBasis.coord 0) = 2 * (5 / 4) ^ m := by
  rw [energy_affineMap, energy_zero_eq_two, mul_comm] <;>
    simp [coord_cornerBasis_corner, -corner_zero, -corner_one, -corner_two]

/-- The barycentric coordinate `cornerBasis.coord 0` takes at each side midpoint the average of
its values at the two ends: `1/2, 1/2, 0` at `q₂, q₁, q₀`. -/
theorem coord_cornerBasis_zero_midpoint :
    cornerBasis.coord 0 (midpoint ℝ (corner 0) (corner 1)) = 1 / 2 ∧
      cornerBasis.coord 0 (midpoint ℝ (corner 2) (corner 0)) = 1 / 2 ∧
      cornerBasis.coord 0 (midpoint ℝ (corner 1) (corner 2)) = 0 := by
  simp only [AffineMap.map_midpoint, midpoint_eq_add_div_two, coord_cornerBasis_corner]
  norm_num

end TauCeti.Examples.SierpinskiGasketEnergy
