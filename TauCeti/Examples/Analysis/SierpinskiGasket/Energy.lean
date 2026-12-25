/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy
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
  attained by `minimiser`, the quadratic interpolant of the values `1, 0, 0` at the corners and
  `1/5, 2/5, 2/5` at `q₀, q₁, q₂` (the `(2/5, 2/5, 1/5)` rule), and `E₁ = 2` exactly when `g` takes
  these values at the midpoints (`energy_one_eq_two_iff`). The renormalisation factor is forced:
  `c` times the least value equals `E₀ = 2` only for `c = 5/3`
  (`isLeast_mul_sum_energy_zero_comp_cellMap_iff`).
* *Linear interpolation is the wrong rule.* The barycentric coordinate `bary 0` has corner values
  `(1, 0, 0)` and takes the values `1/2, 1/2, 0` at `q₂, q₁, q₀`, the average of the two ends of
  each side. Being affine, it has `E₁ = (5/4) · 2 = 5/2 > 2` (`energy_bary_zero`).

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

/-- An affine function takes at a midpoint the average of its values at the two ends. -/
private theorem apply_midpoint (f : Plane →ᵃ[ℝ] ℝ) (x y : Plane) :
    f (midpoint ℝ x y) = (f x + f y) / 2 := by
  rw [AffineMap.map_midpoint, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  ring

/-- The level-`1` energy is `5/3` times the sum of the level-`0` energies on the three cells of
level `1`. -/
private theorem energy_one (g : Plane → ℝ) :
    energy 1 g = 5 / 3 * ∑ i, energy 0 (g ∘ cellMap i) := by
  have h := sum_edges_succ 0
    (Sym2.lift ⟨fun x y ↦ (g x - g y) ^ 2, fun _ _ ↦ by ring⟩)
  simp only [zero_add] at h
  simp only [energy_eq_sum_edges, h, pow_one, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => simp

/-! ### Affine functions -/

/-- **The level energies of an affine function.** For an affine function `f` of the plane,
`E_m(f) = (5/4)^m E₀(f)`. -/
theorem energy_affineMap (f : Plane →ᵃ[ℝ] ℝ) (m : ℕ) :
    energy m f = (5 / 4) ^ m * energy 0 f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key (i : Fin 3) (e : Sym2 Plane) :
        Sym2.lift ⟨fun x y ↦ (f x - f y) ^ 2, fun _ _ ↦ by ring⟩ (e.map (cellMap i)) =
          Sym2.lift ⟨fun x y ↦ (f x - f y) ^ 2, fun _ _ ↦ by ring⟩ e / 4 := by
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.lift_mk, cellMap_apply, apply_midpoint]
        ring
    rw [energy_eq_sum_edges, sum_edges_succ]
    simp only [key, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (5 / 4 : ℝ) ^ (m + 1) * energy 0 f = 5 / 4 * ((5 / 4) ^ m * energy 0 f) by ring,
      ← ih, energy_eq_sum_edges]
    push_cast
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

/-- The barycentric coordinates with respect to the corners, as affine functions of the plane:
`bary 1 x = x₀ - x₁/√3`, `bary 2 x = 2 x₁/√3` and `bary 0 = 1 - bary 1 - bary 2`. -/
def bary : Fin 3 → Plane →ᵃ[ℝ] ℝ :=
  let b₁ : Plane →ᵃ[ℝ] ℝ := LinearMap.toAffineMap
    (EuclideanSpace.projₗ 0 - (Real.sqrt 3)⁻¹ • EuclideanSpace.projₗ 1 : Plane →ₗ[ℝ] ℝ)
  let b₂ : Plane →ᵃ[ℝ] ℝ := LinearMap.toAffineMap
    ((2 / Real.sqrt 3) • EuclideanSpace.projₗ 1 : Plane →ₗ[ℝ] ℝ)
  ![AffineMap.const ℝ Plane 1 - b₁ - b₂, b₁, b₂]

/-- The barycentric coordinate `bary i` is `1` at the corner `pᵢ` and `0` at the other two. -/
theorem bary_corner (i j : Fin 3) : bary i (corner j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bary] <;> field_simp <;> norm_num

/-- The quadratic interpolant of the values `1, 0, 0` at the corners `p₀, p₁, p₂` and
`1/5, 2/5, 2/5` at the side midpoints `q₀, q₁, q₂`, written in the barycentric coordinates
`λᵢ = bary i` as `λ₀ (2 λ₀ - 1) + (8/5) λ₀ λ₁ + (8/5) λ₀ λ₂ + (4/5) λ₁ λ₂`. -/
def minimiser (x : Plane) : ℝ :=
  bary 0 x * (2 * bary 0 x - 1) + 8 / 5 * bary 0 x * bary 1 x + 8 / 5 * bary 0 x * bary 2 x +
    4 / 5 * bary 1 x * bary 2 x

/-- The corner values of `minimiser` are `(1, 0, 0)`. -/
theorem minimiser_corner (j : Fin 3) : minimiser (corner j) = if j = 0 then 1 else 0 := by
  fin_cases j <;> norm_num [minimiser, bary_corner, -corner_zero, -corner_one, -corner_two]

/-- `minimiser` follows the `(2/5, 2/5, 1/5)` rule at the three side midpoints. -/
theorem minimiser_midpoint (i : Fin 3) :
    minimiser (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      2 / 5 * (minimiser (corner (i + 1)) + minimiser (corner (i + 2))) +
        1 / 5 * minimiser (corner i) := by
  fin_cases i <;>
    simp only [minimiser, apply_midpoint, bary_corner] <;> norm_num

/-- The unrenormalised level-`1` energy of `minimiser` is `6/5`. -/
theorem sum_energy_zero_comp_cellMap_minimiser :
    ∑ i, energy 0 (minimiser ∘ cellMap i) = 6 / 5 := by
  rw [(sum_energy_zero_comp_cellMap_eq_iff minimiser).2 minimiser_midpoint,
    energy_zero_eq_two (minimiser_corner 0) (minimiser_corner 1) (minimiser_corner 2)]
  norm_num

/-- **The unrenormalised level-`1` minimum.** Among the functions with corner values
`(1, 0, 0)`, the least value of `∑ᵢ E₀(g ∘ Fᵢ)` is `6/5 = (3/5) E₀`. -/
theorem isLeast_sum_energy_zero_comp_cellMap :
    IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧ g (corner 2) = 0 ∧
      ∑ i, energy 0 (g ∘ cellMap i) = s} (6 / 5) := by
  refine ⟨⟨minimiser, minimiser_corner 0, minimiser_corner 1, minimiser_corner 2,
    sum_energy_zero_comp_cellMap_minimiser⟩, ?_⟩
  rintro s ⟨g, h₀, h₁, h₂, rfl⟩
  have h := mul_energy_zero_le_sum_energy_zero_comp_cellMap g
  rw [energy_zero_eq_two h₀ h₁ h₂] at h
  linarith

/-- **The renormalisation factor is forced.** For `c ≥ 0`, the least value of
`c ∑ᵢ E₀(g ∘ Fᵢ)` over the functions with corner values `(1, 0, 0)` equals their level-`0` energy
`2` exactly when `c = 5/3`. -/
theorem isLeast_mul_sum_energy_zero_comp_cellMap_iff {c : ℝ} (hc : 0 ≤ c) :
    IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧ g (corner 2) = 0 ∧
      c * ∑ i, energy 0 (g ∘ cellMap i) = s} 2 ↔ c = 5 / 3 := by
  have hl : IsLeast {s | ∃ g : Plane → ℝ, g (corner 0) = 1 ∧ g (corner 1) = 0 ∧
      g (corner 2) = 0 ∧ c * ∑ i, energy 0 (g ∘ cellMap i) = s} (c * (6 / 5)) := by
    obtain ⟨⟨g, h₀, h₁, h₂, hg⟩, hlb⟩ := isLeast_sum_energy_zero_comp_cellMap
    refine ⟨⟨g, h₀, h₁, h₂, by rw [hg]⟩, ?_⟩
    rintro s ⟨g', h₀', h₁', h₂', rfl⟩
    exact mul_le_mul_of_nonneg_left (hlb ⟨g', h₀', h₁', h₂', rfl⟩) hc
  constructor
  · intro h
    have := h.unique hl
    linarith
  · rintro rfl
    convert hl using 1
    norm_num

/-- The level-`1` energy of `minimiser` is `2`, its level-`0` energy. -/
theorem energy_one_minimiser : energy 1 minimiser = 2 := by
  rw [energy_one, sum_energy_zero_comp_cellMap_minimiser]
  norm_num

/-- **The level-`1` minimiser is unique on `V₁`.** A function with corner values `(1, 0, 0)` has
`E₁ = 2` exactly when it takes the values `1/5, 2/5, 2/5` at the side midpoints `q₀, q₁, q₂`. -/
theorem energy_one_eq_two_iff {g : Plane → ℝ} (h₀ : g (corner 0) = 1) (h₁ : g (corner 1) = 0)
    (h₂ : g (corner 2) = 0) :
    energy 1 g = 2 ↔ g (midpoint ℝ (corner 1) (corner 2)) = 1 / 5 ∧
      g (midpoint ℝ (corner 2) (corner 0)) = 2 / 5 ∧
      g (midpoint ℝ (corner 0) (corner 1)) = 2 / 5 := by
  have hE : energy 1 g = 2 ↔ ∑ i, energy 0 (g ∘ cellMap i) = 3 / 5 * energy 0 g := by
    rw [energy_one, energy_zero_eq_two h₀ h₁ h₂]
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

/-- **Linear interpolation has too much energy.** The barycentric coordinate `bary 0`, the affine
function with corner values `(1, 0, 0)`, has `E_m = 2 (5/4)^m`; at level `1` this is `5/2`, more
than the least value `2` of `energy_one_eq_two_iff`. -/
theorem energy_bary_zero (m : ℕ) : energy m (bary 0) = 2 * (5 / 4) ^ m := by
  rw [energy_affineMap, energy_zero_eq_two, mul_comm] <;>
    simp [bary_corner, -corner_zero, -corner_one, -corner_two]

/-- The barycentric coordinate `bary 0` takes at each side midpoint the average of its values at
the two ends: `1/2, 1/2, 0` at `q₂, q₁, q₀`. -/
theorem bary_zero_midpoint :
    bary 0 (midpoint ℝ (corner 0) (corner 1)) = 1 / 2 ∧
      bary 0 (midpoint ℝ (corner 2) (corner 0)) = 1 / 2 ∧
      bary 0 (midpoint ℝ (corner 1) (corner 2)) = 0 := by
  simp only [apply_midpoint, bary_corner]
  norm_num

end TauCeti.Examples.SierpinskiGasketEnergy
