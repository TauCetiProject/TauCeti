/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Multilinear interpolation of lattice functions

For a mesh `h` and a point `x` of `EuclideanSpace ℝ (Fin n)`, let `jᵢ = ⌊xᵢ/h⌋`
(`interpIndex h x`) and `θᵢ = xᵢ/h − jᵢ ∈ [0, 1)` (`interpFrac h x`). The multilinear (`Q₁`)
interpolant of a lattice function `v : (Fin n → ℤ) → E` is

    interp h v x = Σ_{s ⊆ Fin n} (Π_{i ∈ s} θᵢ · Π_{i ∉ s} (1 − θᵢ)) • v(j + 1_s),

where `1_s` is the indicator of `s` (`interpWeight θ s` is the coefficient). The weights are
nonnegative and sum to `1` (`sum_interpWeight`), so:

* `interp h v` interpolates `v` at the grid points `x_j = h j` (`interp_toLp_mul`);
* at mesh `0` it is the constant `v 0` (`interp_zero_mesh`), and reflecting both the mesh and the
  point does not change it (`interp_neg_mesh_neg`);
* it is linear in `v` (`interpLinearMap`);
* it is a convex combination of values of `v`, so `‖interp h v x‖ ≤ L` when `‖v j‖ ≤ L` for all
  `j` (`norm_interp_le`);
* it is equivariant under the lattice translations: `interp h (τ_d v) x = interp h v (x + h d)`
  for every lattice direction `d` (`interp_translate`, and `interp_shift` for states), hence
  `(interp h v (x + h d) − interp h v x)/h = interp h (D₊_d v) x` (`interp_fwdQuotFun`, and
  `interp_fwdQuot` for states); summing, the increment over `q` cells in the direction `eᵢ` is
  `h ∑_{l < q} interp h (D₊ᵢ v) (x + l h eᵢ)` (`interp_add_natCast_mul_smul_single_sub`);
* if `v` vanishes outside the box `|jᵢ| ≤ J`, then `interp h v` vanishes outside the box
  `|xᵢ| ≤ h (J + 1)` (`interp_eq_zero_of_lt_abs`).

A finitely supported `State n N` is interpolated through its coercion to a function.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Weights -/

/-- The indicator multi-index `1_s` of a set of coordinates, as a lattice vector. -/
def latticeIndicator (s : Finset (Fin n)) : Fin n → ℤ := fun i ↦ if i ∈ s then 1 else 0

/-- The coordinates of the indicator multi-index. -/
@[simp] theorem latticeIndicator_apply (s : Finset (Fin n)) (i : Fin n) :
    latticeIndicator s i = if i ∈ s then 1 else 0 := by
  rw [latticeIndicator]

/-- Each coordinate of the indicator multi-index is zero or one. -/
theorem latticeIndicator_apply_eq_zero_or_eq_one (s : Finset (Fin n)) (i : Fin n) :
    latticeIndicator s i = 0 ∨ latticeIndicator s i = 1 := by
  rw [latticeIndicator_apply]
  split_ifs <;> simp

/-- Distinct sets of coordinates have distinct indicator multi-indices. -/
theorem latticeIndicator_injective : Function.Injective (latticeIndicator (n := n)) := by
  intro s t hst
  ext i
  have := congrFun hst i
  simp only [latticeIndicator_apply] at this
  split_ifs at this <;> simp_all

/-- The indicator of the empty set of coordinates is zero. -/
@[simp] theorem latticeIndicator_empty : latticeIndicator (∅ : Finset (Fin n)) = 0 := by
  funext i
  simp [latticeIndicator]

/-- The multilinear interpolation weight `Π_{i ∈ s} θᵢ · Π_{i ∉ s} (1 − θᵢ)` of the vertex
`j + 1_s` of a lattice cell. -/
noncomputable def interpWeight (θ : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  (∏ i ∈ s, θ i) * ∏ i ∈ sᶜ, (1 - θ i)

/-- The defining formula of the interpolation weight. -/
theorem interpWeight_def (θ : Fin n → ℝ) (s : Finset (Fin n)) :
    interpWeight θ s = (∏ i ∈ s, θ i) * ∏ i ∈ sᶜ, (1 - θ i) := by
  rw [interpWeight]

/-- The interpolation weights sum to one. -/
theorem sum_interpWeight (θ : Fin n → ℝ) : ∑ s, interpWeight θ s = 1 := by
  have h := Finset.prod_add θ (fun i ↦ 1 - θ i) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [interpWeight, Finset.compl_eq_univ_sdiff]

/-- The interpolation weights are nonnegative when every `θᵢ` lies in `[0, 1]`. -/
theorem interpWeight_nonneg {θ : Fin n → ℝ} (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1)
    (s : Finset (Fin n)) : 0 ≤ interpWeight θ s :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ h0 i)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (h1 i))

/-- At the lower corner of a cell, `θ = 0`, only the vertex `j` itself has nonzero weight. -/
theorem interpWeight_zero (s : Finset (Fin n)) :
    interpWeight 0 s = if s = ∅ then 1 else 0 := by
  classical
  rw [interpWeight]
  split_ifs with hs
  · simp [hs]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hs
    rw [Finset.prod_eq_zero hi (by simp), zero_mul]

/-! ### Lattice cells -/

/-- The lower corner `jᵢ = ⌊xᵢ/h⌋` of the lattice cell containing `x/h`. -/
noncomputable def interpIndex (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i ↦ ⌊x i / h⌋

/-- The position `θᵢ = xᵢ/h − ⌊xᵢ/h⌋ ∈ [0, 1)` of `x/h` in its lattice cell. -/
noncomputable def interpFrac (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ Int.fract (x i / h)

/-- The coordinates of the lower corner of the cell. -/
@[simp] theorem interpIndex_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    interpIndex h x i = ⌊x i / h⌋ := by
  rw [interpIndex]

/-- The coordinates of the position in the cell. -/
@[simp] theorem interpFrac_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    interpFrac h x i = Int.fract (x i / h) := by
  rw [interpFrac]

/-- The lower corner of the cell plus the position in the cell is `xᵢ/h`. -/
theorem interpIndex_add_interpFrac (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (interpIndex h x i : ℝ) + interpFrac h x i = x i / h := by
  rw [interpIndex_apply, interpFrac_apply, Int.floor_add_fract]

/-- The position in the cell is nonnegative. -/
theorem interpFrac_nonneg (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ interpFrac h x i :=
  Int.fract_nonneg _

/-- The position in the cell is less than one. -/
theorem interpFrac_lt_one (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    interpFrac h x i < 1 :=
  Int.fract_lt_one _

/-- The interpolation weights at the position of a point in its cell are nonnegative. -/
theorem interpWeight_interpFrac_nonneg (h : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s : Finset (Fin n)) : 0 ≤ interpWeight (interpFrac h x) s :=
  interpWeight_nonneg (interpFrac_nonneg h x) (fun i ↦ (interpFrac_lt_one h x i).le) s

/-- At the grid point `h j`, the lower corner of the cell is the lattice index `j`. -/
theorem interpIndex_toLp_mul {h : ℝ} (hh : h ≠ 0) (j : Fin n → ℤ) :
    interpIndex h (WithLp.toLp 2 fun i ↦ h * j i) = j := by
  funext i
  simp [mul_div_cancel_left₀ _ hh]

/-- The grid point `h j` is the lower corner of its cell. -/
theorem interpFrac_toLp_mul (h : ℝ) (j : Fin n → ℤ) :
    interpFrac h (WithLp.toLp 2 fun i ↦ h * j i) = 0 := by
  funext i
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · simp [mul_div_cancel_left₀ _ hh]

/-- Translating `x` by the grid point `h d` moves its lattice cell by `d`. -/
theorem interpIndex_add_toLp_mul {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℤ) :
    interpIndex h (x + WithLp.toLp 2 fun i ↦ h * d i) = interpIndex h x + d := by
  funext l
  simp [add_div, mul_div_cancel_left₀ _ hh]

/-- Translating `x` by the grid point `h d` keeps its position in the lattice cell. -/
theorem interpFrac_add_toLp_mul (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (d : Fin n → ℤ) :
    interpFrac h (x + WithLp.toLp 2 fun i ↦ h * d i) = interpFrac h x := by
  funext l
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · simp [add_div, mul_div_cancel_left₀ _ hh]

/-! ### The interpolant -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The multilinear (`Q₁`) interpolant of a lattice function `v` at mesh `h`:
`interp h v x = Σ_{s ⊆ Fin n} (Π_{i ∈ s} θᵢ Π_{i ∉ s} (1 − θᵢ)) • v (j + 1_s)` with
`j = interpIndex h x` and `θ = interpFrac h x`. -/
noncomputable def interp (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∑ s, interpWeight (interpFrac h x) s • v (interpIndex h x + latticeIndicator s)

/-- The defining formula of the interpolant. -/
theorem interp_def (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h v x =
      ∑ s, interpWeight (interpFrac h x) s • v (interpIndex h x + latticeIndicator s) := by
  rw [interp]

/-- In one dimension the interpolant is `(1 − θ) v(j) + θ v(j + 1)`. -/
theorem interp_fin_one (h : ℝ)
    (v : (Fin 1 → ℤ) → E) (x : EuclideanSpace ℝ (Fin 1)) :
    interp h v x = (1 - interpFrac h x 0) • v (interpIndex h x) +
      interpFrac h x 0 • v (interpIndex h x + 1) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hc : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  have hone : latticeIndicator ({0} : Finset (Fin 1)) = 1 := by
    funext i
    simp [Subsingleton.elim i 0]
  simp [interp_def, huniv, interpWeight_def, hc, hone]

/-- At a point in the lower corner of its cell, the interpolant is the value of `v` at that
corner. -/
theorem interp_eq_of_interpFrac_eq_zero {h : ℝ} (v : (Fin n → ℤ) → E)
    {x : EuclideanSpace ℝ (Fin n)} (hx : interpFrac h x = 0) :
    interp h v x = v (interpIndex h x) := by
  rw [interp_def, hx, Finset.sum_eq_single ∅ (fun s _ hs ↦ by simp [interpWeight_zero, hs])
    (by simp)]
  simp [interpWeight_zero]

/-- The interpolant takes the value `v j` at the grid point `h j`. -/
@[simp] theorem interp_toLp_mul {h : ℝ} (hh : h ≠ 0) (v : (Fin n → ℤ) → E) (j : Fin n → ℤ) :
    interp h v (WithLp.toLp 2 fun i ↦ h * j i) = v j := by
  rw [interp_eq_of_interpFrac_eq_zero v (interpFrac_toLp_mul h j), interpIndex_toLp_mul hh]

/-- At mesh `0` every point lies in the cell of the origin with position `0`, so the
interpolant is the constant `v 0`. -/
@[simp] theorem interp_zero_mesh (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp 0 v x = v 0 := by
  have hidx : interpIndex 0 x = 0 := funext fun i ↦ by simp
  rw [interp_eq_of_interpFrac_eq_zero v (funext fun i ↦ by simp), hidx]

/-- Reflecting both the mesh and the point does not change the interpolant:
`interp (−h) v (−x) = interp h v x`, since `(−xᵢ)/(−h) = xᵢ/h`. -/
theorem interp_neg_mesh_neg (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp (-h) v (-x) = interp h v x := by
  have hidx : interpIndex (-h) (-x) = interpIndex h x := funext fun i ↦ by simp [neg_div_neg_eq]
  have hfrac : interpFrac (-h) (-x) = interpFrac h x := funext fun i ↦ by simp [neg_div_neg_eq]
  rw [interp_def, interp_def, hidx, hfrac]

/-- The interpolant is additive in the lattice function. -/
@[simp] theorem interp_add (h : ℝ) (v w : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (v + w) x = interp h v x + interp h w x := by
  simp only [interp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The interpolant is homogeneous in the lattice function. -/
@[simp] theorem interp_smul (h c : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (c • v) x = c • interp h v x := by
  simp only [interp_def, Pi.smul_apply, Finset.smul_sum, smul_comm c]

variable (E) in
/-- Multilinear interpolation at mesh `h` as a linear map from lattice functions to functions. -/
noncomputable def interpLinearMap (h : ℝ) :
    ((Fin n → ℤ) → E) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) → E where
  toFun := interp h
  map_add' v w := funext (interp_add h v w)
  map_smul' c v := funext (interp_smul h c v)

/-- Applying `interpLinearMap` is interpolating. -/
@[simp] theorem interpLinearMap_apply (h : ℝ) (v : (Fin n → ℤ) → E) :
    interpLinearMap E h v = interp h v := by
  rw [interpLinearMap, LinearMap.coe_mk, AddHom.coe_mk]

/-- The interpolant of the zero function is zero. -/
@[simp] theorem interp_zero (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (0 : (Fin n → ℤ) → E) x = 0 := by
  rw [← interpLinearMap_apply, map_zero, Pi.zero_apply]

/-- The interpolant commutes with negation of the lattice function. -/
@[simp] theorem interp_neg (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (-v) x = -interp h v x := by
  rw [← interpLinearMap_apply, map_neg, interpLinearMap_apply, Pi.neg_apply]

/-- The interpolant commutes with subtraction of lattice functions. -/
@[simp] theorem interp_sub (h : ℝ) (v w : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (v - w) x = interp h v x - interp h w x := by
  rw [← interpLinearMap_apply, map_sub, Pi.sub_apply, interpLinearMap_apply,
    interpLinearMap_apply]

/-- A linear map commutes with the interpolant. -/
@[simp] theorem map_interp {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (L : E →ₗ[ℝ] E') (h : ℝ)
    (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    L (interp h v x) = interp h (fun j ↦ L (v j)) x := by
  simp only [interp_def, map_sum, map_smul]

/-! ### Translations and difference quotients -/

/-- Interpolation is equivariant under the lattice translations:
`interp h (τ_d v) x = interp h v (x + h d)`. -/
theorem interp_translate {h : ℝ} (hh : h ≠ 0) (d : Fin n → ℤ) (v : (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    interp h (translate d v) x = interp h v (x + WithLp.toLp 2 fun i ↦ h * d i) := by
  rw [interp_def, interp_def, interpIndex_add_toLp_mul hh, interpFrac_add_toLp_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [translate_apply, add_right_comm]

/-! ### Supports -/

/-- If `v` vanishes outside the box `|jᵢ| ≤ J`, then its interpolant vanishes at every `x` with
some `|xᵢ| > h (J + 1)`. -/
theorem interp_eq_zero_of_lt_abs {h : ℝ} (hh : 0 < h) {v : (Fin n → ℤ) → E} {J : ℤ}
    (hv : ∀ j ∈ Function.support v, ∀ i, |j i| ≤ J) {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hx : h * (J + 1) < |x i|) : interp h v x = 0 := by
  rw [interp_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Function.notMem_support.1 fun hj ↦ (hv _ hj i).not_gt ?_, smul_zero]
  have hfl := Int.floor_le (x i / h)
  have hlt := Int.lt_floor_add_one (x i / h)
  have hxi : J + 1 < |x i / h| := by
    rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh, mul_comm]
    exact_mod_cast hx
  have hind := latticeIndicator_apply_eq_zero_or_eq_one s i
  simp only [Pi.add_apply, interpIndex]
  rcases lt_abs.1 hxi with hpos | hneg
  · have : J + 1 < ⌊x i / h⌋ + 1 := by exact_mod_cast hpos.trans hlt
    rw [lt_abs]
    left
    rcases hind with h0 | h1 <;> omega
  · have : ⌊x i / h⌋ + 1 < -J := by
      have : (⌊x i / h⌋ : ℝ) + 1 < -J := by linarith
      exact_mod_cast this
    rw [lt_abs]
    right
    rcases hind with h0 | h1 <;> omega

end Module

/-- The interpolant is a convex combination of values of the lattice function, so it is bounded
by any bound on the function. -/
theorem norm_interp_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ)
    {v : (Fin n → ℤ) → E} {L : ℝ} (hv : ∀ j, ‖v j‖ ≤ L) (x : EuclideanSpace ℝ (Fin n)) :
    ‖interp h v x‖ ≤ L := by
  have h0 := interpWeight_interpFrac_nonneg h x
  rw [interp_def]
  calc ‖∑ s, interpWeight (interpFrac h x) s • v (interpIndex h x + latticeIndicator s)‖
      ≤ ∑ s, interpWeight (interpFrac h x) s * L := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (h0 s)]
        exact mul_le_mul_of_nonneg_left (hv _) (h0 s)
    _ = L := by rw [← Finset.sum_mul, sum_interpWeight, one_mul]

/-- The interpolant of a forward difference quotient is the difference quotient of the
interpolant: `interp h (D₊_d w) x = (interp h w (x + h d) − interp h w x)/h`. -/
theorem interp_fwdQuotFun {E : Type*} [AddCommGroup E] [Module ℝ E] (h : ℝ) (d : Fin n → ℤ)
    (w : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (fwdQuotFun h d w) x =
      h⁻¹ • (interp h w (x + WithLp.toLp 2 fun i ↦ h * d i) - interp h w x) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [fwdQuotFun_eq_translate]
  · rw [fwdQuotFun_eq_translate, interp_smul, interp_sub, interp_translate hh]

/-- **Shift identity.** The increment of the interpolant over `q` cells in the direction `eᵢ` is
`h` times the sum of the interpolants of `D₊ᵢ v` over these cells. -/
theorem interp_add_natCast_mul_smul_single_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : (Fin n → ℤ) → E) (i : Fin n) (q : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    interp h v (x + (q * h) • EuclideanSpace.single i 1) - interp h v x =
      h • ∑ l ∈ Finset.range q,
        interp h (fwdQuotFun h (Pi.single i 1) v) (x + (l * h) • EuclideanSpace.single i 1) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have he (y : EuclideanSpace ℝ (Fin n)) :
      y + WithLp.toLp 2 (fun j ↦ h * ((Pi.single i 1 : Fin n → ℤ) j : ℝ)) =
        y + h • EuclideanSpace.single i 1 := by
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hstep (l : ℕ) : x + (l * h) • EuclideanSpace.single i 1 + h • EuclideanSpace.single i 1 =
      x + ((l + 1 : ℕ) * h) • EuclideanSpace.single i 1 := by
    rw [add_assoc, ← add_smul]
    push_cast
    ring_nf
  simp only [interp_fwdQuotFun, he, hstep, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hh,
    one_smul]
  rw [Finset.sum_range_sub (fun l : ℕ ↦ interp h v (x + (l * h) • EuclideanSpace.single i 1)) q]
  simp

/-- Interpolation of states is equivariant under the lattice shifts:
`interp h (τ_d v) x = interp h v (x + h d)`. -/
theorem interp_shift {h : ℝ} (hh : h ≠ 0) (d : Fin n → ℤ) (v : State n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    interp h (shift d v) x = interp h v (x + WithLp.toLp 2 fun i ↦ h * d i) := by
  rw [coe_shift, interp_translate hh]

/-- The interpolant of the forward difference quotient of a state is the difference quotient of
the interpolant. -/
theorem interp_fwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (fwdQuot h d v) x =
      h⁻¹ • (interp h v (x + WithLp.toLp 2 fun i ↦ h * d i) - interp h v x) := by
  rw [coe_fwdQuot, interp_fwdQuotFun]

end TauCeti.SymmetricHyperbolic.LatticeGrid
