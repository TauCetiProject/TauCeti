/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
public import TauCeti.Analysis.Convex.LatticeInterpolation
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
  `interp_fwdQuot` for states);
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

/-- The product of hat functions at the vertex `j + 1_s` of the cell of `x` is the interpolation
weight of `s`. -/
theorem prod_hatFunction_interpIndex_add (h : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s : Finset (Fin n)) :
    ∏ i, hatFunction (x i / h - (interpIndex h x + latticeIndicator s) i) =
      interpWeight (interpFrac h x) s := by
  classical
  have hθ (i : Fin n) : x i / h - interpIndex h x i = interpFrac h x i :=
    sub_eq_of_eq_add' (interpIndex_add_interpFrac h x i).symm
  have h0 := interpFrac_nonneg h x
  have h1 := fun i ↦ (interpFrac_lt_one h x i).le
  have hfac (i : Fin n) :
      hatFunction (x i / h - (interpIndex h x + latticeIndicator s) i) =
        if i ∈ s then interpFrac h x i else 1 - interpFrac h x i := by
    simp only [Pi.add_apply, latticeIndicator_apply, Int.cast_add]
    split_ifs
    · rw [Int.cast_one, ← sub_sub, hθ, hatFunction_sub_one (h0 i) (h1 i)]
    · rw [Int.cast_zero, add_zero, hθ, hatFunction_of_mem_Icc (h0 i) (h1 i)]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_ite, interpWeight_def]
  congr 2
  · ext i
    simp
  · ext i
    simp

/-- The product of hat functions vanishes at lattice points that are not vertices of the cell of
`x`. -/
theorem prod_hatFunction_eq_zero (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) {k : Fin n → ℤ}
    (hk : ∀ s, interpIndex h x + latticeIndicator s ≠ k) :
    ∏ i, hatFunction (x i / h - k i) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ interpIndex h x i ∧ k i ≠ interpIndex h x i + 1 := by
    by_contra! hall
    refine hk {i | k i ≠ interpIndex h x i} (funext fun i ↦ ?_)
    by_cases hki : k i = interpIndex h x i
    · simp [hki]
    · simp [hall i hki]
  have hθ := interpIndex_add_interpFrac h x i
  have h0 := interpFrac_nonneg h x i
  have h1 := interpFrac_lt_one h x i
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (hatFunction_sub_intCast_eq_zero (by linarith) (by linarith) hi.1 hi.2)

/-- **Hat-function representation.** The interpolant is
`interp h v x = Σ_{k ∈ K} (Π_i φ (xᵢ/h − kᵢ)) • v k` for every finite set `K` of lattice points
containing the vertices `j + 1_s` of the cell of `x`. -/
theorem interp_eq_sum_hatFunction (h : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n))
    {K : Finset (Fin n → ℤ)} (hK : ∀ s, interpIndex h x + latticeIndicator s ∈ K) :
    interp h v x = ∑ k ∈ K, (∏ i, hatFunction (x i / h - k i)) • v k := by
  classical
  have hinj : Set.InjOn (fun s : Finset (Fin n) ↦ interpIndex h x + latticeIndicator s)
      (Finset.univ : Finset (Finset (Fin n))) :=
    ((add_right_injective _).comp latticeIndicator_injective).injOn
  rw [interp_def, ← Finset.sum_subset (s₁ := Finset.univ.image
      fun s : Finset (Fin n) ↦ interpIndex h x + latticeIndicator s),
    Finset.sum_image hinj]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [prod_hatFunction_interpIndex_add]
  · intro k hk
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk
    exact hK s
  · intro k _ hk
    rw [prod_hatFunction_eq_zero h x fun s hs ↦ hk (Finset.mem_image.2 ⟨s, by simp, hs⟩),
      zero_smul]

/-- Multilinear interpolation at mesh `h` is tensor-hat extension in the coordinates `x/h`.
This identity also holds for the zero mesh. -/
theorem interp_eq_latticeHatExtension (h : ℝ) (v : (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    interp h v x = latticeHatExtension v (fun i ↦ x i / h) := by
  classical
  rw [latticeHatExtension_eq_sum_floor_vertices,
    interp_eq_sum_hatFunction h v x (K := Fintype.piFinset
      fun i ↦ ({⌊x i / h⌋, ⌊x i / h⌋ + 1} : Finset ℤ)) ?_]
  · simp only [latticeHatWeight_def]
  · intro s
    apply Fintype.mem_piFinset.2
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, interpIndex_apply]
    rcases latticeIndicator_apply_eq_zero_or_eq_one s i with hi | hi <;>
      simp only [hi, add_zero, true_or, or_true]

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
  simp only [interp_eq_latticeHatExtension, mul_div_cancel_left₀ _ hh,
    latticeHatExtension_intCast]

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
  simp only [interp_eq_latticeHatExtension, latticeHatExtension_add, Pi.add_apply]

/-- The interpolant is homogeneous in the lattice function. -/
@[simp] theorem interp_smul (h c : ℝ) (v : (Fin n → ℤ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    interp h (c • v) x = c • interp h v x := by
  simp only [interp_eq_latticeHatExtension, latticeHatExtension_smul, Pi.smul_apply]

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
  simp only [interp_eq_latticeHatExtension, map_latticeHatExtension]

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
  rw [interp_eq_latticeHatExtension]
  exact norm_latticeHatExtension_le v hv _

/-- The interpolant of a forward difference quotient is the difference quotient of the
interpolant: `interp h (D₊_d w) x = (interp h w (x + h d) − interp h w x)/h`. -/
theorem interp_fwdQuotFun (h : ℝ) (d : Fin n → ℤ) (w : (Fin n → ℤ) → Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    interp h (fwdQuotFun h d w) x =
      h⁻¹ • (interp h w (x + WithLp.toLp 2 fun i ↦ h * d i) - interp h w x) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [fwdQuotFun_eq_translate]
  · rw [fwdQuotFun_eq_translate, interp_smul, interp_sub, interp_translate hh]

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
