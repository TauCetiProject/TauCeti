/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Grid points and restriction of functions to the lattice

The grid point of mesh `h` at the lattice index `j : Fin n → ℤ` is `x_j = h j`
(`gridPoint h j`, a point of `EuclideanSpace ℝ (Fin n)`). The restriction of a function
`f : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)` to the grid is `j ↦ f (x_j)`. If `f` vanishes
outside the box `‖x‖_∞ ≤ R`, its restriction is finitely supported for `h > 0`
(`finite_support_comp_gridPoint`), and for `R ≥ 0` its discrete squared norm is at most
`(2R + h)ⁿ sup_x |f x|²` (`gridNormSq_ofSupportFinite_comp_gridPoint_le`): the restriction is
supported in the lattice box `|jᵢ| ≤ ⌊R/h⌋`, and `h (2⌊R/h⌋ + 1) ≤ 2R + h`. The box count is
`gridNormSq_le_of_abs_le`: a state vanishing outside the box `|jᵢ| ≤ J` with `|v j|² ≤ M` has
discrete squared norm at most `(h (2J + 1))ⁿ M`. For `0 < h ≤ 1` and `R ≥ 0` this gives the bound
`(2R + 2)ⁿ sup_x |f x|²`, uniform in the mesh
(`gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two`), and the discrete norm is at
most `√((2R + 2)ⁿ sup_x |f x|²)` (`gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt`). The support
bound `|jᵢ| ≤ ⌊R/h⌋` itself is `abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint`, in the
form taken by the support lemmas of the difference quotients.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- The grid point `x_j = h j` of mesh `h` at the lattice index `j`. -/
noncomputable def gridPoint (h : ℝ) (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ h * j i

/-- The coordinates of a grid point. -/
@[simp] theorem gridPoint_apply (h : ℝ) (j : Fin n → ℤ) (i : Fin n) :
    gridPoint h j i = h * j i := by
  rw [gridPoint, PiLp.toLp_apply]

/-- The grid point of the origin of the lattice is the origin. -/
@[simp] theorem gridPoint_zero (h : ℝ) : gridPoint h (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

/-- Grid points are additive in the lattice index. -/
@[simp] theorem gridPoint_add (h : ℝ) (j d : Fin n → ℤ) :
    gridPoint h (j + d) = gridPoint h j + gridPoint h d := by
  ext i
  simp [mul_add]

/-- The grid point of `-j` is the negative of the grid point of `j`. -/
@[simp] theorem gridPoint_neg (h : ℝ) (j : Fin n → ℤ) :
    gridPoint h (-j) = -gridPoint h j := by
  ext i
  simp

/-- The grid point of `j - d` is the difference of the grid points of `j` and `d`. -/
@[simp] theorem gridPoint_sub (h : ℝ) (j d : Fin n → ℤ) :
    gridPoint h (j - d) = gridPoint h j - gridPoint h d := by
  ext i
  simp [mul_sub]

/-- The grid point of the unit lattice vector in direction `i` is `h eᵢ`. -/
@[simp] theorem gridPoint_single (h : ℝ) (i : Fin n) :
    gridPoint h (Pi.single i 1) = EuclideanSpace.single i h := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- The grid point of a unit lattice vector has norm `|h|`. -/
theorem norm_gridPoint_single (h : ℝ) (i : Fin n) :
    ‖gridPoint h (Pi.single i 1)‖ = |h| := by
  rw [gridPoint_single, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Grid points two steps apart in a coordinate direction are at distance `2h`. -/
theorem norm_gridPoint_add_single_sub_gridPoint_sub_single {h : ℝ} (hh : 0 ≤ h)
    (j : Fin n → ℤ) (i : Fin n) :
    ‖gridPoint h (j + Pi.single i 1) - gridPoint h (j - Pi.single i 1)‖ = 2 * h := by
  rw [gridPoint_add, gridPoint_sub, gridPoint_single, add_sub_sub_cancel, ← two_smul ℝ]
  simp [norm_smul, abs_of_nonneg hh]

/-- A lattice index whose grid point has `i`-th coordinate at most `R` in absolute value satisfies
`|jᵢ| ≤ ⌊R/h⌋`. -/
private theorem abs_le_floor_of_abs_gridPoint_apply_le {h R : ℝ} (hh : 0 < h)
    {j : Fin n → ℤ} {i : Fin n} (hj : |gridPoint h j i| ≤ R) : |j i| ≤ ⌊R / h⌋ := by
  rw [gridPoint_apply, abs_mul, abs_of_pos hh, ← le_div_iff₀' hh] at hj
  exact Int.le_floor.2 (by exact_mod_cast hj)

/-- The lattice box `|jᵢ| ≤ ⌊R/h⌋`. -/
private noncomputable def latticeBox (n : ℕ) (h R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-⌊R / h⌋) ⌊R / h⌋

/-- A lattice index with `|jᵢ| ≤ ⌊R/h⌋` for every `i` lies in the lattice box. -/
private theorem mem_latticeBox {h R : ℝ} {j : Fin n → ℤ} (hj : ∀ i, |j i| ≤ ⌊R / h⌋) :
    j ∈ latticeBox n h R :=
  Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 (hj i))

/-- The restriction to the grid of a function vanishing outside the box `‖x‖_∞ ≤ R` is supported
in the lattice box `|jᵢ| ≤ ⌊R/h⌋`. -/
private theorem support_comp_gridPoint_subset {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    Function.support (f ∘ gridPoint h) ⊆ latticeBox n h R :=
  fun _ hj ↦ mem_latticeBox fun i ↦ abs_le_floor_of_abs_gridPoint_apply_le hh (hf _ hj i)

/-- The restriction to the grid of mesh `h > 0` of a function vanishing outside a box
`‖x‖_∞ ≤ R` is finitely supported. -/
theorem finite_support_comp_gridPoint {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    (Function.support (f ∘ gridPoint h)).Finite :=
  (latticeBox n h R).finite_toSet.subset (support_comp_gridPoint_subset hh hf)

/-- The restriction to the grid of mesh `h > 0` of a function vanishing outside the box
`‖x‖_∞ ≤ R` vanishes outside the lattice box `|jᵢ| ≤ ⌊R/h⌋`. -/
theorem abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    ∀ j ∈ (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)).support, ∀ i,
      |j i| ≤ ⌊R / h⌋ := by
  intro j hj i
  rw [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] at hj
  exact abs_le_floor_of_abs_gridPoint_apply_le hh (hf _ hj i)

/-- **Box bound.** For `h ≥ 0` and `J ≥ 0`, a state vanishing outside the lattice box `|jᵢ| ≤ J`
with `|v j|² ≤ M` everywhere has discrete squared norm at most `(h (2J + 1))ⁿ M`. -/
theorem gridNormSq_le_of_abs_le {h M : ℝ} (hh : 0 ≤ h) {J : ℤ} (hJ : 0 ≤ J) {v : State n N}
    (hv : ∀ j ∈ v.support, ∀ i, |j i| ≤ J) (hM : ∀ j, v j ⬝ᵥ v j ≤ M) :
    gridNormSq h v ≤ (h * (2 * J + 1)) ^ n * M := by
  set B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-J) J
  have hsub : v.support ⊆ B := fun j hj ↦
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 (hv j hj i))
  have hcard : ((B.card : ℤ) : ℝ) = (2 * J + 1) ^ n := by
    have hK : 0 ≤ J + 1 + J := by omega
    have : (B.card : ℤ) = (J + 1 + J) ^ n := by
      simp [B, Fintype.card_piFinset, Int.card_Icc, Int.toNat_of_nonneg hK]
    rw [this]
    push_cast
    ring
  rw [gridNormSq_eq_sum_of_subset h v hsub]
  calc h ^ n * ∑ j ∈ B, v j ⬝ᵥ v j ≤ h ^ n * (B.card * M) := by
        gcongr
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hM j
    _ = (h * (2 * J + 1)) ^ n * M := by
        rw [mul_pow, ← hcard]
        push_cast
        ring

/-- **Restriction bound.** For `h > 0` and `R ≥ 0`, if `f` vanishes outside the box
`‖x‖_∞ ≤ R` and `|f x|² ≤ M` everywhere, the restriction of `f` to the grid has discrete squared
norm at most `(2R + h)ⁿ M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le {h R M : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + h) ^ n * M := by
  have hJ : 0 ≤ ⌊R / h⌋ := Int.floor_nonneg.2 (div_nonneg hR hh.le)
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  refine (gridNormSq_le_of_abs_le (M := M) hh.le hJ
    (abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint hh hf) fun j ↦ ?_).trans ?_
  · rw [Finsupp.ofSupportFinite_coe]
    exact hM _
  · have : h * ⌊R / h⌋ ≤ R := by rw [← le_div_iff₀' hh]; exact Int.floor_le _
    gcongr
    linarith

/-- **Restriction bound** for `0 < h ≤ 1` and `R ≥ 0`: if `f` vanishes outside the box
`‖x‖_∞ ≤ R` and `|f x|² ≤ M` everywhere, the restriction of `f` to the grid has discrete squared
norm at most `(2R + 2)ⁿ M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + 2) ^ n * M := by
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  refine (gridNormSq_ofSupportFinite_comp_gridPoint_le hh hR hf hM).trans ?_
  gcongr
  linarith

/-- **Restriction bound** for the discrete norm, for `0 < h ≤ 1` and `R ≥ 0`: if `f` vanishes
outside the box `‖x‖_∞ ≤ R` and `|f x|² ≤ M` everywhere, the restriction of `f` to the grid has
discrete norm at most `√((2R + 2)ⁿ M)`. -/
theorem gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNorm h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      √((2 * R + 2) ^ n * M) := by
  rw [gridNorm_def]
  exact Real.sqrt_le_sqrt
    (gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two hh hh1 hR hf hM)

end TauCeti.SymmetricHyperbolic.LatticeGrid
