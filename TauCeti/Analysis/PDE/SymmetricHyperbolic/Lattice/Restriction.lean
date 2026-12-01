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
(`finite_support_comp_gridPoint`), and its discrete squared norm is at most
`(2R + h)ⁿ sup_x |f x|²` (`gridNormSq_ofSupportFinite_comp_gridPoint_le`): the restriction is
supported in the lattice box `|jᵢ| ≤ ⌊R/h⌋`, which has `(2⌊R/h⌋ + 1)ⁿ` points, and
`h (2⌊R/h⌋ + 1) ≤ 2R + h`. For `0 < h ≤ 1` this gives the bound `(2R + 2)ⁿ sup_x |f x|²` of the
roadmap (`gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two`).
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

/-- The lattice box `|jᵢ| ≤ ⌊R/h⌋`. -/
private noncomputable def latticeBox (n : ℕ) (h R : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-⌊R / h⌋) ⌊R / h⌋

/-- A lattice index whose grid point lies in the box `‖x‖_∞ ≤ R` lies in the lattice box. -/
private theorem mem_latticeBox {h R : ℝ} (hh : 0 < h) {j : Fin n → ℤ}
    (hj : ∀ i, |gridPoint h j i| ≤ R) : j ∈ latticeBox n h R := by
  rw [latticeBox, Fintype.mem_piFinset]
  intro i
  have hi := hj i
  rw [gridPoint_apply, abs_mul, abs_of_pos hh, ← le_div_iff₀' hh] at hi
  have h1 : ((|j i| : ℤ) : ℝ) ≤ R / h := by exact_mod_cast hi
  have h2 : |j i| ≤ ⌊R / h⌋ := Int.le_floor.2 h1
  rw [Finset.mem_Icc]
  constructor <;> linarith [neg_abs_le (j i), le_abs_self (j i)]

/-- The restriction to the grid of a function vanishing outside the box `‖x‖_∞ ≤ R` is supported
in the lattice box `|jᵢ| ≤ ⌊R/h⌋`. -/
private theorem support_comp_gridPoint_subset {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    Function.support (f ∘ gridPoint h) ⊆ latticeBox n h R :=
  fun _ hj ↦ mem_latticeBox hh (hf _ hj)

/-- The restriction to the grid of mesh `h > 0` of a function vanishing outside a box
`‖x‖_∞ ≤ R` is finitely supported. -/
theorem finite_support_comp_gridPoint {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    (Function.support (f ∘ gridPoint h)).Finite :=
  (latticeBox n h R).finite_toSet.subset (support_comp_gridPoint_subset hh hf)

/-- The lattice box `|jᵢ| ≤ ⌊R/h⌋` has `(2⌊R/h⌋ + 1)ⁿ` points, and `hⁿ` times this count is at
most `(2R + h)ⁿ`. -/
private theorem pow_mul_card_latticeBox_le {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) :
    h ^ n * (latticeBox n h R).card ≤ (2 * R + h) ^ n := by
  have hK : 0 ≤ ⌊R / h⌋ := Int.floor_nonneg.2 (div_nonneg hR hh.le)
  have hcard : ((latticeBox n h R).card : ℝ) = (2 * ⌊R / h⌋ + 1 : ℤ) ^ n := by
    rw [latticeBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc, Nat.cast_pow]
    congr 1
    rw [show ⌊R / h⌋ + 1 - -⌊R / h⌋ = 2 * ⌊R / h⌋ + 1 by ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcard, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have hfl : (⌊R / h⌋ : ℝ) ≤ R / h := Int.floor_le _
  push_cast
  have : h * ⌊R / h⌋ ≤ R := by rwa [le_div_iff₀' hh] at hfl
  linarith

/-- **Restriction bound.** For `h > 0`, if `f` vanishes outside the box `‖x‖_∞ ≤ R` and
`|f x|² ≤ M` everywhere, the restriction of `f` to the grid has discrete squared norm at most
`(2R + h)ⁿ M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le {h R M : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + h) ^ n * M := by
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  have hsub : (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)).support ⊆
      latticeBox n h R := by
    intro j hj
    rw [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] at hj
    exact support_comp_gridPoint_subset hh hf hj
  rw [gridNormSq_eq_sum_of_subset h _ hsub]
  calc h ^ n * ∑ j ∈ latticeBox n h R,
          (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) j ⬝ᵥ
            (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) j
      ≤ h ^ n * ((latticeBox n h R).card * M) := by
        gcongr
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ by
          rw [Finsupp.ofSupportFinite_coe]
          exact hM _
    _ = (h ^ n * (latticeBox n h R).card) * M := by ring
    _ ≤ (2 * R + h) ^ n * M := by gcongr; exact pow_mul_card_latticeBox_le hh hR

/-- **Restriction bound** for `0 < h ≤ 1`: if `f` vanishes outside the box `‖x‖_∞ ≤ R` and
`|f x|² ≤ M` everywhere, the restriction of `f` to the grid has discrete squared norm at most
`(2R + 2)ⁿ M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + 2) ^ n * M := by
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  refine (gridNormSq_ofSupportFinite_comp_gridPoint_le hh hR hf hM).trans ?_
  gcongr
  linarith

end TauCeti.SymmetricHyperbolic.LatticeGrid
