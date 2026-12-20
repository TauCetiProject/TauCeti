/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Coordinates
public import TauCeti.GroupTheory.SpecificGroups.HyperbolicMotionGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The boosts of `SO₀(n, 1)`

The boost `a_t ∈ SO₀(n + 1, 1)` acts on `ℝ^{n+2}` by the hyperbolic rotation
`(x₀, x₁) ↦ (cosh t · x₀ + sinh t · x₁, sinh t · x₀ + cosh t · x₁)` of the `(x₀, x₁)`-plane and
fixes the coordinates `x₂, …, x_{n+1}` (Wawrzyńczyk, *Group Representations and Special
Functions*, §11.2, pp. 394–395; Vilenkin–Klimyk, *Representation of Lie Groups and Special
Functions*, Vol. 2, §9.1.5, pp. 12–13). The boosts form a one-parameter subgroup,
`a_{s + t} = a_s a_t`, and move the base point `o = e₀` along the geodesic
`a_t o = (cosh t, sinh t, 0, …, 0)`, at hyperbolic distance `|t|` from `o`. They are the factor
`A` of the Cartan decomposition `K A K` of `SO₀(n + 1, 1)`, which is not proved in this file.

## Main definitions and results

* `TauCeti.RealHyperbolic.boostMatrix n t`: the matrix of `a_t`, with its action
  `boostMatrix_mulVec` and `det_boostMatrix : det a_t = 1`.
* `TauCeti.RealHyperbolic.boostMatrix_zero_mulVec`: for `n = 0` this action is the Lorentz boost
  `TauCeti.lorentzBoost` of the plane.
* `TauCeti.RealHyperbolic.boost n t`: the boost as an element of `lorentzGroup (n + 1)`.
* `TauCeti.RealHyperbolic.boostMatrix_add`, `boost_add`, `boost_zero`, `boost_neg`: the
  one-parameter subgroup.
* `TauCeti.RealHyperbolic.orbitMap_boost`: `a_t o = (cosh t, sinh t, 0, …, 0)`.
* `TauCeti.RealHyperbolic.hyperbolicDist_basePoint_orbitMap_boost`: `d(o, a_t o) = |t|`.

## Implementation notes

The determinant is computed by clearing the entry below the diagonal in the first column with a
transvection, which leaves an upper triangular matrix with diagonal
`(cosh t, (cosh t)⁻¹, 1, …, 1)`.
-/

public section

open Matrix

namespace TauCeti.RealHyperbolic

/-- The matrix of the boost `a_t`: the hyperbolic rotation by `t` of the `(x₀, x₁)`-plane,
extended by the identity on the coordinates `x₂, …, x_{n+1}`. -/
noncomputable def boostMatrix (n : ℕ) (t : ℝ) : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ :=
  1 + (Real.cosh t - 1) • (single 0 0 1 + single 1 1 1) +
    Real.sinh t • (single 0 1 1 + single 1 0 1)

/-- The defining formula of `boostMatrix`. -/
theorem boostMatrix_def (n : ℕ) (t : ℝ) :
    boostMatrix n t = 1 + (Real.cosh t - 1) • (single 0 0 1 + single 1 1 1) +
      Real.sinh t • (single 0 1 1 + single 1 0 1) := by
  rw [boostMatrix]

/-- The action of the boost `a_t` on a vector: a hyperbolic rotation of the first two
coordinates, the identity on the others. -/
theorem boostMatrix_mulVec (n : ℕ) (t : ℝ) (x : Fin (n + 1 + 1) → ℝ) :
    boostMatrix n t *ᵥ x = Fin.cons (Real.cosh t * x 0 + Real.sinh t * x 1)
      (Fin.cons (Real.sinh t * x 0 + Real.cosh t * x 1) fun i ↦ x i.succ.succ) := by
  ext i
  induction i using Fin.cases with
  | zero =>
    simp [boostMatrix_def, add_mulVec, single_mulVec_eq]
    ring
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp [boostMatrix_def, add_mulVec, single_mulVec_eq]
      ring
    | succ i =>
      simp [boostMatrix_def, add_mulVec, single_mulVec_eq,
        Fin.succ_succ_ne_one]

/-- For `n = 0` the matrix of `a_t` acts on the plane as the Lorentz boost `TauCeti.lorentzBoost`
of rapidity `t`. -/
theorem boostMatrix_zero_mulVec (t : ℝ) (p : ℝ × ℝ) :
    boostMatrix 0 t *ᵥ ![p.1, p.2] = ![(lorentzBoost t p).1, (lorentzBoost t p).2] := by
  ext i
  fin_cases i <;> simp [boostMatrix_mulVec, lorentzBoost_def, mul_comm]

/-- The `(0, 0)` entry of `boostMatrix n t` is `cosh t`. -/
@[simp]
theorem boostMatrix_apply_zero_zero (n : ℕ) (t : ℝ) :
    boostMatrix n t 0 0 = Real.cosh t := by
  simp [boostMatrix_def]

/-- The `(1, 1)` entry of `boostMatrix n t` is `cosh t`. -/
@[simp]
theorem boostMatrix_apply_one_one (n : ℕ) (t : ℝ) :
    boostMatrix n t 1 1 = Real.cosh t := by
  simp [boostMatrix_def]

/-- The `(0, 1)` entry of `boostMatrix n t` is `sinh t`. -/
@[simp]
theorem boostMatrix_apply_zero_one (n : ℕ) (t : ℝ) :
    boostMatrix n t 0 1 = Real.sinh t := by
  simp [boostMatrix_def]

/-- The `(1, 0)` entry of `boostMatrix n t` is `sinh t`. -/
@[simp]
theorem boostMatrix_apply_one_zero (n : ℕ) (t : ℝ) :
    boostMatrix n t 1 0 = Real.sinh t := by
  simp [boostMatrix_def]

/-- The rows of `boostMatrix` past the first two are those of the identity matrix. -/
@[simp]
theorem boostMatrix_apply_succ_succ (n : ℕ) (t : ℝ) (i : Fin n) (j : Fin (n + 1 + 1)) :
    boostMatrix n t i.succ.succ j = (1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ)
      i.succ.succ j := by
  have h₀ : (0 : Fin (n + 1 + 1)) ≠ i.succ.succ := (Fin.succ_ne_zero _).symm
  have h₁ : (1 : Fin (n + 1 + 1)) ≠ i.succ.succ := (Fin.succ_succ_ne_one i).symm
  simp [boostMatrix_def, h₀, h₁]

/-- The boost has determinant one. -/
theorem det_boostMatrix (n : ℕ) (t : ℝ) : (boostMatrix n t).det = 1 := by
  -- clearing the entry `sinh t` below `cosh t` leaves an upper triangular matrix
  set T := transvection (1 : Fin (n + 1 + 1)) 0 (-Real.tanh t)
  have hT : T.det = 1 := det_transvection_of_ne _ _ (by simp) _
  have hc := Real.cosh_pos t
  have hrow (j : Fin (n + 1 + 1)) :
      (T * boostMatrix n t) 1 j = boostMatrix n t 1 j - Real.tanh t * boostMatrix n t 0 j := by
    rw [transvection_mul_apply_same]
    ring
  have hother (i j : Fin (n + 1 + 1)) (hi : i ≠ 1) :
      (T * boostMatrix n t) i j = boostMatrix n t i j :=
    transvection_mul_apply_of_ne _ _ _ _ hi _ _
  have hup : (T * boostMatrix n t).IsUpperTriangular := by
    intro i j hji
    simp only [id_eq] at hji
    induction i using Fin.cases with
    | zero => exact absurd hji (Fin.not_lt_zero j)
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        obtain rfl : j = 0 := Fin.le_zero_iff.mp (Fin.le_castSucc_iff.mpr hji)
        rw [Fin.succ_zero_eq_one, hrow, boostMatrix_apply_one_zero, boostMatrix_apply_zero_zero,
          Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc.ne', sub_self]
      | succ i =>
        rw [hother _ _ (Fin.succ_succ_ne_one i), boostMatrix_apply_succ_succ]
        exact one_apply_ne' hji.ne
  -- the diagonal is `(cosh t, (cosh t)⁻¹, 1, …, 1)`
  have h₀ : (T * boostMatrix n t) 0 0 = Real.cosh t := by
    rw [hother _ _ Fin.zero_ne_one, boostMatrix_apply_zero_zero]
  have h₁ : (T * boostMatrix n t) 1 1 = (Real.cosh t)⁻¹ := by
    rw [hrow, boostMatrix_apply_one_one, boostMatrix_apply_zero_one, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination Real.cosh_sq_sub_sinh_sq t
  have hk (k : Fin n) : (T * boostMatrix n t) k.succ.succ k.succ.succ = 1 := by
    rw [hother _ _ (Fin.succ_succ_ne_one k), boostMatrix_apply_succ_succ, one_apply_eq]
  have hdet := det_mul T (boostMatrix n t)
  rw [hT, one_mul, det_of_isUpperTriangular hup] at hdet
  simp [← hdet, Fin.prod_univ_succ, h₀, h₁, hk, hc.ne']

/-- The boost preserves the Lorentz form. -/
theorem lorentz_boostMatrix_mulVec (n : ℕ) (t : ℝ) (x y : Fin (n + 1 + 1) → ℝ) :
    lorentz (boostMatrix n t *ᵥ x) (boostMatrix n t *ᵥ y) = lorentz x y := by
  simp only [lorentz_def, boostMatrix_mulVec, Fin.sum_univ_succ (n := n), Fin.cons_zero,
    Fin.cons_succ, Fin.succ_zero_eq_one]
  linear_combination (x 0 * y 0 - x 1 * y 1) * Real.cosh_sq_sub_sinh_sq t

/-- The boost `a_t`, as an element of `SO₀(n + 1, 1)`. -/
noncomputable def boost (n : ℕ) (t : ℝ) : lorentzGroup (n + 1) :=
  ⟨⟨boostMatrix n t, det_boostMatrix n t⟩,
    mem_lorentzGroup_of_lorentz_mulVec (lorentz_boostMatrix_mulVec n t) (by
      simpa [boostMatrix_mulVec] using Real.cosh_pos t)⟩

/-- The matrix of `boost n t` is `boostMatrix n t`. -/
@[simp]
theorem coe_boost (n : ℕ) (t : ℝ) :
    ((boost n t : Matrix.SpecialLinearGroup (Fin (n + 1 + 1)) ℝ) :
      Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ) = boostMatrix n t :=
  (rfl)

/-- The action of the boost `a_t` on a vector. -/
theorem boost_smul (n : ℕ) (t : ℝ) (x : Fin (n + 1 + 1) → ℝ) :
    boost n t • x = Fin.cons (Real.cosh t * x 0 + Real.sinh t * x 1)
      (Fin.cons (Real.sinh t * x 0 + Real.cosh t * x 1) fun i ↦ x i.succ.succ) := by
  rw [lorentzGroup_smul_eq_mulVec, coe_boost, boostMatrix_mulVec]

/-- The boost matrix by `0` is the identity matrix. -/
@[simp]
theorem boostMatrix_zero (n : ℕ) : boostMatrix n 0 = 1 := by
  simp [boostMatrix_def]

/-- The boost by `0` is the identity. -/
@[simp]
theorem boost_zero (n : ℕ) : boost n 0 = 1 :=
  Subtype.ext (Subtype.ext (by simp))

/-- The boost matrices form a one-parameter group: `a_{s + t} = a_s a_t`. -/
theorem boostMatrix_add (n : ℕ) (s t : ℝ) :
    boostMatrix n (s + t) = boostMatrix n s * boostMatrix n t := by
  refine ext_iff_mulVec.mpr fun x ↦ ?_
  rw [← mulVec_mulVec, boostMatrix_mulVec, boostMatrix_mulVec, boostMatrix_mulVec]
  ext i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Fin.cons_one, Real.cosh_add, Real.sinh_add]
    ring
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, Real.cosh_add, Real.sinh_add]
      ring
    | succ i => simp

/-- The boosts form a one-parameter subgroup: `a_{s + t} = a_s a_t`. -/
theorem boost_add (n : ℕ) (s t : ℝ) : boost n (s + t) = boost n s * boost n t :=
  Subtype.ext (Subtype.ext (by simp [boostMatrix_add]))

/-- The boost by `-t` is the inverse of the boost by `t`. -/
theorem boost_neg (n : ℕ) (t : ℝ) : boost n (-t) = (boost n t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boost_add, neg_add_cancel, boost_zero])

/-- The boost moves the base point along a geodesic: `a_t o = (cosh t, sinh t, 0, …, 0)`. -/
theorem orbitMap_boost (n : ℕ) (t : ℝ) :
    orbitMap (n + 1) (boost n t) = Fin.cons (Real.cosh t) (Fin.cons (Real.sinh t) 0) := by
  rw [orbitMap_eq_smul, boost_smul]
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => induction i using Fin.cases <;> simp

/-- The boost `a_t` moves the base point by the hyperbolic distance `|t|`. -/
theorem hyperbolicDist_basePoint_orbitMap_boost (n : ℕ) (t : ℝ) :
    hyperbolicDist (basePoint (n + 1)) (orbitMap (n + 1) (boost n t)) = |t| := by
  rw [hyperbolicDist_basePoint_left, orbitMap_boost, Fin.cons_zero, ← Real.cosh_abs,
    Real.arcosh_cosh (abs_nonneg t)]

end TauCeti.RealHyperbolic
