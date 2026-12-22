/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The kernel interpolant, the cardinal functions and the power function

Let `K : X → X → ℝ` be a kernel and `x : Fin N → X` a family of centres, with Gram matrix
`A = (K(xᵢ, xⱼ))ᵢⱼ`. The kernel interpolant of data `y` is `s = ∑ⱼ αⱼ K(·, xⱼ)` with `α = A⁻¹ y`,
and the cardinal functions are the entries of `u*(z) = A⁻¹ (K(xᵢ, z))ᵢ`. The power function is
`P(z) = √(Q_z(u*(z)))`, where
`Q_z(u) = K(z, z) - 2 ∑ⱼ uⱼ K(z, xⱼ) + ∑ᵢⱼ uᵢ uⱼ K(xᵢ, xⱼ)`.

Mathlib's inverse of a singular matrix is `0`, so the interpolation and uniqueness guarantees
assume an invertible Gram matrix. The cardinal expansion only needs symmetry on the entries used.

## Main definitions

* `TauCeti.gramMatrix K x`: the Gram (interpolation) matrix `(K(xᵢ, xⱼ))ᵢⱼ`.
* `TauCeti.kernelInterpolant K x y`: the kernel interpolant of the data `y` at the centres `x`.
* `TauCeti.cardinalFunction K x j`: the cardinal function `u_j*`.
* `TauCeti.powerQuadraticForm K x z u`: the quadratic form `Q_z(u)`.
* `TauCeti.powerFunction K x z`: the power function `P(z)`.

## Main results

* `TauCeti.kernelInterpolant_spec`: with symmetry on entries involving centers and an invertible
  Gram matrix, the interpolant interpolates, it is the only combination of kernel sections at
  the centres that does, it is `∑ⱼ yⱼ u_j*`, and `u_j*(x_k) = δ_{jk}`.
* `Matrix.PosSemidef.powerQuadraticForm_nonneg`: `Q_z ≥ 0` for a positive semidefinite augmented
  Gram matrix.
* `Matrix.PosSemidef.powerFunction_sq_le`: with a positive semidefinite augmented Gram matrix
  and an invertible Gram matrix, `P(z)² = Q_z(u*(z))` is the minimum of `Q_z`.
* `TauCeti.powerFunction_sq_le`: the same for a positive semidefinite kernel.
* `TauCeti.powerFunction_apply_center`: with an invertible Gram matrix the power function
  vanishes at the centres.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics 17, Cambridge University Press, 2004: (6.1)–(6.2), p. 64; Theorem 11.1 and (11.2),
  p. 173; Definition 11.2, p. 174; Theorem 11.5, p. 177.
* B. Fornberg and N. Flyer, Solving PDEs with radial basis functions, *Acta Numerica* 24 (2015),
  215–258, (2.3)–(2.4), p. 218.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {X : Type*} {N : ℕ}

/-! ### Definitions -/

/-- The Gram (interpolation) matrix `(K(xᵢ, xⱼ))ᵢⱼ` of the kernel `K` at the centres `x`. -/
def gramMatrix (K : X → X → ℝ) (x : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.submatrix K x x

/-- The entries of the Gram matrix are the kernel values at pairs of centres. -/
@[simp]
theorem gramMatrix_apply (K : X → X → ℝ) (x : Fin N → X) (i j : Fin N) :
    gramMatrix K x i j = K (x i) (x j) := by
  rfl

/-- The Gram matrix is the submatrix of the kernel at the centers. -/
theorem gramMatrix_eq_submatrix (K : X → X → ℝ) (x : Fin N → X) :
    gramMatrix K x = Matrix.submatrix K x x := (rfl)

/-- The Gram matrix of a positive semidefinite kernel is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.gramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) : (gramMatrix K x).PosSemidef := by
  rw [gramMatrix_eq_submatrix]
  exact hK.submatrix x

/-- The Gram matrix is symmetric when the kernel is symmetric on pairs of centres. -/
theorem isSymm_gramMatrix {K : X → X → ℝ} {x : Fin N → X}
    (hK : ∀ i j, K (x i) (x j) = K (x j) (x i)) : (gramMatrix K x).IsSymm :=
  IsSymm.ext fun i j ↦ by rw [gramMatrix_apply, gramMatrix_apply, hK]

/-- The kernel interpolant `∑ⱼ αⱼ K(·, xⱼ)` of the data `y` at the centres `x`, with
`α = A⁻¹ y` for the Gram matrix `A`. For a singular Gram matrix it is `0`, since then
`A⁻¹ = 0`. -/
def kernelInterpolant (K : X → X → ℝ) (x : Fin N → X) (y : Fin N → ℝ) (z : X) : ℝ :=
  ∑ j, ((gramMatrix K x)⁻¹.mulVec y) j * K z (x j)

/-- The defining formula of `kernelInterpolant`. -/
theorem kernelInterpolant_def (K : X → X → ℝ) (x : Fin N → X) (y : Fin N → ℝ) (z : X) :
    kernelInterpolant K x y z = ∑ j, ((gramMatrix K x)⁻¹ *ᵥ y) j * K z (x j) :=
  (rfl)

/-- The cardinal function `u_j*`: the entry `j` of `u*(z) = A⁻¹ (K(xᵢ, z))ᵢ`, for the Gram
matrix `A`. -/
def cardinalFunction (K : X → X → ℝ) (x : Fin N → X) (j : Fin N) (z : X) : ℝ :=
  ((gramMatrix K x)⁻¹.mulVec fun i ↦ K (x i) z) j

/-- The defining formula of `cardinalFunction`. -/
theorem cardinalFunction_def (K : X → X → ℝ) (x : Fin N → X) (j : Fin N) (z : X) :
    cardinalFunction K x j z = ((gramMatrix K x)⁻¹ *ᵥ fun i ↦ K (x i) z) j :=
  (rfl)

/-- The quadratic form `Q_z(u) = K(z, z) - 2 ∑ⱼ uⱼ K(z, xⱼ) + ∑ᵢⱼ uᵢ uⱼ K(xᵢ, xⱼ)`, the kernel
form at `δ_z - ∑ⱼ uⱼ δ_{xⱼ}` for a symmetric kernel. -/
def powerQuadraticForm (K : X → X → ℝ) (x : Fin N → X) (z : X) (u : Fin N → ℝ) : ℝ :=
  K z z - 2 * ∑ j, u j * K z (x j) + ∑ i, ∑ j, u i * u j * K (x i) (x j)

/-- The defining formula of `powerQuadraticForm`. -/
theorem powerQuadraticForm_def (K : X → X → ℝ) (x : Fin N → X) (z : X) (u : Fin N → ℝ) :
    powerQuadraticForm K x z u =
      K z z - 2 * ∑ j, u j * K z (x j) + ∑ i, ∑ j, u i * u j * K (x i) (x j) :=
  (rfl)

/-- The power function `P(z) = √(Q_z(u*(z)))`. -/
def powerFunction (K : X → X → ℝ) (x : Fin N → X) (z : X) : ℝ :=
  Real.sqrt (powerQuadraticForm K x z fun j ↦ cardinalFunction K x j z)

/-- The defining formula of `powerFunction`. -/
theorem powerFunction_def (K : X → X → ℝ) (x : Fin N → X) (z : X) :
    powerFunction K x z = √(powerQuadraticForm K x z fun j ↦ cardinalFunction K x j z) :=
  (rfl)

/-- The power function is nonnegative. -/
theorem powerFunction_nonneg (K : X → X → ℝ) (x : Fin N → X) (z : X) :
    0 ≤ powerFunction K x z :=
  Real.sqrt_nonneg _

/-! ### The interpolant and the cardinal functions -/

/-- For a singular Gram matrix, every cardinal function is zero. -/
theorem cardinalFunction_eq_zero_of_not_isUnit_det (K : X → X → ℝ) (x : Fin N → X)
    (hA : ¬IsUnit (gramMatrix K x).det) (j : Fin N) (z : X) :
    cardinalFunction K x j z = 0 := by
  simp [cardinalFunction_def, nonsing_inv_apply_not_isUnit _ hA]

/-- For a singular Gram matrix, `kernelInterpolant` returns the zero function for any data. -/
theorem kernelInterpolant_eq_zero_of_not_isUnit_det (K : X → X → ℝ) (x : Fin N → X)
    (hA : ¬IsUnit (gramMatrix K x).det) (y : Fin N → ℝ) :
    kernelInterpolant K x y = 0 := by
  funext z
  simp [kernelInterpolant_def, nonsing_inv_apply_not_isUnit _ hA]

/-- For a singular Gram matrix, the power function is the square root of the diagonal
kernel value. -/
theorem powerFunction_eq_sqrt_of_not_isUnit_det (K : X → X → ℝ) (x : Fin N → X)
    (hA : ¬IsUnit (gramMatrix K x).det) (z : X) :
    powerFunction K x z = √(K z z) := by
  simp [powerFunction_def, powerQuadraticForm_def,
    cardinalFunction_eq_zero_of_not_isUnit_det K x hA]

/-- `∑ⱼ βⱼ K(xᵢ, xⱼ)` is the entry `i` of `A β` for the Gram matrix `A`. -/
theorem sum_mul_apply_eq_gramMatrix_mulVec (K : X → X → ℝ) (x : Fin N → X) (β : Fin N → ℝ)
    (i : Fin N) : ∑ j, β j * K (x i) (x j) = (gramMatrix K x *ᵥ β) i := by
  rw [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gramMatrix_apply, mul_comm]

/-- With an invertible Gram matrix the kernel interpolant interpolates the data. -/
theorem kernelInterpolant_apply_center (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (y : Fin N → ℝ) (i : Fin N) :
    kernelInterpolant K x y (x i) = y i := by
  rw [kernelInterpolant_def, sum_mul_apply_eq_gramMatrix_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hA, one_mulVec]

/-- With an invertible Gram matrix, every combination `∑ⱼ βⱼ K(·, xⱼ)` of kernel sections at the
centres that interpolates `y` is the kernel interpolant. -/
theorem eq_kernelInterpolant_of_forall_sum_eq (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) {y : Fin N → ℝ} {β : Fin N → ℝ}
    (hβ : ∀ i, ∑ j, β j * K (x i) (x j) = y i) :
    (fun z ↦ ∑ j, β j * K z (x j)) = kernelInterpolant K x y := by
  have hy : gramMatrix K x *ᵥ β = y := by
    ext i
    rw [← sum_mul_apply_eq_gramMatrix_mulVec, hβ]
  funext z
  rw [kernelInterpolant_def, ← hy, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]

/-- With symmetry on the Gram matrix and the entries at `z`, the kernel interpolant is the
combination `∑ⱼ yⱼ u_j*` of the cardinal functions, even when the Gram matrix is singular. -/
theorem kernelInterpolant_eq_sum_cardinalFunction (K : X → X → ℝ) (x : Fin N → X)
    (hK : (gramMatrix K x).IsSymm) (y : Fin N → ℝ) (z : X)
    (hz : ∀ j, K z (x j) = K (x j) z) :
    kernelInterpolant K x y z = ∑ j, y j * cardinalFunction K x j z := by
  calc
    kernelInterpolant K x y z = ((gramMatrix K x)⁻¹ *ᵥ y) ⬝ᵥ (fun i ↦ K (x i) z) := by
      simp only [kernelInterpolant_def, dotProduct, hz]
    _ = y ⬝ᵥ ((gramMatrix K x)⁻¹ *ᵥ fun i ↦ K (x i) z) := by
      rw [dotProduct_comm, hK.inv.dotProduct_mulVec_comm]
    _ = ∑ j, y j * cardinalFunction K x j z := by
      simp only [dotProduct, cardinalFunction_def]

/-- The cardinal vector solves the Gram system at every evaluation point. -/
theorem gramMatrix_mulVec_cardinalFunction (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (z : X) :
    gramMatrix K x *ᵥ (fun j ↦ cardinalFunction K x j z) = (fun i ↦ K (x i) z) := by
  simp only [cardinalFunction_def, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]

/-- With an invertible Gram matrix the cardinal functions satisfy `u_j*(x_k) = δ_{jk}`. -/
theorem cardinalFunction_apply_center (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (j k : Fin N) :
    cardinalFunction K x j (x k) = if j = k then 1 else 0 := by
  have hu : (fun i ↦ cardinalFunction K x i (x k)) = Pi.single k 1 := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hA)
    rw [gramMatrix_mulVec_cardinalFunction K x hA, mulVec_single_one]
    ext i
    rw [col_apply, gramMatrix_apply]
  simpa only [Pi.single_apply] using congrFun hu j

/-- **The kernel interpolant.** With symmetry on entries involving centers and an invertible
Gram matrix, the interpolant interpolates `y`, every combination of kernel sections at the centers
that interpolates `y` is the interpolant, it equals `∑ⱼ yⱼ u_j*`, and the cardinal functions satisfy
`u_j*(x_k) = δ_{jk}`. -/
theorem kernelInterpolant_spec (K : X → X → ℝ) (x : Fin N → X)
    (hK : ∀ z j, K z (x j) = K (x j) z)
    (hA : IsUnit (gramMatrix K x).det) (y : Fin N → ℝ) :
    (∀ i, kernelInterpolant K x y (x i) = y i) ∧
    (∀ β : Fin N → ℝ, (∀ i, ∑ j, β j * K (x i) (x j) = y i) →
      (fun z ↦ ∑ j, β j * K z (x j)) = kernelInterpolant K x y) ∧
    (∀ z, kernelInterpolant K x y z = ∑ j, y j * cardinalFunction K x j z) ∧
    ∀ j k, cardinalFunction K x j (x k) = if j = k then 1 else 0 :=
  ⟨kernelInterpolant_apply_center K x hA y,
    fun _ hβ ↦ eq_kernelInterpolant_of_forall_sum_eq K x hA hβ,
    fun z ↦ kernelInterpolant_eq_sum_cardinalFunction K x
      (isSymm_gramMatrix fun i j ↦ hK (x i) j) y z (hK z),
    cardinalFunction_apply_center K x hA⟩

/-! ### The power function -/

/-- The quadratic form in vector form: `Q_z(u) = K(z, z) - 2 u ⬝ k(z) + u ⬝ A u`, with
`k(z) = (K(z, xⱼ))ⱼ` and the Gram matrix `A`. -/
theorem powerQuadraticForm_eq_sub_add_dotProduct (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (u : Fin N → ℝ) : powerQuadraticForm K x z u =
      K z z - 2 * (u ⬝ᵥ fun j ↦ K z (x j)) + u ⬝ᵥ (gramMatrix K x *ᵥ u) := by
  simp only [powerQuadraticForm_def, dotProduct, mulVec, gramMatrix_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a kernel that is symmetric on the entries involving `z`, the value of the quadratic form
`Q_z` at the cardinal functions is `K(z, z) - ∑ⱼ K(xⱼ, z) u_j*(z)`. For a singular Gram matrix
the cardinal functions are `0` and both sides are `K(z, z)`. -/
theorem powerQuadraticForm_cardinalFunction (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (hz : ∀ j, K z (x j) = K (x j) z) :
    powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) =
      K z z - ∑ j, K (x j) z * cardinalFunction K x j z := by
  by_cases hA : IsUnit (gramMatrix K x).det
  · rw [powerQuadraticForm_eq_sub_add_dotProduct, gramMatrix_mulVec_cardinalFunction K x hA]
    simp only [hz]
    rw [dotProduct_comm (fun j ↦ cardinalFunction K x j z)]
    simp only [dotProduct]
    ring
  · simp [powerQuadraticForm_def, cardinalFunction_eq_zero_of_not_isUnit_det K x hA]

/-- The augmented Gram pairing is `Q_z(u)` when the entries linking `z` to the centers
are symmetric. This is the kernel form at the coefficient vector `(1, -u)`. -/
theorem powerQuadraticForm_eq_augmented_dotProduct (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (hz : ∀ j, K z (x j) = K (x j) z) (u : Fin N → ℝ) :
    powerQuadraticForm K x z u =
      Fin.cons 1 (-u) ⬝ᵥ (gramMatrix K (Fin.cons z x) *ᵥ Fin.cons 1 (-u)) := by
  rw [powerQuadraticForm_eq_sub_add_dotProduct]
  simp only [dotProduct, Finset.mul_sum, mulVec, gramMatrix_apply, Fin.sum_univ_succ,
    Fin.cons_zero, mul_one, Fin.cons_succ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_add,
    Finset.sum_add_distrib, one_mul, ← hz, neg_mul, neg_add_rev, neg_neg]
  simp only [mul_comm, ← Finset.sum_mul]
  ring

/-- **`Q_z` is nonnegative** when the augmented Gram matrix is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.powerQuadraticForm_nonneg {K : X → X → ℝ}
    {x : Fin N → X} {z : X} (hK : (gramMatrix K (Fin.cons z x)).PosSemidef)
    (u : Fin N → ℝ) : 0 ≤ powerQuadraticForm K x z u := by
  rw [powerQuadraticForm_eq_augmented_dotProduct K x z
    (fun j ↦ hK.isHermitian.isSymm.apply j.succ 0)]
  simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (Fin.cons 1 (-u))

/-- With symmetry on the relevant entries and an invertible Gram matrix `A`, `Q_z` completes
the square at `u*(z)`. The identity gives a minimum when `A` is positive semidefinite. -/
theorem powerQuadraticForm_eq_add (K : X → X → ℝ) (x : Fin N → X)
    (hK : (gramMatrix K x).IsSymm) (hA : IsUnit (gramMatrix K x).det) (z : X)
    (hz : ∀ j, K z (x j) = K (x j) z) (u : Fin N → ℝ) :
    powerQuadraticForm K x z u = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) +
      (u - fun j ↦ cardinalFunction K x j z) ⬝ᵥ
        (gramMatrix K x *ᵥ (u - fun j ↦ cardinalFunction K x j z)) := by
  set v : Fin N → ℝ := fun j ↦ cardinalFunction K x j z
  have hv : gramMatrix K x *ᵥ v = (fun j ↦ K z (x j)) := by
    simpa only [hz] using gramMatrix_mulVec_cardinalFunction K x hA z
  rw [powerQuadraticForm_eq_sub_add_dotProduct, powerQuadraticForm_eq_sub_add_dotProduct,
    mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hv,
    hK.dotProduct_mulVec_comm (x := v) (y := u), hv, dotProduct_comm v]
  ring

/-- The square of the power function is the quadratic form at the cardinal vector.
Only positivity of the augmented Gram matrix is needed, even if the Gram matrix is singular. -/
theorem powerFunction_sq (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (hK : (gramMatrix K (Fin.cons z x)).PosSemidef) :
    powerFunction K x z ^ 2 = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) := by
  rw [powerFunction_def, Real.sq_sqrt (hK.powerQuadraticForm_nonneg _)]

/-- **The power function minimizes `Q_z`.** With a positive semidefinite augmented Gram matrix
and an invertible Gram matrix, `P(z)² = Q_z(u*(z))` is the minimum over `Fin N → ℝ`. -/
theorem _root_.Matrix.PosSemidef.powerFunction_sq_le {K : X → X → ℝ} {x : Fin N → X} {z : X}
    (hK : (gramMatrix K (Fin.cons z x)).PosSemidef) (hA : IsUnit (gramMatrix K x).det) :
    powerFunction K x z ^ 2 = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) ∧
      ∀ u : Fin N → ℝ, powerFunction K x z ^ 2 ≤ powerQuadraticForm K x z u := by
  have hG : (gramMatrix K x).PosSemidef := hK.submatrix Fin.succ
  refine ⟨powerFunction_sq K x z hK, fun u ↦ ?_⟩
  rw [powerFunction_sq K x z hK,
    powerQuadraticForm_eq_add K x hG.isHermitian.isSymm hA z
      (fun j ↦ hK.isHermitian.isSymm.apply j.succ 0) u,
    le_add_iff_nonneg_right]
  simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (u - _)

/-- **The power function minimizes `Q_z`.** For a positive semidefinite kernel with an invertible
Gram matrix, `P(z)² = Q_z(u*(z))` is the minimum over `Fin N → ℝ`. -/
theorem powerFunction_sq_le (K : X → X → ℝ) (hK : Matrix.PosSemidef K) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (z : X) :
    powerFunction K x z ^ 2 = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) ∧
      ∀ u : Fin N → ℝ, powerFunction K x z ^ 2 ≤ powerQuadraticForm K x z u :=
  (hK.gramMatrix (Fin.cons z x)).powerFunction_sq_le hA

/-- **The power function vanishes at the centres** when the Gram matrix is invertible:
`P(xⱼ) = 0`. -/
theorem powerFunction_apply_center (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (j : Fin N) :
    powerFunction K x (x j) = 0 := by
  have hu : (fun i ↦ cardinalFunction K x i (x j)) = Pi.single j 1 := by
    ext i
    rw [cardinalFunction_apply_center K x hA, Pi.single_apply]
  rw [powerFunction_def, hu, powerQuadraticForm_eq_sub_add_dotProduct,
    mulVec_single_one, single_one_dotProduct, single_one_dotProduct, col_apply,
    gramMatrix_apply]
  convert Real.sqrt_zero using 2
  ring

end TauCeti
