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

Mathlib's inverse of a singular matrix is `0`, so every theorem about the interpolant assumes an
invertible Gram matrix.

## Main definitions

* `TauCeti.gramMatrix K x`: the Gram (interpolation) matrix `(K(xᵢ, xⱼ))ᵢⱼ`.
* `TauCeti.kernelInterpolant K x y`: the kernel interpolant of the data `y` at the centres `x`.
* `TauCeti.cardinalFunction K x j`: the cardinal function `u_j*`.
* `TauCeti.powerQuadraticForm K x z u`: the quadratic form `Q_z(u)`.
* `TauCeti.powerFunction K x z`: the power function `P(z)`.

## Main results

* `TauCeti.kernelInterpolant_spec`: for a symmetric kernel with invertible Gram matrix, the
  interpolant interpolates, it is the only combination of kernel sections at the centres that
  does, it is `∑ⱼ yⱼ u_j*`, and `u_j*(x_k) = δ_{jk}`.
* `TauCeti.powerQuadraticForm_nonneg`: `Q_z ≥ 0` for a positive semidefinite kernel.
* `TauCeti.powerFunction_sq_le`: for a positive semidefinite kernel with invertible Gram matrix,
  `P(z)² = Q_z(u*(z))` is the minimum of `Q_z`.
* `TauCeti.powerFunction_apply_centre`: with an invertible Gram matrix the power function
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
  Matrix.of fun i j ↦ K (x i) (x j)

/-- The entries of the Gram matrix are the kernel values at pairs of centres. -/
@[simp]
theorem gramMatrix_apply (K : X → X → ℝ) (x : Fin N → X) (i j : Fin N) :
    gramMatrix K x i j = K (x i) (x j) := by
  rw [gramMatrix, of_apply]

/-- The Gram matrix of a positive semidefinite kernel is positive semidefinite. -/
theorem posSemidef_gramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (x : Fin N → X) :
    (gramMatrix K x).PosSemidef :=
  -- The Gram matrix is `K.submatrix x x` by definition.
  hK.submatrix x

/-- The Gram matrix of a symmetric kernel is symmetric. -/
theorem transpose_gramMatrix {K : X → X → ℝ} (hK : ∀ z w, K z w = K w z) (x : Fin N → X) :
    (gramMatrix K x)ᵀ = gramMatrix K x := by
  ext i j
  rw [transpose_apply, gramMatrix_apply, gramMatrix_apply, hK]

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

/-- `∑ⱼ βⱼ K(xᵢ, xⱼ)` is the entry `i` of `A β` for the Gram matrix `A`. -/
theorem sum_mul_apply_eq_gramMatrix_mulVec (K : X → X → ℝ) (x : Fin N → X) (β : Fin N → ℝ)
    (i : Fin N) : ∑ j, β j * K (x i) (x j) = (gramMatrix K x *ᵥ β) i := by
  rw [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gramMatrix_apply, mul_comm]

/-- With an invertible Gram matrix the kernel interpolant interpolates the data. -/
theorem kernelInterpolant_apply_centre (K : X → X → ℝ) (x : Fin N → X)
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

/-- For a symmetric kernel with invertible Gram matrix, the kernel interpolant is the combination
`∑ⱼ yⱼ u_j*` of the cardinal functions. -/
theorem kernelInterpolant_eq_sum_cardinalFunction {K : X → X → ℝ} (hK : ∀ z w, K z w = K w z)
    (x : Fin N → X) (y : Fin N → ℝ) (z : X) :
    kernelInterpolant K x y z = ∑ j, y j * cardinalFunction K x j z := by
  -- `∑ⱼ yⱼ u_j*(z)` is the dot product `y ⬝ u*(z)` by definition.
  have h : ∑ j, y j * cardinalFunction K x j z = y ⬝ᵥ ((gramMatrix K x)⁻¹ *ᵥ fun i ↦ K (x i) z) :=
    rfl
  rw [h, dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, transpose_gramMatrix hK,
    kernelInterpolant_def, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hK]

/-- With an invertible Gram matrix the cardinal functions satisfy `u_j*(x_k) = δ_{jk}`. -/
theorem cardinalFunction_apply_centre (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (j k : Fin N) :
    cardinalFunction K x j (x k) = if j = k then 1 else 0 := by
  have hcol : (fun i ↦ K (x i) (x k)) = gramMatrix K x *ᵥ Pi.single k 1 := by
    ext i
    simp only [mulVec, dotProduct, gramMatrix_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [cardinalFunction_def, hcol, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec,
    Pi.single_apply]

/-- **The kernel interpolant.** For a symmetric kernel with invertible Gram matrix, the
interpolant interpolates `y`, every combination of kernel sections at the centres that
interpolates `y` is the interpolant, it equals `∑ⱼ yⱼ u_j*`, and the cardinal functions satisfy
`u_j*(x_k) = δ_{jk}`. -/
theorem kernelInterpolant_spec (K : X → X → ℝ) (hK : ∀ z w, K z w = K w z) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (y : Fin N → ℝ) :
    (∀ i, kernelInterpolant K x y (x i) = y i) ∧
    (∀ β : Fin N → ℝ, (∀ i, ∑ j, β j * K (x i) (x j) = y i) →
      (fun z ↦ ∑ j, β j * K z (x j)) = kernelInterpolant K x y) ∧
    (∀ z, kernelInterpolant K x y z = ∑ j, y j * cardinalFunction K x j z) ∧
    ∀ j k, cardinalFunction K x j (x k) = if j = k then 1 else 0 :=
  ⟨kernelInterpolant_apply_centre K x hA y, fun _ hβ ↦ eq_kernelInterpolant_of_forall_sum_eq K x
    hA hβ, kernelInterpolant_eq_sum_cardinalFunction hK x y,
    cardinalFunction_apply_centre K x hA⟩

/-! ### The power function -/

/-- The quadratic form in vector form: `Q_z(u) = K(z, z) - 2 u ⬝ k(z) + u ⬝ A u`, with
`k(z) = (K(z, xⱼ))ⱼ` and the Gram matrix `A`. -/
theorem powerQuadraticForm_eq_dotProduct (K : X → X → ℝ) (x : Fin N → X) (z : X)
    (u : Fin N → ℝ) : powerQuadraticForm K x z u =
      K z z - 2 * (u ⬝ᵥ fun j ↦ K z (x j)) + u ⬝ᵥ (gramMatrix K x *ᵥ u) := by
  simp only [powerQuadraticForm_def, dotProduct, mulVec, gramMatrix_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`Q_z` is nonnegative** for a positive semidefinite kernel: it is the kernel form at the
coefficient vector `δ_z - ∑ⱼ uⱼ δ_{xⱼ}`. -/
theorem powerQuadraticForm_nonneg {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) (z : X) (u : Fin N → ℝ) : 0 ≤ powerQuadraticForm K x z u := by
  have hsym (a b : X) : K a b = K b a := (isHermitian_iff_isSymm.1 hK.isHermitian).apply b a
  set c : Fin (N + 1) → ℝ := Fin.cons 1 (-u)
  have h := (posSemidef_gramMatrix hK (Fin.cons z x)).dotProduct_mulVec_nonneg c
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_succ, gramMatrix_apply, c,
    Fin.cons_zero, Fin.cons_succ, Pi.neg_apply] at h
  have h1 : ∑ b : Fin N, K z (x b) * -u b = -∑ j, u j * K z (x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ∑ a : Fin N, -u a * (K (x a) z * 1 + ∑ b, K (x a) (x b) * -u b) =
      -∑ j, u j * K z (x j) + ∑ i, ∑ j, u i * u j * K (x i) (x j) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsym (x a) z, mul_one, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [powerQuadraticForm_def]
  linarith

/-- With a symmetric kernel and an invertible Gram matrix `A`, `Q_z` is minimal at the cardinal
vector `u*(z)`: `Q_z(u) = Q_z(u*(z)) + (u - u*(z)) ⬝ A (u - u*(z))`. -/
theorem powerQuadraticForm_eq_add {K : X → X → ℝ} (hK : ∀ z w, K z w = K w z) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (z : X) (u : Fin N → ℝ) :
    powerQuadraticForm K x z u = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) +
      (u - fun j ↦ cardinalFunction K x j z) ⬝ᵥ
        (gramMatrix K x *ᵥ (u - fun j ↦ cardinalFunction K x j z)) := by
  set v : Fin N → ℝ := fun j ↦ cardinalFunction K x j z
  set k : Fin N → ℝ := fun j ↦ K z (x j)
  have hv : gramMatrix K x *ᵥ v = k := by
    have : v = (gramMatrix K x)⁻¹ *ᵥ k := by
      ext j
      simp only [v, k, cardinalFunction_def, hK z]
    rw [this, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hsymm (a b : Fin N → ℝ) : a ⬝ᵥ (gramMatrix K x *ᵥ b) = b ⬝ᵥ (gramMatrix K x *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_gramMatrix hK, dotProduct_comm]
  rw [powerQuadraticForm_eq_dotProduct, powerQuadraticForm_eq_dotProduct, mulVec_sub,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, hv, hsymm v u, hv]
  rw [dotProduct_comm v k]
  ring

/-- **The power function minimizes `Q_z`.** For a positive semidefinite kernel with invertible
Gram matrix, `P(z)² = Q_z(u*(z))`, and this is the minimum of `Q_z` over `Fin N → ℝ`. -/
theorem powerFunction_sq_le (K : X → X → ℝ) (hK : Matrix.PosSemidef K) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (z : X) :
    powerFunction K x z ^ 2 = powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) ∧
      ∀ u : Fin N → ℝ, powerFunction K x z ^ 2 ≤ powerQuadraticForm K x z u := by
  have hsym (a b : X) : K a b = K b a := (isHermitian_iff_isSymm.1 hK.isHermitian).apply b a
  have hsq : powerFunction K x z ^ 2 =
      powerQuadraticForm K x z (fun j ↦ cardinalFunction K x j z) := by
    rw [powerFunction_def, Real.sq_sqrt (powerQuadraticForm_nonneg hK x z _)]
  refine ⟨hsq, fun u ↦ ?_⟩
  rw [hsq, powerQuadraticForm_eq_add hsym x hA z u, le_add_iff_nonneg_right]
  simpa only [star_trivial] using (posSemidef_gramMatrix hK x).dotProduct_mulVec_nonneg (u - _)

/-- **The power function vanishes at the centres** when the Gram matrix is invertible: there
the cardinal vector is a unit vector `eⱼ`, and `Q_{xⱼ}(eⱼ) = 0`. -/
theorem powerFunction_apply_centre (K : X → X → ℝ) (x : Fin N → X)
    (hA : IsUnit (gramMatrix K x).det) (j : Fin N) :
    powerFunction K x (x j) = 0 := by
  have hu : (fun i ↦ cardinalFunction K x i (x j)) = Pi.single j 1 := by
    ext i
    rw [cardinalFunction_apply_centre K x hA, Pi.single_apply]
  rw [powerFunction_def, hu, Real.sqrt_eq_zero']
  simp only [powerQuadraticForm_def, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
  linarith

end TauCeti
