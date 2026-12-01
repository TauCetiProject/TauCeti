/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The affine-invariant distance on positive definite matrices

For positive definite matrices `A` and `B`, the **affine-invariant distance** is

`δ(A, B) = ‖log (A^(-1/2) B A^(-1/2))‖_F`,

the Frobenius norm of the logarithm of the congruence of `B` by the inverse square root of `A`
(`Matrix.riemDist`). It is the distance of the invariant Riemannian metric
`⟨X, Y⟩_P = tr (P⁻¹ X P⁻¹ Y)` on the cone of positive definite matrices, and the geometric means
`A #ₜ B` are the geodesics of that metric.

The eigenvalues of `A^(-1/2) B A^(-1/2)` are those of `A⁻¹ * B`, so
`δ(A, B)² = ∑ᵢ (log λᵢ)²` over the eigenvalues `λᵢ` of `A⁻¹ * B`
(`Matrix.riemDist_sq_eq_sum_roots`). More generally `δ(A, B) = ‖log Y‖_F` for every Hermitian `Y`
with the characteristic polynomial of `A⁻¹ * B`
(`Matrix.riemDist_eq_norm_cfc_log_of_charpoly_eq`). This gives the invariance of `δ`:

* under congruence, `δ(Xᴴ A X, Xᴴ B X) = δ(A, B)` for invertible `X`, since
  `(Xᴴ A X)⁻¹ (Xᴴ B X) = X⁻¹ (A⁻¹ B) X` (`Matrix.riemDist_conjTranspose_mul_mul`);
* under inversion, `δ(A⁻¹, B⁻¹) = δ(A, B)` (`Matrix.riemDist_inv`), and under exchange,
  `δ(B, A) = δ(A, B)` (`Matrix.riemDist_comm`): both `A * B⁻¹` and `B⁻¹ * A` have the eigenvalues
  of the inverse of `A^(-1/2) B A^(-1/2)`, and `log C⁻¹ = -log C`.

The infinitesimal form of the comparison between `δ` and the Frobenius distance of logarithms is
`Matrix.IsHermitian.norm_le_norm_cfc_mul_deriv_cfc_exp_mul`: for Hermitian `H` and `K`,

`‖K‖_F ≤ ‖e^(-H/2) (D exp(H)(K)) e^(-H/2)‖_F`,

where `D exp(H)(K)` is the derivative of `t ↦ exp (H + t • K)` at `0`. By the Daleckii–Krein
formula, in the eigenbasis of `H` with eigenvalues `hᵢ` the left side has entries `Kᵢⱼ` and the
right side `Kᵢⱼ sinh(uᵢⱼ) / uᵢⱼ` with `uᵢⱼ = (hⱼ - hᵢ) / 2` (the factor `1` where `hᵢ = hⱼ`), and
`sinh u / u ≥ 1`. Along a path `γ = exp η` of positive definite matrices it bounds the invariant
speed `‖γ^(-1/2) γ' γ^(-1/2)‖_F` below by `‖η'‖_F`, which, integrated along a geodesic, is the
input to the exponential metric increasing property `‖log A - log B‖_F ≤ δ(A, B)`.

The square root is `CFC.sqrt` and the logarithm `cfc Real.log`; the Frobenius norm is Mathlib's
`Matrix.frobeniusNormedAddCommGroup`, available through `open scoped Matrix.Norms.Frobenius`.

## References

* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrices and Generalizations*, 2nd ed., Springer (2016), Section 1.1, (1.11).
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Chapter 6
  (Sections 6.1 and 6.2: the Riemannian metric, the infinitesimal exponential metric increasing
  property and the invariance of the distance).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The **affine-invariant distance** `δ(A, B) = ‖log (A^(-1/2) B A^(-1/2))‖_F` between positive
definite matrices `A` and `B`: the Frobenius norm of the logarithm of the congruence of `B` by the
inverse square root of `A`. It is the distance of the invariant Riemannian metric on the cone of
positive definite matrices. -/
def riemDist (A B : Matrix n n 𝕜) : ℝ :=
  ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖

theorem riemDist_def (A B : Matrix n n 𝕜) :
    riemDist A B = ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)‖ :=
  (rfl)

theorem riemDist_nonneg (A B : Matrix n n 𝕜) : 0 ≤ riemDist A B :=
  norm_nonneg _

/-- The distance from the identity is the Frobenius norm of the logarithm. -/
@[simp]
theorem riemDist_one_left (B : Matrix n n 𝕜) : riemDist 1 B = ‖cfc Real.log B‖ := by
  rw [riemDist_def, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- The inverse square root `(CFC.sqrt A)⁻¹` is Hermitian. -/
private theorem isHermitian_inv_sqrt (A : Matrix n n 𝕜) : (CFC.sqrt A)⁻¹.IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.inv

/-- The congruence `A^(-1/2) B A^(-1/2)` of a Hermitian matrix `B` is Hermitian. -/
private theorem isHermitian_inv_sqrt_mul_mul_inv_sqrt (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian := by
  simpa only [(isHermitian_inv_sqrt A).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hB

/-- The congruence `A^(-1/2) B A^(-1/2)` has the characteristic polynomial of `A⁻¹ * B`. -/
private theorem charpoly_inv_sqrt_mul_mul_inv_sqrt {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (B : Matrix n n 𝕜) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).charpoly = (A⁻¹ * B).charpoly := by
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hA.inv_sqrt_mul_inv_sqrt,
    charpoly_mul_comm]

/-- The distance `δ(A, B)` is `‖log Y‖_F` for every Hermitian matrix `Y` with the characteristic
polynomial of `A⁻¹ * B`. -/
theorem riemDist_eq_norm_cfc_log_of_charpoly_eq {A B Y : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hY : Y.IsHermitian) (h : Y.charpoly = (A⁻¹ * B).charpoly) :
    riemDist A B = ‖cfc Real.log Y‖ := by
  rw [riemDist_def]
  exact (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_eq_of_charpoly_eq hY
    ((charpoly_inv_sqrt_mul_mul_inv_sqrt hA B).trans h.symm) Real.log

/-- **The eigenvalue formula**: `δ(A, B)² = ∑ᵢ (log λᵢ)²` over the eigenvalues `λᵢ` of `A⁻¹ * B`,
the roots of its characteristic polynomial counted with multiplicity. -/
theorem riemDist_sq_eq_sum_roots {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    riemDist A B ^ 2 =
      ((A⁻¹ * B).charpoly.roots.map fun z ↦ Real.log (RCLike.re z) ^ 2).sum := by
  rw [riemDist_def,
    (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_sq_eq_sum_roots,
    charpoly_inv_sqrt_mul_mul_inv_sqrt hA B]

/-- The distance from a positive definite matrix to itself is `0`. -/
theorem riemDist_self {A : Matrix n n 𝕜} (hA : A.PosDef) : riemDist A A = 0 := by
  have h : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
    simpa only [(isHermitian_inv_sqrt A).eq] using hA.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  rw [riemDist_def, h, cfc_apply_one, Real.log_one, map_zero, norm_zero]

/-- **Congruence invariance**: `δ(Xᴴ A X, Xᴴ B X) = δ(A, B)` for invertible `X`. -/
theorem riemDist_conjTranspose_mul_mul {A B X : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hX : IsUnit X) :
    riemDist (Xᴴ * A * X) (Xᴴ * B * X) = riemDist A B := by
  rw [riemDist_def A B]
  refine riemDist_eq_norm_cfc_log_of_charpoly_eq (hA.conjTranspose_mul_mul_same X)
    (isHermitian_conjTranspose_mul_mul X hB) (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB) ?_
  have hXh : IsUnit Xᴴ.det := (isUnit_iff_isUnit_det _).1 ((isUnit_conjTranspose X).2 hX)
  -- `(Xᴴ A X)⁻¹ (Xᴴ B X) = X⁻¹ (A⁻¹ B) X` is similar to `A⁻¹ B`
  have hsim : (Xᴴ * A * X)⁻¹ * (Xᴴ * B * X) = X⁻¹ * (A⁻¹ * B) * X := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ⁻¹, nonsing_inv_mul _ hXh, Matrix.one_mul]
  rw [charpoly_inv_sqrt_mul_mul_inv_sqrt hA B, hsim]
  simpa using (charpoly_units_conj' hX.unit (A⁻¹ * B)).symm

/-- For positive definite `A` and `B`, the congruence `C = A^(-1/2) B A^(-1/2)` is positive
definite. -/
private theorem posDef_inv_sqrt_mul_mul_inv_sqrt {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosDef := by
  have hS : IsUnit (CFC.sqrt A)⁻¹ :=
    isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 hA.isUnit_det_sqrt)
  simpa only [(isHermitian_inv_sqrt A).eq] using
    hB.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hS)

/-- The inverse of the congruence `A^(-1/2) B A^(-1/2)` has the characteristic polynomial of
`B⁻¹ * A`. -/
private theorem charpoly_inv_of_inv_sqrt_mul_mul_inv_sqrt {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)⁻¹.charpoly = (B⁻¹ * A).charpoly := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hA.isUnit_det_sqrt,
    charpoly_mul_comm, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- `δ(A, B)` is also the Frobenius norm of the logarithm of the inverse of
`A^(-1/2) B A^(-1/2)`, since `log C⁻¹ = -log C`. -/
private theorem riemDist_eq_norm_cfc_log_inv {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    riemDist A B = ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)⁻¹‖ := by
  rw [riemDist_def, (posDef_inv_sqrt_mul_mul_inv_sqrt hA hB).cfc_log_inv, norm_neg]

/-- **Inversion invariance**: `δ(A⁻¹, B⁻¹) = δ(A, B)`. -/
theorem riemDist_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A⁻¹ B⁻¹ = riemDist A B := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  refine riemDist_eq_norm_cfc_log_of_charpoly_eq hA.inv.posSemidef hB.inv.isHermitian
    (posDef_inv_sqrt_mul_mul_inv_sqrt hA hB).inv.isHermitian ?_
  rw [charpoly_inv_of_inv_sqrt_mul_mul_inv_sqrt hA B,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), charpoly_mul_comm]

/-- **Symmetry**: `δ(A, B) = δ(B, A)`. -/
theorem riemDist_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A B = riemDist B A := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  exact (riemDist_eq_norm_cfc_log_of_charpoly_eq hB.posSemidef hA.isHermitian
    (posDef_inv_sqrt_mul_mul_inv_sqrt hA hB).inv.isHermitian
    (charpoly_inv_of_inv_sqrt_mul_mul_inv_sqrt hA B)).symm

/-- The scalar inequality behind the infinitesimal bound: `e^(-x/2) [x, y; exp] e^(-y/2) ≥ 1` for
the divided difference `[x, y; exp]`. For `x ≠ y` the left side is `sinh u / u` with
`u = (y - x) / 2`, and for `x = y` it is `1`. -/
private theorem one_le_exp_mul_dslope_exp_mul_exp (x y : ℝ) :
    1 ≤ Real.exp (-x / 2) * dslope Real.exp x y * Real.exp (-y / 2) := by
  rcases eq_or_ne y x with rfl | hxy
  · have h0 : -y / 2 + y + -y / 2 = 0 := by ring
    rw [dslope_same, Real.deriv_exp, ← Real.exp_add, ← Real.exp_add, h0, Real.exp_zero]
  set u := (y - x) / 2 with hu_def
  have hu : u ≠ 0 := by simpa [hu_def, sub_eq_zero] using hxy
  have hkey : Real.exp (-x / 2) * dslope Real.exp x y * Real.exp (-y / 2) = Real.sinh u / u := by
    have hyx : y - x = 2 * u := by rw [hu_def]; ring
    have h1 : Real.exp (-x / 2) * Real.exp y * Real.exp (-y / 2) = Real.exp u := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hu_def]; ring
    have h2 : Real.exp (-x / 2) * Real.exp x * Real.exp (-y / 2) = Real.exp (-u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hu_def]; ring
    rw [dslope_of_ne _ hxy, slope_def_field, Real.sinh_eq, hyx, ← h1, ← h2]
    field_simp
  rw [hkey]
  rcases hu.lt_or_gt with h | h
  · rw [le_div_iff_of_neg h, one_mul]
    exact Real.sinh_le_self_iff.2 h.le
  · rw [le_div_iff₀ h, one_mul]
    exact Real.self_le_sinh_iff.2 h.le

/-- **The infinitesimal bound** behind the exponential metric increasing property: for Hermitian
`H` and `K`, `‖K‖_F ≤ ‖e^(-H/2) (D exp(H)(K)) e^(-H/2)‖_F`, where `D exp(H)(K)` is the derivative of
`t ↦ exp (H + t • K)` at `0`. -/
theorem IsHermitian.norm_le_norm_cfc_mul_deriv_cfc_exp_mul {H K : Matrix n n 𝕜}
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ‖K‖ ≤ ‖cfc (fun x ↦ Real.exp (-x / 2)) H * deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 *
      cfc (fun x ↦ Real.exp (-x / 2)) H‖ := by
  set U : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜)
  set E : Matrix n n 𝕜 := diagonal fun i ↦ ((Real.exp (-hH.eigenvalues i / 2) : ℝ) : 𝕜)
  set L : Matrix n n 𝕜 := TauCeti.loewnerMatrix Real.exp hH.eigenvalues
  set K' : Matrix n n 𝕜 := star U * K * U
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hE : cfc (fun x ↦ Real.exp (-x / 2)) H = U * E * star U := by
    rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [U, E, Function.comp_def]
  -- By the Daleckii–Krein formula the derivative is `U (L ⊙ K') Uᴴ`, so in the eigenbasis of `H`
  -- the matrix on the right is `E (L ⊙ K') E`.
  have hprod : cfc (fun x ↦ Real.exp (-x / 2)) H *
      deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 * cfc (fun x ↦ Real.exp (-x / 2)) H =
      U * (E * (L ⊙ K') * E) * star U := by
    have hD : deriv (fun t : ℝ ↦ cfc Real.exp (H + t • K)) 0 = U * (L ⊙ K') * star U :=
      (hH.hasDerivAt_cfc_add_smul hK fun x _ ↦ Real.differentiableAt_exp).deriv
    rw [hD, hE]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  have hUstar : star U ∈ unitaryGroup n 𝕜 := Unitary.star_mem hH.eigenvectorUnitary.property
  have hnormK : ‖K'‖ = ‖K‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact frobenius_norm_sq_conj_unitary U K hH.eigenvectorUnitary.property
  have hnormP : ‖U * (E * (L ⊙ K') * E) * star U‖ = ‖E * (L ⊙ K') * E‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using
      frobenius_norm_sq_conj_unitary (star U) (E * (L ⊙ K') * E) hUstar
  rw [hprod, hnormP, ← hnormK, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq]
  -- Entrywise, `E (L ⊙ K') E` multiplies `K'` by the factors `e^(-hᵢ/2) [hᵢ, hⱼ; exp] e^(-hⱼ/2)`.
  gcongr with i _ j _
  have hc := one_le_exp_mul_dslope_exp_mul_exp (hH.eigenvalues i) (hH.eigenvalues j)
  have hentry : (E * (L ⊙ K') * E) i j = ((Real.exp (-hH.eigenvalues i / 2) *
      dslope Real.exp (hH.eigenvalues i) (hH.eigenvalues j) *
      Real.exp (-hH.eigenvalues j / 2) : ℝ) : 𝕜) * K' i j := by
    simp only [E, L, diagonal_mul, mul_diagonal, hadamard_apply, TauCeti.loewnerMatrix_apply]
    push_cast
    ring
  rw [hentry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (zero_le_one.trans hc)]
  exact le_mul_of_one_le_left (norm_nonneg _) hc

end Matrix
