/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.WeightedGeometricMean
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference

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
`Matrix.IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul`: for Hermitian
`H` and `K`,

`‖K‖_F ≤ ‖e^(-H/2) (D exp(H)(K)) e^(-H/2)‖_F`,

where `D exp(H)(K)` is the derivative of `t ↦ exp (H + t • K)` at `0`. By the Daleckii–Krein
formula, in the eigenbasis of `H` with eigenvalues `hᵢ` the left side has entries `Kᵢⱼ` and the
right side `Kᵢⱼ sinh(uᵢⱼ) / uᵢⱼ` with `uᵢⱼ = (hⱼ - hᵢ) / 2` (the factor `1` where `hᵢ = hⱼ`), and
`sinh u / u ≥ 1` (`TauCeti.one_le_exp_mul_dslope_exp_mul_exp`). Its path form
`Matrix.IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_mul_cfc_of_hasDerivAt_exp` says that
along a path `γ = exp η` with `η` Hermitian, the invariant speed `‖γ^(-1/2) γ' γ^(-1/2)‖_F` bounds
`‖η'‖_F` from above.

## Geodesics and the exponential metric increasing property

Write `P = A^(-1/2) B A^(-1/2)`, so that `A #ₜ B = A^(1/2) P^t A^(1/2)` (`TauCeti.wgm`). By
congruence invariance, `δ(A #ₛ B, A #ₜ B) = δ(P^s, P^t) = ‖log P^(t - s)‖_F`, so
`δ(A #ₛ B, A #ₜ B) = |s - t| δ(A, B)` for all real `s` and `t` (`Matrix.riemDist_wgm_wgm`): the
weighted geometric means run along a curve of constant speed `δ(A, B)`, with
`δ(A, A #ₜ B) = |t| δ(A, B)` and `δ(A #ₜ B, B) = |1 - t| δ(A, B)`.

Along this curve `γ`, the invariant speed `‖γ^(-1/2) γ' γ^(-1/2)‖_F` is constantly `δ(A, B)`, so by
the path form of the infinitesimal bound the logarithm `log γ` moves at Frobenius speed at most
`δ(A, B)`. The mean value inequality then gives the **exponential metric increasing property**
`‖log A - log B‖_F ≤ δ(A, B)` (`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_riemDist`). Since the
Frobenius norm comes from an inner product, it is strictly convex, and this inequality forces
uniqueness of the geodesic: a positive definite `X` with `δ(A, X) = t δ(A, B)` and
`δ(X, B) = (1 - t) δ(A, B)` is `A #ₜ B` (`Matrix.eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul`).

The square root is `CFC.sqrt` and the logarithm `cfc Real.log`; the Frobenius norm is Mathlib's
`Matrix.frobeniusNormedAddCommGroup`, available through `open scoped Matrix.Norms.Frobenius`.

## References

* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrices and Generalizations*, 2nd ed., Springer (2016), Section 1.1, (1.11).
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Chapter 6
  (Sections 6.1 and 6.2: the Riemannian metric, the exponential metric increasing property, its
  infinitesimal form, the invariance of the distance and the geodesic `t ↦ A #ₜ B`).
-/

public section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder Topology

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

/-- The distance `δ(A, B)` is `‖log Y‖_F` for every Hermitian matrix `Y` with the characteristic
polynomial of `A⁻¹ * B`. -/
theorem riemDist_eq_norm_cfc_log_of_charpoly_eq {A B Y : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.IsHermitian) (hY : Y.IsHermitian) (h : Y.charpoly = (A⁻¹ * B).charpoly) :
    riemDist A B = ‖cfc Real.log Y‖ := by
  rw [riemDist_def]
  exact (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_eq_of_charpoly_eq hY
    ((hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B).trans h.symm) Real.log

/-- **The eigenvalue formula**: `δ(A, B)² = ∑ᵢ (log λᵢ)²` over the eigenvalues `λᵢ` of `A⁻¹ * B`,
the roots of its characteristic polynomial counted with multiplicity. -/
theorem riemDist_sq_eq_sum_roots {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    riemDist A B ^ 2 =
      ((A⁻¹ * B).charpoly.roots.map fun z ↦ Real.log (RCLike.re z) ^ 2).sum := by
  rw [riemDist_def,
    (isHermitian_inv_sqrt_mul_mul_inv_sqrt A hB).frobenius_norm_cfc_sq_eq_sum_roots,
    hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B]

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
  rw [hA.charpoly_inv_sqrt_mul_mul_inv_sqrt B, hsim]
  simpa using (charpoly_units_conj' hX.unit (A⁻¹ * B)).symm

/-- `δ(A, B)` is also the Frobenius norm of the logarithm of the inverse of
`A^(-1/2) B A^(-1/2)`, since `log C⁻¹ = -log C`. -/
private theorem riemDist_eq_norm_cfc_log_inv {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    riemDist A B = ‖cfc Real.log ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)⁻¹‖ := by
  rw [riemDist_def, (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).cfc_log_inv, norm_neg]

/-- **Inversion invariance**: `δ(A⁻¹, B⁻¹) = δ(A, B)`. -/
theorem riemDist_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A⁻¹ B⁻¹ = riemDist A B := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  refine riemDist_eq_norm_cfc_log_of_charpoly_eq hA.inv.posSemidef hB.inv.isHermitian
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).inv.isHermitian ?_
  rw [hA.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt B,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), charpoly_mul_comm]

/-- **Symmetry**: `δ(A, B) = δ(B, A)`. -/
theorem riemDist_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A B = riemDist B A := by
  rw [riemDist_eq_norm_cfc_log_inv hA hB]
  exact (riemDist_eq_norm_cfc_log_of_charpoly_eq hB.posSemidef hA.isHermitian
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).inv.isHermitian
    (hA.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt B)).symm

/-- **The infinitesimal bound** behind the exponential metric increasing property: for Hermitian
`H` and `K`, `‖K‖_F ≤ ‖e^(-H/2) (D exp(H)(K)) e^(-H/2)‖_F`, where `D exp(H)(K)` is the derivative of
`t ↦ exp (H + t • K)` at `0`. -/
theorem IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul
    {H K : Matrix n n 𝕜} (hH : H.IsHermitian) (hK : K.IsHermitian) :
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
  have hnormK : ‖K'‖ = ‖K‖ := by
    rw [UnitaryGroup.frobenius_norm_mul_right, ← Unitary.coe_star,
      UnitaryGroup.frobenius_norm_mul_left]
  have hnormP : ‖U * (E * (L ⊙ K') * E) * star U‖ = ‖E * (L ⊙ K') * E‖ := by
    rw [← Unitary.coe_star, UnitaryGroup.frobenius_norm_mul_right,
      UnitaryGroup.frobenius_norm_mul_left]
  rw [hprod, hnormP, ← hnormK, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq]
  -- Entrywise, `E (L ⊙ K') E` multiplies `K'` by the factors `e^(-hᵢ/2) [hᵢ, hⱼ; exp] e^(-hⱼ/2)`.
  gcongr with i _ j _
  have hc := TauCeti.one_le_exp_mul_dslope_exp_mul_exp (hH.eigenvalues i) (hH.eigenvalues j)
  have hentry : (E * (L ⊙ K') * E) i j = ((Real.exp (-hH.eigenvalues i / 2) *
      dslope Real.exp (hH.eigenvalues i) (hH.eigenvalues j) *
      Real.exp (-hH.eigenvalues j / 2) : ℝ) : 𝕜) * K' i j := by
    simp only [E, L, diagonal_mul, mul_diagonal, hadamard_apply, TauCeti.loewnerMatrix_apply]
    push_cast
    ring
  rw [hentry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (zero_le_one.trans hc)]
  exact le_mul_of_one_le_left (norm_nonneg _) hc

/-! ### Geodesics -/

/-- **Distance between real powers**: `δ(P ^ s, P ^ t) = |s - t| ‖log P‖_F` for positive definite
`P`. -/
theorem PosDef.riemDist_rpow_rpow {P : Matrix n n 𝕜} (hP : P.PosDef) (s t : ℝ) :
    riemDist (P ^ s) (P ^ t) = |s - t| * ‖cfc Real.log P‖ := by
  have hPs := hP.isStrictlyPositive
  have hrpow (r : ℝ) : (P ^ r).PosDef := isStrictlyPositive_iff_posDef.1 (hPs.rpow P r)
  have hinv : (P ^ s)⁻¹ * P ^ t = P ^ (t - s) := by
    rw [nonsing_inv_eq_ringInverse, CFC.inverse_rpow P s hPs, ← CFC.rpow_add hPs.isUnit,
      neg_add_eq_sub]
  rw [riemDist_eq_norm_cfc_log_of_charpoly_eq (hrpow s).posSemidef (hrpow t).isHermitian
    (hrpow (t - s)).isHermitian (by rw [hinv]), hP.rpow_eq_exp_smul_cfc_log,
    (isHermitian_iff_isSelfAdjoint.2 ((IsSelfAdjoint.all (t - s)).smul
      (cfc_predicate Real.log P))).cfc_log_exp, norm_smul, Real.norm_eq_abs, abs_sub_comm]

/-- The weighted geometric mean `A #ᵣ B` is the congruence by `A^(1/2)` of the real power `P ^ r`
of `P = A^(-1/2) B A^(-1/2)`. -/
private theorem wgm_eq_conjTranspose_mul_rpow_mul {A B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (r : ℝ) : TauCeti.wgm r A B =
      (CFC.sqrt A)ᴴ * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) ^ r * CFC.sqrt A := by
  rw [TauCeti.wgm_eq_sqrt_mul_rpow_mul_sqrt r hB.nonneg,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq, nonsing_inv_eq_ringInverse]

/-- **The weighted geometric means are a constant-speed geodesic**:
`δ(A #ₛ B, A #ₜ B) = |s - t| δ(A, B)` for positive definite `A`, `B` and all real `s`, `t`. -/
theorem riemDist_wgm_wgm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (s t : ℝ) :
    riemDist (TauCeti.wgm s A B) (TauCeti.wgm t A B) = |s - t| * riemDist A B := by
  have hS : (CFC.sqrt A).PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  have hP := (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).isStrictlyPositive
  rw [wgm_eq_conjTranspose_mul_rpow_mul hB.posSemidef,
    wgm_eq_conjTranspose_mul_rpow_mul hB.posSemidef,
    riemDist_conjTranspose_mul_mul (isStrictlyPositive_iff_posDef.1 (hP.rpow _ s)).posSemidef
      (isStrictlyPositive_iff_posDef.1 (hP.rpow _ t)).isHermitian hS.isUnit,
    (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).riemDist_rpow_rpow, riemDist_def]

/-- The distance from `A` to `A #ₜ B` is `|t| δ(A, B)`. -/
theorem riemDist_left_wgm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    riemDist A (TauCeti.wgm t A B) = |t| * riemDist A B := by
  have h := riemDist_wgm_wgm hA hB 0 t
  rwa [TauCeti.wgm_zero hA.posSemidef.nonneg hB.isHermitian.isSelfAdjoint, zero_sub,
    abs_neg] at h

/-- The distance from `A #ₜ B` to `B` is `|1 - t| δ(A, B)`. -/
theorem riemDist_wgm_right {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    riemDist (TauCeti.wgm t A B) B = |1 - t| * riemDist A B := by
  have h := riemDist_wgm_wgm hA hB t 1
  rwa [TauCeti.wgm_one hA.isStrictlyPositive hB.isHermitian.isSelfAdjoint, abs_sub_comm] at h

/-! ### The exponential metric increasing property -/

/-- **The path form of the infinitesimal bound**: if a path `η` is Hermitian at time `t` with a
Hermitian derivative `η'` there, then `‖η'‖_F` is at most the invariant speed
`‖γ^(-1/2) γ' γ^(-1/2)‖_F` of `γ = exp η` at time `t`, where `γ^(-1/2) = e^(-η/2)`. -/
theorem IsHermitian.frobenius_norm_le_frobenius_norm_cfc_mul_mul_cfc_of_hasDerivAt_exp
    {η : ℝ → Matrix n n 𝕜} {η' γ' : Matrix n n 𝕜} {t : ℝ} (hH : (η t).IsHermitian)
    (hK : η'.IsHermitian) (hη : HasDerivAt η η' t) (hγ : HasDerivAt (fun s ↦ exp (η s)) γ' t) :
    ‖η'‖ ≤
      ‖cfc (fun x ↦ Real.exp (-x / 2)) (η t) * γ' * cfc (fun x ↦ Real.exp (-x / 2)) (η t)‖ := by
  -- By the chain rule, `γ'` is the derivative of `exp` at `η t` in the direction `η'`, which is
  -- also the derivative of `h ↦ exp (η t + h • η')` at `0`.
  have hexp : DifferentiableAt ℝ (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) (η t) :=
    open scoped Matrix.Norms.Elementwise in
    (TauCeti.contDiff_matrix_exp (𝕜 := ℝ) (k := 1)).differentiable one_ne_zero _
  have hline : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp (η t + h • η')) γ' 0 := by
    rw [hγ.unique (hexp.hasFDerivAt.comp_hasDerivAt t hη)]
    refine hexp.hasFDerivAt.comp_hasDerivAt_of_eq 0 ?_ (by simp)
    exact (((hasDerivAt_id (0 : ℝ)).smul_const η').const_add (η t)).congr_deriv (one_smul _ _)
  have hcfc (h : ℝ) : cfc Real.exp (η t + h • η') = NormedSpace.exp (η t + h • η') := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    exact CFC.real_exp_eq_normedSpace_exp
      (hH.isSelfAdjoint.add ((IsSelfAdjoint.all h).smul hK.isSelfAdjoint))
  have hderiv : deriv (fun h : ℝ ↦ cfc Real.exp (η t + h • η')) 0 = γ' := by
    simpa only [hcfc] using hline.deriv
  simpa only [hderiv] using hH.frobenius_norm_le_frobenius_norm_cfc_mul_deriv_cfc_exp_mul hK

/-- The Frobenius speed of the logarithm of a curve in the positive definite cone is bounded
by its affine-invariant speed. It suffices that the curve stay in the cone near `t`.
If its logarithm is not differentiable there, the left side vanishes by convention. -/
theorem frobenius_norm_deriv_cfc_log_le (γ : ℝ → Matrix n n 𝕜) {t : ℝ}
    (hp : ∀ᶠ s in 𝓝 t, (γ s).PosDef) :
    ‖deriv (fun s ↦ cfc Real.log (γ s)) t‖ ≤
      ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ := by
  let η := fun s ↦ cfc Real.log (γ s)
  by_cases hd : DifferentiableAt ℝ η t
  case neg =>
    exact (congrArg norm (deriv_zero_of_not_differentiableAt hd)).trans_le
      (norm_zero.trans_le (norm_nonneg _))
  have hη : ∀ s, (η s).IsHermitian := fun s ↦
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (γ s))
  have hK : (deriv η t).IsHermitian := by
    apply isHermitian_iff_isSelfAdjoint.mpr
    refine (deriv.star (f := η) (x := t)).symm.trans ?_
    exact congrArg (fun f ↦ deriv f t) (funext fun s ↦ (hη s).isSelfAdjoint.star_eq)
  have hexp_eq {M : Matrix n n 𝕜} (h : M.IsHermitian) : cfc Real.exp M = exp M := by
    open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
      exact CFC.real_exp_eq_normedSpace_exp h.isSelfAdjoint
  have ht := hp.self_of_nhds
  have he : cfc (fun x ↦ Real.exp (-x / 2)) (η t) = (CFC.sqrt (γ t))⁻¹ := by
    have hs := (hη t).smul (IsSelfAdjoint.all (-(1 / 2) : ℝ))
    rw [CFC.sqrt_eq_rpow, ht.rpow_eq_exp_smul_cfc_log, ← Matrix.exp_neg, ← neg_smul]
    refine Eq.trans ?_ (hexp_eq hs)
    refine Eq.trans ?_ (cfc_comp_const_mul (-(1 / 2)) Real.exp (η t)
      (ha := (hη t).isSelfAdjoint))
    exact cfc_congr fun x _ ↦ congrArg Real.exp (by ring)
  have hγ : HasDerivAt (fun s ↦ exp (η s)) (deriv γ t) t := by
    have hexp := (exp_analytic (𝕂 := ℝ) (η t)).differentiableAt.hasFDerivAt
    have h := hexp.comp_hasDerivAt t hd.hasDerivAt
    have hdγ := h.congr_of_eventuallyEq (hp.mono fun s hs ↦ hs.exp_cfc_log.symm)
    exact h.congr_deriv hdγ.deriv.symm
  rw [← he]
  exact (hη t).frobenius_norm_le_frobenius_norm_cfc_mul_mul_cfc_of_hasDerivAt_exp hK
    hd.hasDerivAt hγ

/-- Congruence by an invertible matrix preserves the affine-invariant speed at a positive
definite matrix, for any velocity matrix `V`. -/
theorem PosDef.frobenius_norm_inv_sqrt_mul_conjTranspose_mul_mul_mul_inv_sqrt
    {A X : Matrix n n 𝕜} (hA : A.PosDef) (hX : IsUnit X) (V : Matrix n n 𝕜) :
    ‖(CFC.sqrt (Xᴴ * A * X))⁻¹ * (Xᴴ * V * X) * (CFC.sqrt (Xᴴ * A * X))⁻¹‖ =
      ‖(CFC.sqrt A)⁻¹ * V * (CFC.sqrt A)⁻¹‖ := by
  let P := Xᴴ * A * X
  have hP : P.PosDef := hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hX)
  have hstar := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  -- The normalized factor is unitary since P is the Gram matrix of √A X.
  let U := (CFC.sqrt P)⁻¹ * Xᴴ * CFC.sqrt A
  have hU : U ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [U, conjTranspose_mul, hstar, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    simpa only [P, Matrix.mul_assoc] using hP.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  have hvel : (CFC.sqrt P)⁻¹ * (Xᴴ * V * X) * (CFC.sqrt P)⁻¹ =
      U * ((CFC.sqrt A)⁻¹ * V * (CFC.sqrt A)⁻¹) * Uᴴ := by
    simp only [U, conjTranspose_mul, hstar, conjTranspose_conjTranspose,
      (isHermitian_inv_sqrt P).eq, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hA.isUnit_det_sqrt,
      nonsing_inv_mul_cancel_left _ _ hA.isUnit_det_sqrt]
  exact (congrArg norm hvel).trans (UnitaryGroup.frobenius_norm_conj ⟨U, hU⟩ _)

/-- The curve `γ(t) = Xᴴ exp(tH) X` has constant affine-invariant speed `‖H‖` for
Hermitian `H` and invertible `X`. -/
theorem IsHermitian.frobenius_norm_inv_sqrt_mul_deriv_conjTranspose_mul_exp_smul_mul_mul_inv_sqrt
    {H X : Matrix n n 𝕜} (hH : H.IsHermitian) (hX : IsUnit X) (t : ℝ) :
    let γ := fun s : ℝ ↦ Xᴴ * NormedSpace.exp (s • H) * X
    ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ = ‖H‖ := by
  intro γ
  have hd : HasDerivAt γ (Xᴴ * (NormedSpace.exp (t • H) * H) * X) t :=
    ((hasDerivAt_exp_smul_const H t).const_mul Xᴴ).mul_const X
  let P := NormedSpace.exp (t • H)
  have hP : P.PosDef := (hH.smul (IsSelfAdjoint.all t)).posDef_exp
  have hcomm : Commute (CFC.sqrt P) H := ((Commute.refl H).smul_right t).exp_right.symm.cfcSqrt
  have hvel : P * H = CFC.sqrt P * (H * CFC.sqrt P) := by
    rw [← hcomm.eq, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  rw [hd.deriv, hP.frobenius_norm_inv_sqrt_mul_conjTranspose_mul_mul_mul_inv_sqrt hX,
    hvel, nonsing_inv_mul_cancel_left _ _ hP.isUnit_det_sqrt,
    mul_nonsing_inv_cancel_right _ _ hP.isUnit_det_sqrt]

/-- **The exponential metric increasing property**: `‖log A - log B‖_F ≤ δ(A, B)` for positive
definite `A` and `B`. -/
theorem frobenius_norm_cfc_log_sub_cfc_log_le_riemDist {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) : ‖cfc Real.log A - cfc Real.log B‖ ≤ riemDist A B := by
  set S := CFC.sqrt A
  have hS : S.PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  have hP : (S⁻¹ * B * S⁻¹).PosDef := hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB
  set L := cfc Real.log (S⁻¹ * B * S⁻¹) with hLdef
  have hL : L.IsHermitian := isHermitian_iff_isSelfAdjoint.2 (cfc_predicate _ _)
  -- The geodesic `γ t = S e^(t L) S = A #ₜ B` from `A` to `B`, and its logarithm `η`.
  set γ : ℝ → Matrix n n 𝕜 := fun t ↦ S * exp (t • L) * S
  have hγpos (t : ℝ) : (γ t).PosDef := by
    simpa [γ, hS.isHermitian.eq] using
      (isHermitian_iff_isSelfAdjoint.2 ((IsSelfAdjoint.all t).smul hL.isSelfAdjoint)).posDef_exp
        |>.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hS.isUnit)
  have hγ (t : ℝ) : HasDerivAt γ (S * (exp (t • L) * L) * S) t :=
    ((hasDerivAt_exp_smul_const L t).const_mul S).mul_const S
  set η : ℝ → Matrix n n 𝕜 := fun t ↦ cfc Real.log (γ t)
  -- `η` is differentiable, since the logarithm is smooth on the positive definite matrices.
  have hη (t : ℝ) : HasDerivAt η (deriv η t) t := by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
    have hlog := ((contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := 1)).restrict_scalars ℝ)
      |>.differentiableOn one_ne_zero (γ t) (hγpos t)
    exact (hlog.hasFDerivWithinAt.comp_hasDerivWithinAt t (hγ t).hasDerivWithinAt
      (fun s _ ↦ hγpos s) |>.hasDerivAt Filter.univ_mem).differentiableAt.hasDerivAt
  -- The speed of `η` is at most the invariant speed `‖L‖_F = δ(A, B)` of `γ`.
  have hbound (t : ℝ) : ‖deriv η t‖ ≤ ‖L‖ := by
    refine (frobenius_norm_deriv_cfc_log_le γ (.of_forall hγpos)).trans_eq ?_
    simpa only [hS.isHermitian.eq] using
      hL.frobenius_norm_inv_sqrt_mul_deriv_conjTranspose_mul_exp_smul_mul_mul_inv_sqrt hS.isUnit t
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := η) (a := 0) (b := 1)
    (fun t _ ↦ (hη t).hasDerivWithinAt) (fun t _ ↦ hbound t) 1 ⟨zero_le_one, le_rfl⟩
  -- The endpoints: `γ 0 = A` and `γ 1 = B`.
  have h0 : η 0 = cfc Real.log A := by
    simp [η, γ, S, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have h1 : η 1 = cfc Real.log B := by
    have hdet := (isUnit_iff_isUnit_det S).1 hS.isUnit
    have hγ1 : γ 1 = B := by
      simp only [γ, one_smul, hLdef, hP.exp_cfc_log]
      rw [Matrix.mul_assoc S⁻¹, mul_nonsing_inv_cancel_left _ _ hdet,
        nonsing_inv_mul_cancel_right _ _ hdet]
    simp only [η, hγ1]
  rw [norm_sub_rev, ← h0, ← h1, riemDist_def]
  simpa using hmvt

/-- **Uniqueness of the geodesic**: a positive definite `X` with `δ(A, X) = t δ(A, B)` and
`δ(X, B) = (1 - t) δ(A, B)` is the weighted geometric mean `A #ₜ B`. -/
theorem eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul {A B X : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hX : X.PosDef) {t : ℝ} (hAX : riemDist A X = t * riemDist A B)
    (hXB : riemDist X B = (1 - t) * riemDist A B) : X = TauCeti.wgm t A B := by
  -- Congruence by `T = A^(-1/2)` moves `A` to `1`, `X` to `X'` and `B` to `P`.
  set S := CFC.sqrt A
  set T := S⁻¹
  have hS : S.PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  have hdet := (isUnit_iff_isUnit_det S).1 hS.isUnit
  have hT : T.IsHermitian := isHermitian_inv_sqrt A
  have hTu : IsUnit T := isUnit_nonsing_inv_iff.2 hS.isUnit
  have hTA : Tᴴ * A * T = 1 := hA.conjTranspose_inv_sqrt_mul_mul_inv_sqrt
  have hTinj := mulVec_injective_iff_isUnit.2 hTu
  have hX' : (Tᴴ * X * T).PosDef := hX.conjTranspose_mul_mul_same hTinj
  have hP : (Tᴴ * B * T).PosDef := hB.conjTranspose_mul_mul_same hTinj
  have hdAX := riemDist_conjTranspose_mul_mul hA.posSemidef hX.isHermitian hTu
  have hdXB := riemDist_conjTranspose_mul_mul hX.posSemidef hB.isHermitian hTu
  have hdAB := riemDist_conjTranspose_mul_mul hA.posSemidef hB.isHermitian hTu
  rw [hTA, riemDist_one_left] at hdAX hdAB
  set a := cfc Real.log (Tᴴ * X * T)
  set b := cfc Real.log (Tᴴ * B * T)
  -- In logarithmic coordinates, `‖a‖ = t ‖b‖` and `‖a - b‖ ≤ (1 - t) ‖b‖`; the triangle
  -- inequality is then an equality, and strict convexity puts `a` on the segment from `0` to `b`.
  have hab := frobenius_norm_cfc_log_sub_cfc_log_le_riemDist hX' hP
  rw [hdXB, hXB, ← hdAB] at hab
  have ha : ‖a‖ = t * ‖b‖ := by rw [hdAX, hAX, hdAB]
  have hab' : ‖a - b‖ = (1 - t) * ‖b‖ := by
    refine le_antisymm hab ?_
    have := norm_sub_norm_le b a
    rw [norm_sub_rev] at this
    linarith
  have hline := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := (0 : Matrix n n 𝕜)) (y := a)
    (z := b) (r := t) (by rw [dist_zero_left, dist_zero_left, ha])
    (by rw [dist_zero_left, dist_eq_norm, hab'])
  rw [AffineMap.lineMap_apply_module, smul_zero, zero_add] at hline
  -- So `X' = exp (t • log P) = P ^ t`, and congruence by `S` gives `X = A #ₜ B`.
  have hX'eq : Tᴴ * X * T = (Tᴴ * B * T) ^ t := by
    rw [← hX'.exp_cfc_log, hP.rpow_eq_exp_smul_cfc_log]
    exact congrArg exp hline
  calc X = Sᴴ * (Tᴴ * X * T) * S := by
        rw [hT.eq, hS.isHermitian.eq, Matrix.mul_assoc T, mul_nonsing_inv_cancel_left _ _ hdet,
          nonsing_inv_mul_cancel_right _ _ hdet]
    _ = TauCeti.wgm t A B := by
        rw [hX'eq, wgm_eq_conjTranspose_mul_rpow_mul hB.posSemidef, hT.eq]

end Matrix
