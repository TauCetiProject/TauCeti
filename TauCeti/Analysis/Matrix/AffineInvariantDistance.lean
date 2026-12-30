/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Exponential.ContDiff
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.WeightedGeometricMean
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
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

For a positive definite `A`, the distance `B ↦ δ(A, B)` is continuous on the positive definite
matrices (`Matrix.PosDef.continuousOn_riemDist`).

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

The **length** of a path `γ` of positive definite matrices on `[0, 1]` is the integral of its
invariant speed, `∫₀¹ ‖γ^(-1/2) γ' γ^(-1/2)‖_F dt` (`Matrix.pathLength`). By the path form of the
infinitesimal bound, `log γ` moves at Frobenius speed at most the invariant speed of `γ`, so
`‖log γ(1) - log γ(0)‖_F ≤ pathLength γ`
(`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_pathLength`). Along the geodesic `t ↦ A #ₜ B` the
invariant speed is constantly `δ(A, B)` (its derivative is `Matrix.PosDef.hasDerivAt_wgm`), so
its length is `δ(A, B)` (`Matrix.pathLength_wgm`), and the bound along it is the **exponential
metric increasing property**
`‖log A - log B‖_F ≤ δ(A, B)` (`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_riemDist`). Since the
Frobenius norm comes from an inner product, it is strictly convex, and this inequality forces
uniqueness of the geodesic: a positive definite `X` with `δ(A, X) = t δ(A, B)` and
`δ(X, B) = (1 - t) δ(A, B)` is `A #ₜ B` (`Matrix.eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul`).

## Length minimization and the metric axioms

The invariant speed, and hence path length, is unchanged by a congruence `γ ↦ Xᴴ γ X` with `X`
invertible (`Matrix.frobenius_norm_inv_sqrt_conjTranspose_mul_mul`,
`Matrix.pathLength_conjTranspose_mul_mul`): `(XᴴPX)^(-1/2) Xᴴ P^(1/2)` is unitary. Moving the
starting point to `1` by a congruence, the logarithm bound gives that every path from `A` to `B`
of positive definite matrices that is continuous on `[0, 1]`, differentiable on `(0, 1)` and has
integrable invariant speed (in particular every `C¹` path) has length at least `δ(A, B)`
(`Matrix.riemDist_le_pathLength`, and `Matrix.riemDist_le_pathLength_of_contDiffOn` for `C¹`
paths). So `δ(A, B)` is the least length of such a path from `A` to `B`, attained by the
geodesic. Moving `A` to `1` in the same way, the
exponential metric increasing property for `δ(B, C)` and the triangle inequality of the Frobenius
norm give the triangle inequality `δ(A, C) ≤ δ(A, B) + δ(B, C)` (`Matrix.riemDist_triangle`), and
uniqueness of the geodesic gives definiteness, `δ(A, B) = 0 ↔ A = B`
(`Matrix.riemDist_eq_zero_iff`).

The square root is `CFC.sqrt` and the logarithm `cfc Real.log`; the Frobenius norm is Mathlib's
`Matrix.frobeniusNormedAddCommGroup`, available through `open scoped Matrix.Norms.Frobenius`.

## References

* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrices and Generalizations*, 2nd ed., Springer (2016), Section 1.1, (1.11).
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Chapter 6
  (Sections 6.1 and 6.2: the Riemannian metric, path length, the exponential metric increasing
  property, its infinitesimal form, the invariance of the distance and the geodesic
  `t ↦ A #ₜ B`).
-/

public section

noncomputable section

open NormedSpace Set MeasureTheory
open scoped Topology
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

/-- For a positive definite `A`, the affine-invariant distance `B ↦ δ(A, B)` is continuous on the
positive definite matrices. -/
theorem PosDef.continuousOn_riemDist {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ContinuousOn (riemDist A) {B | B.PosDef} := by
  -- Smoothness of the logarithm is stated for the operator norm, which has the same topology.
  have hlog : ContinuousOn (cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜) {P | P.PosDef} := by
    open scoped Matrix.Norms.L2Operator in
    exact (contDiffOn_cfc_log (k := 0)).continuousOn
  have hconj : Continuous fun B : Matrix n n 𝕜 ↦ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
    fun_prop
  have hmaps : MapsTo (fun B ↦ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) {B | B.PosDef}
      {P : Matrix n n 𝕜 | P.PosDef} :=
    fun _ hB ↦ hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB
  exact (hlog.comp hconj.continuousOn hmaps).norm.congr fun B _ ↦ riemDist_def A B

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

/-- From a matrix `A` that is not positive definite, the distance is the junk value `0`, since
the inverse square root of `A` is `0`. -/
theorem riemDist_eq_zero_of_not_posDef {A : Matrix n n 𝕜} (hA : ¬A.PosDef) (B : Matrix n n 𝕜) :
    riemDist A B = 0 := by
  rw [riemDist_def, inv_sqrt_eq_zero_of_not_posDef hA, Matrix.mul_zero, cfc_apply_zero,
    Real.log_zero, map_zero, norm_zero]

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

/-- **The weighted geometric means are a constant-speed geodesic**:
`δ(A #ₛ B, A #ₜ B) = |s - t| δ(A, B)` for positive definite `A`, `B` and all real `s`, `t`. -/
theorem riemDist_wgm_wgm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (s t : ℝ) :
    riemDist (TauCeti.wgm s A B) (TauCeti.wgm t A B) = |s - t| * riemDist A B := by
  have hS : (CFC.sqrt A).PosDef := isStrictlyPositive_iff_posDef.1 (hA.isStrictlyPositive.sqrt A)
  have hP := (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB).isStrictlyPositive
  rw [hB.posSemidef.wgm_eq_conjTranspose_mul_rpow_mul,
    hB.posSemidef.wgm_eq_conjTranspose_mul_rpow_mul,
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

/-! ### Path length and the exponential metric increasing property -/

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

/-- The **length** `∫₀¹ ‖γ(t)^(-1/2) γ'(t) γ(t)^(-1/2)‖_F dt` of a path `γ` of positive definite
matrices on `[0, 1]` for the invariant Riemannian metric: the integral over `[0, 1]` of its
invariant speed.

The definition accepts any `γ`, using the two-sided `deriv` (`0` where `γ` is not differentiable)
and the junk inverse square root `0` where `γ t` is not positive definite. The value is meaningful
only for paths that are positive definite and differentiable almost everywhere on `[0, 1]` with
integrable invariant speed; otherwise it is junk, for instance `0` when the speed is not
integrable. -/
def pathLength (γ : ℝ → Matrix n n 𝕜) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖

theorem pathLength_def (γ : ℝ → Matrix n n 𝕜) :
    pathLength γ = ∫ t in (0 : ℝ)..1, ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ :=
  (rfl)

/-- Path length is nonnegative. -/
theorem pathLength_nonneg (γ : ℝ → Matrix n n 𝕜) : 0 ≤ pathLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- A constant path has length `0`. -/
@[simp]
theorem pathLength_const (A : Matrix n n 𝕜) : pathLength (fun _ ↦ A) = 0 := by
  -- `simp` does not see through the Frobenius instances here, so `deriv_const` is applied by hand.
  have h (t : ℝ) : deriv (fun _ : ℝ ↦ A) t = 0 := deriv_const t A
  simp only [pathLength_def, h, Matrix.mul_zero, Matrix.zero_mul, norm_zero,
    intervalIntegral.integral_zero]

/-- Along a path `γ` that is differentiable at `t` and positive definite near `t`, the logarithm
moves at Frobenius speed at most the invariant speed `‖γ(t)^(-1/2) γ'(t) γ(t)^(-1/2)‖_F`. -/
private theorem norm_deriv_cfc_log_comp_le {γ : ℝ → Matrix n n 𝕜} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hpos : ∀ᶠ s in 𝓝 t, (γ s).PosDef) :
    ‖deriv (fun s ↦ cfc Real.log (γ s)) t‖ ≤
      ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ := by
  have hη := (hγ.matrix_cfc_log hpos).hasDerivAt
  have hηH (s : ℝ) : (cfc Real.log (γ s)).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.2 (cfc_predicate _ _)
  -- The derivative of the Hermitian path `log γ` is Hermitian.
  have hη'H : (deriv (fun s ↦ cfc Real.log (γ s)) t).IsHermitian := by
    have h := hη.star
    simp only [star_eq_conjTranspose, fun s ↦ (hηH s).eq] at h
    exact (hη.unique h).symm
  have hexp : HasDerivAt (fun s ↦ exp (cfc Real.log (γ s))) (deriv γ t) t :=
    hγ.hasDerivAt.congr_of_eventuallyEq (hpos.mono fun s hs ↦ hs.exp_cfc_log)
  have h := (hηH t).frobenius_norm_le_frobenius_norm_cfc_mul_mul_cfc_of_hasDerivAt_exp hη'H hη hexp
  rwa [← (hηH t).inv_sqrt_exp, hpos.self_of_nhds.exp_cfc_log] at h

/-- **The logarithm moves its endpoints by at most the path length**: for a path `γ` of positive
definite matrices that is continuous on `[0, 1]`, differentiable on `(0, 1)` and has integrable
invariant speed, `‖log γ(1) - log γ(0)‖_F ≤ pathLength γ`. -/
theorem frobenius_norm_cfc_log_sub_cfc_log_le_pathLength {γ : ℝ → Matrix n n 𝕜}
    (hcont : ContinuousOn γ (Icc 0 1)) (hdiff : DifferentiableOn ℝ γ (Ioo 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).PosDef)
    (hint : IntervalIntegrable (fun t ↦ ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖)
      volume 0 1) :
    ‖cfc Real.log (γ 1) - cfc Real.log (γ 0)‖ ≤ pathLength γ := by
  have hnhds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᶠ s in 𝓝 t, (γ s).PosDef :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  have hdt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ γ t :=
    hdiff.differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  refine norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one ?_
    (fun t ht ↦ ((hdt ht).matrix_cfc_log (hnhds ht)).differentiableWithinAt)
    (Filter.Eventually.of_forall fun t ht ↦ norm_deriv_cfc_log_comp_le (hdt ht) (hnhds ht)) hint
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact (contDiffOn_cfc_log (n := n) (𝕜 := 𝕜) (k := 0)).continuousOn.comp hcont hpos

/-- **Congruence invariance of the invariant speed**: for invertible `X` and any `P` and `Y`,
`‖(XᴴPX)^(-1/2) (XᴴYX) (XᴴPX)^(-1/2)‖_F = ‖P^(-1/2) Y P^(-1/2)‖_F`. Off the positive definite
`P` both sides are `0`, as the inverse square roots are the junk value `0`. -/
theorem frobenius_norm_inv_sqrt_conjTranspose_mul_mul {P X : Matrix n n 𝕜} (hX : IsUnit X)
    (Y : Matrix n n 𝕜) :
    ‖(CFC.sqrt (Xᴴ * P * X))⁻¹ * (Xᴴ * Y * X) * (CFC.sqrt (Xᴴ * P * X))⁻¹‖ =
      ‖(CFC.sqrt P)⁻¹ * Y * (CFC.sqrt P)⁻¹‖ := by
  by_cases hP : P.PosDef
  swap
  · have hQ : ¬(Xᴴ * P * X).PosDef := by
      rwa [← star_eq_conjTranspose, Matrix.IsUnit.posDef_star_left_conjugate_iff hX]
    simp only [inv_sqrt_eq_zero_of_not_posDef hP, inv_sqrt_eq_zero_of_not_posDef hQ,
      Matrix.mul_zero, Matrix.zero_mul]
  have hQ : (Xᴴ * P * X).PosDef := hP.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hX)
  set R := (CFC.sqrt (Xᴴ * P * X))⁻¹
  set S := CFC.sqrt P
  have hS : S.PosDef := isStrictlyPositive_iff_posDef.1 (hP.isStrictlyPositive.sqrt P)
  have hdet := (isUnit_iff_isUnit_det S).1 hS.isUnit
  have hR : R.IsHermitian := isHermitian_inv_sqrt _
  -- By the polar decomposition of `S X`, `W = S X R` is unitary, and it conjugates one side into
  -- the other.
  obtain ⟨u, hu⟩ := hX.exists_unitary_mul_sqrt_star_left_conjugate hP.isStrictlyPositive
  rw [star_eq_conjTranspose] at hu
  have hW : S * X * R = u := by
    rw [← hu, Matrix.mul_assoc, mul_nonsing_inv _ hQ.isUnit_det_sqrt, Matrix.mul_one]
  have hWh : (S * X * R)ᴴ = R * Xᴴ * S := by
    simp only [conjTranspose_mul, hR.eq, hS.isHermitian.eq, Matrix.mul_assoc]
  have heq : R * (Xᴴ * Y * X) * R = (S * X * R)ᴴ * (S⁻¹ * Y * S⁻¹) * (S * X * R) := by
    rw [hWh]
    calc R * (Xᴴ * Y * X) * R = R * Xᴴ * (S * S⁻¹) * Y * (S⁻¹ * S) * X * R := by
          rw [mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = R * Xᴴ * S * (S⁻¹ * Y * S⁻¹) * (S * X * R) := by simp only [Matrix.mul_assoc]
  rw [heq, hW, frobenius_norm_conj_unitary (u : Matrix n n 𝕜) _ u.property]

/-- The invariant speed of `t ↦ S e^(t L) S` at time `t` is `‖L‖_F`. -/
private theorem frobenius_norm_inv_sqrt_mul_mul_exp_smul_mul_mul_inv_sqrt {S L : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hSu : IsUnit S) (hL : L.IsHermitian) (t : ℝ) :
    ‖(CFC.sqrt (S * exp (t • L) * S))⁻¹ * (S * (exp (t • L) * L) * S) *
      (CFC.sqrt (S * exp (t • L) * S))⁻¹‖ = ‖L‖ := by
  -- With `F = e^((t/2) L)`, both matrices are congruences by `F S`, of `1` and of `L`.
  have hcL : ((t / 2) • L).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.2 ((IsSelfAdjoint.all _).smul hL.isSelfAdjoint)
  set F := exp ((t / 2) • L)
  have hFF : F * F = exp (t • L) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have hLF : L * F = F * L := (hcL.commute_exp_iff.2 ((Commute.refl L).smul_right _)).eq
  have hXh : (F * S)ᴴ = S * F := by rw [conjTranspose_mul, hS.eq, hcL.posDef_exp.isHermitian.eq]
  have h1 : S * exp (t • L) * S = (F * S)ᴴ * 1 * (F * S) := by
    rw [hXh, Matrix.mul_one, ← hFF]
    simp only [Matrix.mul_assoc]
  have hL' : S * (exp (t • L) * L) * S = (F * S)ᴴ * L * (F * S) := by
    rw [hXh, ← hFF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L F S, hLF, Matrix.mul_assoc]
  rw [h1, hL', frobenius_norm_inv_sqrt_conjTranspose_mul_mul ((Matrix.isUnit_exp _).mul hSu),
    CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- Along the geodesic `t ↦ A #ₜ B`, the invariant speed is constantly `δ(A, B)`. -/
private theorem frobenius_norm_inv_sqrt_wgm_mul_deriv_wgm_mul_inv_sqrt_wgm {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    ‖(CFC.sqrt (TauCeti.wgm t A B))⁻¹ * deriv (fun s ↦ TauCeti.wgm s A B) t *
      (CFC.sqrt (TauCeti.wgm t A B))⁻¹‖ = riemDist A B := by
  rw [(hA.hasDerivAt_wgm hB t).deriv, hA.wgm_eq_sqrt_mul_exp_smul_mul_sqrt hB]
  exact frobenius_norm_inv_sqrt_mul_mul_exp_smul_mul_mul_inv_sqrt
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
    ((isUnit_iff_isUnit_det _).2 hA.isUnit_det_sqrt)
    (isHermitian_iff_isSelfAdjoint.2 (cfc_predicate _ _)) t

/-- **The length of the geodesic**: the path `t ↦ A #ₜ B` has length `δ(A, B)`. -/
theorem pathLength_wgm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    pathLength (fun t ↦ TauCeti.wgm t A B) = riemDist A B := by
  simp only [pathLength_def, frobenius_norm_inv_sqrt_wgm_mul_deriv_wgm_mul_inv_sqrt_wgm hA hB,
    intervalIntegral.integral_const, sub_zero, one_smul]

/-- **The exponential metric increasing property**: `‖log A - log B‖_F ≤ δ(A, B)` for positive
definite `A` and `B`. -/
theorem frobenius_norm_cfc_log_sub_cfc_log_le_riemDist {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) : ‖cfc Real.log A - cfc Real.log B‖ ≤ riemDist A B := by
  -- Apply the path-length bound along the geodesic `t ↦ A #ₜ B`, whose length is `δ(A, B)`.
  have hd (t : ℝ) := (hA.hasDerivAt_wgm hB t).differentiableAt
  have h := frobenius_norm_cfc_log_sub_cfc_log_le_pathLength
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).differentiableWithinAt)
    (fun t _ ↦ isStrictlyPositive_iff_posDef.1
      (TauCeti.isStrictlyPositive_wgm t hA.isStrictlyPositive hB.isStrictlyPositive)) (by
      simp only [frobenius_norm_inv_sqrt_wgm_mul_deriv_wgm_mul_inv_sqrt_wgm hA hB]
      exact intervalIntegrable_const)
  rwa [pathLength_wgm hA hB, TauCeti.wgm_zero hA.posSemidef.nonneg hB.isHermitian.isSelfAdjoint,
    TauCeti.wgm_one hA.isStrictlyPositive hB.isHermitian.isSelfAdjoint, norm_sub_rev] at h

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
        rw [hX'eq, hB.posSemidef.wgm_eq_conjTranspose_mul_rpow_mul, hT.eq]

/-- A positive definite `X` with `δ(A, X) = t δ(A, B)` and `δ(X, B) = (t - 1) δ(A, B)` is
`A #ₜ B`. -/
private theorem eq_wgm_of_riemDist_eq_sub_one_mul {A B X : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hX : X.PosDef) {t : ℝ} (hAX : riemDist A X = t * riemDist A B)
    (hXB : riemDist X B = (t - 1) * riemDist A B) : X = TauCeti.wgm t A B := by
  obtain ht | ht := le_or_gt t 1
  · -- The distance `(t - 1) δ(A, B)` is nonnegative, so it is `0`.
    have h₁ : 0 ≤ (1 - t) * riemDist A B := mul_nonneg (sub_nonneg.2 ht) (riemDist_nonneg A B)
    have h₂ := riemDist_nonneg X B
    exact eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hB hX hAX (by linarith)
  -- For `t > 1`, `B` lies on the geodesic from `A` to `X`.
  have ht₀ : t ≠ 0 := by linarith
  have hB' : B = TauCeti.wgm t⁻¹ A X := by
    refine eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hX hB ?_ ?_
    · rw [hAX, inv_mul_cancel_left₀ ht₀]
    · rw [riemDist_comm hB hX, hXB, hAX]
      field_simp
  conv_rhs => rw [hB', TauCeti.wgm_wgm _ _ hA.isStrictlyPositive hX.isStrictlyPositive,
    inv_mul_cancel₀ ht₀, TauCeti.wgm_one hA.isStrictlyPositive hX.isHermitian.isSelfAdjoint]

/-- For every real `t`, a positive definite `X` with the prescribed distances
`δ(A, X) = |t| δ(A, B)` and `δ(X, B) = |1 - t| δ(A, B)` is `A #ₜ B`. For distinct
endpoints this identifies a point on the geodesic line. For `t ∈ [0, 1]` this is
`Matrix.eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul`. -/
theorem eq_wgm_of_riemDist_eq_abs_mul_of_riemDist_eq_abs_mul {A B X : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X.PosDef) {t : ℝ}
    (hAX : riemDist A X = |t| * riemDist A B) (hXB : riemDist X B = |1 - t| * riemDist A B) :
    X = TauCeti.wgm t A B := by
  obtain ht | ht := lt_or_ge t 0
  · rw [abs_of_neg ht] at hAX
    rw [abs_of_pos (by linarith)] at hXB
    rw [TauCeti.wgm_symm t hA.isStrictlyPositive hB.isStrictlyPositive]
    refine eq_wgm_of_riemDist_eq_sub_one_mul hB hA hX ?_ ?_
    · rw [riemDist_comm hB hX, riemDist_comm hB hA, hXB]
    · rw [riemDist_comm hX hA, riemDist_comm hB hA, hAX]
      ring
  obtain ht₁ | ht₁ := le_or_gt t 1
  · rw [abs_of_nonneg ht] at hAX
    rw [abs_of_nonneg (sub_nonneg.2 ht₁)] at hXB
    exact eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hB hX hAX hXB
  · rw [abs_of_nonneg ht] at hAX
    rw [abs_of_neg (by linarith), neg_sub] at hXB
    exact eq_wgm_of_riemDist_eq_sub_one_mul hA hB hX hAX hXB

/-! ### Length minimization and the metric axioms -/

/-- The invariant speed of the congruence `Xᴴ γ X` by an invertible `X` is that of `γ`. -/
private theorem frobenius_norm_speed_conjTranspose_mul_mul {γ : ℝ → Matrix n n 𝕜}
    {X : Matrix n n 𝕜} (hX : IsUnit X) (t : ℝ) :
    ‖(CFC.sqrt (Xᴴ * γ t * X))⁻¹ * deriv (fun s ↦ Xᴴ * γ s * X) t *
      (CFC.sqrt (Xᴴ * γ t * X))⁻¹‖ = ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖ := by
  rw [show deriv (fun s ↦ Xᴴ * γ s * X) t = Xᴴ * deriv γ t * X from
    TauCeti.deriv_const_mul_mul_const_of_isUnit ((isUnit_conjTranspose X).2 hX) hX t,
    frobenius_norm_inv_sqrt_conjTranspose_mul_mul hX]

/-- **Congruence invariance of path length**: `pathLength (Xᴴ γ X) = pathLength γ` for an
invertible `X`. -/
theorem pathLength_conjTranspose_mul_mul (γ : ℝ → Matrix n n 𝕜) {X : Matrix n n 𝕜}
    (hX : IsUnit X) : pathLength (fun t ↦ Xᴴ * γ t * X) = pathLength γ := by
  simp only [pathLength_def, frobenius_norm_speed_conjTranspose_mul_mul hX]

/-- **Paths are at least as long as the distance**: a path `γ` of positive definite matrices that
is continuous on `[0, 1]`, differentiable on `(0, 1)` and has integrable invariant speed has length
at least `δ(γ(0), γ(1))`. -/
theorem riemDist_le_pathLength {γ : ℝ → Matrix n n 𝕜} (hcont : ContinuousOn γ (Icc 0 1))
    (hdiff : DifferentiableOn ℝ γ (Ioo 0 1)) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).PosDef)
    (hint : IntervalIntegrable (fun t ↦ ‖(CFC.sqrt (γ t))⁻¹ * deriv γ t * (CFC.sqrt (γ t))⁻¹‖)
      volume 0 1) :
    riemDist (γ 0) (γ 1) ≤ pathLength γ := by
  -- Congruence by `T = γ(0)^(-1/2)` moves the path to one starting at `1`, of the same length.
  have h0 := hpos 0 ⟨le_rfl, zero_le_one⟩
  set T := (CFC.sqrt (γ 0))⁻¹
  have hT : T.IsHermitian := isHermitian_inv_sqrt _
  have hTu : IsUnit T := isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 h0.isUnit_det_sqrt)
  have h := frobenius_norm_cfc_log_sub_cfc_log_le_pathLength (γ := fun t ↦ Tᴴ * γ t * T)
    ((continuousOn_const.mul hcont).mul continuousOn_const) ((hdiff.const_mul _).mul_const _)
    (fun t ht ↦ (hpos t ht).conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hTu))
    (by simpa only [frobenius_norm_speed_conjTranspose_mul_mul hTu] using hint)
  rw [pathLength_conjTranspose_mul_mul γ hTu, h0.conjTranspose_inv_sqrt_mul_mul_inv_sqrt,
    cfc_apply_one, Real.log_one, map_zero, sub_zero, hT.eq] at h
  rwa [riemDist_def]

/-- **Paths are at least as long as the distance**, for `C¹` paths: a path `γ` that is `C¹` on
`[0, 1]` and positive definite there has length at least `δ(γ(0), γ(1))`. -/
theorem riemDist_le_pathLength_of_contDiffOn {γ : ℝ → Matrix n n 𝕜}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).PosDef) :
    riemDist (γ 0) (γ 1) ≤ pathLength γ := by
  refine riemDist_le_pathLength hγ.continuousOn
    ((hγ.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self) hpos ?_
  -- The invariant speed agrees on `(0, 1)` with its version through `derivWithin`, which is
  -- continuous on `[0, 1]`.
  have hR := continuousOn_inv_sqrt_posDef.comp hγ.continuousOn hpos
  have hc : ContinuousOn (fun t ↦ ‖(CFC.sqrt (γ t))⁻¹ * derivWithin γ (Icc 0 1) t *
      (CFC.sqrt (γ t))⁻¹‖) (Icc 0 1) :=
    ((hR.mul (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).mul hR).norm
  refine (hc.intervalIntegrable_of_Icc zero_le_one).congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le zero_le_one] at ht
  simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- **The triangle inequality**: `δ(A, C) ≤ δ(A, B) + δ(B, C)` for positive definite `B` and
`C`. It also holds for every `A` that is not positive definite, since then `δ(A, C) = 0`. -/
theorem riemDist_triangle {A B C : Matrix n n 𝕜} (hB : B.PosDef) (hC : C.PosDef) :
    riemDist A C ≤ riemDist A B + riemDist B C := by
  by_cases hA : A.PosDef
  swap
  · rw [riemDist_eq_zero_of_not_posDef hA]
    exact add_nonneg (riemDist_nonneg _ _) (riemDist_nonneg _ _)
  -- Congruence by `T = A^(-1/2)` moves `A` to `1`; then use the exponential metric increasing
  -- property for `δ(B, C)` and the triangle inequality for the Frobenius norm.
  set T := (CFC.sqrt A)⁻¹
  have hTu : IsUnit T := isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 hA.isUnit_det_sqrt)
  have hTinj := mulVec_injective_iff_isUnit.2 hTu
  have hTA : Tᴴ * A * T = 1 := hA.conjTranspose_inv_sqrt_mul_mul_inv_sqrt
  have hAC := riemDist_conjTranspose_mul_mul hA.posSemidef hC.isHermitian hTu
  have hAB := riemDist_conjTranspose_mul_mul hA.posSemidef hB.isHermitian hTu
  have hBC := riemDist_conjTranspose_mul_mul hB.posSemidef hC.isHermitian hTu
  rw [hTA, riemDist_one_left] at hAC hAB
  have hlog := frobenius_norm_cfc_log_sub_cfc_log_le_riemDist
    (hB.conjTranspose_mul_mul_same hTinj) (hC.conjTranspose_mul_mul_same hTinj)
  have htri := norm_le_norm_add_norm_sub (cfc Real.log (Tᴴ * B * T)) (cfc Real.log (Tᴴ * C * T))
  linarith

/-- **Definiteness**: for positive definite `A` and `B`, `δ(A, B) = 0` if and only if `A = B`. -/
theorem riemDist_eq_zero_iff {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    riemDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ riemDist_self hA⟩
  -- `B` is at distance `0 = 0 * δ(A, B)` from `A` and `0 = (1 - 0) * δ(A, B)` from `B`, so it
  -- is `A #₀ B = A` by the uniqueness of the geodesic.
  have hB' := eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul hA hB hB (t := 0)
    (by rw [h, mul_zero]) (by rw [h, riemDist_self hB, mul_zero])
  rw [TauCeti.wgm_zero hA.posSemidef.nonneg hB.isHermitian.isSelfAdjoint] at hB'
  exact hB'.symm

end Matrix
