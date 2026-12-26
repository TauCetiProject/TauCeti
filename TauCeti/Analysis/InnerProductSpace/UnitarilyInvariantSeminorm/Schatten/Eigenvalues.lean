/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.KyFan
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Schatten seminorms, eigenvalues and orthonormal bases

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces with singular
values `σᵢ(A)`, so that its Schatten seminorm satisfies `‖A‖_p ^ p = ∑ᵢ σᵢ(A) ^ p` for finite `p`
(`TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow`). This file computes or estimates these
sums without the singular value decomposition.

* For a symmetric operator `T` the singular values are the absolute values of the eigenvalues, up
  to order (`LinearMap.IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues`), so
  `‖T‖_p ^ p = ∑ᵢ |λᵢ(T)| ^ p`.
* The Hermitian dilation `[[0, A†], [A, 0]]` has every singular value of `A` twice, so its Schatten
  seminorm satisfies `‖·‖_p ^ p = 2 ‖A‖_p ^ p`.
* In an orthonormal basis `e` of `E`, `∑ᵢ ‖A eᵢ‖ ^ p` is at most `∑ᵢ σᵢ(A) ^ p` for `2 ≤ p` and at
  least this sum for `0 ≤ p ≤ 2`. Both are Schur–Horn inequalities for the diagonal entries
  `‖A eᵢ‖ ^ 2` of the Gram operator `A† A`, whose eigenvalues are the numbers `σᵢ(A) ^ 2`.

## Main results

* `LinearMap.IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues`,
  `LinearMap.IsSymmetric.schatten_apply_rpow`.
* `LinearMap.schatten_hermitianDilation_rpow`.
* `LinearMap.sum_map_sq_norm_apply_le_sum_map_sq_singularValues`,
  `LinearMap.sum_norm_apply_rpow_le_sum_singularValues_rpow`,
  `LinearMap.sum_singularValues_rpow_le_sum_norm_apply_rpow`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, §§1.4 and 2.3.
* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271.
-/

public section

open Module (finrank)
open scoped ENNReal InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- For finite `p`, `‖A‖_p ^ p` is the sum of the `p`-th powers of the singular values. -/
theorem TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (A : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) :
    schatten 𝕜 E F p A ^ p.toReal = ∑ i : Fin n, A.singularValues i ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  subst hn
  rw [schatten_apply, PiLp.norm_eq_sum hp0, one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
  simp only [Real.norm_of_nonneg (A.singularValues_nonneg _)]

namespace LinearMap

/-! ### Symmetric operators -/

/-- **Singular values of a symmetric operator.** Up to order, the singular values of a symmetric
operator are the absolute values of its eigenvalues. -/
theorem IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, T.singularValues i = |hT.eigenvalues hn (π i)| := by
  -- List the eigenvalues by decreasing absolute value.
  let π := Tuple.sortDesc fun i ↦ |hT.eigenvalues hn i|
  refine ⟨π, fun i ↦ ?_⟩
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    ((hT.eigenvectorBasis hn).reindex π.symm) (μ := fun k ↦ hT.eigenvalues hn (π k) ^ 2)
    (fun a b hab ↦ by
      simpa only [sq_abs, Function.comp_apply] using pow_le_pow_left₀ (abs_nonneg _)
        (Tuple.antitone_sortDesc (fun i ↦ |hT.eigenvalues hn i|) hab) 2)
    (fun k ↦ by
      rw [LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint T).mp hT)]
      simp [smul_smul, sq]) i
  rw [← abs_of_nonneg (T.singularValues_nonneg i)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

/-- For a symmetric operator and finite `p`, `‖T‖_p ^ p` is the sum of the `p`-th powers of the
absolute values of the eigenvalues. -/
theorem IsSymmetric.schatten_apply_rpow {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {n : ℕ} (hn : finrank 𝕜 E = n) :
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 E E p T ^ p.toReal =
      ∑ i, |hT.eigenvalues hn i| ^ p.toReal := by
  obtain ⟨π, hπ⟩ := hT.exists_perm_singularValues_eq_abs_eigenvalues hn
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp T hn,
    ← Equiv.sum_comp π fun i ↦ |hT.eigenvalues hn i| ^ p.toReal]
  simp only [hπ]

/-! ### Hermitian dilations -/

/-- **The Schatten seminorm of a Hermitian dilation**: `‖[[0, A†], [A, 0]]‖_p ^ p = 2 ‖A‖_p ^ p`
for finite `p`. -/
theorem schatten_hermitianDilation_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 _ _ p A.hermitianDilation ^ p.toReal =
      2 * TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 E F p A ^ p.toReal := by
  have hp0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp).ne'
  have hf : (0 : ℝ) ^ p.toReal = 0 := Real.zero_rpow hp0
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp _ rfl,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_rpow hp _ rfl,
    sum_fin_singularValues _ (· ^ p.toReal) hf, sum_fin_singularValues _ (· ^ p.toReal) hf,
    A.sum_map_singularValues_hermitianDilation (f := (· ^ p.toReal)) hf, two_nsmul, two_mul]

/-! ### Orthonormal bases -/

section OrthonormalBasis

variable {ι : Type*} [Fintype ι]

/-- The Schur–Horn inequality for the diagonal entries `‖A eᵢ‖ ^ 2` of the Gram operator `A† A`
and a function convex on `[0, ∞)`. -/
theorem sum_map_sq_norm_apply_le_sum_map_sq_singularValues (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Set.Ici 0) φ) :
    ∑ i, φ (‖A (e i)‖ ^ 2) ≤ ∑ i : Fin n, φ (A.singularValues i ^ 2) := by
  have h := A.isSymmetric_adjoint_comp_self.sum_map_re_inner_apply_self_le_sum_map_eigenvalues hn e
    hφ fun i ↦ A.isPositive_adjoint_comp_self.nonneg_eigenvalues hn i
  simpa only [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← A.sq_singularValues_fin hn]
    using h

/-- For `2 ≤ p`, the `p`-th powers of the norms of the values of `A` on an orthonormal basis sum to
at most the sum of the `p`-th powers of its singular values. -/
theorem sum_norm_apply_rpow_le_sum_singularValues_rpow (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ‖A (e i)‖ ^ p ≤ ∑ i : Fin n, A.singularValues i ^ p := by
  simpa only [Real.sq_rpow_div_two (norm_nonneg _),
    Real.sq_rpow_div_two (A.singularValues_nonneg _)] using
    A.sum_map_sq_norm_apply_le_sum_map_sq_singularValues e hn
      (convexOn_rpow (p := p / 2) (by linarith))

/-- For `0 ≤ p ≤ 2`, the `p`-th powers of the norms of the values of `A` on an orthonormal basis
sum to at least the sum of the `p`-th powers of its singular values. -/
theorem sum_singularValues_rpow_le_sum_norm_apply_rpow (A : E →ₗ[𝕜] F)
    (e : OrthonormalBasis ι 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 2) :
    ∑ i : Fin n, A.singularValues i ^ p ≤ ∑ i, ‖A (e i)‖ ^ p := by
  have h := A.sum_map_sq_norm_apply_le_sum_map_sq_singularValues e hn
    (Real.concaveOn_rpow (p := p / 2) (by linarith) (by linarith)).neg
  simpa only [Pi.neg_apply, Real.sq_rpow_div_two (norm_nonneg _),
    Real.sq_rpow_div_two (A.singularValues_nonneg _), Finset.sum_neg_distrib, neg_le_neg_iff]
    using h

end OrthonormalBasis

end LinearMap
