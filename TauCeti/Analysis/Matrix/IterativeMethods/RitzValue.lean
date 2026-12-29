/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.SpectralMeasure.Support
import TauCeti.Analysis.MeanInequalities.WeightedMean
import TauCeti.Analysis.OrthogonalPolynomials.LargestZero
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The extreme Ritz values

Up to the grade, the Arnoldi basis has orthonormal columns, so Cauchy interlacing
passes a spectral lower bound to every Ritz value. Beyond the grade, extra zero
eigenvalues can spoil the lower bound when the spectrum is positive.

The homogeneous Rayleigh inequality holds for every Krylov trial vector, even after
breakdown. A nonzero vector gives a numerical upper bound on the smallest Ritz value;
the zero vector gives only `0 ≤ 0`. For polynomial trial vectors the inequality is a
comparison of spectral sums. A shifted Chebyshev polynomial preserves the positive
mass at the target eigenvalue and gives the Kaniel–Paige–Saad bound for the smallest
Ritz value (`Matrix.IsHermitian.exists_eigenvalue_lanczosMatrix_le`).

Up to the grade, the Ritz values are the zeros of the orthogonal polynomials of the scalar
spectral measure of `A` at the starting vector. The Kaniel–Paige–Saad bound for the largest
one (`Matrix.IsHermitian.zeros_last_vectorSpectralMeasure_mem_Icc`) is a statement about the
largest zero of the orthogonal polynomials of a measure
(`TauCeti.OrthogonalPolynomials.sub_mul_le_zeros_last`).

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011,
  Theorems 6.3 and 6.4, pp. 148–149, for the largest eigenvalue and, applied at the lower
  end of the spectrum, for the smallest.
-/

public section

open MeasureTheory Polynomial RCLike TauCeti TauCeti.OrthogonalPolynomials

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {b : ι → 𝕜} {k : ℕ}

/-- Before the Arnoldi basis runs out of nonzero columns, any lower bound on the
spectrum of `A` is a lower bound on each Ritz value. -/
theorem le_eigenvalue_lanczosMatrix (hA : A.IsHermitian) {lam : ℝ}
    (hmin : ∀ i, lam ≤ hA.eigenvalues i)
    (hk : k ≤ Module.finrank 𝕜 (krylov A b (Fintype.card ι)))
    {θ : ℝ} {s : Fin k → 𝕜} (hs : s ≠ 0)
    (he : lanczosMatrix A b k *ᵥ s = (θ : 𝕜) • s) : lam ≤ θ := by
  let Q := arnoldiBasis A b k
  have hQ : Qᴴ * Q = 1 := conjTranspose_arnoldiBasis_mul_arnoldiBasis
    ((finrank_krylov A b k).trans (min_eq_left hk))
  rw [lanczosMatrix_eq] at he
  have hθ : Module.End.HasEigenvalue (toLin' (Qᴴ * A * Q)) (θ : 𝕜) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := s) ⟨?_, hs⟩
    rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply]
    exact he
  obtain ⟨i, hi⟩ := (isHermitian_conjTranspose_mul_mul Q hA).hasEigenvalue_toLin'_iff.mp hθ
  have h := interlaces_iff.mp (hA.interlaces_eigenvalues₀_conjTranspose_mul_mul hQ)
  let j := Fin.cast (Nat.add_sub_of_le h.1)
    (i.addNat (Fintype.card ι - Fintype.card (Fin k)))
  rw [← ofReal_injective hi]
  refine le_trans ?_ (h.2.2 i j rfl)
  rw [← hA.eigenvalues_apply_equivOfCardEq]
  apply hmin

/-- Every Krylov trial vector satisfies this homogeneous Rayleigh inequality, even
after breakdown. Dividing by the squared norm of a nonzero trial vector gives an
upper bound on the smallest Ritz value. -/
theorem exists_eigenvalue_lanczosMatrix_le_of_mem_krylov (hA : A.IsHermitian)
    {v : ι → 𝕜} (hv : v ∈ krylov A b (k + 1)) :
    ∃ (θ : ℝ) (s : Fin (k + 1) → 𝕜), s ≠ 0 ∧ lanczosMatrix A b (k + 1) *ᵥ s = (θ : 𝕜) • s ∧
      θ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ A *ᵥ v) := by
  let Q := arnoldiBasis A b (k + 1)
  have hT : (lanczosMatrix A b (k + 1)).IsHermitian := by
    rw [lanczosMatrix_eq]
    exact isHermitian_conjTranspose_mul_mul _ hA
  let j : Fin (Fintype.card (Fin (k + 1))) :=
    ⟨Fintype.card (Fin (k + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u, hu⟩ := hT.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  refine ⟨hT.eigenvalues₀ j, u j, ?_, hu j, ?_⟩
  · exact fun h ↦ u.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h)
  · have h := (hT.re_star_dotProduct_mulVec_mem_Icc (Qᴴ *ᵥ v)).1
    have hv' : Q *ᵥ (Qᴴ *ᵥ v) = v := arnoldiBasis_mulVec_conjTranspose_mulVec hv
    have hnorm : star (Qᴴ *ᵥ v) ⬝ᵥ (Qᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [← star_mulVec_dotProduct Q, hv']
    have hform : star (Qᴴ *ᵥ v) ⬝ᵥ lanczosMatrix A b (k + 1) *ᵥ (Qᴴ *ᵥ v) =
        star v ⬝ᵥ A *ᵥ v := by
      rw [lanczosMatrix_eq, star_dotProduct_conjTranspose_mul_mul_mulVec, hv']
    rw [hnorm, hform] at h
    exact h

/-- The homogeneous Rayleigh inequality for `p(A)b`, written as spectral sums.
The quotient bounds the smallest Ritz value from above when `p(A)b ≠ 0`. If `p`
annihilates `b`, both sums vanish. Repeated eigenvalues contribute the combined
weight of the starting vector in their eigenspace. -/
theorem exists_eigenvalue_lanczosMatrix_le_of_polynomial (hA : A.IsHermitian) (b : ι → 𝕜)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    let w := fun i ↦ ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2
    ∃ (θ : ℝ) (s : Fin (k + 1) → 𝕜), s ≠ 0 ∧ lanczosMatrix A b (k + 1) *ᵥ s = (θ : 𝕜) • s ∧
      θ * (∑ i, w i * (p.eval (hA.eigenvalues i)) ^ 2) ≤
        ∑ i, w i * (hA.eigenvalues i * (p.eval (hA.eigenvalues i)) ^ 2) := by
  have hd : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ k := natDegree_map_le.trans hp
  have hv := aeval_mulVec_mem_krylov (A := A) (r := b)
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)))
  rw [aeval_map_algebraMap] at hv
  obtain ⟨θ, s, hs, he, h⟩ := hA.exists_eigenvalue_lanczosMatrix_le_of_mem_krylov hv
  refine ⟨θ, s, hs, he, ?_⟩
  have hX := hA.pairing_vectorSpectralMeasure b p (X * p)
  rw [map_mul, aeval_X, ← mulVec_mulVec] at hX
  rw [← hX, ← hA.pairing_vectorSpectralMeasure] at h
  simp only [ofReal_re, OrthogonalPolynomials.pairing_def, hA.integral_vectorSpectralMeasure] at h
  simpa only [eval_mul, eval_X, smul_eq_mul, sq, mul_left_comm, mul_assoc] using h

/-- **Kaniel–Paige–Saad bound for the smallest Ritz value.** Suppose all eigenvalues
other than `lam` lie in `[c, a]` to its right and the starting vector has positive weight
`w` at `lam`. The filter has degree at most `k`. The bound uses the full weight of the target
eigenspace, including when the eigenvalue is repeated. -/
theorem exists_eigenvalue_lanczosMatrix_le (hA : A.IsHermitian) (b : ι → 𝕜)
    {lam a c : ℝ} (hspec : ∀ i, hA.eigenvalues i = lam ∨ hA.eigenvalues i ∈ Set.Icc c a)
    (hc : lam ≤ c)
    (hw : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lam),
      ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) (k : ℕ) :
    let w := ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lam),
      ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2
    ∃ (θ : ℝ) (s : Fin (k + 1) → 𝕜), s ≠ 0 ∧ lanczosMatrix A b (k + 1) *ᵥ s = (θ : 𝕜) • s ∧
      θ ≤ lam + (a - lam) * ((energyNorm 1 b ^ 2 - w) / w) /
        ((Chebyshev.T ℝ k).eval (1 + 2 * (c - lam) / (a - c))) ^ 2 := by
  set μ := hA.vectorSpectralMeasure b
  let z := (Chebyshev.T ℝ k).eval (1 + 2 * (c - lam) / (a - c))
  obtain ⟨p, hd, hp, hb⟩ := exists_polynomial_abs_eval_le_inv_chebyshev (a := a) hc k
  obtain ⟨θ, s, hs, he, hθ⟩ := hA.exists_eigenvalue_lanczosMatrix_le_of_polynomial b hd
  refine ⟨θ, s, hs, he, ?_⟩
  have hint (f : ℝ → ℝ) : Integrable f μ := hA.integrable_vectorSpectralMeasure b f
  have hmem : ∀ᵐ t ∂μ, t = lam ∨ t ∈ Set.Icc c a :=
    Filter.mem_of_superset Measure.support_mem_ae (hA.support_vectorSpectralMeasure_subset hspec b)
  have hmass : ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = lam),
      ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2 = μ.real {lam} := by
    simp [μ, hA.vectorSpectralMeasure_real_apply, Finset.sum_filter, Set.indicator_apply]
  have hcompl : energyNorm 1 b ^ 2 - μ.real {lam} = μ.real {lam}ᶜ := by
    rw [measureReal_compl (measurableSet_singleton lam), vectorSpectralMeasure_real_univ,
      energyNorm_one]
  have hB : ∀ᵐ t ∂μ, t ∉ ({lam} : Set ℝ) →
      (t - lam) * p.eval t ^ 2 ≤ (a - lam) * z⁻¹ ^ 2 := by
    filter_upwards [hmem] with t ht htl
    have ht := ht.resolve_left htl
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb _ ht) 2
    rw [sq_abs] at hh
    exact mul_le_mul (sub_le_sub_right ht.2 lam) hh (sq_nonneg _)
      (sub_nonneg.2 (hc.trans (ht.1.trans ht.2)))
  have hnonneg : ∀ᵐ t ∂μ, 0 ≤ (t - lam) * p.eval t ^ 2 := by
    filter_upwards [hmem] with t ht
    exact mul_nonneg (sub_nonneg.2 (ht.elim Eq.ge fun h ↦ hc.trans h.1)) (sq_nonneg _)
  have hmean : (θ - lam) * ∫ t, p.eval t ^ 2 ∂μ ≤ ∫ t, (t - lam) * p.eval t ^ 2 ∂μ := by
    simp only [sub_mul]
    rw [integral_sub (hint _) (hint _), integral_const_mul]
    refine sub_le_sub_right ?_ _
    simpa only [μ, hA.integral_vectorSpectralMeasure, smul_eq_mul] using hθ
  have h := le_mul_measureReal_compl_div_of_mul_integral_le (measurableSet_singleton lam)
    (hmass ▸ hw) (hint _) (.of_forall fun t ↦ sq_nonneg _) (by simp [hp]) hnonneg (by simp) hB
    hmean
  dsimp only
  rwa [hmass, hcompl, ← sub_le_iff_le_add', div_eq_mul_inv, ← inv_pow, mul_right_comm]

/-- **Kaniel–Paige–Saad bound for the largest Ritz value.** Let `A` be a Hermitian matrix and let
`μ` be its scalar spectral measure at `b`, so that `μ{lam}` is the squared norm of the projection
of `b` on the eigenspace of `lam`. Suppose that every eigenvalue of `A` is `lam`, possibly repeated,
or lies in `[a, c]` with `c ≤ lam`, and that `μ{lam} > 0`. For `k + 1` at most the grade
`|supp μ|` of `b`, let `θ = zeros μ (k + 1) (Fin.last k)` be the largest eigenvalue of the Lanczos
matrix `lanczosMatrix A b (k + 1)` (`Matrix.IsHermitian.roots_charpoly_lanczosMatrix`). Then
`lam - (lam - a) tan² φ / T_k(1 + 2 (lam - c) / (c - a))² ≤ θ ≤ lam`, where
`tan² φ = μ(ℝ ∖ {lam}) / μ{lam}` and `T_k` is the Chebyshev polynomial. -/
theorem zeros_last_vectorSpectralMeasure_mem_Icc (hA : A.IsHermitian) (b : ι → 𝕜) {lam a c : ℝ}
    (hspec : ∀ i, hA.eigenvalues i = lam ∨ hA.eigenvalues i ∈ Set.Icc a c) (hc : c ≤ lam)
    (hlam : 0 < (hA.vectorSpectralMeasure b).real {lam})
    (hk : k + 1 ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    zeros (hA.vectorSpectralMeasure b) (k + 1) (Fin.last k) ∈
      Set.Icc (lam - (lam - a) * ((hA.vectorSpectralMeasure b).real {lam}ᶜ /
        (hA.vectorSpectralMeasure b).real {lam}) /
          (Chebyshev.T ℝ k).eval (1 + 2 * (lam - c) / (c - a)) ^ 2) lam := by
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) (hA.vectorSpectralMeasure b) :=
    hA.integrable_vectorSpectralMeasure b _
  have hfin := hA.finite_support_vectorSpectralMeasure b
  have hk' : ((k + 1 : ℕ) : ℕ∞) ≤ (hA.vectorSpectralMeasure b).support.encard := by
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast hk
  have hmem : ∀ᵐ t ∂hA.vectorSpectralMeasure b, t = lam ∨ t ∈ Set.Icc a c :=
    Filter.mem_of_superset Measure.support_mem_ae (hA.support_vectorSpectralMeasure_subset hspec b)
  refine ⟨sub_mul_le_zeros_last hint hk' hc hmem hlam, ?_⟩
  refine (zeros_mem_Icc_of_le_encard hint (a := min a lam) (b := lam) ?_ hk' _).2
  filter_upwards [hmem] with t ht
  rcases ht with rfl | ht
  · exact ⟨min_le_right _ _, le_rfl⟩
  · exact ⟨(min_le_left _ _).trans ht.1, ht.2.trans hc⟩

end Matrix.IsHermitian
