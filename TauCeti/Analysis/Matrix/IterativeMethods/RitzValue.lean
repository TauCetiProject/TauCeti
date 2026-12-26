/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Moments
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual

/-!
# The smallest Ritz value

A spectral lower bound passes to every Ritz value up to the grade. Conversely, each
trial vector in the Krylov space bounds the smallest Ritz value from above. Applying
a polynomial filter to the starting vector gives an estimate in terms of its spectral
weights. A shifted Chebyshev filter gives the Kaniel–Paige–Saad bound.

Past the grade the compression has extra zero eigenvalues. These can spoil the
lower bound when the spectrum is positive. The upper bound still holds because
the trial vector lies in the range of the Arnoldi basis.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011,
  Theorem 6.4, applied at the lower end of the spectrum.
-/

public section

open Polynomial RCLike TauCeti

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
  have hk0 : 0 < k := by
    by_contra! hz
    exact hs (funext fun i ↦ (Nat.not_lt_of_ge (hz.trans (Nat.zero_le _)) i.isLt).elim)
  have : Nonempty ι := Fintype.card_pos_iff.mp
    (hk0.trans_le (hk.trans (finrank_krylov_le A b _)))
  have hQ := conjTranspose_arnoldiBasis_mul_arnoldiBasis
    ((finrank_krylov A b k).trans (min_eq_left hk))
  let j : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hj : lam ≤ hA.eigenvalues₀ j := by
    rw [← hA.eigenvalues_apply_equivOfCardEq]
    apply hmin
  have h := (hA.re_star_dotProduct_mulVec_mem_Icc (arnoldiBasis A b k *ᵥ s)).1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← lanczosMatrix_eq, he,
    dotProduct_smul, smul_eq_mul, re_ofReal_mul] at h
  have hp : 0 < re (star s ⬝ᵥ s) := by
    have hu : ‖WithLp.toLp 2 s‖ ^ 2 = re (star s ⬝ᵥ s) := by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rw [← hu]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by simpa using hs))
  exact hj.trans (le_of_mul_le_mul_right h hp)

/-- A Krylov trial vector bounds some Ritz value from above in Rayleigh form.
The conclusion still holds after breakdown and needs no normalization. -/
theorem exists_eigenvalue_lanczosMatrix_le_of_mem_krylov (hA : A.IsHermitian)
    {v : ι → 𝕜} (hv : v ∈ krylov A b (k + 1)) :
    ∃ (θ : ℝ) (s : Fin (k + 1) → 𝕜), s ≠ 0 ∧ lanczosMatrix A b (k + 1) *ᵥ s = (θ : 𝕜) • s ∧
      θ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ A *ᵥ v) := by
  let Q := arnoldiBasis A b (k + 1)
  have hT : (lanczosMatrix A b (k + 1)).IsHermitian := by
    rw [lanczosMatrix_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  let j : Fin (Fintype.card (Fin (k + 1))) :=
    ⟨Fintype.card (Fin (k + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u, hu⟩ := hT.exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  refine ⟨hT.eigenvalues₀ j, u j, ?_, hu j, ?_⟩
  · exact fun h ↦ u.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h)
  · have h := (hT.re_star_dotProduct_mulVec_mem_Icc (Qᴴ *ᵥ v)).1
    have hv' : Q *ᵥ (Qᴴ *ᵥ v) = v := arnoldiBasis_mulVec_conjTranspose_mulVec hv
    have hy : lanczosMatrix A b (k + 1) *ᵥ (Qᴴ *ᵥ v) = Qᴴ *ᵥ (A *ᵥ v) := by
      rw [lanczosMatrix_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hv']
    have hdot (x : ι → 𝕜) : star (Qᴴ *ᵥ v) ⬝ᵥ (Qᴴ *ᵥ x) = star v ⬝ᵥ x := by
      rw [dotProduct_mulVec, ← star_mulVec, hv']
    rw [hy, hdot, hdot] at h
    exact h

/-- A real polynomial trial vector gives an upper bound on the smallest Ritz value
in terms of its squared magnitude at each eigenvalue. Repeated eigenvalues contribute
the total weight of the starting vector in their eigenspace. -/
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
  rw [← hX, ← hA.pairing_vectorSpectralMeasure, ofReal_re, ofReal_re,
    OrthogonalPolynomials.pairing_def, OrthogonalPolynomials.pairing_def,
    hA.integral_vectorSpectralMeasure, hA.integral_vectorSpectralMeasure] at h
  simpa only [eval_mul, eval_X, smul_eq_mul, sq, mul_left_comm, mul_assoc] using h

omit [DecidableEq ι] in
/-- Split off the weight at the target eigenvalue in a polynomial Rayleigh quotient. -/
private theorem weighted_ritz_gap_le {x w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {lam B θ : ℝ} (hmin : ∀ i, lam ≤ x i) {p : ℝ[X]} (hp : p.eval lam = 1)
    (hB : ∀ i, x i ≠ lam → (x i - lam) * (p.eval (x i)) ^ 2 ≤ B)
    (hm : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i)
    (hθ : θ * (∑ i, w i * (p.eval (x i)) ^ 2) ≤ ∑ i, w i * (x i * (p.eval (x i)) ^ 2)) :
    let mass := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i
    θ ≤ lam + B * (((∑ i, w i) - mass) / mass) := by
  classical
  let mass := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i
  let N := ∑ i, w i * (p.eval (x i)) ^ 2
  let G := ∑ i, w i * ((x i - lam) * (p.eval (x i)) ^ 2)
  have hN : mass ≤ N := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ ↦ mul_nonneg (hw i) (sq_nonneg _)) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i * (p.eval (x i)) ^ 2) ≤ N)
    exact (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hp,
      one_pow, mul_one]).le
  have hG : G ≤ B * ((∑ i, w i) - mass) := by
    dsimp only [G, mass]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : x i = lam
    · simp [h]
    · rw [ite_eq_right h, sub_zero, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB i h) (hw i)
  have h0 : 0 ≤ G := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hmin i)) (sq_nonneg _))
  have hdiff : (θ - lam) * N ≤ G := by
    dsimp only [G, N]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ lam,
      ← Finset.mul_sum]
    exact sub_le_sub hθ le_rfl
  dsimp only
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm]
  refine le_trans ?_ hG
  rcases le_total θ lam with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le).trans h0
  · exact (mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr h)).trans hdiff

/-- A filter normalized at `lam` for a closed interval to its right. A constant
filter covers a singleton or an empty interval. -/
private theorem exists_ritz_filter {lam c a : ℝ} (hc : lam ≤ c) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval lam = 1 ∧
      ∀ t ∈ Set.Icc c a, |p.eval t| ≤
        ((Chebyshev.T ℝ k).eval (1 + 2 * (c - lam) / (a - c)))⁻¹ := by
  rcases lt_or_ge c a with h | h
  · obtain ⟨hd, he, hb⟩ := chebyshevResidual_spec (sub_nonneg.mpr hc)
      (sub_lt_sub_right h lam) k
    refine ⟨(chebyshevResidual (c - lam) (a - lam) k).comp (X - C lam), ?_, ?_, ?_⟩
    · simpa only [natDegree_comp, natDegree_X_sub_C, mul_one] using hd
    · simpa only [eval_comp, eval_sub, eval_X, eval_C, sub_self] using he
    · intro t ht
      have hx : (a - lam + (c - lam)) / (a - lam - (c - lam)) =
          1 + 2 * (c - lam) / (a - c) := by
        rw [sub_sub_sub_cancel_right]
        field_simp [(sub_pos.mpr h).ne']
        ring
      rw [eval_comp, eval_sub, eval_X, eval_C, ← hx]
      exact hb (t - lam) ⟨sub_le_sub ht.1 le_rfl, sub_le_sub ht.2 le_rfl⟩
  · refine ⟨1, by simp, by simp, fun t ht ↦ ?_⟩
    have : a = c := h.antisymm (ht.1.trans ht.2)
    simp [this, Chebyshev.T_eval_one]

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
  let w := fun i ↦ ‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2
  let z := (Chebyshev.T ℝ k).eval (1 + 2 * (c - lam) / (a - c))
  obtain ⟨p, hd, hp, hb⟩ := exists_ritz_filter (a := a) hc k
  obtain ⟨θ, s, hs, he, hθ⟩ := hA.exists_eigenvalue_lanczosMatrix_le_of_polynomial b hd
  refine ⟨θ, s, hs, he, ?_⟩
  have hmin (i) : lam ≤ hA.eigenvalues i :=
    (hspec i).elim (fun h ↦ h.ge) (fun h ↦ hc.trans h.1)
  have hB (i) (hi : hA.eigenvalues i ≠ lam) :
      (hA.eigenvalues i - lam) * (p.eval (hA.eigenvalues i)) ^ 2 ≤ (a - lam) * z⁻¹ ^ 2 := by
    have ht := (hspec i).resolve_left hi
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb _ ht) 2
    rw [sq_abs] at hh
    exact mul_le_mul (sub_le_sub ht.2 le_rfl) hh (sq_nonneg _)
      (sub_nonneg.mpr ((hmin i).trans ht.2))
  have h := weighted_ritz_gap_le (w := w) (fun i ↦ sq_nonneg _) hmin hp hB hw hθ
  have hsum : ∑ i, w i = energyNorm 1 b ^ 2 := by
    simp only [w, energyNorm_one, hA.eigenvectorBasis.repr_apply_apply,
      hA.eigenvectorBasis.sum_sq_norm_inner_right]
  dsimp only at h
  rw [hsum, inv_pow, mul_right_comm (a - lam), ← div_eq_mul_inv] at h
  exact h

end Matrix.IsHermitian
