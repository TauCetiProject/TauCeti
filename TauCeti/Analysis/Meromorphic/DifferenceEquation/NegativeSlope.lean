/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Analysis.Meromorphic.Rescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.BackwardRecurrence

/-!
# Negative integral slopes for analytic difference equations

For a contracting dilation and an invertible constant matrix `C`, the operator
`x ↦ x(qz) - z^d Cx(z)` on meromorphic vector germs has a complement to its image
consisting of the polynomials of degree less than `d`. Multiplication by the system
matrix `z^d C` carries the difference differential `(z^d C)⁻¹ σ_q - 1` to this normalized
operator, so the kernel and cokernel compute the local difference cohomology. The finite
principal part is solved
from its lowest coefficient upwards. The Taylor tail is solved backwards on a space of
bounded weighted sequences, where sufficiently late coefficients give a contraction.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), §3.1 and Appendix A.7.
-/

public noncomputable section

open Function HahnSeries
open scoped BoundedContinuousFunction Matrix NNReal Topology

namespace TauCeti.meromorphicGerms

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem weighted_backward_iff {q r : ℂ} (hr : r ≠ 0) (d n : ℕ) (C : E ≃L[ℂ] E)
    (u v w : E) :
    r ^ n • u = q ^ n • ((q ^ d / r ^ d) • C.symm.toContinuousLinearMap) (r ^ (n + d) • v) +
      (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • w) ↔ q ^ (n + d) • v - C u = w := by
  have hc : (r ^ d)⁻¹ * r ^ (n + d) = r ^ n := by
    rw [pow_add]
    field_simp [pow_ne_zero d hr]
  have hq : q ^ n * (r ^ (n + d) * (q ^ d / r ^ d)) = r ^ n * q ^ (n + d) := by
    simp only [pow_add]
    field_simp [pow_ne_zero d hr]
  have hweighted :
      q ^ n • ((q ^ d / r ^ d) • C.symm.toContinuousLinearMap) (r ^ (n + d) • v) +
        (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • w) =
        r ^ n • C.symm (q ^ (n + d) • v - w) := by
    simp [smul_apply, map_smul, sub_eq_add_neg, smul_smul, hq, neg_mul, hc, neg_smul]
  rw [hweighted, smul_right_inj (pow_ne_zero n hr), C.eq_symm_apply]
  constructor <;> intro h <;> linear_combination (norm := abel) -h

/-- A Taylor tail of geometric growth has a solution of geometric growth. -/
private theorem exists_weighted_backward {q r : ℂ} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    {d : ℕ} (hd : 0 < d) (C : E ≃L[ℂ] E) (y : ℕ → E)
    {M : ℝ} (hy : ∀ n, ‖r ^ n • y n‖ ≤ M) :
    ∃ x : ℕ → E, ∃ A : ℝ, (∀ n, ‖r ^ n • x n‖ ≤ A) ∧
      ∀ n, q ^ (n + d) • x (n + d) - C (x n) = y (n + d) := by
  let B := (q ^ d / r ^ d) • C.symm.toContinuousLinearMap
  let b := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • y (n + d)))
    (‖(r ^ d)⁻¹‖ * (‖C.symm.toContinuousLinearMap‖ * M)) fun n ↦ by
      rw [norm_smul, norm_neg]
      gcongr
      exact (C.symm.toContinuousLinearMap.le_opNorm _).trans (by gcongr; exact hy _)
  obtain ⟨X, hX, _⟩ := existsUnique_bounded_backward hq hd B b
  let x (n : ℕ) := (r ^ n)⁻¹ • X n
  have hx (n : ℕ) : r ^ n • x n = X n := by
    simp [x, smul_smul, pow_ne_zero n hr]
  refine ⟨x, ‖X‖, fun n ↦ by rw [hx]; exact X.norm_coe_le_norm _, fun n ↦ ?_⟩
  apply (weighted_backward_iff hr d n C ..).mp
  simpa only [hx, B, b, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using hX n

/-- A homogeneous Taylor tail of geometric growth is zero. -/
private theorem eq_zero_of_weighted_backward {q r : ℂ} (hq : ‖q‖ < 1) (hr : r ≠ 0)
    {d : ℕ} (hd : 0 < d) (C : E ≃L[ℂ] E) {x : ℕ → E} {M : ℝ}
    (hx : ∀ n, ‖r ^ n • x n‖ ≤ M)
    (he : ∀ n, q ^ (n + d) • x (n + d) - C (x n) = 0) : x = 0 := by
  let B := (q ^ d / r ^ d) • C.symm.toContinuousLinearMap
  let X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n ↦ r ^ n • x n) M hx
  obtain ⟨Z, _, hu⟩ := existsUnique_bounded_backward hq hd B (0 : ℕ →ᵇ E)
  have hX : X = Z := hu X fun n ↦ by
    simpa [X, B] using (weighted_backward_iff hr d n C ..).2 (he n)
  have hZ : (0 : ℕ →ᵇ E) = Z := hu 0 (by simp)
  funext n
  have hn := congrArg (fun z : ℕ →ᵇ E ↦ z n) (hX.trans hZ.symm)
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n hr)

end

section Matrix

variable {ι : Type*} [Fintype ι]

local notation "K" => meromorphicGerms ℂ 0

/-- The normalized equation for a system with matrix `z^d C`, as a map over the
constant field. -/
def rescaleSubMonomial (q : ℂˣ) (d : ℕ) (C : Matrix ι ι ℂ) :
    (ι → K) →ₗ[ℂ] (ι → K) :=
  LinearMap.pi (fun i ↦ (rescale q).toLinearMap.comp (LinearMap.proj i : (ι → K) →ₗ[ℂ] K)) -
    (coordinate (0 : ℂ) ^ d) •
      LinearMap.pi (fun i ↦ ∑ j, C i j • (LinearMap.proj j : (ι → K) →ₗ[ℂ] K))

/-- The normalized difference operator in vector coordinates. -/
@[simp]
theorem rescaleSubMonomial_apply (q : ℂˣ) (d : ℕ) (C : Matrix ι ι ℂ) (x : ι → K) (i : ι) :
    rescaleSubMonomial q d C x i = rescale q (x i) -
      coordinate (0 : ℂ) ^ d * ∑ j, C i j • x j := by
  simp [rescaleSubMonomial, smul_eq_mul]

private theorem coeff_laurentSeries_smul (c : ℂ) (x : K) (m : ℤ) :
    (laurentSeries 0 (c • x)).coeff m = c * (laurentSeries 0 x).coeff m := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/-- The Laurent coefficient of the normalized difference operator in each coordinate. -/
theorem coeff_laurentSeries_rescaleSubMonomial (q : ℂˣ) (d : ℕ) (C : Matrix ι ι ℂ)
    (x : ι → K) (i : ι) (m : ℤ) :
    (laurentSeries 0 (rescaleSubMonomial q d C x i)).coeff m =
      (q : ℂ) ^ m * (laurentSeries 0 (x i)).coeff m -
        ∑ j, C i j * (laurentSeries 0 (x j)).coeff (m - d) := by
  simp only [rescaleSubMonomial_apply, map_sub, map_mul, map_pow, laurentSeries_coordinate,
    HahnSeries.coeff_sub, laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale,
    Units.val_zpow_eq_zpow_val]
  congr 1
  rw [← RatFunc.single_one_eq_pow, coeff_single_mul, one_mul, map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_laurentSeries_smul (C i j) (x j) (m - d)

private def vectorCoeff (x : ι → K) (m : ℤ) : ι → ℂ :=
  fun i ↦ (laurentSeries 0 (x i)).coeff m

omit [Fintype ι] in
private theorem vectorCoeff_zero (m : ℤ) : vectorCoeff (0 : ι → K) m = 0 := by
  ext i
  simp [vectorCoeff]

omit [Fintype ι] in
private theorem vectorCoeff_injective :
    Injective (vectorCoeff : (ι → K) → ℤ → ι → ℂ) := by
  intro x y h
  funext i
  apply laurentSeries_injective
  ext m
  exact congrArg (fun c : ℤ → ι → ℂ ↦ c m i) h

omit [Fintype ι] in
private theorem vectorCoeff_add (x y : ι → K) (m : ℤ) :
    vectorCoeff (x + y) m = vectorCoeff x m + vectorCoeff y m := by
  ext i
  simp [vectorCoeff]

omit [Fintype ι] in
private theorem vectorCoeff_sub (x y : ι → K) (m : ℤ) :
    vectorCoeff (x - y) m = vectorCoeff x m - vectorCoeff y m := by
  ext i
  simp [vectorCoeff]

private theorem vectorCoeff_rescaleSubMonomial (q : ℂˣ) (d : ℕ) (C : Matrix ι ι ℂ)
    (x : ι → K) (m : ℤ) :
    vectorCoeff (rescaleSubMonomial q d C x) m =
      (q : ℂ) ^ m • vectorCoeff x m - C *ᵥ vectorCoeff x (m - d) := by
  ext i
  simpa only [vectorCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    using coeff_laurentSeries_rescaleSubMonomial q d C x i m

private def vectorMonomial (m : ℤ) (a : ι → ℂ) : ι → K :=
  fun i ↦ a i • coordinate (0 : ℂ) ^ m

omit [Fintype ι] in
private theorem vectorCoeff_vectorMonomial (m n : ℤ) (a : ι → ℂ) :
    vectorCoeff (vectorMonomial m a) n = if n = m then a else 0 := by
  ext i
  simp only [vectorCoeff, vectorMonomial]
  rw [coeff_laurentSeries_smul, map_zpow₀, laurentSeries_coordinate,
    ← RatFunc.single_zpow, coeff_single]
  split <;> simp

omit [Fintype ι] in
private theorem exists_vectorCoeff_lower_bound [Finite ι] (x : ι → K) :
    ∃ N : ℕ, ∀ m < -(N : ℤ), vectorCoeff x m = 0 := by
  let := Fintype.ofFinite ι
  let L (i : ι) := (laurentSeries 0 (x i)).order
  refine ⟨∑ i, (L i).natAbs, fun m hm ↦ ?_⟩
  ext i
  have h := Finset.single_le_sum (f := fun i ↦ (L i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hi : m < L i := by omega
  exact coeff_eq_zero_of_lt_order (x := laurentSeries 0 (x i)) hi

private theorem exists_weighted_vectorCoeff_bound (x : ι → K) :
    ∃ (r : NNReal) (M : ℝ), 0 < r ∧
      ∀ n : ℕ, ‖((r : ℝ) : ℂ) ^ n • vectorCoeff x n‖ ≤ M := by
  choose M R hM hR hbound using fun i ↦ norm_coeff_laurentSeries_le_mul_pow (x i)
  have hMs : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ (hM i).le
  have hRs : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ ↦ (hR i).le
  let A := 1 + ∑ i, M i
  let B := 1 + ∑ i, R i
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one hMs
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hRs
  have hbound' (n : ℕ) : ‖vectorCoeff x n‖ ≤ A * B ^ n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hbound i n).trans ?_
    have h₁ : M i ≤ A :=
      (Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ i)).trans (by simp [A])
    have h₂ : R i ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ (hR j).le) (Finset.mem_univ i)).trans (by simp [B])
    exact mul_le_mul h₁ (pow_le_pow_left₀ (hR i).le h₂ n) (pow_nonneg (hR i).le _) hA.le
  let r : NNReal := ⟨B⁻¹, inv_nonneg.mpr hB.le⟩
  have hr : (r : ℝ) = B⁻¹ := (rfl)
  refine ⟨r, A, NNReal.coe_pos.mp (hr.symm ▸ inv_pos.mpr hB), fun n ↦ ?_⟩
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg, hr]
  calc
    _ ≤ (B⁻¹) ^ n * (A * B ^ n) := by gcongr; exact hbound' n
    _ = A := by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n hB.ne'), mul_one]

private theorem exists_vector_of_weighted_coeff {r : NNReal} (hr : 0 < r)
    {c : ℕ → ι → ℂ} {M : ℝ} (hc : ∀ n, ‖((r : ℝ) : ℂ) ^ n • c n‖ ≤ M) :
    ∃ x : ι → K, (∀ m < 0, vectorCoeff x m = 0) ∧ (∀ n : ℕ, vectorCoeff x n = c n) := by
  have h (i : ι) := exists_laurentSeries_of_coeff_bound (a := (0 : ℂ)) hr
    (c := fun n ↦ c n i) (M := M) fun n ↦ by
      have hi := (norm_le_pi_norm (((r : ℝ) : ℂ) ^ n • c n) i).trans (hc n)
      simpa [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.coe_nonneg, mul_comm] using hi
  choose x hneg hnat using h
  exact ⟨x, fun m hm ↦ funext fun i ↦ hneg i m hm, fun n ↦ funext fun i ↦ hnat i n⟩

/-- Embed the coefficient vectors of a polynomial of degree less than `d` as meromorphic
germs at zero. -/
def polynomialBand (d : ℕ) : (Fin d → ι → ℂ) →ₗ[ℂ] (ι → K) :=
  LinearMap.pi fun i ↦ ∑ j : Fin d,
    ((LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.proj j)).smulRight
      (coordinate (0 : ℂ) ^ (j : ℕ))

omit [Fintype ι] in
/-- Evaluate the polynomial at the meromorphic coordinate germ. -/
@[simp]
theorem polynomialBand_apply (d : ℕ) (a : Fin d → ι → ℂ) (i : ι) :
    polynomialBand d a i = ∑ j : Fin d, a j i • coordinate (0 : ℂ) ^ (j : ℕ) := by
  simp [polynomialBand]

omit [Fintype ι] in
private theorem vectorCoeff_polynomialBand (d : ℕ) (a : Fin d → ι → ℂ) (m : ℤ) :
    vectorCoeff (polynomialBand d a) m =
      if h : 0 ≤ m ∧ m < d then a ⟨m.toNat, by omega⟩ else 0 := by
  classical
  have he (j : Fin d) (i : ι) : a j i • coordinate (0 : ℂ) ^ (j : ℕ) =
      vectorMonomial (j : ℕ) (a j) i := by simp [vectorMonomial]
  have hsum : vectorCoeff (polynomialBand d a) m =
      ∑ j : Fin d, if m = (j : ℕ) then a j else 0 := by
    ext i
    simp only [vectorCoeff, polynomialBand_apply, he, map_sum, HahnSeries.coeff_sum,
      Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (vectorCoeff_vectorMonomial (j : ℕ) m (a j)) i
  rw [hsum]
  split_ifs with h
  · let j : Fin d := ⟨m.toNat, by omega⟩
    have hj : m = (j : ℕ) := by dsimp [j]; omega
    rw [Finset.sum_eq_single j, ite_eq_left hj]
    · intro k _ hkj
      refine ite_eq_right fun hk ↦ hkj ?_
      apply Fin.ext
      omega
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
    have hj := j.isLt
    omega

omit [Fintype ι] in
private theorem eq_polynomialBand_of_coeff_support (d : ℕ) (y : ι → K)
    (hy : ∀ m : ℤ, (m < 0 ∨ d ≤ m) → vectorCoeff y m = 0) :
    y = polynomialBand d (fun j ↦ vectorCoeff y (j : ℕ)) := by
  apply vectorCoeff_injective
  funext m
  rw [vectorCoeff_polynomialBand]
  split_ifs with h
  · rw [Fin.val_mk, Int.toNat_of_nonneg h.1]
  · exact hy m (by omega)

private theorem exists_sub_rescaleSubMonomial_without_principalPart (q : ℂˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι ℂ) (y : ι → K) :
    ∃ z, ∀ m < 0, vectorCoeff (y - rescaleSubMonomial q d C z) m = 0 := by
  obtain ⟨N, hN⟩ := exists_vectorCoeff_lower_bound y
  induction N generalizing y with
  | zero => exact ⟨0, by simpa using hN⟩
  | succ N ih =>
    let k : ℤ := -(N + 1 : ℕ)
    let z := vectorMonomial k (((q : ℂ) ^ k)⁻¹ • vectorCoeff y k)
    have hz : ∀ m < -(N : ℤ), vectorCoeff (y - rescaleSubMonomial q d C z) m = 0 := by
      intro m hm
      rw [vectorCoeff_sub, vectorCoeff_rescaleSubMonomial]
      dsimp only [z]
      rw [vectorCoeff_vectorMonomial, vectorCoeff_vectorMonomial]
      have hmd : m - d ≠ k := by dsimp [k]; omega
      rw [ite_eq_right hmd, Matrix.mulVec_zero, sub_zero]
      by_cases hmk : m = k
      · subst m
        simp [smul_smul, zpow_ne_zero _ (Units.ne_zero q)]
      · rw [ite_eq_right hmk, smul_zero, sub_zero]
        exact hN _ (by dsimp [k] at hmk; omega)
    obtain ⟨w, hw⟩ := ih _ hz
    exact ⟨z + w, by simpa only [map_add, sub_sub] using hw⟩

private theorem vectorCoeff_neg_eq_zero_of_rescaleSubMonomial (q : ℂˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι ℂ) (x : ι → K)
    (hx : ∀ m < 0, vectorCoeff (rescaleSubMonomial q d C x) m = 0) :
    ∀ m < 0, vectorCoeff x m = 0 := by
  obtain ⟨N, hN⟩ := exists_vectorCoeff_lower_bound x
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    apply ih
    intro m hm
    by_cases h : m < -(↑(N + 1) : ℤ)
    · exact hN m h
    · have hstep := hx m (by omega)
      rw [vectorCoeff_rescaleSubMonomial, hN (m - d) (by omega),
        Matrix.mulVec_zero, sub_zero] at hstep
      exact (smul_eq_zero.mp hstep).resolve_left (zpow_ne_zero _ (Units.ne_zero q))

variable [DecidableEq ι]

private def matrixContinuousLinearEquiv (C : Matrix.GeneralLinearGroup ι ℂ) :
    (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
  (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv.toContinuousLinearEquiv

private theorem matrixContinuousLinearEquiv_apply (C : Matrix.GeneralLinearGroup ι ℂ)
    (v : ι → ℂ) : matrixContinuousLinearEquiv C v = (C : Matrix ι ι ℂ) *ᵥ v :=
  Matrix.GeneralLinearGroup.toLin_apply C v

private theorem exists_rescaleSubMonomial_taylor_tail (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (y : ι → K) :
    ∃ x, (∀ m < 0, vectorCoeff x m = 0) ∧
      ∀ m : ℤ, d ≤ m →
        vectorCoeff (rescaleSubMonomial q d (C : Matrix ι ι ℂ) x) m = vectorCoeff y m := by
  obtain ⟨r, M, hr, hy⟩ := exists_weighted_vectorCoeff_bound y
  obtain ⟨c, A, ha, hc⟩ := exists_weighted_backward (r := (r : ℝ)) hq
    (by exact_mod_cast hr.ne') hd (matrixContinuousLinearEquiv C)
    (fun n ↦ vectorCoeff y n) hy
  obtain ⟨x, hx, hx'⟩ := exists_vector_of_weighted_coeff hr ha
  refine ⟨x, hx, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ↑(n + d) := ⟨(m - d).toNat, by omega⟩
  have he : ((n + d : ℕ) : ℤ) - d = (n : ℤ) := by omega
  rw [vectorCoeff_rescaleSubMonomial, he, hx', hx', ← matrixContinuousLinearEquiv_apply,
    zpow_natCast]
  exact hc n

private theorem eq_zero_of_rescaleSubMonomial_coeff_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (x : ι → K)
    (hx : ∀ m : ℤ, (m < 0 ∨ d ≤ m) →
      vectorCoeff (rescaleSubMonomial q d (C : Matrix ι ι ℂ) x) m = 0) : x = 0 := by
  have hn := vectorCoeff_neg_eq_zero_of_rescaleSubMonomial q hd _ x (fun m hm ↦ hx m (.inl hm))
  obtain ⟨r, M, hr, hb⟩ := exists_weighted_vectorCoeff_bound x
  have he (n : ℕ) :
      (q : ℂ) ^ (n + d) • vectorCoeff x (↑(n + d)) -
        matrixContinuousLinearEquiv C (vectorCoeff x n) = 0 := by
    have hn' := hx (↑(n + d)) (.inr (by omega))
    have hshift : ((n + d : ℕ) : ℤ) - d = (n : ℤ) := by omega
    rw [vectorCoeff_rescaleSubMonomial, zpow_natCast, hshift, ← matrixContinuousLinearEquiv_apply]
      at hn'
    exact hn'
  have hz := eq_zero_of_weighted_backward (r := (r : ℝ)) hq
    (by exact_mod_cast hr.ne') hd (matrixContinuousLinearEquiv C) hb he
  apply vectorCoeff_injective
  funext m
  have h : vectorCoeff x m = 0 := by
    by_cases hm : m < 0
    · exact hn m hm
    · have hm' : (m.toNat : ℤ) = m := by omega
      rw [← hm']
      exact congrFun hz m.toNat
  rw [h, vectorCoeff_zero]

/-- Each meromorphic vector germ is the sum of an image under the normalized negative-slope
difference map and a polynomial of degree less than `d`. -/
private theorem exists_rescaleSubMonomial_add_polynomialBand (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (y : ι → K) :
    ∃ x a, rescaleSubMonomial q d (C : Matrix ι ι ℂ) x + polynomialBand d a = y := by
  let D := rescaleSubMonomial q d (C : Matrix ι ι ℂ)
  obtain ⟨z, hz⟩ := exists_sub_rescaleSubMonomial_without_principalPart q hd _ y
  obtain ⟨w, hw, hw'⟩ := exists_rescaleSubMonomial_taylor_tail q hq hd C (y - D z)
  let r := y - D z - D w
  have hr (m : ℤ) (hm : m < 0 ∨ d ≤ m) : vectorCoeff r m = 0 := by
    dsimp only [r]
    rw [vectorCoeff_sub]
    rcases hm with hm | hm
    · rw [hz m hm, vectorCoeff_rescaleSubMonomial, hw m hm, hw (m - d) (by omega)]
      simp
    · rw [hw' m hm, sub_self]
  refine ⟨z + w, fun j ↦ vectorCoeff r (j : ℕ), ?_⟩
  rw [← eq_polynomialBand_of_coeff_support d r hr, map_add]
  dsimp only [r, D]
  abel

/-- The normalized negative-slope equation and the degree band split the space of
meromorphic vector germs. Both the solution and the degree-band representative are unique. -/
def rescaleSubMonomialEquiv (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) :
    ((ι → K) × (Fin d → ι → ℂ)) ≃ₗ[ℂ] (ι → K) := by
  let D := rescaleSubMonomial q d (C : Matrix ι ι ℂ)
  let L := D.coprod (polynomialBand (ι := ι) d)
  refine LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro ⟨x, a⟩ h
    have e : D x + polynomialBand d a = 0 := LinearMap.mem_ker.mp h
    have hx : x = 0 := eq_zero_of_rescaleSubMonomial_coeff_zero q hq hd C x fun m hm ↦ by
      have hh := congrArg (fun y ↦ vectorCoeff y m) e
      rw [vectorCoeff_add, vectorCoeff_polynomialBand, dite_eq_right (by omega), add_zero] at hh
      exact hh.trans (vectorCoeff_zero m)
    subst x
    have ea : polynomialBand d a = 0 := by simpa using e
    suffices a = 0 by simp [this]
    funext j
    have ha := congrArg (fun y ↦ vectorCoeff y (j : ℕ)) ea
    have hj := j.isLt
    rw [vectorCoeff_polynomialBand, dite_eq_left (by omega)] at ha
    have hj' : (⟨((j : ℕ) : ℤ).toNat, by simp⟩ : Fin d) = j :=
      Fin.ext (Int.toNat_natCast _)
    rw [hj'] at ha
    exact ha.trans (vectorCoeff_zero _)
  · intro y
    obtain ⟨x, a, h⟩ := exists_rescaleSubMonomial_add_polynomialBand q hq hd C y
    exact ⟨(x, a), h⟩

/-- The splitting sends a solution and a coefficient band to their combined right-hand side. -/
@[simp]
theorem rescaleSubMonomialEquiv_apply (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ)
    (x : ι → K) (a : Fin d → ι → ℂ) :
    rescaleSubMonomialEquiv q hq hd C (x, a) =
      rescaleSubMonomial q d (C : Matrix ι ι ℂ) x + polynomialBand d a := (rfl)

/-- A negative integral slope has no nonzero meromorphic horizontal germ. -/
theorem rescaleSubMonomial_injective (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) :
    Injective (rescaleSubMonomial q d (C : Matrix ι ι ℂ)) := by
  intro x y h
  have he := (rescaleSubMonomialEquiv q hq hd C).injective
    (by simpa using h : rescaleSubMonomialEquiv q hq hd C (x, 0) =
      rescaleSubMonomialEquiv q hq hd C (y, 0))
  exact congrArg Prod.fst he

/-- Polynomials of degrees `0, …, d-1` give the classes in the cokernel of the normalized
negative-slope difference map. -/
def polynomialBandEquivQuotientRange (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) :
    (Fin d → ι → ℂ) ≃ₗ[ℂ] ((ι → K) ⧸ LinearMap.range
      (rescaleSubMonomial q d (C : Matrix ι ι ℂ))) := by
  let D := rescaleSubMonomial q d (C : Matrix ι ι ℂ)
  let e := rescaleSubMonomialEquiv q hq hd C
  refine LinearEquiv.ofBijective (D.range.mkQ.comp (polynomialBand d))
    ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp (LinearMap.mem_ker.mp ha)
    have h : e (x, 0) = e (0, a) := by simpa [e, D] using hx
    exact congrArg Prod.snd (e.injective h).symm
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective D.range y
    obtain ⟨⟨x, a⟩, h⟩ := e.surjective z
    refine ⟨a, ?_⟩
    have hz : D x + polynomialBand d a = z := by simpa [e, D] using h
    have hx : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero D.range).mpr ⟨x, rfl⟩
    rw [← hz, LinearMap.comp_apply, ← Submodule.mkQ_apply, map_add, hx, zero_add]

/-- The cokernel equivalence is induced by the inclusion of polynomial germs. -/
@[simp]
theorem polynomialBandEquivQuotientRange_apply (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (a : Fin d → ι → ℂ) :
    polynomialBandEquivQuotientRange q hq hd C a =
      Submodule.Quotient.mk (polynomialBand d a) := (rfl)

/-- The cokernel dimension for the normalized difference map for `z^d C` is `d` times
the number of vector coordinates. -/
theorem finrank_quotient_range_rescaleSubMonomial (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) :
    Module.finrank ℂ ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q d (C : Matrix ι ι ℂ))) =
      d * Fintype.card ι := by
  rw [← (polynomialBandEquivQuotientRange q hq hd C).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

end Matrix
end TauCeti.meromorphicGerms
