/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Analysis.Meromorphic.Rescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.BackwardRecurrence

/-!
# Negative integral slopes for analytic difference equations

Over a complete nontrivially normed field, the operator `x ↦ x(qz) - z^d Cx(z)` on
meromorphic vector germs has a complement to its image consisting of the polynomials of
degree less than `d` when the dilation is contracting and the constant matrix `C` is
invertible. Multiplication by the system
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
open scoped Matrix NNReal

namespace TauCeti.meromorphicGerms

section Matrix

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

local notation "K" => meromorphicGerms 𝕜 0

/-- The normalized equation for a system with matrix `z^d C`, as a map over the
constant field. -/
def rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜) :
    (ι → K) →ₗ[𝕜] (ι → K) :=
  LinearMap.pi (fun i ↦ (rescale q).toLinearMap.comp (LinearMap.proj i : (ι → K) →ₗ[𝕜] K)) -
    (coordinate (0 : 𝕜) ^ d) •
      LinearMap.pi (fun i ↦ ∑ j, C i j • (LinearMap.proj j : (ι → K) →ₗ[𝕜] K))

/-- The normalized difference operator in vector coordinates. -/
@[simp]
theorem rescaleSubMonomial_apply (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜) (x : ι → K) (i : ι) :
    rescaleSubMonomial q d C x i = rescale q (x i) -
      coordinate (0 : 𝕜) ^ d * ∑ j, C i j • x j := by
  simp [rescaleSubMonomial, smul_eq_mul]

/-- The Laurent coefficient of the normalized difference operator in each coordinate. -/
theorem coeff_laurentSeries_rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜)
    (x : ι → K) (i : ι) (m : ℤ) :
    (laurentSeries 0 (rescaleSubMonomial q d C x i)).coeff m =
      (q : 𝕜) ^ m * (laurentSeries 0 (x i)).coeff m -
        ∑ j, C i j * (laurentSeries 0 (x j)).coeff (m - d) := by
  simp only [rescaleSubMonomial_apply, map_sub, map_mul, map_pow, laurentSeries_coordinate,
    HahnSeries.coeff_sub, laurentSeries_rescale, TauCeti.LaurentSeries.coeff_rescale,
    Units.val_zpow_eq_zpow_val]
  congr 1
  rw [← RatFunc.single_one_eq_pow, coeff_single_mul, one_mul, map_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_laurentSeries_smul (C i j) (x j) (m - d)

private def vectorCoeff (m : ℤ) : (ι → K) →ₗ[𝕜] (ι → 𝕜) :=
  LinearMap.pi fun i ↦
    { toFun := fun x ↦ (laurentSeries 0 (x i)).coeff m
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simpa using coeff_laurentSeries_smul c (x i) m }

omit [Fintype ι] in
private theorem vectorCoeff_apply (m : ℤ) (x : ι → K) (i : ι) :
    vectorCoeff m x i = (laurentSeries 0 (x i)).coeff m := by
  simp [vectorCoeff]

omit [Fintype ι] in
private theorem vectorCoeff_injective :
    Injective (fun x : ι → K ↦ fun m : ℤ ↦ vectorCoeff m x) := by
  intro x y h
  funext i
  apply laurentSeries_injective
  ext m
  simpa only [vectorCoeff_apply] using congrArg (fun c : ℤ → ι → 𝕜 ↦ c m i) h

private theorem vectorCoeff_rescaleSubMonomial (q : 𝕜ˣ) (d : ℕ) (C : Matrix ι ι 𝕜)
    (x : ι → K) (m : ℤ) :
    vectorCoeff m (rescaleSubMonomial q d C x) =
      (q : 𝕜) ^ m • vectorCoeff m x - C *ᵥ vectorCoeff (m - d) x := by
  ext i
  simpa only [vectorCoeff_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct] using coeff_laurentSeries_rescaleSubMonomial q d C x i m

private def vectorMonomial (m : ℤ) (a : ι → 𝕜) : ι → K :=
  fun i ↦ a i • coordinate (0 : 𝕜) ^ m

omit [Fintype ι] in
private theorem vectorCoeff_vectorMonomial (m n : ℤ) (a : ι → 𝕜) :
    vectorCoeff n (vectorMonomial m a) = if n = m then a else 0 := by
  ext i
  simp only [vectorCoeff_apply, vectorMonomial, ite_apply, Pi.zero_apply]
  rw [coeff_laurentSeries_smul, map_zpow₀, laurentSeries_coordinate,
    ← RatFunc.single_zpow, coeff_single]
  split <;> simp

omit [Fintype ι] in
private theorem exists_vectorCoeff_lower_bound [Finite ι] (x : ι → K) :
    ∃ N : ℕ, ∀ m < -(N : ℤ), vectorCoeff m x = 0 := by
  let := Fintype.ofFinite ι
  let L (i : ι) := (laurentSeries 0 (x i)).order
  refine ⟨∑ i, (L i).natAbs, fun m hm ↦ ?_⟩
  ext i
  have h := Finset.single_le_sum (f := fun i ↦ (L i).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hi : m < L i := by omega
  exact coeff_eq_zero_of_lt_order (x := laurentSeries 0 (x i)) hi

private theorem exists_weighted_vectorCoeff_bound (x : ι → K) :
    ∃ (r : 𝕜) (M : ℝ), 0 < ‖r‖ ∧ ∀ n : ℕ, ‖r ^ n • vectorCoeff n x‖ ≤ M := by
  choose M R hM hR hbound using fun i ↦ norm_coeff_laurentSeries_le_mul_pow (x i)
  have hMs : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ (hM i).le
  have hRs : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ ↦ (hR i).le
  let A := 1 + ∑ i, M i
  let B := 1 + ∑ i, R i
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one hMs
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hRs
  have hbound' (n : ℕ) : ‖vectorCoeff n x‖ ≤ A * B ^ n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hbound i n).trans ?_
    have h₁ : M i ≤ A :=
      (Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ i)).trans (by simp [A])
    have h₂ : R i ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ (hR j).le) (Finset.mem_univ i)).trans (by simp [B])
    exact mul_le_mul h₁ (pow_le_pow_left₀ (hR i).le h₂ n) (pow_nonneg (hR i).le _) hA.le
  obtain ⟨r, hr, hrB⟩ := NormedField.exists_norm_lt 𝕜 (inv_pos.mpr hB)
  refine ⟨r, A, hr, fun n ↦ ?_⟩
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (B⁻¹) ^ n * (A * B ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg r) hrB.le n) (hbound' n)
        (norm_nonneg _) (by positivity)
    _ = A := by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n hB.ne'), mul_one]

private theorem exists_vector_of_weighted_coeff [CompleteSpace 𝕜] {r : 𝕜} (hr : 0 < ‖r‖)
    {c : ℕ → ι → 𝕜} {M : ℝ} (hc : ∀ n, ‖r ^ n • c n‖ ≤ M) :
    ∃ x : ι → K, (∀ m < 0, vectorCoeff m x = 0) ∧ (∀ n : ℕ, vectorCoeff n x = c n) := by
  have h (i : ι) := exists_meromorphicGerm_with_laurentSeries_coeff_of_coeff_bound (a := (0 : 𝕜))
    (r := ‖r‖₊) hr (c := fun n ↦ c n i) (M := M) fun n ↦ by
      have hi := (norm_le_pi_norm (r ^ n • c n) i).trans (hc n)
      simpa [Pi.smul_apply, norm_smul, norm_pow, mul_comm] using hi
  choose x hneg hnat using h
  exact ⟨x, fun m hm ↦ funext fun i ↦ hneg i m hm, fun n ↦ funext fun i ↦ hnat i n⟩

/-- Embed the coefficient vectors of a polynomial of degree less than `d` as meromorphic
germs at zero. -/
def polynomialDegreeLTToGerm (d : ℕ) : (Fin d → ι → 𝕜) →ₗ[𝕜] (ι → K) :=
  LinearMap.pi fun i ↦ ∑ j : Fin d,
    ((LinearMap.proj i : (ι → 𝕜) →ₗ[𝕜] 𝕜).comp (LinearMap.proj j)).smulRight
      (coordinate (0 : 𝕜) ^ (j : ℕ))

omit [Fintype ι] in
/-- Evaluate the polynomial at the meromorphic coordinate germ. -/
@[simp]
theorem polynomialDegreeLTToGerm_apply (d : ℕ) (a : Fin d → ι → 𝕜) (i : ι) :
    polynomialDegreeLTToGerm d a i = ∑ j : Fin d, a j i • coordinate (0 : 𝕜) ^ (j : ℕ) := by
  simp [polynomialDegreeLTToGerm]

omit [Fintype ι] in
/-- The Laurent coefficients are the input coefficients in degrees `0 ≤ m < d` and zero
in every other degree. -/
theorem coeff_laurentSeries_polynomialDegreeLTToGerm (d : ℕ) (a : Fin d → ι → 𝕜)
    (i : ι) (m : ℤ) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m =
      if h : 0 ≤ m ∧ m < d then a ⟨m.toNat, by omega⟩ i else 0 := by
  classical
  have hsum : (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m =
      ∑ j : Fin d, if m = (j : ℕ) then a j i else 0 := by
    simp only [polynomialDegreeLTToGerm_apply, map_sum, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [vectorCoeff_apply, vectorMonomial, zpow_natCast, ite_apply, Pi.zero_apply] using
      congrFun (vectorCoeff_vectorMonomial (j : ℕ) m (a j)) i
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
/-- At each index of the input, the Laurent coefficient recovers that input coefficient. -/
@[simp↓]
theorem coeff_laurentSeries_polynomialDegreeLTToGerm_fin {d : ℕ} (a : Fin d → ι → 𝕜)
    (i : ι) (j : Fin d) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff (j : ℕ) = a j i := by
  have hj := j.isLt
  rw [coeff_laurentSeries_polynomialDegreeLTToGerm, dite_eq_left (by omega)]
  exact congrArg (fun k ↦ a k i) (Fin.ext (Int.toNat_natCast _))

omit [Fintype ι] in
/-- Outside degrees `0 ≤ m < d`, the Laurent coefficient is zero. -/
@[simp↓]
theorem coeff_laurentSeries_polynomialDegreeLTToGerm_eq_zero {d : ℕ} (a : Fin d → ι → 𝕜)
    (i : ι) {m : ℤ} (hm : m < 0 ∨ d ≤ m) :
    (laurentSeries 0 (polynomialDegreeLTToGerm d a i)).coeff m = 0 := by
  rw [coeff_laurentSeries_polynomialDegreeLTToGerm, dite_eq_right (by omega)]

omit [Fintype ι] in
/-- A vector germ comes from a polynomial of degree less than `d` exactly when its
Laurent coefficients vanish outside degrees `0 ≤ m < d`. -/
theorem mem_range_polynomialDegreeLTToGerm_iff (d : ℕ) (y : ι → K) :
    y ∈ LinearMap.range (polynomialDegreeLTToGerm d) ↔
      ∀ (m : ℤ), (m < 0 ∨ d ≤ m) → ∀ i, (laurentSeries 0 (y i)).coeff m = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ m hm i
    exact coeff_laurentSeries_polynomialDegreeLTToGerm_eq_zero a i hm
  · intro hy
    refine ⟨fun j ↦ vectorCoeff (j : ℕ) y, vectorCoeff_injective ?_⟩
    funext m i
    simp only [vectorCoeff_apply, coeff_laurentSeries_polynomialDegreeLTToGerm]
    split_ifs with h
    · rw [Int.toNat_of_nonneg h.1]
    · exact (hy m (by omega) i).symm

private theorem exists_sub_rescaleSubMonomial_without_principalPart (q : 𝕜ˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) (y : ι → K) :
    ∃ z, ∀ m < 0, vectorCoeff m (y - rescaleSubMonomial q d C z) = 0 := by
  obtain ⟨N, hN⟩ := exists_vectorCoeff_lower_bound y
  induction N generalizing y with
  | zero => exact ⟨0, by simpa using hN⟩
  | succ N ih =>
    let k : ℤ := -(N + 1 : ℕ)
    let z := vectorMonomial k (((q : 𝕜) ^ k)⁻¹ • vectorCoeff k y)
    have hz : ∀ m < -(N : ℤ), vectorCoeff m (y - rescaleSubMonomial q d C z) = 0 := by
      intro m hm
      rw [map_sub, vectorCoeff_rescaleSubMonomial]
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

private theorem vectorCoeff_neg_eq_zero_of_rescaleSubMonomial (q : 𝕜ˣ)
    {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) (x : ι → K)
    (hx : ∀ m < 0, vectorCoeff m (rescaleSubMonomial q d C x) = 0) :
    ∀ m < 0, vectorCoeff m x = 0 := by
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

/-- For positive `d`, the normalized difference operator has trivial kernel for every unit
dilation and every constant matrix. -/
theorem rescaleSubMonomial_injective (q : 𝕜ˣ) {d : ℕ} (hd : 0 < d) (C : Matrix ι ι 𝕜) :
    Injective (rescaleSubMonomial q d C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hneg := vectorCoeff_neg_eq_zero_of_rescaleSubMonomial q hd C x
    (fun m _ ↦ by rw [hx, map_zero])
  have hnat (n : ℕ) : vectorCoeff (n : ℤ) x = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hprev : vectorCoeff ((n : ℤ) - d) x = 0 := by
        by_cases hn : (n : ℤ) - d < 0
        · exact hneg _ hn
        · rw [← Int.toNat_of_nonneg (le_of_not_gt hn)]
          exact ih _ (by omega)
      have h := congrArg (vectorCoeff (n : ℤ)) hx
      rw [vectorCoeff_rescaleSubMonomial, hprev, Matrix.mulVec_zero, sub_zero, map_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (zpow_ne_zero _ (Units.ne_zero q))
  apply vectorCoeff_injective
  funext m
  simp only [map_zero]
  by_cases hm : m < 0
  · exact hneg m hm
  · rw [← Int.toNat_of_nonneg (le_of_not_gt hm)]
    exact hnat _

variable [DecidableEq ι] [CompleteSpace 𝕜]

private theorem vectorCoeff_rescaleSubMonomial_natAdd (q : 𝕜ˣ) (d : ℕ)
    (C : Matrix.GeneralLinearGroup ι 𝕜) (x : ι → K) (n : ℕ) :
    vectorCoeff (↑(n + d)) (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) =
      (q : 𝕜) ^ (n + d) • vectorCoeff (↑(n + d)) x -
        C.toLin.toLinearEquiv.toContinuousLinearEquiv (vectorCoeff n x) := by
  have hshift : ((n + d : ℕ) : ℤ) - d = (n : ℤ) := by omega
  rw [vectorCoeff_rescaleSubMonomial, hshift, zpow_natCast,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

private theorem exists_rescaleSubMonomial_taylor_tail (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (y : ι → K) :
    ∃ x, (∀ m < 0, vectorCoeff m x = 0) ∧
      ∀ m : ℤ, d ≤ m →
        vectorCoeff m (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) = vectorCoeff m y := by
  obtain ⟨r, M, hr, hy⟩ := exists_weighted_vectorCoeff_bound y
  obtain ⟨c, A, ha, hc⟩ := exists_weighted_backwardRecurrence hq
    (norm_pos_iff.mp hr) hd C.toLin.toLinearEquiv.toContinuousLinearEquiv
    (fun n ↦ vectorCoeff n y) hy
  obtain ⟨x, hx, hx'⟩ := exists_vector_of_weighted_coeff hr ha
  refine ⟨x, hx, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ↑(n + d) := ⟨(m - d).toNat, by omega⟩
  rw [vectorCoeff_rescaleSubMonomial_natAdd, hx', hx']
  exact hc n

private theorem eq_zero_of_rescaleSubMonomial_coeff_zero (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (x : ι → K)
    (hx : ∀ m : ℤ, (m < 0 ∨ d ≤ m) →
      vectorCoeff m (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x) = 0) : x = 0 := by
  have hn := vectorCoeff_neg_eq_zero_of_rescaleSubMonomial q hd _ x (fun m hm ↦ hx m (.inl hm))
  obtain ⟨r, M, hr, hb⟩ := exists_weighted_vectorCoeff_bound x
  have he (n : ℕ) :
      (q : 𝕜) ^ (n + d) • vectorCoeff (↑(n + d)) x -
        C.toLin.toLinearEquiv.toContinuousLinearEquiv (vectorCoeff n x) = 0 := by
    rw [← vectorCoeff_rescaleSubMonomial_natAdd]
    exact hx (↑(n + d)) (.inr (by omega))
  have hz := eq_zero_of_weighted_backwardRecurrence hq
    (norm_pos_iff.mp hr) hd C.toLin.toLinearEquiv.toContinuousLinearEquiv hb he
  apply vectorCoeff_injective
  funext m
  have h : vectorCoeff m x = 0 := by
    by_cases hm : m < 0
    · exact hn m hm
    · have hm' : (m.toNat : ℤ) = m := by omega
      rw [← hm']
      exact congrFun hz m.toNat
  exact h.trans (map_zero _).symm

/-- Each meromorphic vector germ is the sum of an image under the normalized negative-slope
difference map and a polynomial of degree less than `d`. -/
private theorem rescaleSubMonomial_coprod_surjective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Surjective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
      (polynomialDegreeLTToGerm d)) := by
  intro y
  let D := rescaleSubMonomial q d (C : Matrix ι ι 𝕜)
  obtain ⟨z, hz⟩ := exists_sub_rescaleSubMonomial_without_principalPart q hd _ y
  obtain ⟨w, hw, hw'⟩ := exists_rescaleSubMonomial_taylor_tail q hq hd C (y - D z)
  let r := y - D z - D w
  have hr (m : ℤ) (hm : m < 0 ∨ d ≤ m) : vectorCoeff m r = 0 := by
    dsimp only [r]
    rw [map_sub]
    rcases hm with hm | hm
    · rw [hz m hm, vectorCoeff_rescaleSubMonomial, hw m hm, hw (m - d) (by omega)]
      simp
    · rw [hw' m hm, sub_self]
  obtain ⟨a, ha⟩ := (mem_range_polynomialDegreeLTToGerm_iff d r).2
    fun m hm i ↦ by simpa only [vectorCoeff_apply, Pi.zero_apply] using congrFun (hr m hm) i
  refine ⟨(z + w, a), ?_⟩
  rw [LinearMap.coprod_apply, ha, map_add]
  dsimp only [r, D]
  abel

private theorem rescaleSubMonomial_coprod_bijective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Bijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
      (polynomialDegreeLTToGerm d)) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, rescaleSubMonomial_coprod_surjective q hq hd C⟩
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, a⟩ h
  have e := LinearMap.mem_ker.mp h
  rw [LinearMap.coprod_apply] at e
  have hx : x = 0 := eq_zero_of_rescaleSubMonomial_coeff_zero q hq hd C x fun m hm ↦ by
    funext i
    have hh := congrArg (vectorCoeff m) e
    rw [map_add, map_zero] at hh
    simpa only [Pi.add_apply, Pi.zero_apply, vectorCoeff_apply,
      coeff_laurentSeries_polynomialDegreeLTToGerm_eq_zero a i hm, add_zero] using congrFun hh i
  subst x
  have ea : polynomialDegreeLTToGerm d a = 0 := by simpa using e
  suffices a = 0 by simp [this]
  funext j i
  have ha := congrArg (vectorCoeff (j : ℕ)) ea
  rw [map_zero] at ha
  simpa only [Pi.zero_apply, vectorCoeff_apply,
    coeff_laurentSeries_polynomialDegreeLTToGerm_fin] using congrFun ha i

/-- The normalized negative-slope equation splits meromorphic vector germs into an image
and a polynomial of degree less than `d`. Both the solution and the polynomial are unique. -/
def rescaleSubMonomialEquiv (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    ((ι → K) × (Fin d → ι → 𝕜)) ≃ₗ[𝕜] (ι → K) :=
  LinearEquiv.ofBijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).coprod
    (polynomialDegreeLTToGerm d))
    (rescaleSubMonomial_coprod_bijective q hq hd C)

/-- The splitting sends a solution and polynomial coefficients to their combined right-hand side. -/
@[simp]
theorem rescaleSubMonomialEquiv_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜)
    (x : ι → K) (a : Fin d → ι → 𝕜) :
    rescaleSubMonomialEquiv q hq hd C (x, a) =
      rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x + polynomialDegreeLTToGerm d a := by
  rw [rescaleSubMonomialEquiv, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply]

/-- The inverse splitting recovers the solution and coefficients from a known decomposition. -/
@[simp]
theorem rescaleSubMonomialEquiv_symm_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜)
    (x : ι → K) (a : Fin d → ι → 𝕜) :
    (rescaleSubMonomialEquiv q hq hd C).symm
      (rescaleSubMonomial q d (C : Matrix ι ι 𝕜) x + polynomialDegreeLTToGerm d a) =
        (x, a) := by
  rw [← rescaleSubMonomialEquiv_apply q hq hd C, LinearEquiv.symm_apply_apply]

private theorem mkQ_comp_polynomialDegreeLTToGerm_surjective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Surjective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).range.mkQ.comp
      (polynomialDegreeLTToGerm d)) := by
  let D := rescaleSubMonomial q d (C : Matrix ι ι 𝕜)
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective D.range y
  obtain ⟨⟨x, a⟩, h⟩ := (rescaleSubMonomialEquiv q hq hd C).surjective z
  have hz : D x + polynomialDegreeLTToGerm d a = z := by simpa only
    [rescaleSubMonomialEquiv_apply, D] using h
  have hx : D.range.mkQ (D x) = 0 := (Submodule.Quotient.mk_eq_zero D.range).mpr ⟨x, rfl⟩
  refine ⟨a, ?_⟩
  rw [← hz, LinearMap.comp_apply, ← Submodule.mkQ_apply, map_add, hx, zero_add]

private theorem mkQ_comp_polynomialDegreeLTToGerm_bijective (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Bijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).range.mkQ.comp
      (polynomialDegreeLTToGerm d)) := by
  let D := rescaleSubMonomial q d (C : Matrix ι ι 𝕜)
  let e := rescaleSubMonomialEquiv q hq hd C
  refine ⟨LinearMap.ker_eq_bot.mp ?_, mkQ_comp_polynomialDegreeLTToGerm_surjective q hq hd C⟩
  rw [Submodule.eq_bot_iff]
  intro a ha
  have hzero : (Submodule.Quotient.mk (polynomialDegreeLTToGerm d a) :
      (ι → K) ⧸ D.range) = 0 := by
    simpa only [LinearMap.comp_apply, Submodule.mkQ_apply] using LinearMap.mem_ker.mp ha
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hzero
  have h : e (x, 0) = e (0, a) := by simpa [e, D] using hx
  exact congrArg Prod.snd (e.injective h).symm

/-- Polynomials of degree less than `d` represent the cokernel of the normalized
negative-slope difference map. -/
def polynomialDegreeLTEquivQuotientRange (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    (Fin d → ι → 𝕜) ≃ₗ[𝕜] ((ι → K) ⧸ LinearMap.range
      (rescaleSubMonomial q d (C : Matrix ι ι 𝕜))) :=
  LinearEquiv.ofBijective ((rescaleSubMonomial q d (C : Matrix ι ι 𝕜)).range.mkQ.comp
    (polynomialDegreeLTToGerm d))
    (mkQ_comp_polynomialDegreeLTToGerm_bijective q hq hd C)

/-- The cokernel equivalence is induced by the inclusion of polynomial germs. -/
@[simp]
theorem polynomialDegreeLTEquivQuotientRange_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (a : Fin d → ι → 𝕜) :
    polynomialDegreeLTEquivQuotientRange q hq hd C a =
      Submodule.Quotient.mk (polynomialDegreeLTToGerm d a) := by
  rw [polynomialDegreeLTEquivQuotientRange, LinearEquiv.ofBijective_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply]

/-- The inverse cokernel equivalence recovers the coefficients of a polynomial representative. -/
@[simp]
theorem polynomialDegreeLTEquivQuotientRange_symm_apply (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) (a : Fin d → ι → 𝕜) :
    (polynomialDegreeLTEquivQuotientRange q hq hd C).symm
      (Submodule.Quotient.mk (polynomialDegreeLTToGerm d a)) = a := by
  rw [← polynomialDegreeLTEquivQuotientRange_apply q hq hd C, LinearEquiv.symm_apply_apply]

/-- The cokernel dimension for the normalized difference map for `z^d C` is `d` times
the number of vector coordinates. -/
theorem finrank_quotient_range_rescaleSubMonomial (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι 𝕜) :
    Module.finrank 𝕜 ((ι → K) ⧸ LinearMap.range (rescaleSubMonomial q d (C : Matrix ι ι 𝕜))) =
      d * Fintype.card ι := by
  rw [← (polynomialDegreeLTEquivQuotientRange q hq hd C).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

end Matrix
end TauCeti.meromorphicGerms
