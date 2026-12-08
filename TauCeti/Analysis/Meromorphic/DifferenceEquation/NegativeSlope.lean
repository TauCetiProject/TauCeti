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
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.FormalMultilinearSeries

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

open Filter Function HahnSeries
open scoped BoundedContinuousFunction Matrix NNReal Topology

namespace TauCeti.meromorphicGerms

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The weighted backward recurrence is contractive on a sufficiently late tail. -/
private theorem existsUnique_bounded_backward_tail {q : ℂ} (hq : ‖q‖ < 1)
    (d : ℕ) (B : E →L[ℂ] E) (b : ℕ →ᵇ E) :
    ∃ N : ℕ, ∃! x : ℕ →ᵇ E, ∀ n,
      x n = q ^ (n + N) • B (x (n + d)) + b (n + N) := by
  have ht : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖B‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖B‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  have hc (n : ℕ) : ‖q‖ ^ (n + N) * ‖B‖ ≤ 1/2 := (hN _ (by omega)).le
  have hmul (n : ℕ) (v : E) : ‖q ^ (n + N) • B v‖ ≤ (1/2 : ℝ) * ‖v‖ := by
    rw [norm_smul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ (n + N) * (‖B‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm v) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
  let F (x : ℕ →ᵇ E) : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ q ^ (n + N) • B (x (n + d)) + b (n + N)) (‖x‖ / 2 + ‖b‖) fun n ↦ by
      refine (norm_add_le ..).trans (add_le_add ?_ (b.norm_coe_le_norm _))
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact (hmul n _).trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _)
        (by norm_num : (0 : ℝ) ≤ 1/2))
  have hF (x : ℕ →ᵇ E) (n : ℕ) : F x n = q ^ (n + N) • B (x (n + d)) + b (n + N) :=
    by simp [F]
  have hcon : ContractingWith (1/2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n ↦ ?_
    simp only [sub_apply, hF, add_sub_add_right_eq_sub,
      ← smul_sub, ← map_sub]
    exact (hmul n _).trans (mul_le_mul_of_nonneg_left ((x - y).norm_coe_le_norm _) (by norm_num))
  refine ⟨N, hcon.fixedPoint F, fun n ↦ ?_, fun x hx ↦ hcon.fixedPoint_unique ?_⟩
  · rw [← hF, hcon.fixedPoint_isFixedPt.eq]
  · ext n
    exact (hF x n).trans (hx n).symm

/-- Fill the finite prefix of a contracting tail using the backward recurrence. -/
private def extendBackward (q : ℂ) (d : ℕ) (hd : 0 < d) (B : E →L[ℂ] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E) (n : ℕ) : E :=
  if n < N then q ^ n • B (extendBackward q d hd B b N tail (n + d)) + b n
  else tail (n - N)
termination_by N - n
decreasing_by omega

omit [CompleteSpace E] in
private theorem extendBackward_eq (q : ℂ) (d : ℕ) (hd : 0 < d) (B : E →L[ℂ] E)
    (b : ℕ →ᵇ E) (N : ℕ) (tail : ℕ →ᵇ E)
    (ht : ∀ n, tail n = q ^ (n + N) • B (tail (n + d)) + b (n + N)) (n : ℕ) :
    extendBackward q d hd B b N tail n =
      q ^ n • B (extendBackward q d hd B b N tail (n + d)) + b n := by
  by_cases hn : n < N
  · rw [extendBackward, ite_eq_left hn]
  · have hnd : ¬ n + d < N := by omega
    have h₁ : extendBackward q d hd B b N tail n = tail (n - N) := by
      rw [extendBackward, ite_eq_right hn]
    have h₂ : extendBackward q d hd B b N tail (n + d) = tail (n + d - N) := by
      rw [extendBackward, ite_eq_right hnd]
    rw [h₁, h₂, ht (n - N), Nat.sub_add_cancel (by omega : N ≤ n)]
    rw [show n - N + d = n + d - N by omega]

/-- With bounded forcing, the entire backward recurrence has one bounded solution. -/
private theorem existsUnique_bounded_backward {q : ℂ} (hq : ‖q‖ < 1)
    {d : ℕ} (hd : 0 < d) (B : E →L[ℂ] E) (b : ℕ →ᵇ E) :
    ∃! x : ℕ →ᵇ E, ∀ n, x n = q ^ n • B (x (n + d)) + b n := by
  obtain ⟨N, tail, ht, hu⟩ := existsUnique_bounded_backward_tail hq d B b
  let x := extendBackward q d hd B b N tail
  have hb (n : ℕ) : ‖x n‖ ≤ ‖tail‖ + ∑ k ∈ Finset.range N, ‖x k‖ := by
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := fun k ↦ ‖x k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left (norm_nonneg tail))
    · have he : x n = tail (n - N) := by
        dsimp only [x]
        rw [extendBackward, ite_eq_right hn]
      rw [he]
      exact (tail.norm_coe_le_norm _).trans (le_add_of_nonneg_right (by positivity))
  let X := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x _ hb
  have hX (n : ℕ) : X n = q ^ n • B (X (n + d)) + b n :=
    extendBackward_eq q d hd B b N tail ht n
  refine ⟨X, hX, fun y hy ↦ ?_⟩
  have htail : ∀ n, y (n + N) = tail n := by
    let shift := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ y (n + N)) ‖y‖ (fun _ ↦ y.norm_coe_le_norm _)
    have hs (n : ℕ) : shift n = q ^ (n + N) • B (shift (n + d)) + b (n + N) := by
      simpa [shift, Nat.add_right_comm] using hy (n + N)
    exact fun n ↦ congrArg (fun z : ℕ →ᵇ E ↦ z n) (hu shift hs)
  ext n
  suffices ∀ k m : ℕ, N - m = k → y m = X m from this (N - n) n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    by_cases h : m < N
    · rw [hy m, hX m, ih (N - (m + d)) (by omega) (m + d) rfl]
    · have he : X m = tail (m - N) := by
        simp only [X, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, x]
        rw [extendBackward, ite_eq_right h]
      rw [he, ← htail, Nat.sub_add_cancel (by omega)]

omit [CompleteSpace E] in
private theorem weighted_backward_iff {q r : ℂ} (hr : r ≠ 0) (d n : ℕ) (C : E ≃L[ℂ] E)
    (u v w : E) :
    r ^ n • u = q ^ n • ((q ^ d / r ^ d) • C.symm.toContinuousLinearMap) (r ^ (n + d) • v) +
      (-(r ^ d)⁻¹) • C.symm (r ^ (n + d) • w) ↔ q ^ (n + d) • v - C u = w := by
  have hc : (r ^ d)⁻¹ * r ^ (n + d) = r ^ n := by
    rw [pow_add, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero d hr), mul_one]
  rw [smul_apply, ContinuousLinearEquiv.coe_coe, map_smul, map_smul]
  simp only [smul_smul, div_eq_mul_inv, neg_mul, mul_assoc, hc]
  rw [← mul_assoc, ← pow_add, mul_comm (q ^ (n + d)) (r ^ n), neg_smul,
    ← smul_smul, ← sub_eq_add_neg, ← smul_sub,
    ← map_smul, ← map_sub, smul_right_inj (pow_ne_zero n hr), C.eq_symm_apply]
  rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm w, eq_comm]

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

private def vectorCoeff (x : ι → K) (m : ℤ) : ι → ℂ :=
  fun i ↦ (laurentSeries 0 (x i)).coeff m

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
  simp only [vectorCoeff, rescaleSubMonomial_apply, map_sub, map_mul, map_pow,
    laurentSeries_coordinate, HahnSeries.coeff_sub, laurentSeries_rescale,
    TauCeti.LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  rw [← RatFunc.single_one_eq_pow, coeff_single_mul, one_mul, map_sum, HahnSeries.coeff_sum]
  simp only [Matrix.mulVec, dotProduct, vectorCoeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

private def vectorMonomial (m : ℤ) (a : ι → ℂ) : ι → K :=
  fun i ↦ a i • coordinate (0 : ℂ) ^ m

omit [Fintype ι] in
private theorem vectorCoeff_vectorMonomial (m n : ℤ) (a : ι → ℂ) :
    vectorCoeff (vectorMonomial m a) n = if n = m then a else 0 := by
  ext i
  simp only [vectorCoeff, vectorMonomial]
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, map_zpow₀, laurentSeries_coordinate,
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

private theorem norm_laurentCoeff_le_mul_pow (x : K) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∀ n : ℕ, ‖(laurentSeries 0 x).coeff (n : ℤ)‖ ≤ M * R ^ n := by
  obtain ⟨N, f, hf, he⟩ := exists_eq_inv_pow_mul x
  obtain ⟨p, hp⟩ := hf
  obtain ⟨M, R, hM, hR, hbound⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  refine ⟨M * R ^ N, R, by positivity, hR, fun n ↦ ?_⟩
  rw [laurentSeries_eq hp.analyticAt he, coeff_single_mul, one_mul,
    show (n : ℤ) - -(N : ℤ) = ((n + N : ℕ) : ℤ) by omega]
  rw [LaurentSeries.coeff_coe_powerSeries, hp.coeff_taylorSeries]
  calc
    ‖p.coeff (n + N)‖ ≤ ‖p (n + N)‖ := by
      simpa only [FormalMultilinearSeries.coeff, norm_one, Pi.one_apply,
        Finset.prod_const_one, mul_one]
        using (p (n + N)).le_opNorm (1 : Fin (n + N) → ℂ)
    _ ≤ _ := by simpa only [pow_add, mul_assoc, mul_comm (R ^ n)] using hbound (n + N)

private theorem exists_weighted_vectorCoeff_bound (x : ι → K) :
    ∃ (r : NNReal) (M : ℝ), 0 < r ∧
      ∀ n : ℕ, ‖((r : ℝ) : ℂ) ^ n • vectorCoeff x n‖ ≤ M := by
  choose M R hM hR hbound using fun i ↦ norm_laurentCoeff_le_mul_pow (x i)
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
  let p i := mkPiRingSeries ℂ (fun n ↦ c n i)
  have hp (i : ι) : 0 < (p i).radius := by
    refine (ENNReal.coe_pos.mpr hr).trans_le ((p i).le_radius_of_bound M fun n ↦ ?_)
    rw [norm_mkPiRingSeries]
    have hi := (norm_le_pi_norm (((r : ℝ) : ℂ) ^ n • c n) i).trans (hc n)
    simpa [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg r), mul_comm] using hi
  have hs (i : ι) := ((p i).hasFPowerSeriesOnBall (hp i)).hasFPowerSeriesAt
  let x (i : ι) : K := mk (p i).sum (hs i).analyticAt.meromorphicAt
  have hcoeff (m : ℤ) (i : ι) :
      vectorCoeff x m i = if m < 0 then 0 else c m.natAbs i := by
    simp only [vectorCoeff, x, laurentSeries_mk_of_analyticAt (hs i).analyticAt]
    rw [PowerSeries.coeff_coe, (hs i).coeff_taylorSeries, coeff_mkPiRingSeries]
  refine ⟨x, fun m hm ↦ ?_, fun n ↦ ?_⟩
  · ext i
    simp [hcoeff, hm]
  · ext i
    simp [hcoeff]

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

private theorem exists_rescaleSubMonomial_taylor_tail (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (y : ι → K) :
    ∃ x, (∀ m < 0, vectorCoeff x m = 0) ∧
      ∀ m : ℤ, d ≤ m →
        vectorCoeff (rescaleSubMonomial q d (C : Matrix ι ι ℂ) x) m = vectorCoeff y m := by
  let T := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv.toContinuousLinearEquiv
  have hT (v : ι → ℂ) : T v = (C : Matrix ι ι ℂ) *ᵥ v :=
    Matrix.GeneralLinearGroup.toLin_apply C v
  obtain ⟨r, M, hr, hy⟩ := exists_weighted_vectorCoeff_bound y
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨c, A, ha, hc⟩ := exists_weighted_backward hq hr' hd T
    (fun n ↦ vectorCoeff y n) hy
  obtain ⟨x, hx, hx'⟩ := exists_vector_of_weighted_coeff hr ha
  refine ⟨x, hx, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ↑(n + d) := ⟨(m - d).toNat, by omega⟩
  have he : ((n + d : ℕ) : ℤ) - d = (n : ℤ) := by omega
  rw [vectorCoeff_rescaleSubMonomial, he, hx', hx', ← hT, zpow_natCast]
  exact hc n

private theorem eq_zero_of_rescaleSubMonomial_coeff_zero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) (C : Matrix.GeneralLinearGroup ι ℂ) (x : ι → K)
    (hx : ∀ m : ℤ, (m < 0 ∨ d ≤ m) →
      vectorCoeff (rescaleSubMonomial q d (C : Matrix ι ι ℂ) x) m = 0) : x = 0 := by
  have hn := vectorCoeff_neg_eq_zero_of_rescaleSubMonomial q hd _ x (fun m hm ↦ hx m (.inl hm))
  let T := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv.toContinuousLinearEquiv
  have hT (v : ι → ℂ) : T v = (C : Matrix ι ι ℂ) *ᵥ v :=
    Matrix.GeneralLinearGroup.toLin_apply C v
  obtain ⟨r, M, hr, hb⟩ := exists_weighted_vectorCoeff_bound x
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he (n : ℕ) :
      (q : ℂ) ^ (n + d) • vectorCoeff x (↑(n + d)) - T (vectorCoeff x n) = 0 := by
    have hn' := hx (↑(n + d)) (.inr (by omega))
    rw [vectorCoeff_rescaleSubMonomial, zpow_natCast,
      show ((n + d : ℕ) : ℤ) - d = (n : ℤ) by omega, ← hT] at hn'
    exact hn'
  have hz := eq_zero_of_weighted_backward hq hr' hd T hb he
  apply vectorCoeff_injective
  funext m
  have h : vectorCoeff x m = 0 := by
    by_cases hm : m < 0
    · exact hn m hm
    · have hm' : (m.toNat : ℤ) = m := by omega
      rw [← hm']
      exact congrFun hz m.toNat
  rw [h]
  ext i
  simp [vectorCoeff]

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
      exact hh.trans (by ext i; simp [vectorCoeff])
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
    exact ha.trans (by ext i; simp [vectorCoeff])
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
theorem injective_rescaleSubMonomial (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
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
