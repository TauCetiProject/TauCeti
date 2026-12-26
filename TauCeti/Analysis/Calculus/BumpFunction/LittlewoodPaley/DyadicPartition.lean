/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth inhomogeneous dyadic partitions

A **smooth inhomogeneous dyadic partition** of a real normed space `E` is a sequence of smooth
functions `ψ₀, ψ₁, ψ₂, … : E → ℝ` with sum `1`, where `ψ₀` is supported in a ball, `ψⱼ` for `j ≥ 1`
is supported in an annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b`, and `‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`.
These are the properties of a frequency partition on which the theory of Besov spaces rests. No
relation between the pieces at different scales is assumed, nor any sign or symmetry.

The pieces of two dyadic partitions meet only at nearby indices, so that each piece of one is a
finite sum of its products with the pieces of the other. This is what makes the function spaces
built from two dyadic partitions agree.

The basic examples telescope: a smooth compactly supported `χ` equal to `1` near the origin gives
the partition `χ, χ (2⁻¹ ·) - χ, χ (2⁻² ·) - χ (2⁻¹ ·), …`. The inhomogeneous Littlewood–Paley
partition of a bump function (`ContDiffBump.inhomogeneousLittlewoodPaley`) is of this form.

## Main declarations

* `TauCeti.IsDyadicPartition`: the predicate that `ψ : ℕ → E → ℝ` is a smooth inhomogeneous dyadic
  partition.
* `TauCeti.IsDyadicPartition.exists_mul_eq_zero`: finite overlap, between two partitions.
* `TauCeti.IsDyadicPartition.exists_eq_sum_Ico_mul`: a piece of one partition is the sum of its
  products with the nearby pieces of another.
* `TauCeti.isDyadicPartition_telescope`: the partition of a cutoff function.
* `ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`: the partition of a bump function.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.1.
-/

public section

open Filter Metric Topology
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence `ψ₀, ψ₁, ψ₂, …` of real functions on `E` is a **smooth inhomogeneous dyadic
partition** if the `ψⱼ` are smooth with sum `1`, `ψ₀` is supported in a ball, `ψⱼ` for `j ≥ 1` is
supported in an annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b` with `a > 0`, and the derivatives of order `k` satisfy
`‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. -/
structure IsDyadicPartition (ψ : ℕ → E → ℝ) : Prop where
  /-- The pieces are smooth. -/
  contDiff (j : ℕ) : ContDiff ℝ ∞ (ψ j)
  /-- The pieces are supported in balls and, for `j ≠ 0`, in annuli, of radii comparable to
  `2^j`. -/
  exists_norm_le_and_le_norm : ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℕ) (ξ : E), ψ j ξ ≠ 0 →
    ‖ξ‖ ≤ 2 ^ j * b ∧ (j ≠ 0 → 2 ^ j * a ≤ ‖ξ‖)
  /-- The derivatives of order `k` are `O(2^{-jk})`. -/
  exists_norm_iteratedFDeriv_le (k : ℕ) : ∃ B : ℝ, ∀ (j : ℕ) (ξ : E),
    ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ B / (2 ^ j) ^ k
  /-- The pieces sum to `1`. -/
  hasSum (ξ : E) : HasSum (fun j ↦ ψ j ξ) 1

namespace IsDyadicPartition

variable {ψ ψ' : ℕ → E → ℝ}

/-- The pieces of a dyadic partition are compactly supported. -/
theorem hasCompactSupport [ProperSpace E] (hψ : IsDyadicPartition ψ) (j : ℕ) :
    HasCompactSupport (ψ j) := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 ^ j * b))
    fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hab j ξ hξ).1

/-- On the closed support of the pieces of a dyadic partition, `1 + ‖ξ‖ ^ 2` is comparable to
`(2^j) ^ 2`, uniformly in `j`. -/
theorem exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
    (hψ : IsDyadicPartition ψ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℕ), ∀ ξ ∈ tsupport (ψ j),
      a * (2 ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * (2 ^ j) ^ 2 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  refine ⟨min 1 (a ^ 2), 1 + b ^ 2, by positivity, fun j ↦ ?_⟩
  have hcont : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2 := by fun_prop
  -- Both inequalities are closed conditions, so it is enough to check them where `ψⱼ ≠ 0`.
  refine closure_minimal (t := {ξ : E | min 1 (a ^ 2) * (2 ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧
    1 + ‖ξ‖ ^ 2 ≤ (1 + b ^ 2) * (2 ^ j) ^ 2}) (fun ξ hξ ↦ ?_)
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  obtain ⟨hle, hge⟩ := hab j ξ hξ
  have h1 : (1 : ℝ) ≤ (2 ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  have hsq : ‖ξ‖ ^ 2 ≤ (2 ^ j) ^ 2 * b ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg ξ) hle 2
  refine ⟨?_, by linarith⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · calc min 1 (a ^ 2) * (2 ^ j) ^ 2 ≤ a ^ 2 * (2 ^ j) ^ 2 := by gcongr; exact min_le_right _ _
      _ = (2 ^ j * a) ^ 2 := by ring
      _ ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hge hj) 2
      _ ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_left zero_le_one

/-- **Finite overlap.** The pieces of two dyadic partitions whose indices differ by at least some
fixed `L` have disjoint supports. -/
theorem exists_mul_eq_zero (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ') :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k ∨ k + L ≤ j → ∀ ξ, ψ j ξ * ψ' k ξ = 0 := by
  -- One half of the statement, for the two orders of the partitions.
  have key {ψ ψ' : ℕ → E → ℝ} (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ') :
      ∃ L : ℕ, ∀ L' ≥ L, ∀ j k : ℕ, j + L' ≤ k → ∀ ξ, ψ j ξ * ψ' k ξ = 0 := by
    obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_norm
    obtain ⟨a, _, ha, ha'⟩ := hψ'.exists_norm_le_and_le_norm
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (b / a) (one_lt_two (α := ℝ))
    refine ⟨L + 1, fun L' hL' j k hjk ξ ↦ ?_⟩
    by_contra h
    have h1 := (hb j ξ (left_ne_zero_of_mul h)).1
    have h2 := (ha' k ξ (right_ne_zero_of_mul h)).2 (by omega)
    have h3 : (2 : ℝ) ^ (j + L) * a ≤ 2 ^ k * a := by
      gcongr
      · exact one_le_two
      · omega
    have h4 : (2 : ℝ) ^ j * b < 2 ^ j * (2 ^ L * a) := by
      gcongr
      exact (div_lt_iff₀ ha).1 hL
    rw [pow_add, mul_assoc] at h3
    linarith
  obtain ⟨L₁, h₁⟩ := key hψ hψ'
  obtain ⟨L₂, h₂⟩ := key hψ' hψ
  refine ⟨max L₁ L₂, fun j k hjk ξ ↦ hjk.elim (fun h ↦ h₁ _ (le_max_left _ _) j k h ξ) fun h ↦ ?_⟩
  rw [mul_comm]
  exact h₂ _ (le_max_right _ _) k j h ξ

/-- **Two dyadic partitions differ only at nearby indices.** Each piece `ψⱼ` of a dyadic partition
is the sum of its products `ψⱼ ψ'ₖ` with the pieces of another one of index
`j - L ≤ k < j + L`. -/
theorem exists_eq_sum_Ico_mul (hψ : IsDyadicPartition ψ) (hψ' : IsDyadicPartition ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (ξ : E), ψ j ξ = ∑ k ∈ Finset.Ico (j - L) (j + L), ψ j ξ * ψ' k ξ := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'
  refine ⟨L, fun j ξ ↦ ?_⟩
  have h := (hψ'.hasSum ξ).mul_left (ψ j ξ)
  rw [mul_one] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ hL j k ?_ ξ)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  omega

end IsDyadicPartition

section Telescope

/-! ### The dyadic partition of a cutoff function -/

variable {χ : E → ℝ} {r R : ℝ} {ψ : ℕ → E → ℝ}

private theorem norm_inv_two_pow_smul (j : ℕ) (ξ : E) : ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ = ‖ξ‖ / 2 ^ j := by
  rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_eq_div]

/-- The support condition for the pieces `χ (2^{-(j+1)} ·) - χ (2^{-j} ·)`: above `2^{j+1} R` both
terms vanish, and below `2^j r` both are `1`. -/
private theorem norm_le_and_le_norm_of_telescope_ne_zero (hr : 0 < r) (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1)
    (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) {j : ℕ} {ξ : E}
    (hξ : χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) ≠ 0) :
    ‖ξ‖ ≤ 2 ^ (j + 1) * R ∧ 2 ^ (j + 1) * (r / 2) ≤ ‖ξ‖ := by
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ one_le_two j.le_succ
  constructor
  · by_contra! h
    -- Here `R ≥ 0`, since `χ` does not vanish at the origin.
    have hR : 0 ≤ R := by
      by_contra! hR
      simpa [h1 0 (by simpa using hr.le)] using h0 0 (by simpa using hR)
    refine hξ ?_
    rw [h0, h0, sub_zero]
    · rw [norm_inv_two_pow_smul, lt_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right h2 hR).trans_lt h
    · rwa [norm_inv_two_pow_smul, lt_div_iff₀' (by positivity)]
  · by_contra! h
    have h' : ‖ξ‖ ≤ 2 ^ j * r := by
      rw [pow_succ] at h
      linarith
    refine hξ ?_
    rw [h1, h1, sub_self]
    · rwa [norm_inv_two_pow_smul, div_le_iff₀' (by positivity)]
    · rw [norm_inv_two_pow_smul, div_le_iff₀' (by positivity)]
      exact h'.trans (mul_le_mul_of_nonneg_right h2 hr.le)

/-- The derivatives of order `k` of the pieces `χ (2^{-(j+1)} ·) - χ (2^{-j} ·)` are
`O(2^{-(j+1)k})`. -/
private theorem norm_iteratedFDeriv_telescope_le {k : ℕ} {M : ℝ} (hχ : ContDiff ℝ k χ)
    (hM : ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ M) (j : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ k
        (fun ξ ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) ξ‖ ≤
      (1 + 2 ^ k) * M / (2 ^ (j + 1)) ^ k := by
  have hsmooth (c : ℝ) : ContDiff ℝ k fun ξ ↦ χ (c • ξ) := hχ.comp (contDiff_const_smul c)
  -- Each term `χ (2^{-i} ·)` has `k`-th derivative at most `M / 2^{ik}`.
  have hterm (i : ℕ) :
      ‖iteratedFDeriv ℝ k (fun y ↦ χ (((2 : ℝ) ^ i)⁻¹ • y)) ξ‖ ≤ M / (2 ^ i) ^ k := by
    rw [iteratedFDeriv_comp_const_smul _ hχ, norm_smul, norm_pow, norm_inv, norm_pow,
      Real.norm_two, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM _) (by positivity)
  rw [fun_iteratedFDeriv_sub_apply (f := fun y ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • y))
    (g := fun y ↦ χ (((2 : ℝ) ^ j)⁻¹ • y)) (hsmooth _).contDiffAt (hsmooth _).contDiffAt]
  refine (norm_sub_le _ _).trans ((add_le_add (hterm _) (hterm _)).trans_eq ?_)
  rw [pow_succ, mul_pow]
  field_simp

/-- The pieces of the partition of a cutoff function sum to `1`: the partial sums telescope to
`χ (2^{-N} ·)`, which is eventually `1`, and the terms vanish from the same index on. -/
private theorem hasSum_telescope (hr : 0 < r) (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) (hψ0 : ψ 0 = χ)
    (hψ : ∀ j ξ, ψ (j + 1) ξ = χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) (ξ : E) :
    HasSum (fun j ↦ ψ j ξ) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖ξ‖ / r) (one_lt_two (α := ℝ))
  have hone {j : ℕ} (hj : N ≤ j) : χ (((2 : ℝ) ^ j)⁻¹ • ξ) = 1 := by
    refine h1 _ ?_
    rw [norm_inv_two_pow_smul, div_le_iff₀ (by positivity), ← div_le_iff₀' hr]
    exact hN.le.trans (pow_le_pow_right₀ one_le_two hj)
  have hsum (n : ℕ) : ∑ j ∈ Finset.range (n + 1), ψ j ξ = χ (((2 : ℝ) ^ n)⁻¹ • ξ) := by
    rw [Finset.sum_range_succ', hψ0]
    simp_rw [hψ]
    rw [Finset.sum_range_sub fun j ↦ χ (((2 : ℝ) ^ j)⁻¹ • ξ)]
    simp
  rw [← hone le_rfl, ← hsum N]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [hψ, hone (by omega), hone (by omega), sub_self]

/-- **The dyadic partition of a cutoff function.** Let `χ` be a smooth function equal to `1` on the
closed ball of radius `r > 0` and to `0` outside the closed ball of radius `R`. Then
`ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` for `j ≥ 1`, is a smooth inhomogeneous dyadic
partition. -/
theorem isDyadicPartition_telescope [ProperSpace E] (hχ : ContDiff ℝ ∞ χ) (hr : 0 < r)
    (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) (hψ0 : ψ 0 = χ)
    (hψ : ∀ j ξ, ψ (j + 1) ξ = χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) :
    IsDyadicPartition ψ := by
  have hψ' (j : ℕ) : ψ (j + 1) =
      fun ξ ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) := funext (hψ j)
  have hball (ξ : E) (hξ : χ ξ ≠ 0) : ‖ξ‖ ≤ R := le_of_not_gt fun h ↦ hξ (h0 ξ h)
  refine ⟨fun j ↦ ?_, ⟨r / 2, R, by positivity, fun j ξ hξ ↦ ?_⟩, fun k ↦ ?_,
    hasSum_telescope hr h1 hψ0 hψ⟩
  · rcases j with _ | j
    · rwa [hψ0]
    · rw [hψ']
      exact (hχ.comp (contDiff_const_smul _)).sub (hχ.comp (contDiff_const_smul _))
  · rcases j with _ | j
    · rw [hψ0] at hξ
      exact ⟨by simpa using hball ξ hξ, fun h ↦ absurd rfl h⟩
    · rw [hψ] at hξ
      exact (norm_le_and_le_norm_of_telescope_ne_zero hr h1 h0 hξ).imp_right fun h _ ↦ h
  · have hcs : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun ξ hξ ↦
        mem_closedBall_zero_iff.2 (hball ξ hξ)
    have hχk : ContDiff ℝ k χ := hχ.of_le (mod_cast le_top)
    obtain ⟨M, hM0, hM⟩ := hcs.exists_bound_iteratedFDeriv_of_contDiff hχk
    refine ⟨(1 + 2 ^ k) * M, fun j ξ ↦ ?_⟩
    rcases j with _ | j
    · rw [hψ0, pow_zero, one_pow, div_one]
      exact (hM k le_rfl ξ).trans
        (le_mul_of_one_le_left hM0 (le_add_of_nonneg_right (by positivity)))
    · rw [hψ']
      exact norm_iteratedFDeriv_telescope_le hχk (hM k le_rfl) j ξ

end Telescope

end TauCeti

/-- The inhomogeneous Littlewood–Paley partition of a bump function is a smooth inhomogeneous
dyadic partition. -/
theorem ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [HasContDiffBump E]
    (φ : ContDiffBump (0 : E)) :
    TauCeti.IsDyadicPartition φ.inhomogeneousLittlewoodPaley :=
  TauCeti.isDyadicPartition_telescope φ.contDiff φ.rIn_pos
    (fun _ hξ ↦ φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ))
    (fun _ hξ ↦ φ.zero_of_le_dist (by simpa using hξ.le))
    φ.inhomogeneousLittlewoodPaley_zero φ.inhomogeneousLittlewoodPaley_succ_apply
