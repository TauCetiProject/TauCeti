/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Smooth inhomogeneous dyadic partitions

A **smooth dyadic family** on a real normed space `E` is a sequence of smooth functions
`ψ₀, ψ₁, ψ₂, … : E → ℝ` such that `ψⱼ` is supported where `1 + ‖ξ‖` is comparable to `2^j`, that is
in a ball for small `j` and in an annulus of radii comparable to `2^j` for large `j`, and such that
`‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. A **smooth inhomogeneous dyadic partition** is a smooth
dyadic family with sum `1`. These are the properties of a frequency partition on which the theory of
Besov spaces rests. No relation between the pieces at different scales is assumed, nor any sign or
symmetry.

The pieces of two dyadic families meet only at nearby indices, so that each piece of a family is a
finite sum of its products with the pieces of a partition. This is what makes the function spaces
built from two dyadic partitions agree.

Dyadic families that do not sum to `1` arise as enlarged cutoffs. The sums of neighbouring pieces of
a dyadic family form a dyadic family, and for a dyadic partition `ψ` and a large enough window the
resulting `Ψⱼ` equals `1` on the support of `ψⱼ`.

The basic examples of partitions telescope: a smooth compactly supported `χ` equal to `1` near the
origin gives the partition `χ, χ (2⁻¹ ·) - χ, χ (2⁻² ·) - χ (2⁻¹ ·), …`. The inhomogeneous
Littlewood–Paley partition of a bump function (`ContDiffBump.inhomogeneousLittlewoodPaley`) is of
this form.

## Main declarations

* `TauCeti.IsDyadicFamily`: the predicate that `ψ : ℕ → E → ℝ` is a smooth dyadic family.
* `TauCeti.IsDyadicPartition`: the predicate that `ψ` is a smooth inhomogeneous dyadic partition.
* `TauCeti.IsDyadicFamily.memLp_top_ofReal`: the pieces are essentially bounded.
* `TauCeti.IsDyadicFamily.exists_lt_add_of_mem_tsupport` and
  `TauCeti.IsDyadicFamily.exists_mul_eq_zero`: finite overlap, between two families.
* `TauCeti.IsDyadicFamily.exists_sum_norm_iteratedFDeriv_le`: the sums of the norms of the
  derivatives of the pieces are bounded; `TauCeti.IsDyadicFamily.exists_sum_sq_le`: so are the sums
  of the squares of the pieces.
* `TauCeti.IsDyadicFamily.exists_eq_sum_Ico_mul`: a piece of a family is the sum of its products
  with the nearby pieces of a partition.
* `TauCeti.IsDyadicFamily.sum_of_forall_mem`: sums of neighbouring pieces form a dyadic family.
* `TauCeti.IsDyadicPartition.exists_isDyadicFamily_mul_eq`: every dyadic partition has enlarged
  cutoffs `Ψⱼ` with `Ψⱼ ψⱼ = ψⱼ`.
* `TauCeti.IsDyadicPartition.exists_sum_eq_one`: the partial sums of a dyadic partition are
  eventually `1` on bounded sets.
* `TauCeti.IsDyadicTelescope`: the partition of a cutoff function, a dyadic partition by
  `TauCeti.IsDyadicTelescope.isDyadicPartition`, and
  `TauCeti.mul_le_norm_and_norm_le_of_comp_inv_smul_sub_comp_inv_smul_ne_zero`: the supports of
  its pieces.
* `ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`: the partition of a bump function.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Triebel, *Theory of Function Spaces*, Section 2.3.1.
-/

public section

open Filter Metric Topology
open scoped ContDiff ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence `ψ₀, ψ₁, ψ₂, …` of real functions on `E` is a **smooth dyadic family** if the `ψⱼ`
are smooth, `ψⱼ` is supported where `2^j a ≤ 1 + ‖ξ‖` and `‖ξ‖ ≤ 2^j b` for some `a > 0` and `b`,
and the derivatives of order `k` satisfy `‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`.

The lower support condition says that `ψⱼ` is supported in an annulus of radii comparable to `2^j`
once `j` is large, and is no restriction on the first few pieces. -/
structure IsDyadicFamily (ψ : ℕ → E → ℝ) : Prop where
  /-- The pieces are smooth. -/
  contDiff (j : ℕ) : ContDiff ℝ ∞ (ψ j)
  /-- The `j`-th piece is supported where `1 + ‖ξ‖` is comparable to `2^j`. -/
  exists_norm_le_and_le_one_add_norm : ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℕ) (ξ : E), ψ j ξ ≠ 0 →
    ‖ξ‖ ≤ 2 ^ j * b ∧ 2 ^ j * a ≤ 1 + ‖ξ‖
  /-- The derivatives of order `k` are `O(2^{-jk})`. -/
  exists_norm_iteratedFDeriv_le (k : ℕ) : ∃ B : ℝ, ∀ (j : ℕ) (ξ : E),
    ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ B / (2 ^ j) ^ k

/-- A **smooth inhomogeneous dyadic partition** is a smooth dyadic family `ψ₀, ψ₁, ψ₂, …` with
sum `1`. -/
structure IsDyadicPartition (ψ : ℕ → E → ℝ) : Prop extends IsDyadicFamily ψ where
  /-- The pieces sum to `1`. -/
  hasSum (ξ : E) : HasSum (fun j ↦ ψ j ξ) 1

namespace IsDyadicFamily

variable {ψ ψ' : ℕ → E → ℝ}

/-- The constants in the derivative bounds `‖D^k ψⱼ‖ ≤ B / 2^{jk}` of a dyadic family can be taken
nonnegative. -/
theorem exists_nonneg_and_norm_iteratedFDeriv_le (hψ : IsDyadicFamily ψ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : E), ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
  exact ⟨B, by simpa using (norm_nonneg _).trans (hB 0 0), hB⟩

/-- The pieces of a dyadic family are compactly supported. -/
theorem hasCompactSupport [ProperSpace E] (hψ : IsDyadicFamily ψ) (j : ℕ) :
    HasCompactSupport (ψ j) := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 ^ j * b))
    fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hab j ξ hξ).1

/-- The pieces of a dyadic family, as complex functions, are essentially bounded: they are
continuous and uniformly bounded. This is what makes them `L²` Fourier multipliers. -/
theorem memLp_top_ofReal [MeasurableSpace E] [OpensMeasurableSpace E] (hψ : IsDyadicFamily ψ)
    (j : ℕ) (μ : MeasureTheory.Measure E) : MeasureTheory.MemLp (fun ξ ↦ (ψ j ξ : ℂ)) ∞ μ := by
  obtain ⟨B, -, hB⟩ := hψ.exists_nonneg_and_norm_iteratedFDeriv_le 0
  refine (MeasureTheory.memLp_top_of_bound (hψ.contDiff j).continuous.aestronglyMeasurable B
    (.of_forall fun ξ ↦ ?_)).ofReal
  simpa using hB j ξ

/-- On the closed support of the pieces of a dyadic family, `1 + ‖ξ‖ ^ 2` is comparable to
`(2^j) ^ 2`, uniformly in `j`. -/
theorem exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
    (hψ : IsDyadicFamily ψ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℕ), ∀ ξ ∈ tsupport (ψ j),
      a * (2 ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * (2 ^ j) ^ 2 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  refine ⟨a ^ 2 / 2, 1 + b ^ 2, by positivity, fun j ↦ ?_⟩
  have hcont : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2 := by fun_prop
  -- Both inequalities are closed conditions, so it is enough to check them where `ψⱼ ≠ 0`.
  refine closure_minimal (t := {ξ : E | a ^ 2 / 2 * (2 ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧
    1 + ‖ξ‖ ^ 2 ≤ (1 + b ^ 2) * (2 ^ j) ^ 2}) (fun ξ hξ ↦ ?_)
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  obtain ⟨hle, hge⟩ := hab j ξ hξ
  have h1 : (1 : ℝ) ≤ (2 ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hle 2
  have hsq' := pow_le_pow_left₀ (by positivity) hge 2
  rw [mul_pow] at hsq hsq'
  exact ⟨by linarith [sq_nonneg (1 - ‖ξ‖)], by linarith⟩

/-- **Finite overlap, on closed supports.** There is `L` such that whenever the closed supports of
the pieces `ψⱼ` and `ψ'ₖ` of two dyadic families meet, `k < j + L`. -/
theorem exists_lt_add_of_mem_tsupport (hψ : IsDyadicFamily ψ) (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j k : ℕ) (ξ : E), ξ ∈ tsupport (ψ j) → ξ ∈ tsupport (ψ' k) → k < j + L := by
  obtain ⟨_, b, -, hb⟩ := hψ.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨a, _, ha, ha'⟩ := hψ'.exists_le_one_add_norm_sq_and_one_add_norm_sq_le_of_mem_tsupport
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2 ^ 2)
  refine ⟨L, fun j k ξ hj hk ↦ ?_⟩
  have h : a * (2 ^ k) ^ 2 < a * (2 ^ (j + L)) ^ 2 := by
    calc a * (2 ^ k) ^ 2 ≤ b * (2 ^ j) ^ 2 := (ha' k ξ hk).1.trans (hb j ξ hj).2
      _ < (2 ^ 2) ^ L * a * (2 ^ j) ^ 2 := by gcongr; exact (div_lt_iff₀ ha).1 hL
      _ = a * (2 ^ (j + L)) ^ 2 := by rw [← pow_mul 2 2 L]; ring
  exact (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_left h ha.le))

/-- **Finite overlap.** The pieces of two dyadic families whose indices differ by at least some
fixed `L` have disjoint supports. -/
theorem exists_mul_eq_zero (hψ : IsDyadicFamily ψ) (hψ' : IsDyadicFamily ψ') :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k ∨ k + L ≤ j → ∀ ξ, ψ j ξ * ψ' k ξ = 0 := by
  obtain ⟨L₁, h₁⟩ := hψ.exists_lt_add_of_mem_tsupport hψ'
  obtain ⟨L₂, h₂⟩ := hψ'.exists_lt_add_of_mem_tsupport hψ
  refine ⟨max L₁ L₂, fun j k hjk ξ ↦ ?_⟩
  by_contra h
  have hj := subset_tsupport _ (left_ne_zero_of_mul h)
  have hk := subset_tsupport _ (right_ne_zero_of_mul h)
  have := h₁ j k ξ hj hk
  have := h₂ k j ξ hk hj
  omega

/-- **Bounded sums of derivatives.** At each point only boundedly many pieces of a dyadic family are
active, so the sums `∑ⱼ ‖D^k ψⱼ(ξ)‖` over finite sets of indices are bounded uniformly in `ξ`. -/
theorem exists_sum_norm_iteratedFDeriv_le (hψ : IsDyadicFamily ψ) (k : ℕ) :
    ∃ C : ℝ, ∀ (t : Finset ℕ) (ξ : E), ∑ j ∈ t, ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ C := by
  classical
  obtain ⟨L, hL⟩ := hψ.exists_lt_add_of_mem_tsupport hψ
  obtain ⟨B, hB0, hB⟩ := hψ.exists_nonneg_and_norm_iteratedFDeriv_le k
  refine ⟨L * B, fun t ξ ↦ ?_⟩
  -- Two pieces whose derivatives do not vanish at `ξ` have indices at distance less than `L`.
  have hcard := card_filter_ne_zero_le_of_mul_eq_zero
    (f := fun i ↦ ‖iteratedFDeriv ℝ k (ψ i) ξ‖) Nat.cast_injective (L := L) (fun i j hij ↦ by
      by_contra h
      have := hL i j ξ
        (support_iteratedFDeriv_subset k (norm_ne_zero_iff.1 (left_ne_zero_of_mul h)))
        (support_iteratedFDeriv_subset k (norm_ne_zero_iff.1 (right_ne_zero_of_mul h)))
      omega) t
  rw [← Finset.sum_filter_ne_zero]
  calc ∑ j ∈ t with ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≠ 0, ‖iteratedFDeriv ℝ k (ψ j) ξ‖
      ≤ (t.filter fun j ↦ ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≠ 0).card • B :=
        Finset.sum_le_card_nsmul _ _ _ fun j _ ↦
          (hB j ξ).trans (div_le_self hB0 (one_le_pow₀ (one_le_pow₀ one_le_two)))
    _ ≤ L * B := by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (mod_cast hcard) hB0

/-- **Bounded sums of squares.** The sums `∑ⱼ ψⱼ(ξ)²` of the pieces of a dyadic family over finite
sets of indices are bounded uniformly in `ξ`. -/
theorem exists_sum_sq_le (hψ : IsDyadicFamily ψ) :
    ∃ C : ℝ, ∀ (t : Finset ℕ) (ξ : E), ∑ j ∈ t, ψ j ξ ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := hψ.exists_sum_norm_iteratedFDeriv_le 0
  simp only [norm_iteratedFDeriv_zero] at hC
  refine ⟨C ^ 2, fun t ξ ↦ ?_⟩
  calc ∑ j ∈ t, ψ j ξ ^ 2 = ∑ j ∈ t, ‖ψ j ξ‖ ^ 2 := by simp
    _ ≤ (∑ j ∈ t, ‖ψ j ξ‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ C ^ 2 := by gcongr; exact hC t ξ

/-- **Sums of neighbouring pieces.** If the finite sets `S j` contain only indices within `L` of
`j`, then the sums `∑_{k ∈ S j} ψₖ` of pieces of a dyadic family form a dyadic family. -/
theorem sum_of_forall_mem (hψ : IsDyadicFamily ψ) {S : ℕ → Finset ℕ} {L : ℕ}
    (hS : ∀ j, ∀ k ∈ S j, j ≤ k + L ∧ k ≤ j + L) :
    IsDyadicFamily fun j ξ ↦ ∑ k ∈ S j, ψ k ξ := by
  have hpow {j k : ℕ} (h : j ≤ k + L) : (2 : ℝ) ^ j ≤ 2 ^ k * 2 ^ L :=
    (pow_le_pow_right₀ one_le_two h).trans_eq (pow_add _ _ _)
  refine ⟨fun j ↦ ContDiff.sum fun k _ ↦ hψ.contDiff k, ?_, fun m ↦ ?_⟩
  · obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
    refine ⟨a / 2 ^ L, 2 ^ L * max b 0, by positivity, fun j ξ hξ ↦ ?_⟩
    obtain ⟨k, hk, hkξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    obtain ⟨hjk, hkj⟩ := hS j k hk
    obtain ⟨hle, hge⟩ := hab k ξ hkξ
    constructor
    · calc ‖ξ‖ ≤ 2 ^ k * max b 0 := hle.trans (by gcongr; exact le_max_left _ _)
        _ ≤ 2 ^ j * 2 ^ L * max b 0 := by gcongr; exact hpow hkj
        _ = 2 ^ j * (2 ^ L * max b 0) := mul_assoc _ _ _
    · refine le_trans ?_ hge
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc 2 ^ j * a ≤ 2 ^ k * 2 ^ L * a := by gcongr; exact hpow hjk
        _ = 2 ^ k * a * 2 ^ L := by ring
  · obtain ⟨B, hB0, hB⟩ := hψ.exists_nonneg_and_norm_iteratedFDeriv_le m
    refine ⟨(2 * (L + 1) : ℕ) * (B * (2 ^ L) ^ m), fun j ξ ↦ ?_⟩
    have hcard : (S j).card ≤ 2 * (L + 1) :=
      card_le_two_mul_of_abs_sub_lt (c := Nat.cast) (a := j) Nat.cast_injective fun k hk ↦ by
        have := hS j k hk
        rw [abs_sub_lt_iff]
        omega
    rw [iteratedFDeriv_fun_sum_apply fun k _ ↦
      ((hψ.contDiff k).of_le (mod_cast le_top)).contDiffAt]
    calc ‖∑ k ∈ S j, iteratedFDeriv ℝ m (ψ k) ξ‖
        ≤ (S j).card • (B * (2 ^ L) ^ m / (2 ^ j) ^ m) := by
          refine norm_sum_le_of_le _ (fun k hk ↦ (hB k ξ).trans ?_) |>.trans_eq
            (Finset.sum_const _)
          rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow,
            mul_comm (2 ^ L)]
          gcongr
          exact hpow (hS j k hk).1
      _ ≤ (2 * (L + 1) : ℕ) * (B * (2 ^ L) ^ m / (2 ^ j) ^ m) := by rw [nsmul_eq_mul]; gcongr
      _ = _ := by ring

/-- **A dyadic partition localizes a dyadic family to nearby indices.** Each piece `ψⱼ` of a dyadic
family is the sum of its products `ψⱼ ψ'ₖ` with the pieces of a dyadic partition of index
`j - L ≤ k < j + L`. -/
theorem exists_eq_sum_Ico_mul (hψ : IsDyadicFamily ψ) (hψ' : IsDyadicPartition ψ') :
    ∃ L : ℕ, ∀ (j : ℕ) (ξ : E), ψ j ξ = ∑ k ∈ Finset.Ico (j - L) (j + L), ψ j ξ * ψ' k ξ := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'.toIsDyadicFamily
  refine ⟨L, fun j ξ ↦ ?_⟩
  have h := (hψ'.hasSum ξ).mul_left (ψ j ξ)
  rw [mul_one] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ hL j k ?_ ξ)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  omega

end IsDyadicFamily

/-- **Enlarged cutoffs.** For every dyadic partition `ψ` there is a dyadic family `Ψ` with
`Ψⱼ = 1` on the support of `ψⱼ`, that is `Ψⱼ ψⱼ = ψⱼ`, for every `j`. -/
theorem IsDyadicPartition.exists_isDyadicFamily_mul_eq {ψ : ℕ → E → ℝ}
    (hψ : IsDyadicPartition ψ) :
    ∃ Ψ : ℕ → E → ℝ, IsDyadicFamily Ψ ∧ ∀ j ξ, Ψ j ξ * ψ j ξ = ψ j ξ := by
  obtain ⟨L, hL⟩ := hψ.exists_eq_sum_Ico_mul hψ
  refine ⟨_, hψ.sum_of_forall_mem (S := fun j ↦ Finset.Ico (j - L) (j + L)) (L := L)
    fun j k hk ↦ ?_, fun j ξ ↦ ?_⟩
  · rw [Finset.mem_Ico] at hk
    omega
  · rw [mul_comm, Finset.mul_sum, ← hL]

/-- **The partial sums of a dyadic partition are eventually `1` on bounded sets:** there is `N` such
that `∑_{j ∈ t} ψⱼ ξ = 1` for every finite set `t ⊇ {0, …, N - 1}` and every `‖ξ‖ ≤ R`. -/
theorem IsDyadicPartition.exists_sum_eq_one {ψ : ℕ → E → ℝ} (hψ : IsDyadicPartition ψ) (R : ℝ) :
    ∃ N : ℕ, ∀ t : Finset ℕ, Finset.range N ⊆ t → ∀ ξ : E, ‖ξ‖ ≤ R → ∑ j ∈ t, ψ j ξ = 1 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 + R) / a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ ha] at hN
  refine ⟨N, fun t ht ξ hξ ↦ (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique (hψ.hasSum ξ)⟩
  by_contra h
  have hj : N ≤ j := by simpa using fun h ↦ hj (ht h)
  have : 2 ^ N * a ≤ 2 ^ j * a := by gcongr; exact one_le_two
  linarith [(hab j ξ h).2]

section Telescope

/-! ### The dyadic partition of a cutoff function -/

/-- **The dyadic partition of a cutoff function.** The sequence `ψ` is the partition
`ψ₀ = χ`, `ψⱼ = χ (2^{-j} ·) - χ (2^{1-j} ·)` for `j ≥ 1`, of a smooth function `χ` which is `1` on
the closed ball of radius `r > 0` and `0` outside the closed ball of radius `R`. It is a smooth
inhomogeneous dyadic partition (`TauCeti.IsDyadicTelescope.isDyadicPartition`), whose partial sums
are the dilates `χ (2^{-m} ·)` (`TauCeti.IsDyadicTelescope.sum_range_succ`). The Littlewood–Paley
partition of a bump function `φ` is the case `χ = φ`, `r = φ.rIn`, `R = φ.rOut`
(`ContDiffBump.isDyadicTelescope_inhomogeneousLittlewoodPaley`). -/
structure IsDyadicTelescope (χ : E → ℝ) (r R : ℝ) (ψ : ℕ → E → ℝ) : Prop where
  /-- The cutoff function is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The inner radius is positive. -/
  pos : 0 < r
  /-- The cutoff function is `1` on the closed ball of radius `r`. -/
  eq_one (ξ : E) : ‖ξ‖ ≤ r → χ ξ = 1
  /-- The cutoff function vanishes outside the closed ball of radius `R`. -/
  eq_zero (ξ : E) : R < ‖ξ‖ → χ ξ = 0
  /-- The first piece is the cutoff function. -/
  apply_zero : ψ 0 = χ
  /-- The other pieces are differences of consecutive dyadic dilates of the cutoff function. -/
  apply_succ (j : ℕ) (ξ : E) :
    ψ (j + 1) ξ = χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)

variable {χ : E → ℝ} {r R : ℝ} {ψ : ℕ → E → ℝ}

/-- **The support of a difference of two dilates of a cutoff function.** If `χ = 1` on the closed
ball of radius `r > 0` and `χ = 0` outside the closed ball of radius `R`, then
`χ ((2 ν)⁻¹ ·) - χ (ν⁻¹ ·)`, `ν > 0`, vanishes outside the annulus `ν r ≤ ‖ξ‖ ≤ 2 ν R`: where
`‖ξ‖ < ν r` both terms are `1`, and where `‖ξ‖ > 2 ν R` both are `0`. -/
theorem mul_le_norm_and_norm_le_of_comp_inv_smul_sub_comp_inv_smul_ne_zero (hr : 0 < r)
    (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) {ν : ℝ} (hν : 0 < ν) {ξ : E}
    (hξ : χ ((2 * ν)⁻¹ • ξ) - χ (ν⁻¹ • ξ) ≠ 0) : ν * r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ ν * (2 * R) := by
  have h2ν : 0 < 2 * ν := by positivity
  constructor
  · by_contra! h
    refine hξ ?_
    rw [h1 _ ((norm_inv_smul_le_iff h2ν).2 ?_), h1 _ ((norm_inv_smul_le_iff hν).2 h.le), sub_self]
    linarith [norm_nonneg ξ]
  · by_contra! h
    -- Here `R ≥ 0`, since `χ` does not vanish at the origin.
    have hR : 0 ≤ R := by
      by_contra! hR
      simpa [h1 0 (by simpa using hr.le)] using h0 0 (by simpa using hR)
    refine hξ ?_
    rw [h0 _ ?_, h0 _ ?_, sub_zero]
    · rw [norm_inv_smul_of_nonneg hν.le, lt_div_iff₀' hν]
      linarith [mul_nonneg hν.le hR]
    · rw [norm_inv_smul_of_nonneg h2ν.le, lt_div_iff₀' h2ν]
      linarith

/-- The derivatives of order `k` of the pieces `χ (2^{-(j+1)} ·) - χ (2^{-j} ·)` are
`O(2^{-(j+1)k})`. -/
private theorem norm_iteratedFDeriv_telescope_le {k : ℕ} {M : ℝ} (hχ : ContDiff ℝ k χ)
    (hM : ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ M) (j : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ k
        (fun ξ ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) ξ‖ ≤
      (1 + 2 ^ k) * M / (2 ^ (j + 1)) ^ k := by
  refine (hχ.norm_iteratedFDeriv_comp_const_smul_sub_comp_const_smul_le hM _ _ ξ).trans_eq ?_
  simp only [norm_inv, norm_mul, norm_pow, Real.norm_two, pow_succ, inv_pow, mul_pow]
  field_simp

namespace IsDyadicTelescope

/-- The partial sums of the partition of a cutoff function telescope to a dilate of it. -/
theorem sum_range_succ (h : IsDyadicTelescope χ r R ψ) (m : ℕ) (ξ : E) :
    ∑ j ∈ Finset.range (m + 1), ψ j ξ = χ (((2 : ℝ) ^ m)⁻¹ • ξ) := by
  rw [Finset.sum_range_succ', h.apply_zero]
  simp_rw [h.apply_succ]
  rw [Finset.sum_range_sub fun j ↦ χ (((2 : ℝ) ^ j)⁻¹ • ξ)]
  simp

/-- The outer radius is nonnegative, since the cutoff function is `1` at the origin. -/
theorem nonneg (h : IsDyadicTelescope χ r R ψ) : 0 ≤ R := by
  by_contra! hR
  simpa [h.eq_one 0 (by simpa using h.pos.le)] using h.eq_zero 0 (by simpa using hR)

/-- The cutoff function is supported in the closed ball of radius `R`. -/
theorem support_subset (h : IsDyadicTelescope χ r R ψ) : Function.support χ ⊆ closedBall 0 R :=
  fun ξ hξ ↦ mem_closedBall_zero_iff.2 <| le_of_not_gt fun h' ↦ hξ (h.eq_zero ξ h')

/-- The cutoff function has compact support. -/
theorem hasCompactSupport [ProperSpace E] (h : IsDyadicTelescope χ r R ψ) : HasCompactSupport χ :=
  .of_support_subset_isCompact (isCompact_closedBall 0 R) h.support_subset

/-- **The piece `ψ_{j+1}` is supported in the annulus `2^j r ≤ ‖ξ‖ ≤ 2^{j+1} R`.** -/
theorem support_succ_subset (h : IsDyadicTelescope χ r R ψ) (j : ℕ) :
    Function.support (ψ (j + 1)) ⊆ closedBall 0 (2 ^ (j + 1) * R) \ ball 0 (2 ^ j * r) := by
  intro ξ hξ
  rw [Function.mem_support, h.apply_succ, pow_succ'] at hξ
  obtain ⟨hge, hle⟩ := mul_le_norm_and_norm_le_of_comp_inv_smul_sub_comp_inv_smul_ne_zero
    h.pos h.eq_one h.eq_zero (pow_pos two_pos j) hξ
  refine ⟨mem_closedBall_zero_iff.2 (hle.trans_eq (by ring)), fun hb ↦ ?_⟩
  exact (mem_ball_zero_iff.1 hb).not_ge hge

/-- The pieces of the partition of a cutoff function sum to `1`: the partial sums telescope to
`χ (2^{-N} ·)`, which is eventually `1`, and the terms vanish from the same index on. -/
private theorem hasSum (h : IsDyadicTelescope χ r R ψ) (ξ : E) : HasSum (fun j ↦ ψ j ξ) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖ξ‖ / r) (one_lt_two (α := ℝ))
  have hone {j : ℕ} (hj : N ≤ j) : χ (((2 : ℝ) ^ j)⁻¹ • ξ) = 1 := by
    refine h.eq_one _ ((norm_inv_smul_le_iff (by positivity)).2 ?_)
    rw [← div_le_iff₀ h.pos]
    exact hN.le.trans (pow_le_pow_right₀ one_le_two hj)
  rw [← hone le_rfl, ← h.sum_range_succ N]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [h.apply_succ, hone (by omega), hone (by omega), sub_self]

/-- **The dyadic partition of a cutoff function is a smooth inhomogeneous dyadic partition.** -/
theorem isDyadicPartition [ProperSpace E] (h : IsDyadicTelescope χ r R ψ) :
    IsDyadicPartition ψ := by
  obtain ⟨hχ, hr, h1, h0, hψ0, hψ⟩ := id h
  have hψ' (j : ℕ) : ψ (j + 1) =
      fun ξ ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) := funext (hψ j)
  refine ⟨⟨fun j ↦ ?_, ⟨min (r / 2) 1, R, by positivity, fun j ξ hξ ↦ ?_⟩, fun k ↦ ?_⟩,
    h.hasSum⟩
  · rcases j with _ | j
    · rwa [hψ0]
    · rw [hψ']
      exact (hχ.comp (contDiff_const_smul _)).sub (hχ.comp (contDiff_const_smul _))
  · rcases j with _ | j
    · rw [hψ0] at hξ
      refine ⟨by simpa using h.support_subset hξ, ?_⟩
      rw [pow_zero, one_mul]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (norm_nonneg ξ))
    · rw [hψ] at hξ
      rw [pow_succ'] at hξ ⊢
      obtain ⟨hge, hle⟩ :=
        mul_le_norm_and_norm_le_of_comp_inv_smul_sub_comp_inv_smul_ne_zero hr h1 h0
          (pow_pos two_pos j) hξ
      refine ⟨hle.trans_eq (by ring), ?_⟩
      calc 2 * 2 ^ j * min (r / 2) 1 ≤ 2 * 2 ^ j * (r / 2) := by gcongr; exact min_le_left _ _
        _ = 2 ^ j * r := by ring
        _ ≤ 1 + ‖ξ‖ := hge.trans (le_add_of_nonneg_left zero_le_one)
  · have hχk : ContDiff ℝ k χ := hχ.of_le (mod_cast le_top)
    obtain ⟨M, hM0, hM⟩ := h.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff hχk
    refine ⟨(1 + 2 ^ k) * M, fun j ξ ↦ ?_⟩
    rcases j with _ | j
    · rw [hψ0, pow_zero, one_pow, div_one]
      exact (hM k le_rfl ξ).trans
        (le_mul_of_one_le_left hM0 (le_add_of_nonneg_right (by positivity)))
    · rw [hψ']
      exact norm_iteratedFDeriv_telescope_le hχk (hM k le_rfl) j ξ

end IsDyadicTelescope

end Telescope

end TauCeti

/-- The inhomogeneous Littlewood–Paley partition of a bump function is its dyadic partition as a
cutoff function. -/
theorem ContDiffBump.isDyadicTelescope_inhomogeneousLittlewoodPaley {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] (φ : ContDiffBump (0 : E)) :
    TauCeti.IsDyadicTelescope φ φ.rIn φ.rOut φ.inhomogeneousLittlewoodPaley where
  contDiff := φ.contDiff
  pos := φ.rIn_pos
  eq_one _ hξ := φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ)
  eq_zero _ hξ := φ.zero_of_le_dist (by simpa using hξ.le)
  apply_zero := φ.inhomogeneousLittlewoodPaley_zero
  apply_succ := φ.inhomogeneousLittlewoodPaley_succ_apply

/-- The inhomogeneous Littlewood–Paley partition of a bump function is a smooth inhomogeneous
dyadic partition. -/
theorem ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [HasContDiffBump E]
    (φ : ContDiffBump (0 : E)) :
    TauCeti.IsDyadicPartition φ.inhomogeneousLittlewoodPaley :=
  φ.isDyadicTelescope_inhomogeneousLittlewoodPaley.isDyadicPartition
