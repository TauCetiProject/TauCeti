/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Algebra.BigOperators.Finset.BoundedOverlap
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.SpecificLimits.ZPow
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smooth homogeneous dyadic partitions

A **smooth homogeneous dyadic family** on a real normed space `E` is a family of smooth functions
`ψⱼ : E → ℝ`, `j ∈ ℤ`, such that `ψⱼ` is supported in an annulus of radii comparable to `2^j` and
`‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. A **smooth homogeneous dyadic partition** is a smooth
homogeneous dyadic family with sum `1` on `E \ {0}`. These are the properties of a frequency
partition on which the theory of homogeneous Besov spaces rests. No relation between the pieces at
different scales is assumed, nor any sign or symmetry.

This is the counterpart over `ℤ` of the inhomogeneous notions `TauCeti.IsDyadicFamily` and
`TauCeti.IsDyadicPartition`, in which a single piece collects all the low frequencies. Here every
piece vanishes near the origin, so the pieces cannot sum to `1` there.

The basic examples are the dilates `ψⱼ = ψ (2^{-j} ·)` of one smooth function `ψ` supported in an
annulus. If `χ` is smooth and compactly supported, and equal to `1` near the origin, then the
dilates of `ψ = χ (2⁻¹ ·) - χ` telescope to a partition. The homogeneous Littlewood–Paley partition
of a bump function (`ContDiffBump.littlewoodPaley`) is of this form.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily`: the predicate that `ψ : ℤ → E → ℝ` is a smooth homogeneous
  dyadic family.
* `TauCeti.IsHomogeneousDyadicPartition`: the predicate that `ψ` is a smooth homogeneous dyadic
  partition.
* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth` and
  `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth_ofReal`: the pieces have temperate growth,
  as real-valued and as complex-valued functions, so they are Fourier multipliers.
* `TauCeti.IsHomogeneousDyadicFamily.exists_norm_le_and_le_norm_of_mem_tsupport`: the support
  bounds hold on the closed supports of the pieces.
* `TauCeti.IsHomogeneousDyadicFamily.exists_lt_add_of_mem_tsupport` and
  `TauCeti.IsHomogeneousDyadicFamily.exists_mul_eq_zero`: finite overlap, between two families.
* `TauCeti.IsHomogeneousDyadicFamily.exists_eq_sum_Ico_mul`: a piece of a family is the sum of its
  products with the nearby pieces of a partition.
* `TauCeti.IsHomogeneousDyadicFamily.exists_norm_pow_mul_sum_norm_iteratedFDeriv_le`: the sums
  `‖ξ‖ ^ k ∑ⱼ ‖D^k ψⱼ(ξ)‖` are bounded uniformly in `ξ`.
* `TauCeti.IsHomogeneousDyadicPartition.eventually_sum_eq_one`: large finite partial sums of a
  partition equal `1` on a given annulus.
* `TauCeti.isHomogeneousDyadicFamily_comp_two_zpow_inv_smul`: the family of dilates of a function
  supported in an annulus.
* `TauCeti.isHomogeneousDyadicPartition_telescope`: the partition of a cutoff function.
* `ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley`: the partition of a bump function.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.3.
-/

public section

open Filter Metric
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `ψⱼ`, `j ∈ ℤ`, of real functions on `E` is a **smooth homogeneous dyadic family** if
the `ψⱼ` are smooth, `ψⱼ` is supported in the annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b` for some `a > 0` and
`b`, and the derivatives of order `k` satisfy `‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. -/
structure IsHomogeneousDyadicFamily (ψ : ℤ → E → ℝ) : Prop where
  /-- The pieces are smooth. -/
  contDiff (j : ℤ) : ContDiff ℝ ∞ (ψ j)
  /-- The `j`-th piece is supported where `‖ξ‖` is comparable to `2^j`. -/
  exists_norm_le_and_le_norm : ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℤ) (ξ : E), ψ j ξ ≠ 0 →
    ‖ξ‖ ≤ 2 ^ j * b ∧ 2 ^ j * a ≤ ‖ξ‖
  /-- The derivatives of order `k` are `O(2^{-jk})`. -/
  exists_norm_iteratedFDeriv_le (k : ℕ) : ∃ B : ℝ, ∀ (j : ℤ) (ξ : E),
    ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ B / (2 ^ j) ^ k

/-- A **smooth homogeneous dyadic partition** is a smooth homogeneous dyadic family `ψⱼ`, `j ∈ ℤ`,
with sum `1` away from the origin. -/
structure IsHomogeneousDyadicPartition (ψ : ℤ → E → ℝ) : Prop
    extends IsHomogeneousDyadicFamily ψ where
  /-- The pieces sum to `1` away from the origin. -/
  hasSum {ξ : E} (hξ : ξ ≠ 0) : HasSum (fun j ↦ ψ j ξ) 1

namespace IsHomogeneousDyadicFamily

variable {ψ ψ' : ℤ → E → ℝ}

/-- The pieces of a homogeneous dyadic family vanish at the origin. -/
theorem apply_zero (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) : ψ j 0 = 0 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  by_contra h
  have := (hab j 0 h).2
  rw [norm_zero] at this
  exact this.not_gt (by positivity)

/-- The pieces of a homogeneous dyadic family are compactly supported. -/
theorem hasCompactSupport [ProperSpace E] (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    HasCompactSupport (ψ j) := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  exact .of_support_subset_isCompact (isCompact_closedBall 0 (2 ^ j * b))
    fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hab j ξ hξ).1

/-- The pieces of a homogeneous dyadic family have temperate growth, since all their derivatives are
bounded. -/
theorem hasTemperateGrowth (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (ψ j).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

/-- The pieces of a homogeneous dyadic family, as complex-valued functions, have temperate growth,
so they are Fourier multipliers. -/
theorem hasTemperateGrowth_ofReal (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (hψ.hasTemperateGrowth j)

/-- The support bounds of a homogeneous dyadic family are closed conditions, so they hold on the
closed supports of the pieces. -/
theorem exists_norm_le_and_le_norm_of_mem_tsupport (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℤ) (ξ : E), ξ ∈ tsupport (ψ j) →
      ‖ξ‖ ≤ 2 ^ j * b ∧ 2 ^ j * a ≤ ‖ξ‖ := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  exact ⟨a, b, ha, fun j ↦ closure_minimal (t := {ξ : E | ‖ξ‖ ≤ 2 ^ j * b ∧ 2 ^ j * a ≤ ‖ξ‖})
    (fun ξ hξ ↦ hab j ξ hξ) ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_norm))⟩

/-- **Finite overlap, on closed supports.** There is `L` such that whenever the closed supports of
the pieces `ψⱼ` and `ψ'ₖ` of two homogeneous dyadic families meet, `k < j + L`. -/
theorem exists_lt_add_of_mem_tsupport (hψ : IsHomogeneousDyadicFamily ψ)
    (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j k : ℤ) (ξ : E), ξ ∈ tsupport (ψ j) → ξ ∈ tsupport (ψ' k) → k < j + L := by
  obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_norm_of_mem_tsupport
  obtain ⟨a, _, ha, ha'⟩ := hψ'.exists_norm_le_and_le_norm_of_mem_tsupport
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (b / a) (one_lt_two (α := ℝ))
  refine ⟨L, fun j k ξ hj hk ↦ (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 ?_⟩
  refine lt_of_mul_lt_mul_right (a := a) ?_ ha.le
  calc (2 : ℝ) ^ k * a ≤ 2 ^ j * b := (ha' k ξ hk).2.trans (hb j ξ hj).1
    _ < 2 ^ j * (2 ^ L * a) := by gcongr; exact (div_lt_iff₀ ha).1 hL
    _ = 2 ^ (j + L) * a := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]

/-- **Finite overlap.** The pieces of two homogeneous dyadic families whose indices differ by at
least some fixed `L` have disjoint supports. -/
theorem exists_mul_eq_zero (hψ : IsHomogeneousDyadicFamily ψ)
    (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ j k : ℤ, j + L ≤ k ∨ k + L ≤ j → ∀ ξ, ψ j ξ * ψ' k ξ = 0 := by
  obtain ⟨L₁, h₁⟩ := hψ.exists_lt_add_of_mem_tsupport hψ'
  obtain ⟨L₂, h₂⟩ := hψ'.exists_lt_add_of_mem_tsupport hψ
  refine ⟨max L₁ L₂, fun j k hjk ξ ↦ ?_⟩
  by_contra h
  have hj := subset_tsupport _ (left_ne_zero_of_mul h)
  have hk := subset_tsupport _ (right_ne_zero_of_mul h)
  have := h₁ j k ξ hj hk
  have := h₂ k j ξ hk hj
  omega

/-- **A homogeneous dyadic partition localizes a homogeneous dyadic family to nearby indices.** Each
piece `ψⱼ` of a homogeneous dyadic family is the sum of its products `ψⱼ ψ'ₖ` with the pieces of a
homogeneous dyadic partition of index `j - L ≤ k < j + L`. This holds at the origin too, where both
sides vanish. -/
theorem exists_eq_sum_Ico_mul (hψ : IsHomogeneousDyadicFamily ψ)
    (hψ' : IsHomogeneousDyadicPartition ψ') :
    ∃ L : ℕ, ∀ (j : ℤ) (ξ : E), ψ j ξ = ∑ k ∈ Finset.Ico (j - L) (j + L), ψ j ξ * ψ' k ξ := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'.toIsHomogeneousDyadicFamily
  refine ⟨L, fun j ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hψ.apply_zero]
  have h := (hψ'.hasSum hξ).mul_left (ψ j ξ)
  rw [mul_one] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ hL j k ?_ ξ)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  omega

/-- **Scale-invariant bounds on sums of derivatives.** At each point only boundedly many pieces of a
homogeneous dyadic family are active, and the derivatives of order `k` of the active pieces are
`O(‖ξ‖ ^ (-k))`. So the sums `‖ξ‖ ^ k ∑ⱼ ‖D^k ψⱼ(ξ)‖` over finite sets of indices are bounded
uniformly in `ξ`. -/
theorem exists_norm_pow_mul_sum_norm_iteratedFDeriv_le (hψ : IsHomogeneousDyadicFamily ψ)
    (k : ℕ) : ∃ C : ℝ, ∀ (t : Finset ℤ) (ξ : E),
      ‖ξ‖ ^ k * ∑ j ∈ t, ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ C := by
  classical
  obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_norm_of_mem_tsupport
  obtain ⟨L, hL⟩ := hψ.exists_lt_add_of_mem_tsupport hψ
  obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0)
  have hsupp (j : ℤ) (ξ : E) (h : ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≠ 0) : ξ ∈ tsupport (ψ j) :=
    support_iteratedFDeriv_subset k (norm_ne_zero_iff.1 h)
  refine ⟨L * (|b| ^ k * B), fun t ξ ↦ ?_⟩
  -- Two pieces whose derivatives do not vanish at `ξ` have indices at distance less than `L`.
  have hcard := card_filter_ne_zero_le_of_mul_eq_zero
    (f := fun j ↦ ‖iteratedFDeriv ℝ k (ψ j) ξ‖) (e := id) Function.injective_id (L := L)
    (fun i j hij ↦ by
      by_contra h
      have := hL i j ξ (hsupp i ξ (left_ne_zero_of_mul h)) (hsupp j ξ (right_ne_zero_of_mul h))
      simp only [id] at hij
      omega) t
  rw [← Finset.sum_filter_ne_zero, Finset.mul_sum]
  calc ∑ j ∈ t with ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≠ 0, ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k (ψ j) ξ‖
      ≤ (t.filter fun j ↦ ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≠ 0).card • (|b| ^ k * B) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        have hξ : ‖ξ‖ ≤ 2 ^ j * |b| := (hb j ξ (hsupp j ξ (Finset.mem_filter.1 hj).2)).1.trans <| by
          gcongr; exact le_abs_self b
        calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ (2 ^ j * |b|) ^ k * (B / (2 ^ j) ^ k) := by
              gcongr; exact hB j ξ
          _ = |b| ^ k * B := by rw [mul_pow]; field_simp
    _ ≤ L * (|b| ^ k * B) := by rw [nsmul_eq_mul]; gcongr

end IsHomogeneousDyadicFamily

/-- **The partial sums of a homogeneous dyadic partition are eventually `1` on annuli.** For
`0 < r` and every `R`, all sufficiently large finite partial sums of a homogeneous dyadic partition
equal `1` on the closed annulus `r ≤ ‖ξ‖ ≤ R`. -/
theorem IsHomogeneousDyadicPartition.eventually_sum_eq_one {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∀ᶠ t : Finset ℤ in atTop, ∀ ξ : E, r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → ∑ j ∈ t, ψ j ξ = 1 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  have hb : 0 < max b 1 := lt_max_of_lt_right one_pos
  -- Only the pieces with `r / b ≤ 2^j ≤ R / a` meet the annulus.
  obtain ⟨m, hm⟩ := ((tendsto_zpow_atBot_nhds_zero_of_one_lt (one_lt_two (α := ℝ))).eventually
    (gt_mem_nhds (div_pos hr hb))).exists
  obtain ⟨n, hn⟩ := ((tendsto_zpow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_gt_atTop (R / a)).exists
  rw [lt_div_iff₀ hb] at hm
  rw [div_lt_iff₀ ha] at hn
  filter_upwards [eventually_ge_atTop (Finset.Icc m n)] with t ht ξ hrξ hξR
  refine (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique
    (hψ.hasSum (norm_pos_iff.1 (hr.trans_le hrξ)))
  by_contra h
  obtain ⟨hle, hge⟩ := hab j ξ h
  have hj' : ¬ (m ≤ j ∧ j ≤ n) := fun h' ↦ hj (ht (Finset.mem_Icc.2 h'))
  rw [not_and_or, not_le, not_le] at hj'
  rcases hj' with hj' | hj'
  · have : (2 : ℝ) ^ j * b ≤ 2 ^ m * max b 1 :=
      calc (2 : ℝ) ^ j * b ≤ 2 ^ j * max b 1 := by gcongr; exact le_max_left _ _
        _ ≤ 2 ^ m * max b 1 := by gcongr; exact one_le_two
    linarith
  · have : (2 : ℝ) ^ n * a ≤ 2 ^ j * a := by gcongr; exact one_le_two
    linarith

/-! ### Dilates of one function and the partition of a cutoff function -/

/-- **The dilates of one function.** If `ψ` is smooth and supported in the annulus `a ≤ ‖ξ‖ ≤ b`,
with `a > 0`, then the dilates `ψ (2^{-j} ·)`, `j ∈ ℤ`, form a smooth homogeneous dyadic family. -/
theorem isHomogeneousDyadicFamily_comp_two_zpow_inv_smul [ProperSpace E] {ψ : E → ℝ} {a b : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hab : ∀ ξ, ψ ξ ≠ 0 → a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b) :
    IsHomogeneousDyadicFamily fun (j : ℤ) ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  refine ⟨fun j ↦ hψ.comp (contDiff_const_smul _), ⟨a, b, ha, fun j ξ hξ ↦ ?_⟩, fun k ↦ ?_⟩
  · have h2 : (0 : ℝ) < 2 ^ j := by positivity
    obtain ⟨h₁, h₂⟩ := hab _ hξ
    exact ⟨(norm_inv_smul_le_iff h2).1 h₂, (le_norm_inv_smul_iff h2).1 h₁⟩
  · have hcs : HasCompactSupport ψ := .of_support_subset_isCompact (isCompact_closedBall 0 b)
      fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hab ξ hξ).2
    obtain ⟨M, -, hM⟩ :=
      hcs.exists_bound_iteratedFDeriv_of_contDiff (hψ.of_le (mod_cast le_top) : ContDiff ℝ k ψ)
    refine ⟨M, fun j ξ ↦ ?_⟩
    rw [norm_iteratedFDeriv_comp_const_smul, norm_inv, norm_zpow, Real.norm_two, inv_pow,
      div_eq_inv_mul]
    gcongr
    exact hM k le_rfl _

/-- The dilates `χ (2^{-(j+1)} ·) - χ (2^{-j} ·)` of a cutoff function sum to `1` away from the
origin: `χ (2^{-j} ξ)` is `1` for large `j` and, if `ξ ≠ 0`, it is `0` for large `-j`. -/
private theorem hasSum_int_telescope {χ : E → ℝ} {r R : ℝ} (hr : 0 < r)
    (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1) (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) {ξ : E} (hξ : ξ ≠ 0) :
    HasSum (fun j : ℤ ↦ χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ)) 1 := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨m, hm, -⟩ := exists_mem_Ioc_zpow (div_pos hξ0 hR) one_lt_two
  obtain ⟨n, -, hn⟩ := exists_mem_Ioc_zpow (div_pos hξ0 hr) one_lt_two
  have hone {j : ℤ} (hj : n + 1 ≤ j) : χ (((2 : ℝ) ^ j)⁻¹ • ξ) = 1 := by
    refine h1 _ ((norm_inv_smul_le_iff (by positivity)).2 ((div_le_iff₀ hr).1 (hn.trans ?_)))
    exact zpow_le_zpow_right₀ one_le_two hj
  have hzero {j : ℤ} (hj : j ≤ m) : χ (((2 : ℝ) ^ j)⁻¹ • ξ) = 0 := by
    refine h0 _ ((le_max_left R 1).trans_lt ?_)
    rw [norm_inv_smul_of_nonneg (by positivity), lt_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hj) hR.le).trans_lt
      ((lt_div_iff₀ hR).1 hm)
  have hsum : Summable fun j : ℤ ↦
      χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc m n) fun j hj ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hj | hj
    · rw [hzero (by omega), hzero hj.le, sub_zero]
    · rw [hone (by omega), hone (by omega), sub_self]
  simpa using hsum.hasSum_int_add_one_sub (g := fun j ↦ χ (((2 : ℝ) ^ j)⁻¹ • ξ))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (n + 1)).mono fun _ hj ↦ (hone hj).symm))
    (tendsto_const_nhds.congr' ((eventually_le_atBot m).mono fun _ hj ↦ (hzero hj).symm))

/-- **The homogeneous dyadic partition of a cutoff function.** Let `χ` be a smooth function equal to
`1` on the closed ball of radius `r > 0` and to `0` outside the closed ball of radius `R`, and put
`ψ = χ (2⁻¹ ·) - χ`. Then the dilates `ψⱼ = ψ (2^{-j} ·)`, `j ∈ ℤ`, form a smooth homogeneous dyadic
partition. -/
theorem isHomogeneousDyadicPartition_telescope [ProperSpace E] {χ : E → ℝ} {r R : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hr : 0 < r) (h1 : ∀ ξ, ‖ξ‖ ≤ r → χ ξ = 1)
    (h0 : ∀ ξ, R < ‖ξ‖ → χ ξ = 0) {ψ : E → ℝ} (hψ : ∀ ξ, ψ ξ = χ ((2 : ℝ)⁻¹ • ξ) - χ ξ) :
    IsHomogeneousDyadicPartition fun (j : ℤ) ξ ↦ ψ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  have hψ' : ψ = fun ξ ↦ χ ((2 : ℝ)⁻¹ • ξ) - χ ξ := funext hψ
  refine ⟨isHomogeneousDyadicFamily_comp_two_zpow_inv_smul (a := r) (b := 2 * max R 0) ?_ hr
    fun ξ hξ ↦ ⟨?_, ?_⟩, fun {ξ} hξ ↦ ?_⟩
  · rw [hψ']
    exact (hχ.comp (contDiff_const_smul _)).sub hχ
  · -- Inside the ball of radius `r` both terms are `1`.
    by_contra! h
    refine hξ ?_
    rw [hψ, h1 ξ h.le, h1, sub_self]
    rw [norm_inv_smul_le_iff two_pos]
    linarith
  · -- Outside the ball of radius `2 R` both terms are `0`.
    by_contra! h
    refine hξ ?_
    rw [hψ, h0 ξ (by linarith [le_max_left R 0, le_max_right R 0]), h0, sub_self]
    rw [norm_inv_smul_of_nonneg zero_le_two, lt_div_iff₀' two_pos]
    linarith [le_max_left R 0]
  · refine (hasSum_int_telescope hr h1 h0 hξ).congr_fun fun j ↦ ?_
    rw [hψ, smul_smul, ← mul_inv, ← zpow_one_add₀ two_ne_zero, add_comm]

end TauCeti

/-- The homogeneous Littlewood–Paley partition of a bump function is a smooth homogeneous dyadic
partition. -/
theorem ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : ContDiffBump (0 : E)) : TauCeti.IsHomogeneousDyadicPartition φ.littlewoodPaley where
  contDiff j := φ.contDiff_littlewoodPaley j
  exists_norm_le_and_le_norm := by
    refine ⟨φ.rIn / 2, φ.rOut, half_pos φ.rIn_pos, fun j ξ hξ ↦ ⟨?_, ?_⟩⟩
    · exact le_of_not_ge fun h ↦ hξ (φ.littlewoodPaley_eq_zero_of_le_norm h)
    · refine le_of_not_ge fun h ↦ hξ (φ.littlewoodPaley_eq_zero_of_norm_le (h.trans_eq ?_))
      rw [zpow_sub_one₀ two_ne_zero]
      ring
  exists_norm_iteratedFDeriv_le k :=
    (φ.exists_norm_iteratedFDeriv_littlewoodPaley_le k).imp fun _ h ↦ h.2
  hasSum hξ := φ.hasSum_littlewoodPaley hξ
