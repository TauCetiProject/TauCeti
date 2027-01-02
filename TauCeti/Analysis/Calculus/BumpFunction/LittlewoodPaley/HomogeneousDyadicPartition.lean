/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Normed.Module.Ball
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
piece vanishes near the origin, so the pieces cannot sum to `1` there. The pieces `ψⱼ` with
`j ≥ 1` of a homogeneous partition are completed to an inhomogeneous one by the single piece
`1 - ∑_{j ≥ 1} ψⱼ`. It is smooth, and supported in a ball, because near each point the series has
finitely many nonzero terms and it sums to `1` outside a ball.

The basic examples are the dilates `ψⱼ = ψ (2^{-j} ·)` of one smooth function `ψ` supported in an
annulus. If `χ` is smooth and compactly supported, and equal to `1` near the origin, then the
dilates of `ψ = χ (2⁻¹ ·) - χ` telescope to a partition. The homogeneous Littlewood–Paley partition
of a bump function (`ContDiffBump.littlewoodPaley`) is of this form.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily`: the predicate that `ψ : ℤ → E → ℝ` is a smooth homogeneous
  dyadic family.
* `TauCeti.IsHomogeneousDyadicPartition`: the predicate that `ψ` is a smooth homogeneous dyadic
  partition.
* `TauCeti.IsHomogeneousDyadicFamily.exists_mul_eq_zero`: finite overlap, between two families.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_mul` and
  `TauCeti.IsHomogeneousDyadicFamily.exists_eq_sum_Ico_mul`: a function vanishing at the origin is
  the sum of its products with the pieces of a partition; for a piece of a family only the nearby
  pieces of the partition contribute.
* `TauCeti.IsHomogeneousDyadicPartition.exists_isDyadicPartition`: the pieces of index `j ≥ 1`
  belong to an inhomogeneous dyadic partition, whose first piece is `1 - ∑_{j ≥ 1} ψⱼ`.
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

/-- A function `g` vanishing at the origin is the sum of its products `g ψₖ` with the pieces of a
homogeneous dyadic partition. This holds at the origin too, where both sides vanish. -/
theorem IsHomogeneousDyadicPartition.hasSum_mul {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) {g : E → ℝ} (hg : g 0 = 0) (ξ : E) :
    HasSum (fun k ↦ g ξ * ψ k ξ) (g ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hg]
  · simpa using (hψ.hasSum hξ).mul_left (g ξ)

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

/-- If the pieces `ψⱼ` and `ψ'ₖ` of two homogeneous dyadic families are both nonzero at some point,
then `k < j + L`, where `L` depends only on the two families. -/
private theorem exists_lt_add_of_ne_zero (hψ : IsHomogeneousDyadicFamily ψ)
    (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ (j k : ℤ) (ξ : E), ψ j ξ ≠ 0 → ψ' k ξ ≠ 0 → k < j + L := by
  obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_norm
  obtain ⟨a, _, ha, ha'⟩ := hψ'.exists_norm_le_and_le_norm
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
  obtain ⟨L₁, h₁⟩ := hψ.exists_lt_add_of_ne_zero hψ'
  obtain ⟨L₂, h₂⟩ := hψ'.exists_lt_add_of_ne_zero hψ
  refine ⟨max L₁ L₂, fun j k hjk ξ ↦ ?_⟩
  by_contra h
  have := h₁ j k ξ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  have := h₂ k j ξ (right_ne_zero_of_mul h) (left_ne_zero_of_mul h)
  omega

/-- **A homogeneous dyadic partition localizes a homogeneous dyadic family to nearby indices.** Each
piece `ψⱼ` of a homogeneous dyadic family is the sum of its products `ψⱼ ψ'ₖ` with the pieces of a
homogeneous dyadic partition of index `j - L ≤ k < j + L`. This holds at the origin too, where both
sides vanish. -/
theorem exists_eq_sum_Ico_mul (hψ : IsHomogeneousDyadicFamily ψ)
    (hψ' : IsHomogeneousDyadicPartition ψ') :
    ∃ L : ℕ, ∀ (j : ℤ) (ξ : E), ψ j ξ = ∑ k ∈ Finset.Ico (j - L) (j + L), ψ j ξ * ψ' k ξ := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'.toIsHomogeneousDyadicFamily
  refine ⟨L, fun j ξ ↦ (hψ'.hasSum_mul (hψ.apply_zero j) ξ).unique
    (hasSum_sum_of_ne_finset_zero fun k hk ↦ hL j k ?_ ξ)⟩
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  omega

end IsHomogeneousDyadicFamily

/-! ### Completion to an inhomogeneous partition -/

/-- On a ball, only finitely many of the pieces `ψ₁, ψ₂, …` of a homogeneous dyadic partition are
nonzero. -/
private theorem IsHomogeneousDyadicPartition.exists_hasSum_sum_range {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) (R : ℝ) : ∃ N : ℕ, ∀ ξ : E, ‖ξ‖ ≤ R →
      HasSum (fun j : ℕ ↦ ψ (j + 1) ξ) (∑ j ∈ Finset.range N, ψ (j + 1) ξ) := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ ha] at hN
  refine ⟨N, fun ξ hξ ↦ hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_⟩
  by_contra h
  refine ((hab _ ξ h).2.trans hξ).not_gt (hN.trans_le ?_)
  rw [← zpow_natCast]
  gcongr
  · exact one_le_two
  · rw [Finset.mem_range] at hj
    omega

/-- Outside a ball, the pieces `ψ₁, ψ₂, …` of a homogeneous dyadic partition sum to `1`. -/
private theorem IsHomogeneousDyadicPartition.exists_hasSum_one {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ : E, r < ‖ξ‖ → HasSum (fun j : ℕ ↦ ψ (j + 1) ξ) 1 := by
  obtain ⟨_, b, _, hab⟩ := hψ.exists_norm_le_and_le_norm
  refine ⟨max b 1, by positivity, fun ξ hξ ↦ ?_⟩
  -- The pieces of index `j ≤ 0` vanish at `ξ`.
  have hlow (j : ℤ) (hj : j < 1) : ψ j ξ = 0 := by
    by_contra h
    refine hξ.not_ge ((hab j ξ h).1.trans ?_)
    calc (2 : ℝ) ^ j * b ≤ 2 ^ j * max b 1 := by gcongr; exact le_max_left _ _
      _ ≤ 1 * max b 1 := by
        gcongr
        exact zpow_le_one_of_nonpos₀ one_le_two (by omega)
      _ = max b 1 := one_mul _
  simpa only [sub_neg_eq_add] using
    (hasSum_int_iff_natCast_sub (k := -1) fun j hj ↦ hlow j (by omega)).1
      (hψ.hasSum (norm_pos_iff.1 ((zero_lt_one.trans_le (le_max_right b 1)).trans hξ)))

open Topology in
/-- The pieces `ψ₁, ψ₂, …` of a homogeneous dyadic partition sum to `1 - χ` for a smooth function
`χ` supported in a ball, with bounded derivatives of every order. Near each point only finitely many
pieces are nonzero, and outside a ball the pieces `ψⱼ` with `j ≤ 0` vanish. -/
private theorem IsHomogeneousDyadicPartition.exists_hasSum_one_sub {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∃ r : ℝ, ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ r) ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ M) ∧
        ∀ ξ, HasSum (fun j : ℕ ↦ ψ (j + 1) ξ) (1 - χ ξ) := by
  obtain ⟨r, -, hr⟩ := hψ.exists_hasSum_one
  obtain ⟨χ, hχ⟩ : ∃ χ : E → ℝ, ∀ ξ, χ ξ = 1 - ∑' j : ℕ, ψ (j + 1) ξ := ⟨_, fun _ ↦ rfl⟩
  have hsum (ξ : E) : HasSum (fun j : ℕ ↦ ψ (j + 1) ξ) (1 - χ ξ) := by
    obtain ⟨N, hN⟩ := hψ.exists_hasSum_sum_range ‖ξ‖
    rw [hχ, sub_sub_cancel]
    exact (hN ξ le_rfl).summable.hasSum
  -- Near a point of the open ball of radius `R`, `χ` is `1` minus a finite sum of pieces.
  have hnear (R : ℝ) : ∃ N : ℕ, ∀ ξ : E, ‖ξ‖ < R →
      χ =ᶠ[𝓝 ξ] fun η ↦ 1 - ∑ j ∈ Finset.range N, ψ (j + 1) η := by
    obtain ⟨N, hN⟩ := hψ.exists_hasSum_sum_range R
    refine ⟨N, fun ξ hξ ↦ ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ)] with η hη
    linarith [(hsum η).unique (hN η (mem_ball_zero_iff.1 hη).le)]
  -- Near a point outside the closed ball of radius `r`, `χ` vanishes.
  have hfar {ξ : E} (hξ : r < ‖ξ‖) : χ =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with η hη
    linarith [(hsum η).unique (hr η hη), show (0 : E → ℝ) η = 0 from rfl]
  refine ⟨χ, contDiff_iff_contDiffAt.2 fun ξ ↦ ?_, ⟨r, fun ξ hξ ↦ ?_⟩, fun k ↦ ?_, hsum⟩
  · obtain ⟨N, hN⟩ := hnear (‖ξ‖ + 1)
    exact (contDiff_const.sub (ContDiff.sum fun j _ ↦ hψ.contDiff _)).contDiffAt
      |>.congr_of_eventuallyEq (hN ξ (lt_add_one _))
  · by_contra h
    exact hξ (hfar (not_le.1 h)).self_of_nhds
  · obtain ⟨N, hN⟩ := hnear (r + 1)
    obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    have hk (j : ℤ) : ContDiff ℝ k (ψ j) := (hψ.contDiff j).of_le (mod_cast le_top)
    refine ⟨1 + ∑ j ∈ Finset.range N, B / (2 ^ ((j : ℤ) + 1)) ^ k, fun ξ ↦ ?_⟩
    rcases lt_or_ge ‖ξ‖ (r + 1) with hξ | hξ
    · rw [((hN ξ hξ).iteratedFDeriv ℝ k).eq_of_nhds,
        fun_iteratedFDeriv_sub_apply contDiffAt_const ((ContDiff.sum fun j _ ↦ hk _).contDiffAt),
        iteratedFDeriv_sum fun j _ ↦ hk _, Finset.sum_apply]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hB _ ξ)))
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [iteratedFDeriv_const_of_ne hk0.ne', Pi.zero_apply, norm_zero]
        exact zero_le_one
    · rw [((hfar (by linarith)).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
        norm_zero]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ (norm_nonneg _).trans (hB _ 0))

/-- **A homogeneous dyadic partition extends to an inhomogeneous one.** For every smooth homogeneous
dyadic partition `ψ` there is a smooth inhomogeneous dyadic partition `Ψ` with `Ψⱼ = ψⱼ` for
`j ≥ 1`. Its first piece `Ψ₀ = 1 - ∑_{j ≥ 1} ψⱼ` collects the low frequencies. -/
theorem IsHomogeneousDyadicPartition.exists_isDyadicPartition {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) :
    ∃ Ψ : ℕ → E → ℝ, IsDyadicPartition Ψ ∧ (∀ j : ℕ, Ψ (j + 1) = ψ (j + 1)) ∧
      ∀ ξ, HasSum (fun j : ℕ ↦ ψ (j + 1) ξ) (1 - Ψ 0 ξ) := by
  obtain ⟨χ, hχ, ⟨R, hR⟩, hbd, hsum⟩ := hψ.exists_hasSum_one_sub
  let Ψ : ℕ → E → ℝ := fun j ↦ Nat.casesOn j χ fun k ↦ ψ (k + 1)
  refine ⟨Ψ, ⟨⟨?_, ?_, fun k ↦ ?_⟩, fun ξ ↦ ?_⟩, fun j ↦ rfl, hsum⟩
  · rintro (_ | j)
    exacts [hχ, hψ.contDiff _]
  · obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
    refine ⟨min a 1, max b R, by positivity, ?_⟩
    rintro (_ | j) ξ hξ
    · rw [pow_zero, one_mul, one_mul]
      exact ⟨(hR ξ hξ).trans (le_max_right _ _),
        (min_le_right _ _).trans (by linarith [norm_nonneg ξ])⟩
    · obtain ⟨h₁, h₂⟩ := hab _ ξ hξ
      rw [← Nat.cast_add_one, zpow_natCast] at h₁ h₂
      constructor
      · exact h₁.trans (by gcongr; exact le_max_left _ _)
      · calc (2 : ℝ) ^ (j + 1) * min a 1 ≤ 2 ^ (j + 1) * a := by gcongr; exact min_le_left _ _
          _ ≤ 1 + ‖ξ‖ := by linarith
  · obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    obtain ⟨M, hM⟩ := hbd k
    refine ⟨max B M, ?_⟩
    rintro (_ | j) ξ
    · rw [pow_zero, one_pow, div_one]
      exact (hM ξ).trans (le_max_right _ _)
    · refine (hB _ ξ).trans ?_
      rw [← Nat.cast_add_one, zpow_natCast]
      gcongr
      exact le_max_left _ _
  · simpa [Ψ] using (hasSum_nat_add_iff' (f := fun j ↦ Ψ j ξ) 1).1 (by simpa [Ψ] using hsum ξ)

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
