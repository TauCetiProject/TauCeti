/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smooth homogeneous dyadic partitions

A **smooth homogeneous dyadic family** on a real normed space `E` is a family of smooth functions
`ψⱼ : E → G`, `j ∈ ℤ`, with values in a real normed space `G`, such that `ψⱼ` is supported in an
annulus of radii comparable to `2^j` and `‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. A **smooth
homogeneous dyadic partition** is a smooth homogeneous dyadic family of real functions with sum `1`
on `E \ {0}`. These are the properties of a frequency partition on which the theory of homogeneous
Besov spaces rests. No relation between the pieces at different scales is assumed, nor any sign or
symmetry.

This is the counterpart over `ℤ` of the inhomogeneous notions `TauCeti.IsDyadicFamily` and
`TauCeti.IsDyadicPartition`, in which a single piece collects all the low frequencies. Here every
piece vanishes near the origin, so the pieces cannot sum to `1` there.

Frequency cutoffs are real functions, but the symbols of Fourier multipliers are complex ones. A
real family is also a complex one, and the complex families are closed under products and
conjugation, so that the symbols `|ψⱼ|²` of `Pⱼ Pⱼ*` form a family when the symbols `ψⱼ` of `Pⱼ` do.

The basic examples are the dilates `ψⱼ = ψ (2^{-j} ·)` of one smooth function `ψ` supported in an
annulus. If `χ` is smooth and compactly supported, and equal to `1` near the origin, then the
dilates of `ψ = χ (2⁻¹ ·) - χ` telescope to a partition. The homogeneous Littlewood–Paley partition
of a bump function (`ContDiffBump.littlewoodPaley`) is of this form.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily`: the predicate that `ψ : ℤ → E → G` is a smooth homogeneous
  dyadic family.
* `TauCeti.IsHomogeneousDyadicPartition`: the predicate that `ψ` is a smooth homogeneous dyadic
  partition.
* `TauCeti.IsHomogeneousDyadicFamily.continuousLinearMap_comp`,
  `TauCeti.IsHomogeneousDyadicFamily.ofReal`, `TauCeti.IsHomogeneousDyadicFamily.mul` and
  `TauCeti.IsHomogeneousDyadicFamily.mul_star_self`: new families from old ones.
* `TauCeti.IsHomogeneousDyadicFamily.exists_mul_eq_zero`: finite overlap, between two families.
* `TauCeti.IsHomogeneousDyadicFamily.exists_eq_sum_Ico_mul`: a piece of a family is the sum of its
  products with the nearby pieces of a partition.
* `TauCeti.isHomogeneousDyadicFamily_comp_two_zpow_inv_smul`: the family of dilates of a function
  supported in an annulus.
* `TauCeti.exists_forall_eq_one_and_isHomogeneousDyadicFamily_comp_two_zpow_inv_smul`: a
  cutoff equal to `1` on a given annulus whose dilates form a family.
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

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A family `ψⱼ`, `j ∈ ℤ`, of functions on `E` with values in a real normed space is a **smooth
homogeneous dyadic family** if the `ψⱼ` are smooth, `ψⱼ` is supported in the annulus
`2^j a ≤ ‖ξ‖ ≤ 2^j b` for some `a > 0` and `b`, and the derivatives of order `k` satisfy
`‖D^k ψⱼ‖ ≤ B_k 2^{-jk}` uniformly in `j`. -/
structure IsHomogeneousDyadicFamily (ψ : ℤ → E → G) : Prop where
  /-- The pieces are smooth. -/
  contDiff (j : ℤ) : ContDiff ℝ ∞ (ψ j)
  /-- The `j`-th piece is supported where `‖ξ‖` is comparable to `2^j`. -/
  exists_norm_le_and_le_norm : ∃ a b : ℝ, 0 < a ∧ ∀ (j : ℤ) (ξ : E), ψ j ξ ≠ 0 →
    ‖ξ‖ ≤ 2 ^ j * b ∧ 2 ^ j * a ≤ ‖ξ‖
  /-- The derivatives of order `k` are `O(2^{-jk})`. -/
  exists_norm_iteratedFDeriv_le (k : ℕ) : ∃ B : ℝ, ∀ (j : ℤ) (ξ : E),
    ‖iteratedFDeriv ℝ k (ψ j) ξ‖ ≤ B / (2 ^ j) ^ k

/-- A **smooth homogeneous dyadic partition** is a smooth homogeneous dyadic family `ψⱼ`, `j ∈ ℤ`,
of real functions with sum `1` away from the origin. -/
structure IsHomogeneousDyadicPartition (ψ : ℤ → E → ℝ) : Prop
    extends IsHomogeneousDyadicFamily ψ where
  /-- The pieces sum to `1` away from the origin. -/
  hasSum {ξ : E} (hξ : ξ ≠ 0) : HasSum (fun j ↦ ψ j ξ) 1

namespace IsHomogeneousDyadicFamily

section Values

variable {ψ : ℤ → E → G}

/-- The pieces of a homogeneous dyadic family vanish at the origin. -/
theorem apply_zero (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) : ψ j 0 = 0 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  by_contra h
  have := (hab j 0 h).2
  rw [norm_zero] at this
  exact this.not_gt (by positivity)

/-- The pieces of a homogeneous dyadic family vanish near the origin. -/
theorem zero_notMem_tsupport (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (0 : E) ∉ tsupport (ψ j) := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [ball_mem_nhds (0 : E) (show (0 : ℝ) < 2 ^ j * a by positivity)] with ξ hξ
  by_contra h
  exact (mem_ball_zero_iff.1 hξ).not_ge (hab j ξ h).2

/-- The pieces of a homogeneous dyadic family are compactly supported. -/
theorem hasCompactSupport [ProperSpace E] (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    HasCompactSupport (ψ j) := by
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  exact .of_support_subset_isCompact (isCompact_closedBall 0 (2 ^ j * b))
    fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hab j ξ hξ).1

/-- The pieces of a homogeneous dyadic family are bounded, uniformly in `j`. -/
theorem exists_norm_le (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (ξ : E), ‖ψ j ξ‖ ≤ B := by
  obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, div_one] at hB
  exact ⟨B, (norm_nonneg _).trans (hB 0 0), hB⟩

/-- The composition of a homogeneous dyadic family with a continuous linear map is a homogeneous
dyadic family. -/
theorem continuousLinearMap_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hψ : IsHomogeneousDyadicFamily ψ) (L : G →L[ℝ] H) :
    IsHomogeneousDyadicFamily fun j ξ ↦ L (ψ j ξ) where
  contDiff j := L.contDiff.comp (hψ.contDiff j)
  exists_norm_le_and_le_norm := by
    obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
    exact ⟨a, b, ha, fun j ξ hξ ↦ hab j ξ fun h ↦ hξ (by rw [h, map_zero])⟩
  exists_norm_iteratedFDeriv_le k := by
    obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    refine ⟨‖L‖ * B, fun j ξ ↦ ?_⟩
    refine (L.norm_iteratedFDeriv_comp_left (hψ.contDiff j).contDiffAt (mod_cast le_top)).trans ?_
    rw [mul_div_assoc]
    gcongr
    exact hB j ξ

/-- A homogeneous dyadic family of real functions is one of complex functions. -/
theorem ofReal {ψ : ℤ → E → ℝ} (hψ : IsHomogeneousDyadicFamily ψ) :
    IsHomogeneousDyadicFamily fun j ξ ↦ (ψ j ξ : ℂ) :=
  hψ.continuousLinearMap_comp Complex.ofRealCLM

/-- The products of the pieces of two homogeneous dyadic families with the same index form a
homogeneous dyadic family, by the Leibniz formula. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {ψ ψ' : ℤ → E → A}
    (hψ : IsHomogeneousDyadicFamily ψ) (hψ' : IsHomogeneousDyadicFamily ψ') :
    IsHomogeneousDyadicFamily fun j ξ ↦ ψ j ξ * ψ' j ξ where
  contDiff j := (hψ.contDiff j).mul (hψ'.contDiff j)
  exists_norm_le_and_le_norm := by
    obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
    exact ⟨a, b, ha, fun j ξ hξ ↦ hab j ξ (left_ne_zero_of_mul hξ)⟩
  exists_norm_iteratedFDeriv_le k := by
    choose B hB using hψ.exists_norm_iteratedFDeriv_le
    choose B' hB' using hψ'.exists_norm_iteratedFDeriv_le
    refine ⟨∑ i ∈ Finset.range (k + 1), k.choose i * B i * B' (k - i), fun j ξ ↦ ?_⟩
    refine (norm_iteratedFDeriv_mul_le (hψ.contDiff j) (hψ'.contDiff j) ξ
      (mod_cast le_top)).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i + (k - i) = k := Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hi)
    calc _ ≤ k.choose i * (B i / (2 ^ j) ^ i) * (B' (k - i) / (2 ^ j) ^ (k - i)) := by
          gcongr
          · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB i j ξ))
          · exact hB i j ξ
          · exact hB' (k - i) j ξ
      _ = k.choose i * B i * B' (k - i) / (2 ^ j) ^ (i + (k - i)) := by
          rw [pow_add]
          field_simp
      _ = _ := by rw [hik]

/-- The functions `ψⱼ ψⱼ*` of a complex homogeneous dyadic family `ψ`, that is `|ψⱼ|²`, form a
homogeneous dyadic family. If `ψⱼ` is the symbol of a Fourier multiplier `Pⱼ`, they are the symbols
of `Pⱼ Pⱼ*`. -/
theorem mul_star_self {ψ : ℤ → E → ℂ} (hψ : IsHomogeneousDyadicFamily ψ) :
    IsHomogeneousDyadicFamily fun j ξ ↦ ψ j ξ * star (ψ j ξ) :=
  hψ.mul (hψ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)

end Values

variable {ψ ψ' : ℤ → E → ℝ}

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
  refine ⟨L, fun j ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hψ.apply_zero]
  have h := (hψ'.hasSum hξ).mul_left (ψ j ξ)
  rw [mul_one] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ hL j k ?_ ξ)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  omega

end IsHomogeneousDyadicFamily

/-! ### Dilates of one function and the partition of a cutoff function -/

/-- **The dilates of one function.** If `ψ` is smooth and supported in the annulus `a ≤ ‖ξ‖ ≤ b`,
with `a > 0`, then the dilates `ψ (2^{-j} ·)`, `j ∈ ℤ`, form a smooth homogeneous dyadic family. -/
theorem isHomogeneousDyadicFamily_comp_two_zpow_inv_smul [ProperSpace E] {ψ : E → G} {a b : ℝ}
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

/-- **A cutoff of an annulus whose dilates form a dyadic family.** For `a > 0` and any `b` there is
a function `θ`, equal to `1` on the annulus `a ≤ ‖ξ‖ ≤ b`, whose dilates `θ (2^{-j} ·)`, `j ∈ ℤ`,
form a smooth homogeneous dyadic family. In particular `θ = θ (2⁰ ·)` is smooth, compactly supported
and zero near the origin. If the pieces `ψⱼ` of a homogeneous dyadic family are supported in
`2^j a ≤ ‖ξ‖ ≤ 2^j b`, then `ψⱼ = ψⱼ θ (2^{-j} ·)`, which reduces estimates for a family to those
for the dilates of one function. -/
theorem exists_forall_eq_one_and_isHomogeneousDyadicFamily_comp_two_zpow_inv_smul
    [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ θ : E → ℝ, (∀ ξ, a ≤ ‖ξ‖ → ‖ξ‖ ≤ b → θ ξ = 1) ∧
      IsHomogeneousDyadicFamily fun (j : ℤ) ξ ↦ θ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  -- The difference of a bump function equal to `1` for `‖ξ‖ ≤ b` and one supported in `‖ξ‖ < a`.
  let φ : ContDiffBump (0 : E) := ⟨max a b, max a b + 1, lt_max_of_lt_left ha, lt_add_one _⟩
  let φ' : ContDiffBump (0 : E) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  refine ⟨fun ξ ↦ φ ξ - φ' ξ, fun ξ h₁ h₂ ↦ ?_,
    isHomogeneousDyadicFamily_comp_two_zpow_inv_smul (a := a / 2) (b := max a b + 1)
      (φ.contDiff.sub φ'.contDiff) (half_pos ha) fun ξ hξ ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h₂.trans (le_max_right a b))),
      φ'.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]
  · by_contra! h
    refine hξ ?_
    rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (h.le.trans ((half_le_self ha.le).trans (le_max_left a b)))),
      φ'.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h.le), sub_self]
  · by_contra! h
    refine hξ ?_
    rw [φ.zero_of_le_dist (by rw [dist_zero_right]; exact h.le), φ'.zero_of_le_dist
      (by rw [dist_zero_right]; exact ((le_max_left a b).trans (lt_add_one _).le).trans h.le),
      sub_self]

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
