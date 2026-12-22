/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Characteristic
import TauCeti.NumberTheory.GeometryOfNumbers.PlanarTransference

/-!
# Banaszczyk's transference theorem

For a full lattice `L` in a Euclidean space of dimension `n ≥ 1` and every index `i`, the
`i`-th Euclidean successive minimum of `L` times the oppositely indexed minimum of its
inner-product dual `Lᵛ` is at most `n`
(`ZLattice.successiveMin_mul_successiveMin_dual_rev_le_finrank`). With zero-based indices, the
minimum paired with `i` is `i.rev`. In dimension at least three the product is even strictly less
than `n`
(`ZLattice.successiveMin_mul_successiveMin_dual_rev_lt_finrank`).

In dimension at least three the proof compares two estimates for the Gaussian characteristic
function. After rescaling, suppose the `i`-th minimum of `L` and the paired minimum of `Lᵛ`
are both at least `√n`. The short vectors of `L` and of `Lᵛ` then span subspaces of total
dimension less than `n`, so some `u` of norm `√n / 4` is orthogonal to both. Orthogonality to
the short vectors of `L` keeps the characteristic function at `u` close to `1`, while
orthogonality to the short vectors of `Lᵛ` makes the Gaussian mass of `u + Lᵛ` small. By Poisson
summation these are the same quantity, a contradiction. The plane is
`ZLattice.successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two`, and on a line the
product is at most one.

## References

* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. 296 (1993), Theorem 2.1 and its proof, pp. 631–632. The constants here differ:
  we use thresholds `√n` on both sides and a vector of norm `√n / 4`, with the Gaussian tail
  estimate at scale `2` (`ZLattice.tsum_gaussian_outside_le`).
-/

open Module Real Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower bound `1 + x₀ + x₀² / 2 ≥ 1 / q` for `exp x₀` bounds `exp (-x)` by `q` for `x ≥ x₀`. -/
private theorem exp_neg_le_of_le {x x₀ q : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 < q)
    (h : 1 ≤ q * (1 + x₀ + x₀ ^ 2 / 2)) : exp (-x) ≤ q := by
  have h₁ := quadratic_le_exp_of_nonneg hx₀
  have h₂ : exp (-x) * exp x₀ ≤ 1 := by
    rw [← exp_add, exp_le_one_iff]
    linarith
  nlinarith [exp_pos (-x), exp_pos x₀]

/-- The numerical inequality behind the transference theorem: in dimension `n ≥ 3`, a vector of
norm `√n / 4` and thresholds `√n` leave the two Gaussian estimates incompatible. -/
private theorem gaussian_estimates_lt_one {n : ℕ} (hn : 3 ≤ n) :
    exp (-π * (√(n : ℝ) / 4) ^ 2) +
        exp (-(π - π / 2 ^ 2) * (√(n : ℝ) - √(n : ℝ) / 4) ^ 2) * 2 ^ n +
      2 * (exp (-(π - π / 2 ^ 2) * √(n : ℝ) ^ 2) * 2 ^ n) < 1 := by
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  have e₁ : exp (-π * (√(n : ℝ) / 4) ^ 2) = exp (-(π / 16)) ^ n := by
    rw [← exp_natCast_mul, div_pow, hsq]
    ring_nf
  have e₂ : exp (-(π - π / 2 ^ 2) * (√(n : ℝ) - √(n : ℝ) / 4) ^ 2) * 2 ^ n =
      (2 * exp (-(27 * π / 64))) ^ n := by
    rw [mul_pow, ← exp_natCast_mul, mul_comm,
      show (√(n : ℝ) - √(n : ℝ) / 4) ^ 2 = 9 / 16 * √(n : ℝ) ^ 2 by ring, hsq]
    ring_nf
  have e₃ : exp (-(π - π / 2 ^ 2) * √(n : ℝ) ^ 2) * 2 ^ n = (2 * exp (-(3 * π / 4))) ^ n := by
    rw [mul_pow, ← exp_natCast_mul, mul_comm, hsq]
    ring_nf
  rw [e₁, e₂, e₃]
  have ha : exp (-(π / 16)) ≤ 83 / 100 :=
    exp_neg_le_of_le (x₀ := 3 / 16) (by norm_num) (by linarith [pi_gt_three]) (by norm_num)
      (by norm_num)
  have hb : 2 * exp (-(27 * π / 64)) ≤ 66 / 100 := by
    have := exp_neg_le_of_le (x := 27 * π / 64) (x₀ := 81 / 64) (q := 33 / 100) (by norm_num)
      (by linarith [pi_gt_three]) (by norm_num) (by norm_num)
    linarith
  have hc : 2 * exp (-(3 * π / 4)) ≤ 35 / 100 := by
    have := exp_neg_le_of_le (x := 3 * π / 4) (x₀ := 9 / 4) (q := 35 / 200) (by norm_num)
      (by linarith [pi_gt_three]) (by norm_num) (by norm_num)
    linarith
  -- Each base is less than one, so the worst case is `n = 3`.
  have hpow {a q : ℝ} (ha₀ : 0 ≤ a) (haq : a ≤ q) (hq : q ≤ 1) : a ^ n ≤ q ^ 3 :=
    (pow_le_pow_of_le_one ha₀ (haq.trans hq) hn).trans (pow_le_pow_left₀ ha₀ haq 3)
  have h₁ := hpow (exp_nonneg _) ha (by norm_num)
  have h₂ := hpow (by positivity) hb (by norm_num)
  have h₃ := hpow (by positivity) hc (by norm_num)
  norm_num at h₁ h₂ h₃
  linarith

/-- On a line, every vector of `L` is an integer multiple of a shortest nonzero vector `v`, so
`v / ‖v‖²` lies in the dual lattice. -/
private theorem inv_norm_sq_smul_mem_dual_of_finrank_eq_one
    (L : Submodule ℤ E) (hE : finrank ℝ E = 1) {v : E} (hv : v ∈ L) (hv₀ : v ≠ 0)
    (hmin : ∀ z ∈ L, z ≠ 0 → ‖v‖ ≤ ‖z‖) : (‖v‖ ^ 2)⁻¹ • v ∈ dual L := by
  refine mem_dual.mpr fun y hy ↦ ?_
  obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv₀).mp hE y
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  -- The fractional part of `t` must vanish, or it would give a shorter nonzero vector.
  have ht : t = ⌊t⌋ := by
    by_contra hne
    have hfrac : 0 < t - ⌊t⌋ := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le t))
      (fun h ↦ hne (by linarith))
    have hz : (t - ⌊t⌋) • v ∈ L := by
      rw [sub_smul, Int.cast_smul_eq_zsmul ℝ]
      exact L.sub_mem hy (L.smul_mem _ hv)
    have hle := hmin _ hz (smul_ne_zero hfrac.ne' hv₀)
    rw [norm_smul, norm_of_nonneg hfrac.le] at hle
    nlinarith [Int.lt_floor_add_one t]
  refine ⟨⌊t⌋, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← ht]
  field_simp

public section

variable [FiniteDimensional ℝ E]

/-- On a line, the first Euclidean minimum of a full lattice times that of its inner-product
dual is at most one. -/
theorem successiveMin_mul_successiveMin_dual_le_one_of_finrank_eq_one (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : finrank ℝ E = 1) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ 1 := by
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  set d := successiveMin L (ConvexBody.closedUnitBall E) ⟨0, by omega⟩
  have hd := successiveMin_nonneg L (ConvexBody.closedUnitBall E) ⟨0, by omega⟩
  obtain ⟨v, hv, hv₀, hvK⟩ := (successiveMin_zero_le_iff L hK (by omega) hd).mp le_rfl
  have hvd : ‖v‖ ≤ d :=
    (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall hd).mp hvK
  have hmin (z : E) (hz : z ∈ L) (hz₀ : z ≠ 0) : ‖v‖ ≤ ‖z‖ :=
    hvd.trans (firstMinimum_le_norm L (by omega) hz hz₀)
  have hw := inv_norm_sq_smul_mem_dual_of_finrank_eq_one L hE hv hv₀ hmin
  have hw₀ : (‖v‖ ^ 2)⁻¹ • v ≠ 0 := smul_ne_zero (by positivity) hv₀
  have hdual := firstMinimum_le_norm (dual L) (by omega) hw hw₀
  rw [norm_smul, norm_of_nonneg (by positivity)] at hdual
  calc
    _ ≤ ‖v‖ * ((‖v‖ ^ 2)⁻¹ * ‖v‖) :=
      mul_le_mul (firstMinimum_le_norm L (by omega) hv hv₀) hdual
        (successiveMin_nonneg _ _ _) (norm_nonneg v)
    _ = 1 := by field_simp

/-- **Banaszczyk's transference theorem in dimension at least three.** For a full lattice in a
Euclidean space of dimension `n ≥ 3`, the `i`-th Euclidean successive minimum times the
oppositely indexed minimum of the inner-product dual is strictly less than `n`. -/
theorem successiveMin_mul_successiveMin_dual_rev_lt_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 3 ≤ finrank ℝ E) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev < finrank ℝ E := by
  have hB : ConvexBody.closedUnitBall E = ConvexBody.closedBall 0 1 zero_le_one :=
    SetLike.coe_injective (by rw [ConvexBody.coe_closedUnitBall, ConvexBody.coe_closedBall])
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  set a := successiveMin L (ConvexBody.closedUnitBall E) i
  set b := successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev
  have ha : 0 < a := successiveMin_pos L hK i
  have hsn : 0 < √(finrank ℝ E : ℝ) := sqrt_pos.mpr (by positivity)
  by_contra! hab
  -- Rescale so that both minima are at least `√n`.
  set c := √(finrank ℝ E : ℝ) / a
  have hc : 0 < c := div_pos hsn ha
  have hca : c * a = √(finrank ℝ E : ℝ) := div_mul_cancel₀ _ ha.ne'
  have hcb : c * √(finrank ℝ E : ℝ) ≤ b := by
    rw [div_mul_eq_mul_div, mul_self_sqrt (Nat.cast_nonneg _), div_le_iff₀ ha, mul_comm]
    exact hab
  obtain ⟨x, ⟨hxL, hxD⟩, hx⟩ := exists_mem_orthogonal_shortVectorSpan_dual L i
    (r := a) (s := c * √(finrank ℝ E : ℝ)) (t := √(finrank ℝ E : ℝ) / 4 / c) (by rw [← hB])
    (by rwa [← hB]) (by positivity)
  let : NeZero c := ⟨hc.ne'⟩
  set M := c • L
  set u := c • x
  have hu : ‖u‖ = √(finrank ℝ E : ℝ) / 4 := by
    rw [norm_smul, norm_of_nonneg hc.le, hx]
    field_simp
  -- `u` is orthogonal to the vectors of `M` of norm less than `√n`.
  have hM : ∀ z ∈ M, ‖z‖ < √(finrank ℝ E : ℝ) → ⟪z, u⟫ = 0 := by
    refine mem_orthogonal_shortVectorSpan_iff.mp ?_
    rw [← hca, ← abs_of_pos hc, shortVectorSpan_smul L hc.ne']
    exact (shortVectorSpan L a)ᗮ.smul_mem c hxL
  -- `u` is orthogonal to the vectors of the dual of `M` of norm less than `√n`.
  have hMD : ∀ z ∈ dual M, ‖z‖ < √(finrank ℝ E : ℝ) → ⟪z, u⟫ = 0 := by
    refine mem_orthogonal_shortVectorSpan_iff.mp ?_
    have hs : √(finrank ℝ E : ℝ) = |c⁻¹| * (c * √(finrank ℝ E : ℝ)) := by
      rw [abs_of_pos (inv_pos.mpr hc), inv_mul_cancel_left₀ hc.ne']
    rw [dual_smul L hc.ne', hs, shortVectorSpan_smul (dual L) (inv_ne_zero hc.ne')]
    exact (shortVectorSpan (dual L) (c * √(finrank ℝ E : ℝ)))ᗮ.smul_mem c hxD
  have hlow := one_sub_le_gaussianCharacteristic M one_le_two hsn.le hM
  have hhigh := gaussianSum_le_of_forall_inner_eq_zero (dual M) one_le_two
    (r := √(finrank ℝ E : ℝ)) (by rw [hu]; linarith) hMD
  have hρ := zero_lt_one.trans_le (one_le_gaussianSum_zero (dual M) one_ne_zero)
  rw [gaussianCharacteristic_eq_div, le_div_iff₀ hρ] at hlow
  have key := gaussian_estimates_lt_one hn
  rw [hu] at hhigh
  nlinarith only [hlow, hhigh, hρ, key]

/-- **Banaszczyk's transference theorem.** For a full lattice `L` in a Euclidean space of
dimension `n`, the `i`-th Euclidean successive minimum of `L` times the oppositely indexed
Euclidean successive minimum of its inner-product dual is at most `n`. With zero-based indices
the index paired with `i` is `i.rev`. -/
theorem successiveMin_mul_successiveMin_dual_rev_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev ≤ finrank ℝ E := by
  have hi := i.isLt
  rcases (show finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ 3 ≤ finrank ℝ E by omega) with h1 | h2 | h3
  · have hi₀ : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hir : i.rev = ⟨0, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hir, hi₀]
    exact (successiveMin_mul_successiveMin_dual_le_one_of_finrank_eq_one L h1).trans
      (by simp [h1])
  · refine (successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two L h2 i).trans ?_
    rw [h2, Nat.cast_ofNat]
    exact div_le_self zero_le_two (one_le_sqrt.mpr (by norm_num))
  · exact (successiveMin_mul_successiveMin_dual_rev_lt_finrank L h3 i).le

end

end ZLattice
