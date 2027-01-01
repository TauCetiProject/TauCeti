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
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Characteristic
import TauCeti.NumberTheory.GeometryOfNumbers.PlanarTransference

/-!
# Banaszczyk's transference theorem

For a full lattice `L` in a Euclidean space of dimension `n ≥ 1` and every index `i`, the
`i`-th Euclidean successive minimum of `L` times the oppositely indexed minimum of its
inner-product dual `Lᵛ` is at most `n`
(`ZLattice.successiveMin_mul_successiveMin_dual_rev_le_finrank`). With zero-based indices, the
minimum paired with `i` is `i.rev`. In dimension at least two the product is even strictly less
than `n`
(`ZLattice.successiveMin_mul_successiveMin_dual_rev_lt_finrank`). Hence, if every nonzero vector
of the dual of a discrete subgroup has norm at least `ρ > 0`, every minimum of the subgroup is at
most `n / ρ` (`ZLattice.successiveMin_le_finrank_div_of_le_norm_dual`).

In dimension at least three the proof compares two estimates for the Gaussian characteristic
function. After rescaling, suppose the `i`-th minimum of `L` and the paired minimum of `Lᵛ`
are both at least `√n`. The short vectors of `L` and of `Lᵛ` then span subspaces of total
dimension less than `n`, so some `u` of norm `√n / 4` is orthogonal to both. Orthogonality to
the short vectors of `L` bounds the characteristic function at `u` below by `1` minus a Gaussian
tail, while orthogonality to the short vectors of `Lᵛ` bounds the relative Gaussian mass
`ρ(u + Lᵛ) / ρ(Lᵛ)` above by `exp (-π‖u‖²)` plus a Gaussian tail. For `n ≥ 3` the three error
terms total less than one, but by Poisson summation the characteristic function and the relative
mass are the same quantity, a contradiction. The plane is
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
    exp_neg_le_of_one_le_mul_quadratic (x₀ := 3 / 16) (by norm_num) (by linarith [pi_gt_three])
      (by norm_num)
  have hb : 2 * exp (-(27 * π / 64)) ≤ 66 / 100 := by
    have := exp_neg_le_of_one_le_mul_quadratic (x := 27 * π / 64) (x₀ := 81 / 64)
      (q := 33 / 100) (by norm_num) (by linarith [pi_gt_three]) (by norm_num)
    linarith
  have hc : 2 * exp (-(3 * π / 4)) ≤ 35 / 100 := by
    have := TauCeti.two_mul_exp_neg_three_pi_div_four_lt_one_div_four
    rw [neg_mul, neg_div] at this
    linarith
  -- Each base is less than one, so the worst case is `n = 3`.
  have hpow {a q : ℝ} (ha₀ : 0 ≤ a) (haq : a ≤ q) (hq : q ≤ 1) : a ^ n ≤ q ^ 3 :=
    (pow_le_pow_of_le_one ha₀ (haq.trans hq) hn).trans (pow_le_pow_left₀ ha₀ haq 3)
  have h₁ := hpow (exp_nonneg _) ha (by norm_num)
  have h₂ := hpow (by positivity) hb (by norm_num)
  have h₃ := hpow (by positivity) hc (by norm_num)
  norm_num at h₁ h₂ h₃
  linarith

public section

variable [FiniteDimensional ℝ E]

/-- On a line, the first Euclidean minimum of a full lattice times that of its inner-product
dual is at most one. -/
theorem successiveMin_mul_successiveMin_dual_le_one_of_finrank_eq_one (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : finrank ℝ E = 1) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ 1 := by
  -- A generator `v` of the rank-one lattice, so that `v / ‖v‖²` lies in the dual.
  obtain ⟨v, hv, hv₀, hspan⟩ := (rank_submodule_eq_one_iff L).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mpr ((ZLattice.rank ℝ L).trans hE))
  have _ : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  have hw : (‖v‖ ^ 2)⁻¹ • v ∈ dual L := mem_dual.mpr fun y hy ↦ by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp (hspan hy)
    exact ⟨m, by
      rw [real_inner_smul_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp⟩
  have hdual := firstMinimum_le_norm (dual L) (by omega) hw (smul_ne_zero (by positivity) hv₀)
  rw [norm_smul, norm_of_nonneg (by positivity)] at hdual
  calc
    _ ≤ ‖v‖ * ((‖v‖ ^ 2)⁻¹ * ‖v‖) :=
      mul_le_mul (firstMinimum_le_norm L (by omega) hv hv₀) hdual
        (successiveMin_nonneg _ _ _) (norm_nonneg v)
    _ = 1 := by field_simp

/-- The Gaussian argument for the strict transference bound in dimension at least three. -/
private theorem successiveMin_mul_successiveMin_dual_rev_lt_finrank_of_three_le (L : Submodule ℤ E)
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

/-- **Banaszczyk's transference theorem, strict form.** For a full lattice in a Euclidean space of
dimension `n ≥ 2`, the `i`-th Euclidean successive minimum times the oppositely indexed minimum of
the inner-product dual is strictly less than `n`. -/
theorem successiveMin_mul_successiveMin_dual_rev_lt_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 2 ≤ finrank ℝ E) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev < finrank ℝ E := by
  rcases hn.eq_or_lt with h2 | h3
  · refine (successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two L h2.symm i).trans_lt ?_
    rw [← h2, Nat.cast_ofNat, div_lt_iff₀ (by positivity)]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg (3 : ℝ)]
  · exact successiveMin_mul_successiveMin_dual_rev_lt_finrank_of_three_le L h3 i

/-- **Banaszczyk's transference theorem.** For a full lattice `L` in a Euclidean space of
dimension `n`, the `i`-th Euclidean successive minimum of `L` times the oppositely indexed
Euclidean successive minimum of its inner-product dual is at most `n`. With zero-based indices
the index paired with `i` is `i.rev`. -/
theorem successiveMin_mul_successiveMin_dual_rev_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev ≤ finrank ℝ E := by
  have hi := i.isLt
  rcases (show finrank ℝ E = 1 ∨ 2 ≤ finrank ℝ E by omega) with h1 | h2
  · have hi₀ : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hir : i.rev = ⟨0, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hir, hi₀]
    exact (successiveMin_mul_successiveMin_dual_le_one_of_finrank_eq_one L h1).trans
      (by simp [h1])
  · exact (successiveMin_mul_successiveMin_dual_rev_lt_finrank L (by omega) i).le

/-- If every nonzero vector of the inner-product dual of a discrete subgroup has norm at least
`ρ > 0`, every Euclidean successive minimum of the subgroup is at most `dim / ρ`. The lower bound
forces the subgroup to span. -/
theorem successiveMin_le_finrank_div_of_le_norm_dual (L : Submodule ℤ E)
    [DiscreteTopology L] {ρ : ℝ} (hρ : 0 < ρ)
    (hdual : ∀ u ∈ dual L, u ≠ 0 → ρ ≤ ‖u‖) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i ≤ finrank ℝ E / ρ := by
  have : IsZLattice ℝ L := ⟨span_eq_top_of_forall_mem_dual_le_norm hρ hdual⟩
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have hn : 0 < finrank ℝ E := i.pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hlower : ρ ≤ successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hn⟩ :=
    le_firstMinimum_of_forall_le_norm _ (IsZLattice.ne_bot ℝ _) hn hdual
  rw [le_div_iff₀ hρ]
  exact (mul_le_mul_of_nonneg_left
    (hlower.trans (monotone_successiveMin (dual L) hK (Fin.le_def.mpr (Nat.zero_le _))))
    (successiveMin_nonneg L _ _)).trans (successiveMin_mul_successiveMin_dual_rev_le_finrank L i)

end

end ZLattice
