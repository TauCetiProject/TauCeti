/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Remainder

/-!
# Upper transference for lattice covering

If the nonzero vectors of the reciprocal lattice have length at least `t > 0`, every point is
within `n / t` of a lattice vector, where `n` is the dimension. In positive dimension one may
take `t` to be the reciprocal lattice's first Euclidean successive minimum.

The Gaussian mass bound and the covering bound are Corollary 8 and Theorem 4 of Oded Regev's
[*Transference Theorems*][regev], Lecture 11 of *Lattices in Computer Science* (2004). We use a
difference of two Gaussians as a single
Poisson test function: it is nonpositive outside the radius-`√n` ball and has nonnegative
Fourier transform. Poisson summation on the separated lattice controls the nonzero modes,
then the constant mode forces a positive test value on every reciprocal translate.

[regev]: https://cims.nyu.edu/~regev/teaching/lattices_fall_2004/ln/transference.pdf
-/

open Module MeasureTheory FourierTransform
open scoped FourierTransform Pointwise RealInnerProductSpace SchwartzMap

namespace ZLattice

open Real in
private theorem exp_neg_three_pi_div_four_le : exp (-(3 * π / 4)) ≤ 1 / 8 := by
  rw [← log_le_log_iff (exp_pos _) (by norm_num : (0 : ℝ) < 1 / 8), log_exp, log_div
    (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0), log_one]
  have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
  rw [h8, log_pow]
  linarith [pi_gt_three, log_two_lt_d9]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "ρ" => fun x => Real.exp (-(Real.pi * ‖x‖ ^ 2))
local notation "d" => finrank ℝ E
local notation "κ" => Real.exp (-(3 * Real.pi / 4))

private theorem coveringFactor_pow_le_quarter (n : ℕ) (hn : 0 < n) :
    (2 * κ) ^ n ≤ 1 / 4 := by
  calc
    _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by
      linarith [exp_neg_three_pi_div_four_le]) _
    _ ≤ _ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num) hn

/-- A difference of the unit and double-width Gaussians, nonpositive off the ball of radius `√d`. -/
private noncomputable def coveringTest : 𝓢(E, ℂ) :=
  SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) -
    (↑(κ ^ d) : ℂ) •
      SchwartzMap.gaussian (b := ((Real.pi / 4 : ℝ) : ℂ)) (by simp [Real.pi_pos])

private theorem coveringTest_re (x : E) :
    (coveringTest x).re = ρ x - κ ^ d * Real.exp (-(Real.pi / 4 * ‖x‖ ^ 2)) := by
  simp only [coveringTest, sub_apply, smul_apply, smul_eq_mul]
  rw [congrFun (SchwartzMap.coe_gaussian_ofReal _) x,
    congrFun (SchwartzMap.coe_gaussian_ofReal _) x, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re]

private theorem coveringTest_re_nonpos {x : E} (hx : Real.sqrt d ≤ ‖x‖) :
    (coveringTest x).re ≤ 0 := by
  have hsq : (d : ℝ) ≤ ‖x‖ ^ 2 := (Real.sqrt_le_iff.mp hx).2
  rw [coveringTest_re, sub_nonpos]
  calc
    ρ x = Real.exp (-(3 * Real.pi / 4 * ‖x‖ ^ 2)) *
        Real.exp (-(Real.pi / 4 * ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      calc
        _ ≤ Real.exp (-(3 * Real.pi / 4 * d)) := Real.exp_le_exp.mpr (by gcongr)
        _ = κ ^ d := by rw [← Real.exp_natCast_mul]; ring_nf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem fourier_coveringTest (x : E) :
    𝓕 (coveringTest : E → ℂ) x =
      ↑(ρ x - (2 * κ) ^ d * Real.exp (-(4 * Real.pi * ‖x‖ ^ 2))) := by
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  have hb : 0 < ((Real.pi / 4 : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have hwide : 𝓕 ((SchwartzMap.gaussian hb : 𝓢(E, ℂ)) : E → ℂ) x =
      ↑((2 : ℝ) ^ d * Real.exp (-(4 * Real.pi * ‖x‖ ^ 2))) := by
    rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
    have hratio : (Real.pi : ℂ) / ↑(Real.pi / 4) = 4 := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hpow : (4 : ℂ) ^ (d / 2 : ℂ) = ((2 : ℝ) ^ d : ℝ) := by
      rw [← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_natCast d,
        ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) d]
      congr 1
      ring
    rw [hratio, hpow, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    congr 2
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← SchwartzMap.fourier_coe]
  unfold coveringTest
  rw [fourier_sub, fourier_smul, SchwartzMap.fourier_gaussian_pi]
  simp only [sub_apply, smul_apply, smul_eq_mul, SchwartzMap.fourier_coe]
  rw [hwide, congrFun (SchwartzMap.coe_gaussian_ofReal hπ) x, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, ← mul_assoc, ← mul_pow, mul_comm κ]

private theorem fourier_coveringTest_bounds (x : E) :
    (1 - (2 * κ) ^ d) * ρ x ≤ (𝓕 (coveringTest : E → ℂ) x).re ∧
      ‖𝓕 (coveringTest : E → ℂ) x‖ ≤ ρ x := by
  have hdecay : Real.exp (-(4 * Real.pi * ‖x‖ ^ 2)) ≤ ρ x :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)])
  have hpow : (2 * κ) ^ d ≤ 1 := pow_le_one₀ (by positivity) (by
    linarith [exp_neg_three_pi_div_four_le])
  have h := mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ (2 * κ) ^ d)
  rw [fourier_coveringTest, Complex.ofReal_re]
  have hlo : 0 ≤ ρ x - (2 * κ) ^ d * Real.exp (-(4 * Real.pi * ‖x‖ ^ 2)) := by
    linarith [mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (-(Real.pi * ‖x‖ ^ 2)))]
  rw [Complex.norm_real, Real.norm_of_nonneg hlo]
  constructor
  · linarith
  · exact sub_le_self _ (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tsum_re_coveringTest_le_one (L : Submodule ℤ E) [DiscreteTopology L]
    (hL : ∀ x ∈ L, x ≠ 0 → Real.sqrt d ≤ ‖x‖) :
    (∑' x : L, (coveringTest (x : E)).re) ≤ 1 := by
  have hs : Summable fun x : L ↦ (coveringTest (x : E)).re := by
    simpa only [zero_add] using
      (Complex.hasSum_re (summable_poisson_left L coveringTest 0).hasSum).summable
  classical
  rw [← hs.sum_add_tsum_compl (s := {0}), Finset.sum_singleton, Finset.coe_singleton,
    Set.compl_singleton_eq, Submodule.coe_zero, coveringTest_re]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero, mul_one]
  have htail : (∑' x : {x : L // x ≠ 0}, (coveringTest (x.val : E)).re) ≤ 0 :=
    tsum_nonpos fun x ↦ coveringTest_re_nonpos (hL _ x.val.property (by simpa using x.property))
  exact (add_le_of_nonpos_right htail).trans (sub_le_self _ (by positivity))

end

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

local notation "ρ" => fun x => Real.exp (-(Real.pi * ‖x‖ ^ 2))
local notation "d" => finrank ℝ E
local notation "κ" => Real.exp (-(3 * Real.pi / 4))

/-- If all nonzero lattice vectors have length at least `√d`, then their unit Gaussian mass
is at most `c^d / (1 - c^d)`, where `d` is the dimension and `c = 2 exp(-3π/4)`.
In dimension zero both sides are zero. -/
theorem _root_.Submodule.tsum_gaussian_ne_zero_le_of_sqrt_finrank_le_norm
    (hL : ∀ x ∈ L, x ≠ 0 → Real.sqrt d ≤ ‖x‖) :
    (∑' x : {x : L // x ≠ 0}, ρ (x.val : E)) ≤ (2 * κ) ^ d / (1 - (2 * κ) ^ d) := by
  by_cases hd : d = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    let : IsEmpty {x : L // x ≠ 0} := ⟨fun x ↦ x.property (Subsingleton.elim _ _)⟩
    simp [hd]
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have htop := tsum_re_coveringTest_le_one L hL
  have hpoisson (f : 𝓢(E, ℂ)) : (∑' x : L, (f (x : E)).re) = (covolume L)⁻¹ *
      ∑' y : dual L, (𝓕 (f : E → ℂ) (y : E)).re := by
    have h := congrArg Complex.re (f.tsum_eq_tsum_dual_fourier L 0)
    simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h
    rw [Complex.re_tsum (by simpa using summable_poisson_left L f 0),
      Complex.re_tsum (by simpa using summable_poisson_right L f 0)] at h
    exact h
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian hπ
  have hg (x : E) : (g x).re = ρ x := by
    rw [congrFun (SchwartzMap.coe_gaussian_ofReal hπ) x, Complex.ofReal_re]
  have hgauss : (∑' x : L, ρ (x : E)) = (covolume L)⁻¹ * ∑' y : dual L, ρ (y : E) := by
    simpa only [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi, g, ← hg] using
      hpoisson g
  have hG (M : Submodule ℤ E) [DiscreteTopology M] : Summable fun x : M ↦ ρ (x : E) := by
    simpa only [zero_add, neg_mul] using summable_exp_neg_mul_norm_add_sq M Real.pi_pos (0 : E)
  have hsum := ((hG (dual L)).mul_left (1 - (2 * κ) ^ d)).tsum_le_tsum
    (fun x : dual L ↦ (fourier_coveringTest_bounds (x : E)).1)
    (Complex.hasSum_re (by simpa using (summable_poisson_right L coveringTest 0).hasSum)).summable
  rw [tsum_mul_left] at hsum
  rw [hpoisson] at htop
  have hmass : (1 - (2 * κ) ^ d) * (∑' x : L, ρ (x : E)) ≤ 1 := by
    rw [hgauss, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (covolume_pos L volume).le)).trans htop
  classical
  rw [← (hG L).sum_add_tsum_compl (s := {0}), Finset.sum_singleton,
    Finset.coe_singleton, Set.compl_singleton_eq, Submodule.coe_zero] at hmass
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero] at hmass
  have hp : 0 < 1 - (2 * κ) ^ d := by
    linarith [coveringFactor_pow_le_quarter d (Nat.pos_of_ne_zero hd)]
  refine (le_div_iff₀ hp).2 ?_
  let R : ℝ := ∑' x : {x : L // x ≠ 0}, ρ (x.val : E)
  have hR : (1 - (2 * κ) ^ d) * (1 + R) ≤ 1 := hmass
  suffices R * (1 - (2 * κ) ^ d) ≤ (2 * κ) ^ d from this
  linarith only [hR]

/-- If every nonzero vector of a full lattice in dimension `d` has norm at least `√d`, then every
translate of its reciprocal lattice meets the closed ball of radius `√d`. -/
theorem _root_.Submodule.exists_norm_add_le_sqrt_finrank_dual
    (hL : ∀ x ∈ L, x ≠ 0 → Real.sqrt d ≤ ‖x‖) (v : E) :
    ∃ y ∈ dual L, ‖v + y‖ ≤ Real.sqrt d := by
  by_cases hd : d = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, (dual L).zero_mem, by simp [Subsingleton.elim v 0]⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  by_contra! havoid
  have hnonpos : (∑' y : dual L, (coveringTest (v + (y : E))).re) ≤ 0 :=
    tsum_nonpos fun y ↦ coveringTest_re_nonpos (havoid y y.property).le
  have hnorm := (coveringTest (E := E)).norm_tsum_lattice_sub_le (dual L) v
  rw [dual_dual, covolume_dual, inv_inv] at hnorm
  have hzero : 𝓕 (coveringTest : E → ℂ) 0 = ↑(1 - (2 * κ) ^ d) := by
    rw [fourier_coveringTest]
    simp
  rw [hzero, ← Complex.ofReal_inv, inv_inv, ← Complex.ofReal_mul] at hnorm
  have hre := (Complex.abs_re_le_norm _).trans hnorm
  rw [Complex.sub_re, Complex.ofReal_re,
    Complex.re_tsum (summable_poisson_left (dual L) _ v)] at hre
  have htail : Summable (fun x : dual (dual L) ↦ ‖𝓕 (coveringTest : E → ℂ) (x : E)‖) := by
    simpa only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      summable_norm_poisson_right (dual L) coveringTest (0 : E)
  rw [dual_dual] at htail
  have hg : Summable fun x : L ↦ ρ (x : E) := by
    simpa only [zero_add, neg_mul] using summable_exp_neg_mul_norm_add_sq L Real.pi_pos (0 : E)
  have hbound := (htail.subtype fun x ↦ x ≠ 0).tsum_le_tsum
    (fun x : {x : L // x ≠ 0} ↦ (fourier_coveringTest_bounds (x.val : E)).2)
    (hg.subtype fun x ↦ x ≠ 0)
  have hpow := coveringFactor_pow_le_quarter d (Nat.pos_of_ne_zero hd)
  have hp : (2 * κ) ^ d / (1 - (2 * κ) ^ d) ≤ 1 / 3 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hR := (L.tsum_gaussian_ne_zero_le_of_sqrt_finrank_le_norm hL).trans hp
  have hC := covolume_pos L volume
  have herror := mul_le_mul_of_nonneg_left (hbound.trans hR) hC.le
  have hlower := (neg_le_abs _).trans (hre.trans herror)
  linarith [mul_le_mul_of_nonneg_left hpow hC.le]

/-- If the nonzero reciprocal vectors have lengths at least `t > 0`, every point lies within
`dim E / t` of a vector of the lattice. -/
theorem _root_.Submodule.exists_norm_sub_le_finrank_div_of_le_norm_dual
    {t : ℝ} (ht : 0 < t) (hL : ∀ y ∈ dual L, y ≠ 0 → t ≤ ‖y‖) (v : E) :
    ∃ x ∈ L, ‖v - x‖ ≤ finrank ℝ E / t := by
  by_cases hd : d = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, L.zero_mem, by simp [Subsingleton.elim v 0, hd]⟩
  let a : ℝ := Real.sqrt d / t
  have ha : 0 < a := div_pos (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))) ht
  let : NeZero a := ⟨ha.ne'⟩
  let D : Submodule ℤ E := a • dual L
  have hD : ∀ y ∈ D, y ≠ 0 → Real.sqrt (finrank ℝ E) ≤ ‖y‖ := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
    have hz0 : z ≠ 0 := fun h ↦ hy0 (by simp [h])
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc Real.sqrt (finrank ℝ E) = a * t := (div_mul_cancel₀ _ ht.ne').symm
      _ ≤ a * ‖z‖ := mul_le_mul_of_nonneg_left (hL z hz hz0) ha.le
  obtain ⟨y, hy, hnorm⟩ := D.exists_norm_add_le_sqrt_finrank_dual hD (a⁻¹ • v)
  have hdual : dual D = a⁻¹ • L := by rw [dual_smul _ ha.ne', dual_dual]
  rw [hdual] at hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hy
  refine ⟨-x, L.neg_mem hx, ?_⟩
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at hnorm
  calc
    ‖v - -x‖ = a * (a⁻¹ * ‖v + x‖) := by
      rw [sub_neg_eq_add, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ ≤ a * Real.sqrt (finrank ℝ E) := mul_le_mul_of_nonneg_left hnorm ha.le
    _ = finrank ℝ E / t := by
      rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The upper covering transference bound, expressed as closed-ball coverage with radius
`dim E / λ₁(Lᵛ)`, where `λ₁` is the first Euclidean successive minimum. -/
theorem _root_.Submodule.exists_norm_sub_le_div_first_minimum_dual (hd : 0 < finrank ℝ E) (v : E) :
    ∃ x ∈ L, ‖v - x‖ ≤ finrank ℝ E /
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, hd⟩ :=
  L.exists_norm_sub_le_finrank_div_of_le_norm_dual
    (successiveMin_pos (dual L)
      (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _)
    (fun _ hx hx0 ↦ firstMinimum_le_norm (dual L) hd hx hx0) v

end

end ZLattice
