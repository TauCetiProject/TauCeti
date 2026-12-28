/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Cube
public import Mathlib.Data.Nat.Log
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Probability.Martingale.PaleyWalsh.SupNorm
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Growth of randomized bounds on finite supremum-norm spaces

The optimal upper dyadic randomized constant of the real supremum-norm space with `N`
coordinates is at least `√(⌊log₂ N⌋ / 2) / 2`, for every exponent at least one, including
infinity. The lower constant is at least
`√⌊log₂ N⌋ / (2^(1/p) kahaneConst 2 p + 1)` at every finite exponent `p ≥ 1`.
Both families of constants are unbounded with the dimension. Either dyadic bound forces
the distortion of finite supremum-norm blocks to grow at least as the square root of the
binary logarithm. Uniformly bounded distortion in arbitrarily large dimensions therefore
forces both dyadic constants to be infinite at every finite exponent at least one, and
the upper constant to be infinite also at infinity.

The binary witness from `TauCeti.Probability.Martingale.PaleyWalsh.SupNorm` has terminal norm
at most two. Its independent randomization has a scalar random walk on the diagonal, whose
mean absolute value is at least `√(n / 2)`. Padding with zero coordinates passes from binary
leaf counts to arbitrary finite dimensions. For the lower randomized constant, use the
alternating witness with terminal norm at least the depth. Its randomized norm grows at most
as the square root of the depth: Lévy's inequality controls the scalar partial sums and
Kahane's inequality compares their moments. Thus the lower constants also grow at least as the
square root of the logarithm at every finite exponent at least one. No identification of individual
dyadic and weighted finite-probability constants is used.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2–4.3, pp. 294–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

/-- On the real supremum-norm space with `2 ^ n` coordinates, every upper dyadic randomized
bound at exponent at least one is at least `√(n / 2) / 2`. -/
theorem CubeRandomBound.sqrt_le_of_sup {n : ℕ} {p : ℝ≥0∞} {C : ℝ≥0}
    (h : CubeRandomBound ((Fin n → Bool) → ℝ) true p C) (hp : 1 ≤ p) :
    Real.sqrt (n / 2) / 2 ≤ C := by
  have ht := cubeRandomBound_iff.mp h n (paleyWalshSupAmplitudes n)
  dsimp only at ht
  simp only [↓reduceIte] at ht
  have hd := eLpNorm_paleyWalshProcess_sup_le n (uniformOn Set.univ) p
  rw [paleyWalshProcess_zero_eq_sum] at hd
  have hR : ENNReal.ofReal (Real.sqrt (n / 2)) ≤ (C : ℝ≥0∞) * 2 :=
    (sqrt_le_rademacherELpNorm_paleyWalshSupAmplitudes n (uniformOn Set.univ) hp).trans
      (ht.trans (mul_le_mul_right hd _))
  have hreal : Real.sqrt (n / 2) ≤ (C : ℝ) * 2 := by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hR)
  linarith

private theorem betaCubeRandom_binary_le (ι : Type*) [Fintype ι] [Nonempty ι]
    (b : Bool) (p : ℝ≥0∞) :
    betaCubeRandom ((Fin (Nat.log 2 (Fintype.card ι)) → Bool) → ℝ) b p ≤
      betaCubeRandom (ι → ℝ) b p := by
  classical
  let n := Nat.log 2 (Fintype.card ι)
  have hcard : Fintype.card (Fin n → Bool) ≤ Fintype.card ι := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Nat.pow_log_le_self 2 (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ) hcard
  exact T.betaCubeRandom_le b p

/-- The upper dyadic randomized constant on a finite real supremum-norm space grows at least
as the square root of the binary logarithm of its dimension. The empty space gives zero. -/
theorem sqrt_log_le_betaCubeRandom_sup (ι : Type*) [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.sqrt (Nat.log 2 (Fintype.card ι) / 2) / 2) ≤
      betaCubeRandom (ι → ℝ) true p := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine (le_betaCubeRandom_iff.mpr ?_).trans (betaCubeRandom_binary_le ι true p)
  intro C hC
  exact ENNReal.ofReal_le_coe.mpr (hC.sqrt_le_of_sup hp)

/-- There is no finite common upper dyadic randomized constant for the finite real
supremum-norm spaces, at any fixed exponent at least one. -/
@[simp]
theorem iSup_betaCubeRandom_sup_eq_top {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (⨆ N : ℕ, betaCubeRandom (Fin N → ℝ) true p) = ∞ := by
  by_contra htop
  let C := (⨆ N : ℕ, betaCubeRandom (Fin N → ℝ) true p).toNNReal
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * (C : ℝ) ^ 2)
  have hbound : ENNReal.ofReal (Real.sqrt (n / 2) / 2) ≤ (C : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal htop]
    have hg := sqrt_log_le_betaCubeRandom_sup (Fin (2 ^ n)) hp
    simp only [Fintype.card_fin, Nat.log_pow (by decide : 1 < 2)] at hg
    exact hg.trans (le_iSup (fun N ↦ betaCubeRandom (Fin N → ℝ) true p) (2 ^ n))
  have hsqrt : Real.sqrt (n / 2) ≤ 2 * (C : ℝ) := by
    have := ENNReal.ofReal_le_coe.mp hbound
    linarith
  have := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / 2)
  nlinarith [Real.sqrt_nonneg (n / 2)]

/-- Every lower dyadic randomized bound on the real supremum-norm space with `2 ^ n`
coordinates grows at least as the square root of the depth, at every finite exponent
at least one. The coefficient is explicit and depends only on the exponent. -/
theorem CubeRandomBound.sqrt_le_mul_of_sup {n : ℕ} {p : ℝ} {C : ℝ≥0}
    (h : CubeRandomBound ((Fin n → Bool) → ℝ) false (.ofReal p) C) (hp : 1 ≤ p) :
    Real.sqrt n ≤ (2 ^ (1 / p) * kahaneConst 2 p + 1) * C := by
  have ht := cubeRandomBound_iff.mp h n
    (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e)
  dsimp only at ht
  simp only [Bool.false_eq_true, ↓reduceIte] at ht
  rw [← paleyWalshProcess_zero_eq_sum,
    rademacherELpNorm_paleyWalshIncrement_sup_alternating_eq] at ht
  have hn := (le_eLpNorm_paleyWalshProcess_sup_alternating n (uniformOn Set.univ)
    (by positivity : ENNReal.ofReal p ≠ 0)).trans (ht.trans
      (mul_le_mul_right (rademacherELpNorm_paleyWalshSupAmplitudes_le n _ hp) _))
  have hn' : (n : ℝ) ≤ C * (2 ^ (1 / p) * kahaneConst 2 p * Real.sqrt n + 1) := by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hn)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, Real.sqrt_zero]
    positivity
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn0)
  have hs0 : 0 < Real.sqrt n := zero_lt_one.trans_le hs
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hmul : Real.sqrt n * Real.sqrt n ≤
      ((2 ^ (1 / p) * kahaneConst 2 p + 1) * C) * Real.sqrt n := by
    nlinarith [mul_nonneg C.coe_nonneg (sub_nonneg.mpr hs)]
  exact (mul_le_mul_iff_left₀ hs0).mp (by simpa [mul_comm] using hmul)

/-- The lower dyadic randomized constant of a finite real supremum-norm space grows at least
as the square root of the binary logarithm of its dimension, with an explicit coefficient
depending only on the finite exponent at least one. The empty space gives zero. -/
theorem sqrt_log_div_le_betaCubeRandom_sup_lower (ι : Type*) [Fintype ι]
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.sqrt (Nat.log 2 (Fintype.card ι)) /
      (2 ^ (1 / p) * kahaneConst 2 p + 1)) ≤ betaCubeRandom (ι → ℝ) false (.ofReal p) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine (le_betaCubeRandom_iff.mpr ?_).trans (betaCubeRandom_binary_le ι false (.ofReal p))
  intro C hC
  apply ENNReal.ofReal_le_coe.mpr
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hC.sqrt_le_mul_of_sup hp)

/-- The lower dyadic randomized constants of finite real supremum-norm spaces are
unbounded at every finite exponent at least one. -/
@[simp]
theorem iSup_betaCubeRandom_sup_lower_eq_top {p : ℝ} (hp : 1 ≤ p) :
    (⨆ N : ℕ, betaCubeRandom (Fin N → ℝ) false (.ofReal p)) = ∞ := by
  by_contra htop
  let C := (⨆ N : ℕ, betaCubeRandom (Fin N → ℝ) false (.ofReal p)).toNNReal
  let A : ℝ := 2 ^ (1 / p) * kahaneConst 2 p + 1
  obtain ⟨n, hn⟩ := exists_nat_gt ((A * C) ^ 2)
  have hbound : ENNReal.ofReal (Real.sqrt n / A) ≤ (C : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal htop]
    have hg := sqrt_log_div_le_betaCubeRandom_sup_lower (Fin (2 ^ n)) hp
    simp only [Fintype.card_fin, Nat.log_pow (by decide : 1 < 2)] at hg
    exact hg.trans (le_iSup (fun N ↦ betaCubeRandom (Fin N → ℝ) false (.ofReal p)) (2 ^ n))
  have hsqrt : Real.sqrt n ≤ A * C := by
    have := ENNReal.ofReal_le_coe.mp hbound
    exact (div_le_iff₀ (by positivity : 0 < A)).mp this |>.trans_eq (mul_comm _ _)
  have := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnonneg : 0 ≤ A * C := by positivity
  nlinarith [Real.sqrt_nonneg n]

variable {upper : Bool}

/-- Either dyadic randomized bound forces a lower bound on the distortion of each
finite real supremum space in the fibre. The two comparison factors need not be equal. -/
theorem CubeRandomBound.sqrt_log_le_mul_of_pi {E ι : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] {p : ℝ} {A B C : ℝ≥0} (h : CubeRandomBound E upper (.ofReal p) C)
    (hp : 1 ≤ p) (T : (ι → ℝ) →+ E)
    (hlo : ∀ x, ‖x‖ ≤ A * ‖T x‖) (hhi : ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    Real.sqrt (Nat.log 2 (Fintype.card ι)) ≤
      max (2 * Real.sqrt 2) (2 ^ (1 / p) * kahaneConst 2 p + 1) * (A * C * B : ℝ≥0) := by
  have hT := (h.of_norm_bounds T hlo hhi).betaCubeRandom_le
  cases upper
  · have hl := ENNReal.ofReal_le_coe.mp
      ((sqrt_log_div_le_betaCubeRandom_sup_lower ι hp).trans hT)
    exact ((div_le_iff₀ (by positivity)).mp hl).trans
      (by rw [mul_comm]; gcongr; exact le_max_right _ _)
  · have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    have hu := ENNReal.ofReal_le_coe.mp ((sqrt_log_le_betaCubeRandom_sup ι hp').trans hT)
    rw [Real.sqrt_div (by positivity), div_div] at hu
    exact ((div_le_iff₀ (by positivity)).mp hu).trans
      (by rw [mul_comm, mul_comm (Real.sqrt 2)]; gcongr; exact le_max_left _ _)

/-- Uniformly distorted copies of arbitrarily large finite real supremum spaces
force both dyadic randomized constants to be infinite for `1 ≤ p < ∞`, and the upper
constant also for `p = ∞`. Only the product of the comparison factors needs to be
bounded independently of the dimension. -/
theorem betaCubeRandom_eq_top_of_linfty_blocks {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : upper = false → p ≠ ∞) (D : ℝ≥0)
    (h : ∀ n : ℕ, ∃ N ≥ n, ∃ (T : (Fin N → ℝ) →+ E) (A B : ℝ≥0), A * B ≤ D ∧
      (∀ x, ‖x‖ ≤ A * ‖T x‖) ∧ ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    betaCubeRandom E upper p = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := betaCubeRandom_ne_top_iff.mp hfin
  have hb : (⨆ n : ℕ, betaCubeRandom (Fin n → ℝ) upper p) ≤
      ((D * C : ℝ≥0) : ℝ≥0∞) := by
    refine iSup_le fun n ↦ ?_
    obtain ⟨N, hn, T, A, B, hAB, hlo, hhi⟩ := h n
    obtain ⟨S⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
      (ι := Fin n) (ι' := Fin N) (by simpa using hn)
    refine (S.betaCubeRandom_le _ _).trans ((hC.of_norm_bounds T hlo hhi).mono ?_).betaCubeRandom_le
    rw [mul_right_comm]
    exact mul_le_mul_left hAB _
  apply ENNReal.not_top_le_coe (r := D * C)
  refine le_trans ?_ hb
  cases upper
  · specialize hptop rfl
    have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    simpa only [ENNReal.ofReal_toReal hptop] using (iSup_betaCubeRandom_sup_lower_eq_top hp').ge
  · exact (iSup_betaCubeRandom_sup_eq_top hp).ge

end TauCeti.UMD
