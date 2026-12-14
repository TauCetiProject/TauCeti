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
infinity. In particular these constants are unbounded with the dimension. This obstruction
is useful when finite supremum-norm blocks are embedded into a space with a purported
uniform upper randomized bound.

The binary witness from `TauCeti.Probability.Martingale.PaleyWalsh.SupNorm` has terminal norm
at most two. Its independent randomization has a scalar random walk on the diagonal, whose
mean absolute value is at least `√(n / 2)`. Padding with zero coordinates passes from binary
leaf counts to arbitrary finite dimensions. For the lower randomized constant, use the
alternating witness with terminal norm at least the depth. Its randomized norm grows at most
as the square root of the depth: Lévy's inequality controls the scalar partial sums and
Kahane's inequality compares their moments. Thus the lower constants also have square-root
logarithmic growth at every finite exponent at least one. No identification of individual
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
  have hsum : paleyWalshProcess (finiteWordBits n) 0 (paleyWalshSupAmplitudes n) n =
      (fun ω ↦ ∑ i : Fin n,
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i ω) := by
    funext ω
    simpa only [one_smul, Finset.sum_apply] using congrFun
      (paleyWalshProcess_zero_smul_eq_sum (finiteWordBits n)
        (paleyWalshSupAmplitudes n) (fun _ ↦ (1 : ℝ)) n) ω
  have hd := eLpNorm_paleyWalshProcess_sup_le n (uniformOn Set.univ) p
  rw [hsum] at hd
  have hR : ENNReal.ofReal (Real.sqrt (n / 2)) ≤ (C : ℝ≥0∞) * 2 :=
    (sqrt_le_rademacherELpNorm_paleyWalshSupAmplitudes n (uniformOn Set.univ) hp).trans
      (ht.trans (mul_le_mul_right hd _))
  have hreal : Real.sqrt (n / 2) ≤ (C : ℝ) * 2 := by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hR)
  linarith

/-- The upper dyadic randomized constant on a finite real supremum-norm space grows at least
as the square root of the binary logarithm of its dimension. The empty space gives zero. -/
theorem sqrt_log_le_betaCubeRandom_sup (ι : Type*) [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.sqrt (Nat.log 2 (Fintype.card ι) / 2) / 2) ≤
      betaCubeRandom (ι → ℝ) true p := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let n := Nat.log 2 (Fintype.card ι)
  have hcard : Fintype.card (Fin n → Bool) ≤ Fintype.card ι := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Nat.pow_log_le_self 2 (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  let e : (Fin n → Bool) ↪ ι := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let T : ((Fin n → Bool) → ℝ) →ₗᵢ[ℝ] (ι → ℝ) :=
    (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : ι ↦ ℝ)).toLinearIsometry.comp
      ((LinearIsometry.piLpExtendByZero ∞ ℝ ℝ e).comp
        (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : Fin n → Bool ↦ ℝ)).symm.toLinearIsometry)
  refine (le_betaCubeRandom_iff.mpr ?_).trans (T.betaCubeRandom_le true p)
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
  have heq : (fun ω ↦ ∑ i : Fin n, paleyWalshIncrement (finiteWordBits n)
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) i ω) =
      paleyWalshProcess (finiteWordBits n) 0
        (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n := by
    funext ω
    simpa only [one_smul, Finset.sum_apply] using congrFun
      (paleyWalshProcess_zero_smul_eq_sum (finiteWordBits n)
        (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) (fun _ ↦ (1 : ℝ)) n).symm ω
  have hinc (i : Fin n) : paleyWalshIncrement (finiteWordBits n)
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) i =
      (-1 : ℤˣ) ^ (i : ℕ) •
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i := by
    ext ω t
    rw [paleyWalshIncrement_smul]
    simp [Pi.smul_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq] at ht
  simp_rw [hinc] at ht
  have hR : rademacherELpNorm (fun i : Fin n ↦ (-1 : ℤˣ) ^ (i : ℕ) •
      paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i)
      (.ofReal p) (uniformOn Set.univ) =
      rademacherELpNorm (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i)
        (.ofReal p) (uniformOn Set.univ) := by
    simpa only [Pi.smul_def] using rademacherELpNorm_units_smul
      (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i)
      (.ofReal p) (uniformOn Set.univ) (fun i ↦ (-1 : ℤˣ) ^ (i : ℕ))
  rw [hR] at ht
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

/-- The lower dyadic randomized constant of a finite real supremum-norm space has
square-root logarithmic growth at every finite exponent at least one. -/
theorem sqrt_log_div_le_betaCubeRandom_sup_lower (ι : Type*) [Fintype ι]
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.sqrt (Nat.log 2 (Fintype.card ι)) /
      (2 ^ (1 / p) * kahaneConst 2 p + 1)) ≤ betaCubeRandom (ι → ℝ) false (.ofReal p) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let n := Nat.log 2 (Fintype.card ι)
  have hcard : Fintype.card (Fin n → Bool) ≤ Fintype.card ι := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Nat.pow_log_le_self 2 (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  let e : (Fin n → Bool) ↪ ι := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let T : ((Fin n → Bool) → ℝ) →ₗᵢ[ℝ] (ι → ℝ) :=
    (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : ι ↦ ℝ)).toLinearIsometry.comp
      ((LinearIsometry.piLpExtendByZero ∞ ℝ ℝ e).comp
        (PiLp.equivₗᵢ (𝕜 := ℝ) (fun _ : Fin n → Bool ↦ ℝ)).symm.toLinearIsometry)
  refine (le_betaCubeRandom_iff.mpr ?_).trans (T.betaCubeRandom_le false (.ofReal p))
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

end TauCeti.UMD
