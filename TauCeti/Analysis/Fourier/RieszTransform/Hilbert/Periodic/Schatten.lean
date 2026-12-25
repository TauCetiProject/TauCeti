/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Transference
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Cotlar
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Holder
import TauCeti.Data.ENNReal.Holder

/-!
# Cotlar's bound for the Hilbert transform on Schatten classes

For complex Hilbert spaces `E`, `F` and `n ≥ 1`, the line Hilbert transform is bounded on
`L^{2ⁿ}(ℝ; S_{2ⁿ}(E, F))`, with the time exponent equal to the Schatten exponent, by
`cot (π / 2ⁿ⁺¹)` (`TauCeti.SchattenClass.fourierMultiplierBound_hilbert_two_pow`,
`TauCeti.SchattenClass.fourierMultiplierNorm_hilbert_two_pow_le`). This is the dyadic case of the
Schatten-class Hilbert estimate behind operator-Lipschitz bounds in Schatten classes; for the
scalar transform, `cot (π / 2p)` is Pichorides' optimal constant for `p ≥ 2`.

The proof is Cotlar's doubling recursion
(`ContinuousLinearMap.eLpNorm_periodicHilbertSum_two_mul_le_cot_mul`) for the pairing
`(A, B) ↦ A† B` from `S_{2p}(E, F)` to `S_p(E, E)`
(`TauCeti.SchattenClass.adjointCompL`): Hölder's inequality `‖A† B‖_p ≤ ‖A‖_{2p} ‖B‖_{2p}` and
the Gram bound `‖A‖_{2p}² ≤ ‖A† A‖_p` are its two hypotheses. A bound `cot θ` for mean-zero
`S_p(E, E)`-valued trigonometric polynomials in `Lᵖ` thus gives `cot (θ / 2)` for mean-zero
`S_{2p}(E, F)`-valued ones in `L²ᵖ`
(`TauCeti.SchattenClass.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul`). The recursion starts at
`p = 2`: through the column isometry `S₂(E, F) ≃ ℓ²(ι, F)` of a Hilbert basis of `E`
(`HilbertBasis.schattenColumnEquiv`), the periodic Hilbert transform is an `L²` isometry on
mean-zero `S₂(E, F)`-valued polynomials, as on those with values in any inner product space
(`TauCeti.SchattenClass.eLpNorm_periodicHilbertSum_two_eq`). Transference from the circle to the
line, which holds with the same constant for mean-zero polynomials, gives the line bound.

## References

* M. Cotlar, *A unified theory of Hilbert transforms and ergodic theorems*,
  Rev. Mat. Cuyana 1 (1955), 105–167.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.4.
* S. K. Pichorides, *On the best values of the constants in the theorems of M. Riesz,
  Zygmund and Kolmogorov*, Studia Math. 44 (1972), 165–179.
-/

public section

open MeasureTheory
open AddCircle (haarAddCircle)
open Finset (periodicHilbertSum periodicHilbertSum_def)
open scoped ENNReal NNReal

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The `L²` isometry on `S₂`.** On mean-zero trigonometric polynomials with values in the
Hilbert–Schmidt class `S₂(E, F)`, the periodic Hilbert transform is an `L²` isometry. -/
theorem SchattenClass.eLpNorm_periodicHilbertSum_two_eq {s : Finset ℤ}
    {c : ℤ → SchattenClass ℂ 2 E F} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) 2 haarAddCircle =
      eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) 2 haarAddCircle := by
  -- Transport to the inner product space `ℓ²(ι, F)` of columns in a Hilbert basis of `E`.
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ E
  let J := b.schattenColumnEquiv (F := F)
  have hJ {g : AddCircle T → SchattenClass ℂ 2 E F} (hg : Continuous g) :
      eLpNorm g 2 haarAddCircle = eLpNorm (fun x ↦ J (g x)) 2 haarAddCircle :=
    eLpNorm_congr_norm_ae hg.aestronglyMeasurable (J.continuous.comp hg).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (J.norm_map (g x)).symm)
  have hH : (fun x ↦ J (periodicHilbertSum (T := T) s c x)) =
      periodicHilbertSum s fun n ↦ J (c n) :=
    funext fun x ↦ by simp [periodicHilbertSum_def]
  have hf : (fun x ↦ J (∑ n ∈ s, AddCircle.fourier n x • c n)) =
      fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • J (c n) :=
    funext fun x ↦ by simp
  rw [hJ (Finset.continuous_periodicHilbertSum s c), hJ (continuous_sum_fourier_smul s c), hH, hf]
  exact TauCeti.eLpNorm_periodicHilbertSum_two_eq (by simp [hc])

/-- One step of Cotlar's recursion on Schatten classes: a bound `cot θ` for mean-zero
`S_p(E, E)`-valued polynomials in `Lᵖ` gives the bound `cot (θ / 2)` for mean-zero
`S_{2p}(E, F)`-valued polynomials in `L²ᵖ`. -/
private theorem SchattenClass.eLpNorm_periodicHilbertSum_two_mul_le_cot_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ 2 * p)] {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    (hZ : ∀ (s : Finset ℤ) (c : ℤ → SchattenClass ℂ p E E), c 0 = 0 →
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        ENNReal.ofReal (Real.cot θ) *
          eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle)
    {s : Finset ℤ} {c : ℤ → SchattenClass ℂ (2 * p) E F} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 * p) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (θ / 2)) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 * p)
          haarAddCircle := by
  have : (2 * p).HolderTriple (2 * p) p := by
    simpa only [mul_comm 2 p, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] using
      ENNReal.HolderTriple.div_two (2 * p)
  exact (SchattenClass.adjointCompL ℂ (2 * p) (2 * p) p
    ).eLpNorm_periodicHilbertSum_two_mul_le_cot_mul SchattenClass.norm_adjointCompL_le
    SchattenClass.sq_norm_le_norm_adjointCompL_self Fact.out hθ₀ hθ hZ hc

/-- The start of the recursion: on `S₂`, the bound `cot (π / 4) = 1` holds in `L²`. The
exponent `q = 2¹` is a variable, so that the Schatten class can be stated at `2` itself. -/
private theorem SchattenClass.eLpNorm_periodicHilbertSum_two_pow_one_le {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q = 2 ^ 1) {s : Finset ℤ} {c : ℤ → SchattenClass ℂ q E F} (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) q haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (1 + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) q haarAddCircle := by
  obtain rfl : q = 2 := hq.trans (pow_one 2)
  have h4 : Real.cot (Real.pi / 2 ^ (1 + 1)) = 1 := by
    rw [← Real.tan_inv_eq_cot, show Real.pi / 2 ^ (1 + 1) = Real.pi / 4 by norm_num,
      Real.tan_pi_div_four, inv_one]
  simp [h4, SchattenClass.eLpNorm_periodicHilbertSum_two_eq hc]

/-- One step along the exponents `2ᵐ`: the bound `cot (π / 2ᵐ⁺¹)` on `S_{2ᵐ}(E, E)` in `L^{2ᵐ}`
gives the bound `cot (π / 2ᵐ⁺²)` on `S_{2ᵐ⁺¹}(E, F)` in `L^{2ᵐ⁺¹}`. The exponents are variables
`q = 2ᵐ` and `q = 2ᵐ⁺¹`, so that the Schatten class can be stated at `2 · 2ᵐ`. -/
private theorem SchattenClass.eLpNorm_periodicHilbertSum_two_pow_succ_le {m : ℕ}
    (hZ : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = 2 ^ m →
      ∀ (s : Finset ℤ) (c : ℤ → SchattenClass ℂ q E E), c 0 = 0 →
        eLpNorm (periodicHilbertSum (T := T) s c) q haarAddCircle ≤
          ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (m + 1))) *
            eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) q
              haarAddCircle) :
    ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = 2 ^ (m + 1) →
      ∀ (s : Finset ℤ) (c : ℤ → SchattenClass ℂ q E F), c 0 = 0 →
        eLpNorm (periodicHilbertSum (T := T) s c) q haarAddCircle ≤
          ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (m + 2))) *
            eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) q
              haarAddCircle := by
  rintro q _ hq s c hc
  obtain rfl : q = 2 * 2 ^ m := hq.trans (pow_succ' 2 m)
  have : Fact (1 ≤ (2 : ℝ≥0∞) ^ m) := ⟨one_le_pow₀ one_le_two⟩
  have h := SchattenClass.eLpNorm_periodicHilbertSum_two_mul_le_cot_mul (s := s) (by positivity)
    (by gcongr; exact le_self_pow₀ one_le_two (by omega)) (hZ _ rfl) hc
  rwa [div_div, ← pow_succ] at h

/-- Cotlar's dyadic bound on `S_{2ⁿ}(E, E)`, by induction along the exponents `2ⁿ`. -/
private theorem SchattenClass.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul_self {n : ℕ}
    (hn : 1 ≤ n) :
    ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = 2 ^ n →
      ∀ (s : Finset ℤ) (c : ℤ → SchattenClass ℂ q E E), c 0 = 0 →
        eLpNorm (periodicHilbertSum (T := T) s c) q haarAddCircle ≤
          ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
            eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) q
              haarAddCircle := by
  induction n, hn using Nat.le_induction with
  | base =>
    rintro q _ hq s c hc
    exact SchattenClass.eLpNorm_periodicHilbertSum_two_pow_one_le hq hc
  | succ m _ ih => exact SchattenClass.eLpNorm_periodicHilbertSum_two_pow_succ_le ih

/-- **Cotlar's dyadic bound on Schatten classes.** For `n ≥ 1`, the periodic Hilbert transform
of a mean-zero trigonometric polynomial with values in the Schatten class `S_{2ⁿ}(E, F)` satisfies
`‖H f‖_{2ⁿ} ≤ cot (π / 2ⁿ⁺¹) ‖f‖_{2ⁿ}`, with the time exponent equal to the Schatten exponent. -/
theorem SchattenClass.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul {n : ℕ} (hn : 1 ≤ n)
    [Fact (1 ≤ (2 : ℝ≥0∞) ^ n)] {s : Finset ℤ} {c : ℤ → SchattenClass ℂ ((2 : ℝ≥0∞) ^ n) E F}
    (hc : c 0 = 0) :
    eLpNorm (periodicHilbertSum (T := T) s c) (2 ^ n) haarAddCircle ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) *
        eLpNorm (fun x : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n x • c n) (2 ^ n)
          haarAddCircle := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne m 0 with rfl | hm
  · exact SchattenClass.eLpNorm_periodicHilbertSum_two_pow_one_le rfl hc
  -- Reach `S_{2ᵐ⁺¹}(E, F)` in one step from the bound on `S_{2ᵐ}(E, E)`.
  exact SchattenClass.eLpNorm_periodicHilbertSum_two_pow_succ_le
    (SchattenClass.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul_self
      (Nat.one_le_iff_ne_zero.2 hm)) _ rfl s c hc

/-- **Cotlar's bound for the line Hilbert transform on Schatten classes.** For `n ≥ 1`, the line
Hilbert transform is bounded on `L^{2ⁿ}(ℝ; S_{2ⁿ}(E, F))` by `cot (π / 2ⁿ⁺¹)`. -/
theorem SchattenClass.fourierMultiplierBound_hilbert_two_pow {n : ℕ} (hn : 1 ≤ n)
    [Fact (1 ≤ (2 : ℝ≥0∞) ^ n)] :
    FourierMultiplierBound ((2 : ℝ≥0∞) ^ n)
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (SchattenClass ℂ ((2 : ℝ≥0∞) ^ n) E F))
      (Real.cot (Real.pi / 2 ^ (n + 1))).toNNReal := by
  rw [fourierMultiplierBound_hilbert_iff_mean_zero_periodicHilbertSum
    (ENNReal.one_lt_two.trans_le (le_self_pow₀ one_le_two (by omega)))
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  intro s hs c
  -- Replace the coefficient at the excluded frequency `0` by zero.
  have hcoeff : ∀ k ∈ s, Function.update c 0 0 k = c k := fun k hk ↦
    Function.update_of_ne (ne_of_mem_of_not_mem hk hs) _ _
  have hH : periodicHilbertSum (T := 1) s (Function.update c 0 0) = periodicHilbertSum s c := by
    simp only [periodicHilbertSum_def]
    exact funext fun x ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  have hf : (fun x : AddCircle (1 : ℝ) ↦
      ∑ k ∈ s, AddCircle.fourier k x • Function.update c 0 0 k) =
      fun x ↦ ∑ k ∈ s, AddCircle.fourier k x • c k :=
    funext fun x ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  have h := SchattenClass.eLpNorm_periodicHilbertSum_two_pow_le_cot_mul (T := 1) (s := s) hn
    (c := Function.update c 0 0) (by simp)
  rw [hH, hf] at h
  rwa [ENNReal.ofNNReal_toNNReal]

/-- The norm of the line Hilbert transform on `L^{2ⁿ}(ℝ; S_{2ⁿ}(E, F))`, `n ≥ 1`, is at most
`cot (π / 2ⁿ⁺¹)`. -/
theorem SchattenClass.fourierMultiplierNorm_hilbert_two_pow_le {n : ℕ} (hn : 1 ≤ n)
    [Fact (1 ≤ (2 : ℝ≥0∞) ^ n)] :
    fourierMultiplierNorm ((2 : ℝ≥0∞) ^ n)
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (SchattenClass ℂ ((2 : ℝ≥0∞) ^ n) E F)) ≤
      ENNReal.ofReal (Real.cot (Real.pi / 2 ^ (n + 1))) := by
  rw [← ENNReal.ofNNReal_toNNReal]
  exact (SchattenClass.fourierMultiplierBound_hilbert_two_pow hn).norm_le

end TauCeti
