/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.HatExtension.Mihlin
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
public import TauCeti.Analysis.Fourier.Multiplier.Periodic.DyadicBlock
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Periodic Mihlin multiplier estimates

For complex UMD spaces, Rademacher bounds on the mixed inward differences of a
lattice symbol control its full torus multiplier norm. The order-zero test includes
the origin. The dimension factor is `81 * 2^d * (2^d - 1) * 2^d`, where the last
factor comes from tensor hat interpolation.

On the circle the two tests are the values and the weighted first differences.
They give the numerical factor 324. For coefficients constant on signed dyadic
blocks, the value test alone suffices and the factor is 162. Here one restricts
the step symbol by moving the finitely many occupied frequencies off the jumps,
as in `TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_dyadicBlock_le`.

The constants are finite, so each norm bound is also an estimate for trigonometric
polynomials, including the constant mode: on the torus
(`TauCeti.eLpNorm_sum_mFourier_smul_le_of_radBound_inwardDifference`) and, for the two
one-dimensional tests, on the circle of any positive period with Haar probability measure
(`TauCeti.eLpNorm_sum_fourier_smul_le_of_radBound_bwdDiff` and
`TauCeti.eLpNorm_sum_fourier_smul_dyadicBlock_le`). On the circle,
`TauCeti.exists_periodicMultiplier_extension` extends such estimates to a unique bounded
operator on Bochner `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 5.7.9, 5.7.10(1), 5.7.11 and 5.7.12.
-/

public section

open MeasureTheory Set
open AddCircle (haarAddCircle)
open _root_.UnitAddTorus
open scoped ENNReal NNReal

namespace TauCeti

open SymmetricHyperbolic.LatticeGrid

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {p : ℝ}

/-- The fibre constants in the periodic Mihlin bounds are finite for UMD spaces. -/
private theorem min_hilbert_ne_top_and_beta_ne_top (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞) :
    min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) ≠ ∞ ∧
      UMD.beta ℂ X (.ofReal p) ≠ ∞ ∧ UMD.beta ℂ Y (.ofReal p) ≠ ∞ := by
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨hβX, -, hHX, -⟩ :=
    cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp1 ENNReal.ofReal_ne_top hX
  obtain ⟨hβY, -⟩ :=
    cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top hp1 ENNReal.ofReal_ne_top hY
  exact ⟨((min_le_left _ _).trans_lt hHX.lt_top).ne, hβX, hβY⟩

/-- **Periodic Mihlin theorem.** Each mixed inward difference is weighted by the
Euclidean length of the frequency to the order of the difference. The bound uses
the sum of the Rademacher bounds, the smaller line Hilbert norm to the power of
the dimension and the complex UMD constants of the two spaces. -/
theorem periodicMultiplierNorm_le_of_inwardDifference {d : ℕ} [NeZero d] (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : (Fin d → ℤ) → X →L[ℂ] Y} {C : Finset (Fin d) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k ↦ ‖latticePoint k‖ ^ B.card •
      inwardDifference a B k) (C B)) :
    periodicMultiplierNorm (.ofReal p) a ≤
      (2 ^ d * (2 ^ d - 1) : ℕ) * (81 * ((2 ^ d * ∑ B, C B : ℝ≥0) : ℝ≥0∞) *
        (min (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))) ^ d *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p)) := by
  have hpoint (k : Fin d → ℤ) :
      latticePoint k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := by ext i; simp
  simp only [hpoint] at ha
  have hm := mihlinBound_interp (a := a) (C := C) hp.le ha
  have he (k : Fin d → ℤ) : interp 1 a (latticePoint k) = a k := by
    simpa only [one_mul, hpoint] using interp_toLp_mul one_ne_zero a k
  have hr := periodicMultiplierNorm_le_fourierMultiplierNorm (m := interp 1 a)
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top
    (fun k x ↦ ContinuousAt.tendsto_setAverage_ball_norm_sub
      ((continuous_interp 1 a).clm_apply continuous_const).continuousAt volume)
  simp only [he] at hr
  simpa only [Fintype.card_fin] using hr.trans (hm.fourierMultiplierNorm_le hp hX hY)

/-- **Periodic Mihlin theorem for trigonometric polynomials.** The bound of
`TauCeti.periodicMultiplierNorm_le_of_inwardDifference` holds for every trigonometric
polynomial on the torus, including the constant mode. -/
theorem eLpNorm_sum_mFourier_smul_le_of_radBound_inwardDifference {d : ℕ} [NeZero d]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : (Fin d → ℤ) → X →L[ℂ] Y} {C : Finset (Fin d) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k ↦ ‖latticePoint k‖ ^ B.card •
      inwardDifference a B k) (C B))
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) (.ofReal p) volume ≤
      (2 ^ d * (2 ^ d - 1) : ℕ) * (81 * ((2 ^ d * ∑ B, C B : ℝ≥0) : ℝ≥0∞) *
        (min (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))) ^ d *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p)) *
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) (.ofReal p) volume := by
  obtain ⟨hH, hβX, hβY⟩ := min_hilbert_ne_top_and_beta_ne_top hp hX hY
  exact eLpNorm_sum_mFourier_smul_le_of_periodicMultiplierNorm_le (by finiteness)
    (periodicMultiplierNorm_le_of_inwardDifference hp hX hY ha) s c

/-- **Circle Mihlin theorem.** The two Rademacher tests use all values and the
first differences towards zero, weighted by the absolute frequency. The weighted
difference vanishes at zero, while the differences at `±1` compare `a (±1)` with
`a 0`. The value test bounds `a 0` directly. -/
theorem periodicMultiplierNorm_le_of_bwdDiff (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : ℤ → X →L[ℂ] Y} {A B : ℝ≥0} (ha : RadBound p (range a) A)
    (hb : RadBound p (range fun k : ℤ ↦ |(k : ℝ)| • bwdDiff k.sign a k) B) :
    periodicMultiplierNorm (.ofReal p) (fun k : Fin 1 → ℤ ↦ a (k 0)) ≤
      324 * ((A + B : ℝ≥0) : ℝ≥0∞) * min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) := by
  let C (s : Finset (Fin 1)) := if s = ∅ then A else B
  have hsum : ∑ s, C s = A + B := by simpa [C] using Fin.sum_univ_finset_one C
  refine (periodicMultiplierNorm_le_of_inwardDifference (C := C) hp hX hY ?_).trans_eq ?_
  · intro s
    obtain rfl | rfl : s = ∅ ∨ s = {0} := by decide +revert
    · simp only [Finset.card_empty, pow_zero, one_smul, inwardDifference_empty]
      exact ha.mono (Set.range_comp_subset_range (fun k : Fin 1 → ℤ ↦ k 0) a) (by simp [C])
    · refine hb.mono ?_ (by simp [C])
      rintro _ ⟨k, rfl⟩
      refine ⟨k 0, ?_⟩
      dsimp only
      rw [← PiLp.norm_apply_eq_norm (by simp) (latticePoint k) 0]
      simp [inwardDifference_singleton, Real.norm_eq_abs]
  · rw [hsum]
    norm_num
    ring

/-- **Circle Mihlin theorem for trigonometric polynomials.** The bound of
`TauCeti.periodicMultiplierNorm_le_of_bwdDiff` holds for every trigonometric polynomial,
including the constant mode, on a circle of any positive period. -/
theorem eLpNorm_sum_fourier_smul_le_of_radBound_bwdDiff {P : ℝ} [Fact (0 < P)]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : ℤ → X →L[ℂ] Y} {A B : ℝ≥0} (ha : RadBound p (range a) A)
    (hb : RadBound p (range fun k : ℤ ↦ |(k : ℝ)| • bwdDiff k.sign a k) B)
    (s : Finset ℤ) (c : ℤ → X) :
    eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t •
        a k (c k)) (.ofReal p) haarAddCircle ≤
      324 * ((A + B : ℝ≥0) : ℝ≥0∞) * min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) *
      eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) (.ofReal p)
        haarAddCircle := by
  obtain ⟨hH, hβX, hβY⟩ := min_hilbert_ne_top_and_beta_ne_top hp hX hY
  exact UnitAddTorus.eLpNorm_sum_fourier_smul_le_of_unique
    (m := fun k ↦ a k)
    (eLpNorm_sum_mFourier_smul_le_of_periodicMultiplierNorm_le (by finiteness)
      (periodicMultiplierNorm_le_of_bwdDiff hp hX hY ha hb)) s c

/-- Operator coefficients indexed by signed dyadic blocks give a circle multiplier
with a bound depending only on their Rademacher bound and the fibre constants.
The block of index zero acts on the mean. -/
theorem periodicMultiplierNorm_dyadicBlock_le (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {T : ℤ → X →L[ℂ] Y} {B : ℝ≥0} (hT : RadBound p (range T) B) :
    periodicMultiplierNorm (.ofReal p) (fun k : Fin 1 → ℤ ↦
      T ((k 0).sign * (Nat.log 2 (k 0).natAbs + 1))) ≤
      162 * (B : ℝ≥0∞) * min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) := by
  have hm := mihlinBound_dyadicBlockSymbol (zero_lt_one.trans hp) T hT
  refine le_trans (b := fourierMultiplierNorm (.ofReal p) (dyadicBlockSymbol T)) ?_ ?_
  · exact le_fourierMultiplierNorm_iff.mpr fun _ h ↦ periodicMultiplierNorm_le_iff.mpr
      (h.eLpNorm_sum_mFourier_smul_dyadicBlock_le (ENNReal.one_le_ofReal.mpr hp.le)
        ENNReal.ofReal_ne_top)
  · refine (hm.fourierMultiplierNorm_le hp hX hY).trans_eq ?_
    norm_num
    ring

/-- **Signed dyadic block multipliers on the circle.** Coefficients `T j` with Rademacher
bound `B` act by `T 0` on the constant mode and by `T (± (n + 1))` on the frequencies
`2 ^ n ≤ ± k < 2 ^ (n + 1)`. The bound of `TauCeti.periodicMultiplierNorm_dyadicBlock_le`
holds for every trigonometric polynomial on a circle of any positive period. -/
theorem eLpNorm_sum_fourier_smul_dyadicBlock_le {P : ℝ} [Fact (0 < P)]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {T : ℤ → X →L[ℂ] Y} {B : ℝ≥0} (hT : RadBound p (range T) B)
    (s : Finset ℤ) (c : ℤ → X) :
    eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t •
        T (k.sign * (Nat.log 2 k.natAbs + 1)) (c k)) (.ofReal p) haarAddCircle ≤
      162 * (B : ℝ≥0∞) * min
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm (.ofReal p)
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) *
      eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) (.ofReal p)
        haarAddCircle := by
  obtain ⟨hH, hβX, hβY⟩ := min_hilbert_ne_top_and_beta_ne_top hp hX hY
  exact UnitAddTorus.eLpNorm_sum_fourier_smul_le_of_unique
    (m := fun k ↦ T (k.sign * (Nat.log 2 k.natAbs + 1)))
    (eLpNorm_sum_mFourier_smul_le_of_periodicMultiplierNorm_le (by finiteness)
      (periodicMultiplierNorm_dyadicBlock_le hp hX hY hT)) s c

end TauCeti
