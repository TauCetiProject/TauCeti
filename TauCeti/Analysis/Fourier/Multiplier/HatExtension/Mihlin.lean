/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.HatExtension
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Mihlin bounds for tensor hat interpolation

The tensor hat interpolant of an operator-valued lattice symbol satisfies an isotropic
Mihlin bound whenever its weighted mixed inward differences have Rademacher bounds.
The Mihlin bound is at most `2 ^ n` times the sum of the lattice bounds in dimension `n`.
This connects discrete symbol estimates to the Euclidean multiplier class, retaining the
value at zero.

The interpolant is continuous everywhere. Its mixed derivatives are smooth off the
integer coordinate hyperplanes; only finitely many of these intersect each Whitney cube.
The Euclidean weighted derivative estimates imply the required supremum-norm estimates
along each dyadic orbit by phase contraction.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.7.11.
-/

public noncomputable section

open Set MeasureTheory
open scoped NNReal Pointwise

namespace TauCeti

open SymmetricHyperbolic.LatticeGrid

variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

-- Integer coordinate hyperplanes meeting the outer cube of the given scale.
private def hatMihlinCuts (k : ℤ) (_s : Fin n → Fin 4) (_i : Fin n) : Finset ℝ :=
  (Finset.Icc ⌊-(2 : ℝ) ^ (k + 1)⌋ ⌈(2 : ℝ) ^ (k + 1)⌉).image (Int.cast : ℤ → ℝ)

private theorem not_int_of_mem_mihlinRegularSet_hatMihlinCuts
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ mihlinRegularSet hatMihlinCuts) (i : Fin n) :
    ξ i ∉ range (Int.cast : ℤ → ℝ) := by
  rw [mem_mihlinRegularSet] at hξ
  obtain ⟨k, s, _hs, hint, hcut⟩ := hξ
  have hb := mem_dyadicFrequencyCube.mp
    (dyadicWhitneyCube_subset_frequencyCube k s (interior_subset hint)) i
  rintro ⟨m, hm⟩
  apply hcut i
  apply Finset.mem_image.mpr
  refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hm⟩
  · simpa only [← hm, Int.floor_intCast] using Int.floor_le_floor hb.1
  · simpa only [← hm, Int.ceil_intCast] using Int.ceil_le_ceil hb.2.le

private theorem isMihlinFamily_interp {p : ℝ} (hp : 1 ≤ p)
    (a : (Fin n → ℤ) → X →L[ℂ] Y) {K : Finset (Fin n) → ℝ≥0}
    (hderiv : ∀ α : List (Fin n), α.Nodup →
      RadBound p {T | ∃ ξ : EuclideanSpace ℝ (Fin n),
        (∀ i, ξ i ∉ range (Int.cast : ℤ → ℝ)) ∧
        T = ‖ξ‖ ^ α.length • coordinateDeriv α (interp 1 a) ξ} (K α.toFinset)) :
    IsMihlinFamily p hatMihlinCuts
      (fun A ↦ coordinateDeriv (A.sort (· ≤ ·)) (interp 1 a)) K := by
  let D (A : Finset (Fin n)) := coordinateDeriv (A.sort (· ≤ ·)) (interp 1 a)
  have hgrid {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ mihlinRegularSet hatMihlinCuts) :
      ∀ i, ξ i / 1 ∉ range (Int.cast : ℤ → ℝ) := by
    simpa only [div_one] using not_int_of_mem_mihlinRegularSet_hatMihlinCuts hξ
  refine ⟨fun A ξ hξ ↦ ?_, fun A i hi ξ hξ ↦ ?_, fun A ξ ↦ ?_⟩
  · exact (contDiffAt_coordinateDeriv_interp a _ (hgrid hξ)).continuousAt.continuousWithinAt
  · have hd := (contDiffAt_coordinateDeriv_interp a (A.sort (· ≤ ·)) (hgrid hξ)).differentiableAt
      (by simp)
    have heq : coordinateDeriv (i :: A.sort (· ≤ ·)) (interp 1 a) ξ = D (insert i A) ξ := by
      apply coordinateDeriv_interp_eq_of_toFinset_eq 1 a
        (by simpa using And.intro hi (Finset.sort_nodup A (· ≤ ·)))
        (Finset.sort_nodup (insert i A) (· ≤ ·))
        (by simp) (hgrid hξ)
    have hline := hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1)
    rw [← coordinateDeriv_cons, heq] at hline
    exact hline
  · have hglobal := (hderiv (A.sort (· ≤ ·)) (Finset.sort_nodup _ _)).closedBall_smul hp
    simp only [Finset.sort_toFinset, Finset.length_sort] at hglobal
    apply hglobal.mono ?_ le_rfl
    rintro _ ⟨k, hk, rfl⟩
    set η := (2 : ℝ) ^ k • ξ
    have hw : ‖WithLp.ofLp η‖ ^ A.card ≤ ‖η‖ ^ A.card :=
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_ofLp_le η) _
    have hwc : (↑(‖WithLp.ofLp η‖ ^ A.card) : ℂ) ∈
        Metric.closedBall 0 (‖η‖ ^ A.card) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg (WithLp.ofLp η)) _)] using hw
    rw [← smul_unitClosedBall_of_nonneg (pow_nonneg (norm_nonneg η) A.card),
      Set.mem_smul_set] at hwc
    obtain ⟨c, hc, hceq⟩ := hwc
    refine ⟨c, hc, _, ⟨η, not_int_of_mem_mihlinRegularSet_hatMihlinCuts hk, rfl⟩, ?_⟩
    dsimp only
    rw [smul_comm c, ← smul_assoc, hceq, Complex.coe_smul]

/-- Weighted mixed inward-difference bounds on a lattice symbol give its tensor hat
interpolant an isotropic Mihlin bound of at most `2 ^ n` times their sum. The lattice
weights use Euclidean length; the resulting Mihlin bound uses the supremum norm.
No completeness or UMD hypothesis is required for this symbol estimate. -/
theorem mihlinBound_interp {p : ℝ} (hp : 1 ≤ p)
    {a : (Fin n → ℤ) → X →L[ℂ] Y} {C : Finset (Fin n) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k : Fin n → ℤ ↦
      ‖(WithLp.toLp 2 fun i ↦ (k i : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ B.card •
        inwardDifference a B k) (C B)) :
    MihlinBound p (interp 1 a) (2 ^ n * ∑ B, C B) := by
  have hvalues : RadBound p (range a) (C ∅) := by simpa using ha ∅
  have hrange := hvalues.range_interp hp 1
  have hcontinuous := continuous_interp 1 a
  obtain ⟨K, hK, hderiv⟩ := exists_radBound_weighted_coordinateDeriv_interp hp ha
  refine ⟨isFourierSymbol_iff.mpr ⟨⟨C ∅, Filter.Eventually.of_forall fun ξ ↦
    hrange.norm_le (by linarith) (mem_range_self ξ)⟩,
    fun x ↦ (hcontinuous.clm_apply continuous_const).aestronglyMeasurable⟩,
    fun _ _ _ ↦ hcontinuous.continuousOn, hatMihlinCuts, _, K, ?_, hK,
    isMihlinFamily_interp hp a hderiv⟩
  simp

end TauCeti
