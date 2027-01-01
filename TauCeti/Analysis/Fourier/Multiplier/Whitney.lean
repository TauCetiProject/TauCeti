/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Partition
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Fourier.FinsetSum

/-!
# Reconstructing multipliers from Whitney cubes

A localized Mihlin estimate after duality controls a sum over finitely many dilates
of one Whitney cube. To recover the full multiplier one must sum over the shapes
and remove the finite scale restriction. The only loss here is the number of shapes,
`2 ^ d * (2 ^ d - 1)` in dimension `d`.

The pointwise reconstruction applies to any integrable frequency data. In particular
it applies to the multiplied datum before we know that its inverse transform is in
`Lᵖ`. No boundedness of the individual cube projections is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d X Y : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

omit [DecidableEq d] [Nonempty d] in
/-- The inverse transform restricted in frequency to a group of cubes at one scale
is the sum of the individual inverse transforms. Integrability on the union suffices. -/
theorem fourierInv_biUnion_dyadicWhitney {g : EuclideanSpace ℝ d → Y}
    (k : ℤ) (S : Finset (d → Fin 4))
    (hg : IntegrableOn g (WithLp.ofLp ⁻¹' ⋃ s ∈ S, dyadicCube k (dyadicWhitneyPosition s)))
    (x : EuclideanSpace ℝ d) :
    𝓕⁻ ((WithLp.ofLp ⁻¹' ⋃ s ∈ S, dyadicCube k (dyadicWhitneyPosition s)).indicator g) x =
      ∑ s ∈ S, 𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator g) x := by
  let Q (s : d → Fin 4) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)
  have hd : (S : Set (d → Fin 4)).PairwiseDisjoint Q := fun _ _ _ _ h ↦
    Disjoint.preimage _ (disjoint_dyadicCube.mpr (dyadicWhitneyPosition_injective.ne h))
  have hi (s) (hs : s ∈ S) : Integrable ((Q s).indicator g) := by
    apply (integrable_indicator_iff ((measurableSet_dyadicCube _ _).preimage
      (PiLp.continuous_ofLp 2 _).measurable)).2
    exact hg.mono_set (preimage_mono (subset_iUnion₂_of_subset s hs Subset.rfl))
  simp only [preimage_iUnion]
  rw [Real.fourierInv_indicator_biUnion S Q hd.aedisjoint hi, Finset.sum_apply]

/-- At every spatial point, summing over all scales and noncentral shapes recovers
the inverse Fourier integral. The half-open Whitney cubes assign each nonzero frequency
to exactly one summand. -/
theorem _root_.MeasureTheory.Integrable.hasSum_fourierInv_dyadicWhitney
    {b : EuclideanSpace ℝ d → Y} (hb : Integrable b) (x : EuclideanSpace ℝ d) :
    HasSum (fun k : ℤ ↦ ∑ s ∈ dyadicWhitneyShapes,
      𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator b) x)
      (𝓕⁻ b x) := by
  let Q (q : ℤ × ↥(dyadicWhitneyShapes (ι := d))) : Set (EuclideanSpace ℝ d) :=
    WithLp.ofLp ⁻¹' dyadicCube q.1 (dyadicWhitneyPosition q.2)
  have hm (q) : MeasurableSet (Q q) :=
    (measurableSet_dyadicCube _ _).preimage (PiLp.continuous_ofLp 2 _).measurable
  have hd : Pairwise (Disjoint on Q) := fun _ _ h ↦
    Disjoint.preimage _ (pairwise_disjoint_dyadicWhitney h)
  have hcov : ∀ᵐ ξ, ξ ∉ (⋃ q, Q q) → b ξ = 0 := by
    filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ d)] with ξ hξ
    obtain ⟨⟨k, s⟩, ⟨hs, hmem⟩, -⟩ :=
      existsUnique_mem_dyadicCube_whitneyPosition_nonzero ((WithLp.ofLp_eq_zero 2).not.mpr hξ)
    exact fun h ↦ (h (mem_iUnion.mpr ⟨(k, ⟨s, hs⟩), hmem⟩)).elim
  have h := hb.hasSum_fourierInv_indicator (fun q ↦ (hm q).nullMeasurableSet)
    (hd.mono fun _ _ hqr ↦ hqr.aedisjoint) hcov x
  refine h.prod_fiberwise fun k ↦ ?_
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype _

/-- Finite sums on each Whitney shape control the full inverse transform by the sum of
the shape bounds. The bounds may depend on the input, and may be infinite. -/
theorem _root_.MeasureTheory.Integrable.eLpNorm_fourierInv_le_of_dyadicWhitney_sums
    {b : EuclideanSpace ℝ d → Y} (hb : Integrable b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : (d → Fin 4) → ℝ≥0∞}
    (hC : ∀ s ∈ dyadicWhitneyShapes, ∀ K : Finset ℤ,
      eLpNorm (∑ k ∈ K,
        𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator b))
        p volume ≤ C s) :
    eLpNorm (𝓕⁻ b) p volume ≤ ∑ s ∈ dyadicWhitneyShapes, C s := by
  let F (k : ℤ) (s : d → Fin 4) :=
    𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator b)
  refine Lp.eLpNorm_le_of_ae_tendsto
    (f := fun K : Finset ℤ ↦ ∑ k ∈ K, ∑ s ∈ dyadicWhitneyShapes, F k s)
    (u := atTop) (.of_forall fun K ↦ ?_) (fun K ↦ ?_)
    hb.continuous_fourierInv.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  · rw [Finset.sum_comm]
    exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun s hs ↦ hC s hs K)
  · refine Finset.aestronglyMeasurable_sum _ fun k _ ↦
      Finset.aestronglyMeasurable_sum _ fun s _ ↦ ?_
    exact (hb.indicator ((measurableSet_dyadicCube k (dyadicWhitneyPosition s)).preimage
      (PiLp.continuous_ofLp 2 _).measurable)).continuous_fourierInv.aestronglyMeasurable
  · simp only [Finset.sum_apply]
    exact hb.hasSum_fourierInv_dyadicWhitney x

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [CompleteSpace Y]

/-- A common multiplier estimate for finite sums of dilates of each Whitney shape
gives a full multiplier estimate with the common bound multiplied by the number of
shapes. On the line this gives twice the common bound. -/
theorem IsFourierSymbol.fourierMultiplierBound_of_dyadicWhitney_sums
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} (hm : IsFourierSymbol volume m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ s ∈ dyadicWhitneyShapes, ∀ (K : Finset ℤ) (a : EuclideanSpace ℝ d → X),
      Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (∑ k ∈ K, 𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)).indicator
        (fun ξ ↦ m ξ (a ξ)))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume) :
    FourierMultiplierBound p m
      ((2 ^ Fintype.card d * (2 ^ Fintype.card d - 1) : ℕ) * C) := by
  refine FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le hp).ne' hm fun a ha hap ↦ ?_
  have h := (hm.integrable_apply ha).eLpNorm_fourierInv_le_of_dyadicWhitney_sums hp
    (C := fun _ ↦ C * eLpNorm (𝓕⁻ a) p volume) (fun s hs K ↦ hC s hs K a ha hap)
  simpa only [Finset.sum_const, nsmul_eq_mul, card_dyadicWhitneyShapes,
    ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc] using h

/-- The number of Whitney shapes in dimension `n`, multiplied by the cost of two
comparisons between real signs and complex phases, is at most `8 ^ n`. -/
theorem _root_.Nat.dyadicWhitneyShapeCount_mul_pi_div_two_sq_le (n : ℕ) :
    (↑(2 ^ n * (2 ^ n - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2) ^ 2 ≤ 8 ^ n := by
  have hπ : ENNReal.ofReal (Real.pi / 2) ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal Real.pi_div_two_le_two
  have h : 4 * (2 ^ n - 1 : ℕ) ≤ (2 ^ n) ^ 2 := by
    simpa only [mul_one, Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))] using
      four_mul_le_sq_add (2 ^ n - 1 : ℕ) 1
  have hc : (2 ^ n * (2 ^ n - 1) : ℕ) * 2 ^ 2 ≤ 8 ^ n := by
    calc
      _ = 2 ^ n * (4 * (2 ^ n - 1)) := by ring
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 := Nat.mul_le_mul_left _ h
      _ = 8 ^ n := by
        rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
        norm_num
  exact (mul_le_mul_right (pow_le_pow_left₀ (by positivity) hπ 2) _).trans (by exact_mod_cast hc)

end TauCeti
