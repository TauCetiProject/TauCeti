/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Null images of sets with a small oscillation modulus

Let `E` and `F` be finite-dimensional real normed spaces of dimensions `m` and `d ≥ 1`. A
subset `A` of `E` has null image under a map `f : E → F` if `f` has a uniform little-o modulus of
order `r` on `A`, that is `‖f y - f x‖ = o(‖y - x‖ ^ r)` uniformly for `x, y ∈ A`, and `m ≤ r * d`.
The proof writes `A` as a countable union of bounded sets. On a bounded set, `f` is Hölder of
exponent `r` near each point, with any positive constant, so
`TauCeti.hausdorffMeasure_image_le_of_locally_holder_on` bounds the Hausdorff measure of the image,
and the Hölder constant can tend to zero. The Hausdorff measures `μH[m]` on `E` and `μH[d]` on `F`
are additive Haar measures, which is where the dimensions enter. Neither the set nor its image
needs to be measurable.

This is the measure estimate in the Morse--Sard theorem. The input statement is adapted from KLS
at commit `65810c73f9dd7945fc646ab484cb19d673f5291d`, `Analysis/Sard/QuadraticCover.lean`; the
proof uses Mathlib's Hausdorff-measure API instead of its coordinate grid count. See A. Norton,
*A critical set with nonnull image has large Hausdorff dimension*, Trans. Amer. Math. Soc. 296
(1986), Section 5, Lemma 1.
-/

public section

open Set MeasureTheory Filter Topology Module
open scoped MeasureTheory NNReal ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
  [MeasurableSpace F] [BorelSpace F]

/-- A subset of a finite-dimensional real normed space `E`, on which `f` has a uniform
little-o modulus of order `r`, has null image in a nontrivial finite-dimensional space `F` as soon
as `finrank ℝ E ≤ r * finrank ℝ F`. The set need not be measurable. -/
theorem addHaar_image_eq_zero_of_oscillation_pow (ν : Measure F) [ν.IsAddHaarMeasure]
    {r : ℕ} {A : Set E} {f : E → F}
    (hr : finrank ℝ E ≤ r * finrank ℝ F)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ < δ → ‖f y - f x‖ ≤ ε * ‖y - x‖ ^ r) :
    ν (f '' A) = 0 := by
  borelize E
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have : Subsingleton E := Module.finrank_zero_iff.mp (by simpa using hr)
    exact (Set.Subsingleton.image f (fun a _ b _ ↦ Subsingleton.elim a b)).measure_zero ν
  -- Cutting `A` with the balls of integer radius reduces to a bounded set.
  wlog hA : Bornology.IsBounded A generalizing A with hbdd
  · rw [← Metric.iUnion_inter_closedBall_nat A 0, image_iUnion, measure_iUnion_null_iff]
    exact fun n ↦ hbdd (fun ε hε ↦ (hosc ε hε).imp fun δ hδ ↦
      ⟨hδ.1, fun x hx y hy ↦ hδ.2 x hx.1 y hy.1⟩)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  apply Measure.absolutelyContinuous_isAddHaarMeasure ν (μH[finrank ℝ F] : Measure F)
  -- As `A` is bounded, its Hausdorff measure of dimension `r * d ≥ m` is finite.
  have hμ : μH[((r : ℝ≥0) : ℝ) * finrank ℝ F] A ≠ ∞ :=
    ((Measure.hausdorffMeasure_mono (d₁ := finrank ℝ E)
      (by simpa [← Nat.cast_mul] using hr) A).trans_lt hA.measure_lt_top).ne
  -- Near each point, the map `f` is Hölder on `A` with any given constant `ε`.
  have hhol (ε : ℝ≥0) (hε : 0 < ε) (x : E) :
      ∃ t ∈ 𝓝[A] x, HolderOnWith ε (r : ℝ≥0) f t := by
    obtain ⟨δ, hδ, hd⟩ := hosc ε hε
    refine ⟨A ∩ Metric.ball x (δ / 2),
      inter_mem_nhdsWithin A (Metric.ball_mem_nhds x (half_pos hδ)),
      fun y hy z hz ↦ ?_⟩
    have hyz : dist z y < δ := by
      linarith [dist_triangle_right z y x, Metric.mem_ball.1 hy.2, Metric.mem_ball.1 hz.2]
    have hreal : dist (f y) (f z) ≤ (ε : ℝ) * dist y z ^ r := by
      simpa [dist_eq_norm, norm_sub_rev] using
        hd y hy.1 z hz.1 (by simpa [dist_eq_norm] using hyz)
    simpa only [edist_dist, ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow dist_nonneg, NNReal.coe_natCast, ENNReal.rpow_natCast] using
      ENNReal.ofReal_le_ofReal hreal
  have key (ε : ℝ≥0) (hε : 0 < ε) : μH[finrank ℝ F] (f '' A) ≤
      (ε : ℝ≥0∞) ^ finrank ℝ F * μH[((r : ℝ≥0) : ℝ) * finrank ℝ F] A := by
    simpa only [ENNReal.rpow_natCast] using hausdorffMeasure_image_le_of_locally_holder_on
      (by exact_mod_cast hr0) (fun x _ ↦ hhol ε hε x) (Nat.cast_nonneg (finrank ℝ F))
  -- Letting the Hölder constant tend to zero gives nullity.
  have htend : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞) ^ finrank ℝ F *
      μH[((r : ℝ≥0) : ℝ) * finrank ℝ F] A) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞) ^ finrank ℝ F) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, zero_pow (Module.finrank_pos (R := ℝ) (M := F)).ne'] using
        ((ENNReal.continuous_pow (finrank ℝ F)).comp ENNReal.continuous_coe).tendsto (0 : ℝ≥0)
    simpa using (ENNReal.Tendsto.mul_const h0 (Or.inr hμ)).mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto htend (eventually_nhdsWithin_of_forall key)) bot_le

end TauCeti
