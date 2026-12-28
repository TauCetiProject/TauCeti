/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.MeasureTheory.Constructions.BorelSpace.ClosureRange
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Vector.Law
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Topology.Semicontinuity.CompactInfimum
import TauCeti.Topology.Separation.Hausdorff

/-!
# Points are polar for Brownian motion in dimension at least two

Let `W` be a Brownian motion in a real inner-product space of finite dimension `d ≥ 2`. For all
points `x` and `a`, including `a = x`, the path `x + W` almost surely does not visit `a` at any
positive time. In dimension one this is false, since every level is hit.

The proof is that of Mörters and Peres. The expected volume `m` of the path on `[0, 1]` is finite,
and by scaling the expected volume of the path on `[0, 3]` is at least `3 m`. So the unit pieces
on `[0, 1]` and `[2, 3]` overlap in volume zero almost surely. These pieces are independent up to
the increment on `[1, 2]`, whose law charges every set of positive volume. Hence almost every point
is avoided almost surely by the path on `[0, 1]`. Restarting at a time `s > 0`, where the law of
the position has a density, turns almost every point into every point.

To make the events measurable, the path on `[0, T]` is written as the closure of its values at a
dense sequence of times.

## Main results

* `TauCeti.Probability.IsBrownian.ae_forall_pos_add_ne`: points are polar for Brownian motion in an
  inner-product space of dimension at least two. If `x ≠ a`, this holds at all times, by
  `TauCeti.Probability.IsBrownian.ae_forall_add_ne`.
* `TauCeti.Probability.IsBrownianVector.ae_forall_pos_add_ne`: the same for a family of at least two
  independent real Brownian motions.
* `TauCeti.Probability.IsBrownian.ae_volume_range_eq_zero`: in dimension at least two the range of a
  Brownian path almost surely has volume zero.
* `TauCeti.Probability.IsBrownianVector.ae_volume_range_eq_zero`: the same for a finite family of at
  least two independent real Brownian motions.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 2.24 and
  Corollary 2.26.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Module
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W V : ℝ≥0 → Ω → E}

/-- In a Hausdorff space, the image of `[0, T]` under a continuous path is the closure of its values
at a dense sequence of times in `[0, T]`. -/
private theorem closure_range_denseSeq {X : Type*} [TopologicalSpace X] [T2Space X] {x : ℝ≥0 → X}
    (hx : Continuous x) (T : ℝ≥0) :
    closure (range fun n ↦ x (denseSeq (Iic T) n)) = x '' Iic T := by
  have : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (Icc_bot (a := T) ▸ isCompact_Icc)
  exact ((denseRange_denseSeq (Iic T)).closure_range_comp (hx.comp continuous_subtypeVal)).trans
    (image_eq_range x (Iic T)).symm

section Laws

/-- The pairs of a point `z` and a sequence with `y - z` in its closed range form a measurable
set. -/
private theorem measurableSet_setOf_sub_mem_closure_range (y : E) :
    MeasurableSet {p : E × (ℕ → E) | y - p.1 ∈ closure (range p.2)} :=
  MeasureTheory.measurableSet_mem_closure_range.preimage
    (f := fun p : E × (ℕ → E) ↦ (p.2, y - p.1)) (by fun_prop)

/-- For a random point `Z` independent of a random sequence `ξ`, the probability that `y - Z` lies
in the closed range of `ξ` is computed by averaging over `Z`. -/
private theorem measure_sub_mem_closure_range [IsFiniteMeasure P] {Z : Ω → E} {ξ : Ω → ℕ → E}
    (hZ : AEMeasurable Z P) (hξ : AEMeasurable ξ P) (h : IndepFun Z ξ P) (y : E) :
    P {ω | y - Z ω ∈ closure (range (ξ ω))} =
      ∫⁻ z, P.map ξ {x | y - z ∈ closure (range x)} ∂P.map Z := by
  have hS := measurableSet_setOf_sub_mem_closure_range y
  have := Measure.map_apply_of_aemeasurable (hZ.prodMk hξ) hS
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZ hξ).1 h, Measure.prod_apply hS] at this
  exact this.symm

/-- If `y - Z` avoids the closed range of an independent random sequence `ξ` almost surely for
one `y`, and the law of `Z` charges every set of positive volume, then almost every point is
avoided by `ξ` almost surely. -/
private theorem ae_measure_mem_closure_range_eq_zero [IsFiniteMeasure P] {Z : Ω → E}
    {ξ : Ω → ℕ → E} (hZ : AEMeasurable Z P) (hξ : AEMeasurable ξ P) (h : IndepFun Z ξ P)
    (hac : volume ≪ P.map Z) {y : E} (hy : P {ω | y - Z ω ∈ closure (range (ξ ω))} = 0) :
    ∀ᵐ x : E, P.map ξ {s | x ∈ closure (range s)} = 0 := by
  rw [measure_sub_mem_closure_range hZ hξ h] at hy
  replace hy := (lintegral_eq_zero_iff
    ((MeasureTheory.measurable_measure_mem_closure_range _).comp
      (measurable_const.sub measurable_id))).1 hy
  have := (quasiMeasurePreserving_sub_left (volume : Measure E) y).ae (hac.ae_le hy)
  simpa using this

end Laws

section Volume

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A path sampled at countably many times is an almost everywhere measurable random sequence. -/
private theorem aemeasurable_sample {ι : Type*} [Countable ι] (hW : IsPreBrownian W P)
    (u : ι → ℝ≥0) : AEMeasurable (fun ω i ↦ W (u i) ω) P :=
  aemeasurable_pi_iff.2 fun i ↦ hW.aemeasurable (u i)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Almost every path on `[0, T]` is the closure of its values at a dense sequence of times. -/
private theorem ae_closure_range_eq (hW : IsBrownian W P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, closure (range fun n ↦ W (denseSeq (Iic T) n) ω) = (W · ω) '' Iic T :=
  hW.ae_continuous.mono fun _ h ↦ closure_range_denseSeq h T

/-- The volume of the path on `[0, T]` is almost everywhere measurable. -/
private theorem aemeasurable_volume_image (hW : IsBrownian W P) (T : ℝ≥0) :
    AEMeasurable (fun ω ↦ volume ((W · ω) '' Iic T)) P :=
  ((MeasureTheory.measurable_measure_closure_range volume).comp_aemeasurable
    (aemeasurable_sample hW.toIsPreBrownian fun n ↦ (denseSeq (Iic T) n : ℝ≥0))).congr
      ((ae_closure_range_eq hW T).mono fun ω h ↦ by simp only [Function.comp_apply, h])

/-- The expected volume of the path on `[0, T]` is the integral over `y` of the probability that `y`
lies in the closed range of the sampled path. -/
private theorem lintegral_volume_image (hW : IsBrownian W P) (T : ℝ≥0) :
    ∫⁻ ω, volume ((W · ω) '' Iic T) ∂P =
      ∫⁻ y, P.map (fun ω n ↦ W (denseSeq (Iic T) n) ω) {x | y ∈ closure (range x)} ∂volume := by
  have := hW.isProbabilityMeasure
  have hm := aemeasurable_sample hW.toIsPreBrownian fun n ↦ (denseSeq (Iic T) n : ℝ≥0)
  rw [MeasureTheory.lintegral_measure_mem_closure_range,
    lintegral_map' (MeasureTheory.measurable_measure_closure_range volume).aemeasurable hm]
  exact lintegral_congr_ae ((ae_closure_range_eq hW T).mono fun ω h ↦ by simp only [h])

/-- The expected volume of the path on `[0, T]` is finite: the path lies in a ball whose radius is a
sum of running maxima of real Brownian motions. -/
private theorem lintegral_volume_image_lt_top (hW : IsBrownian W P) (T : ℝ≥0) :
    ∫⁻ ω, volume ((W · ω) '' Iic T) ∂P < ∞ := by
  have := hW.isProbabilityMeasure
  let b := stdOrthonormalBasis ℝ E
  let d := finrank ℝ E
  let M : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun B ω ↦ ⨆ s : Iic T, B s ω
  let R : Ω → ℝ := fun ω ↦ ∑ i, (M (fun t ω ↦ ⟪b i, W t ω⟫) ω + M (fun t ω ↦ -⟪b i, W t ω⟫) ω)
  have hB (i) : IsBrownianReal (fun t ω ↦ ⟪b i, W t ω⟫) P :=
    hW.isBrownianReal_inner_of_norm_eq_one (b.norm_eq_one i)
  have hd : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hR : MemLp R d P := memLp_finsetSum _ fun i _ ↦
    ((hB i).memLp_iSup_Iic T hd).add ((hB i).neg.memLp_iSup_Iic T hd)
  have hle : ∀ᵐ ω ∂P, volume ((W · ω) '' Iic T) ≤
      ENNReal.ofReal (‖R ω‖ ^ d) * volume (Metric.ball (0 : E) 1) := by
    filter_upwards [hW.ae_continuous, hW.toIsPreBrownian.eval_zero_ae_eq_zero] with ω hc h0
    have hbdd {f : ℝ≥0 → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) {s : ℝ≥0} (hs : s ≤ T) :
        f s ≤ ⨆ r : Iic T, f r ∧ 0 ≤ ⨆ r : Iic T, f r := by
      have : CompactSpace (Iic T) :=
        isCompact_iff_compactSpace.mp (Icc_bot (a := T) ▸ isCompact_Icc)
      have hle := (hf.comp (continuous_subtypeVal (p := (· ∈ Iic T)))).le_ciSup_of_compactSpace
      exact ⟨hle ⟨s, hs⟩, hf0 ▸ hle ⟨0, mem_Iic.2 bot_le⟩⟩
    rw [← Measure.addHaar_closedBall volume (0 : E) (norm_nonneg _)]
    refine measure_mono (image_subset_iff.2 fun s hs ↦ mem_closedBall_zero_iff.2 ?_)
    refine le_trans ?_ (le_abs_self _)
    calc ‖W s ω‖ ≤ ∑ i, |⟪b i, W s ω⟫| := b.norm_le_sum_norm_inner _
      _ ≤ R ω := Finset.sum_le_sum fun i _ ↦ by
        have h1 := hbdd (f := fun t ↦ ⟪b i, W t ω⟫) (by fun_prop) (by simp [h0]) hs
        have h2 := hbdd (f := fun t ↦ -⟪b i, W t ω⟫) (by fun_prop) (by simp [h0]) hs
        exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
  exact ENNReal.mul_lt_top hR.integrable_norm_pow'.lintegral_lt_top measure_ball_lt_top

/-- The expected volume of the path on `[0, T]` is the same for any two Brownian motions in `E` on
the same probability space. -/
private theorem lintegral_volume_image_eq (hW : IsBrownian W P) (hV : IsBrownian V P) (T : ℝ≥0) :
    ∫⁻ ω, volume ((W · ω) '' Iic T) ∂P = ∫⁻ ω, volume ((V · ω) '' Iic T) ∂P := by
  rw [lintegral_volume_image hW, lintegral_volume_image hV,
    hW.map_eq_map hV.toIsPreBrownian _ (aemeasurable_sample hW.toIsPreBrownian _)
      (aemeasurable_sample hV.toIsPreBrownian _)]

/-- By Brownian scaling, the expected volume of the path on `[0, 3]` is at least three times that
of the path on `[0, 1]`, in dimension at least two. -/
private theorem three_mul_lintegral_volume_image_le (hW : IsBrownian W P)
    (hd : 2 ≤ finrank ℝ E) :
    3 * ∫⁻ ω, volume ((W · ω) '' Iic 1) ∂P ≤ ∫⁻ ω, volume ((W · ω) '' Iic 3) ∂P := by
  have hV := hW.smul (c := 3) (by norm_num)
  rw [lintegral_volume_image_eq hW hV, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω ↦ ?_
  have h3 : (0 : ℝ) < √3 := by positivity
  have hi : (W · ω) '' Iic 3 = √3 • ((fun t ↦ (√((3 : ℝ≥0) : ℝ))⁻¹ • W (3 * t) ω) '' Iic 1) := by
    rw [← image_smul, image_image, ← mul_one 3, ← image_mul_left_Iic (by norm_num), image_image]
    simp [smul_inv_smul₀ h3.ne']
  rw [hi, Measure.addHaar_smul_of_nonneg _ h3.le]
  gcongr
  rw [← ENNReal.ofReal_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    _ ≤ √3 ^ finrank ℝ E := pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) hd

end Volume

section Polar

/-- Translating a path does not change the volume of its image. -/
private theorem volume_image_sub (x : ℝ≥0 → E) (c : E) (s : Set ℝ≥0) :
    volume ((fun t ↦ x t - c) '' s) = volume (x '' s) := by
  simp [sub_eq_add_neg, ← image_image (· + -c) x]

/-- **The overlap estimate.** For a continuous path `x`, the volume of the path on `[0, 3]` plus the
volume of the overlap of its pieces on `[0, 1]` and `[2, 3]` is at most the sum of the volumes of
its three unit pieces. The overlap is seen from `x 1`; the pieces on `[1, 2]` and `[2, 3]` are seen
from their starting points. -/
private theorem volume_image_add_volume_inter_le {x : ℝ≥0 → E} (hx : Continuous x) :
    volume (x '' Iic 3) + volume {y | y ∈ (fun t ↦ x t - x 1) '' Iic 1 ∧
        y - (x (1 + 1) - x 1) ∈
          (fun t ↦ x (1 + (1 + t)) - x 1 - (x (1 + 1) - x 1)) '' Iic 1} ≤
      volume (x '' Iic 1) + volume ((fun t ↦ x (1 + t) - x 1) '' Iic 1) +
        volume ((fun t ↦ x (1 + (1 + t)) - x 1 - (x (1 + 1) - x 1)) '' Iic 1) := by
  set A := (fun t ↦ x t - x 1) '' Iic 1
  set B := (fun t ↦ x (1 + t) - x 1) '' Iic 1
  set R := (fun t ↦ x (1 + (1 + t)) - x 1 - (x (1 + 1) - x 1)) '' Iic 1
  have hc : IsCompact (Iic (1 : ℝ≥0)) := Icc_bot (a := (1 : ℝ≥0)) ▸ isCompact_Icc
  have hsub (a : E) (D : Set E) : volume ((· - a) ⁻¹' D) = volume D := by
    simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-a) D
  have hRm : MeasurableSet R := (hc.image (by fun_prop)).measurableSet
  have hCm : MeasurableSet ((· - (x (1 + 1) - x 1)) ⁻¹' R) := hRm.preimage (by fun_prop)
  have h3 : x '' Iic 3 ⊆ (· - x 1) ⁻¹' (A ∪ (· - (x (1 + 1) - x 1)) ⁻¹' R ∪ B) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t 1 with h1 | h1
    · exact .inl (.inl ⟨t, h1, rfl⟩)
    obtain ⟨t, rfl⟩ := exists_add_of_le h1
    rcases le_total t 1 with h2 | h2
    · exact .inr ⟨t, h2, rfl⟩
    obtain ⟨t, rfl⟩ := exists_add_of_le h2
    refine .inl (.inr ⟨t, ?_, rfl⟩)
    have : 1 + 1 + t ≤ 1 + 1 + 1 := by
      rw [add_assoc]
      exact (mem_Iic.1 ht).trans_eq (by norm_num)
    exact le_of_add_le_add_left this
  have hA1 : volume A = volume (x '' Iic 1) := volume_image_sub x (x 1) _
  calc _ ≤ volume (A ∪ (· - (x (1 + 1) - x 1)) ⁻¹' R) + volume B +
        volume (A ∩ (· - (x (1 + 1) - x 1)) ⁻¹' R) := by
        refine add_le_add ((measure_mono h3).trans ?_) le_rfl
        rw [hsub]
        exact measure_union_le _ _
    _ = _ := by
      rw [add_right_comm, measure_union_add_inter _ hCm, hsub, hA1,
        add_right_comm]

/-- Let the random sequence `ζ` be independent of `(Z, ξ)`. If the closed ranges of `ζ` and `Z + ξ`
overlap in volume zero almost surely, then almost every point is avoided almost surely by one of
the two. -/
private theorem ae_measure_mul_measure_eq_zero [IsFiniteMeasure P] {Z : Ω → E} {ζ ξ : Ω → ℕ → E}
    (hZ : AEMeasurable Z P) (hζ : AEMeasurable ζ P) (hξ : AEMeasurable ξ P)
    (h : IndepFun ζ (fun ω ↦ (Z ω, ξ ω)) P)
    (h0 : ∫⁻ ω, volume {y | y ∈ closure (range (ζ ω)) ∧ y - Z ω ∈ closure (range (ξ ω))} ∂P = 0) :
    ∀ᵐ y : E, P.map ζ {x | y ∈ closure (range x)} *
      P {ω | y - Z ω ∈ closure (range (ξ ω))} = 0 := by
  have hS := MeasureTheory.measurableSet_mem_closure_range (ι := ℕ) (X := E)
  let S : Set (((ℕ → E) × E × (ℕ → E)) × E) :=
    {q | q.2 ∈ closure (range q.1.1) ∧ q.2 - q.1.2.1 ∈ closure (range q.1.2.2)}
  have hSm : MeasurableSet S :=
    (hS.preimage (f := fun q : ((ℕ → E) × E × (ℕ → E)) × E ↦ (q.1.1, q.2)) (by fun_prop)).inter
      (hS.preimage (f := fun q : ((ℕ → E) × E × (ℕ → E)) × E ↦ (q.1.2.2, q.2 - q.1.2.1))
        (by fun_prop))
  have hq : AEMeasurable (fun ω ↦ (ζ ω, Z ω, ξ ω)) P := hζ.prodMk (hZ.prodMk hξ)
  have h1 : ∫⁻ y, P.map (fun ω ↦ (ζ ω, Z ω, ξ ω)) ((fun q ↦ (q, y)) ⁻¹' S) = 0 := by
    rw [← Measure.prod_apply_symm hSm, Measure.prod_apply hSm,
      lintegral_map' (measurable_measure_prodMk_left hSm).aemeasurable hq]
    exact h0
  filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)).1 h1] with y hy
  have hA := MeasureTheory.measurableSet_setOf_mem_closure_range (ι := ℕ) y
  have hB := measurableSet_setOf_sub_mem_closure_range y
  rw [Pi.zero_apply, Measure.map_apply_of_aemeasurable hq (hSm.preimage (by fun_prop))] at hy
  rw [Measure.map_apply_of_aemeasurable hζ hA]
  exact (h.measure_inter_preimage_eq_mul _ _ hA hB).symm.trans hy

/-- In dimension at least two, the first and the third unit piece of a Brownian path almost surely
overlap in volume zero: by scaling, the three unit pieces together have the full expected volume. -/
private theorem lintegral_volume_overlap_eq_zero (hW : IsBrownian W P) (hd : 2 ≤ finrank ℝ E) :
    ∫⁻ ω, volume {y | y ∈ (fun t ↦ W t ω - W 1 ω) '' Iic 1 ∧ y - (W (1 + 1) ω - W 1 ω) ∈
      (fun t ↦ W (1 + (1 + t)) ω - W 1 ω - (W (1 + 1) ω - W 1 ω)) '' Iic 1} ∂P = 0 := by
  have hS := hW.shift 1
  have hR := hS.shift 1
  set O : Ω → Set E := fun ω ↦ {y | y ∈ (fun t ↦ W t ω - W 1 ω) '' Iic 1 ∧
    y - (W (1 + 1) ω - W 1 ω) ∈
      (fun t ↦ W (1 + (1 + t)) ω - W 1 ω - (W (1 + 1) ω - W 1 ω)) '' Iic 1}
  have hle : ∫⁻ ω, volume ((W · ω) '' Iic 3) ∂P + ∫⁻ ω, volume (O ω) ∂P ≤
      3 * ∫⁻ ω, volume ((W · ω) '' Iic 1) ∂P := by
    refine (le_lintegral_add _ _).trans ((lintegral_mono_ae (hW.ae_continuous.mono fun ω hc ↦
      volume_image_add_volume_inter_le hc)).trans_eq ?_)
    rw [lintegral_add_right' _ (aemeasurable_volume_image hR 1),
      lintegral_add_right' _ (aemeasurable_volume_image hS 1),
      ← lintegral_volume_image_eq hW hS, ← lintegral_volume_image_eq hW hR]
    ring
  have hfin := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 3))
    (lintegral_volume_image_lt_top hW 1).ne
  have h3 := (add_le_add (three_mul_lintegral_volume_image_le hW hd) le_rfl).trans hle
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hfin).1
    (h3.trans_eq (add_zero _).symm))

/-- Almost every point is avoided by the path on `[0, 1]` almost surely, in dimension at least
two. -/
private theorem ae_map_mem_closure_range_eq_zero (hW : IsBrownian W P) (hd : 2 ≤ finrank ℝ E) :
    ∀ᵐ y : E, P.map (fun ω n ↦ W (denseSeq (Iic (1 : ℝ≥0)) n) ω) {x | y ∈ closure (range x)} =
      0 := by
  have := hW.isProbabilityMeasure
  let v (n : ℕ) : ℝ≥0 := denseSeq (Iic (1 : ℝ≥0)) n
  have hS := hW.shift 1
  have hR := hS.shift 1
  -- The path on `[0, 1]` seen from `W 1`, the increment `S 1` on `[1, 2]`, and the path `R` on
  -- `[2, 3]` seen from `W 2` are independent.
  let S : ℝ≥0 → Ω → E := fun t ω ↦ W (1 + t) ω - W 1 ω
  let R : ℝ≥0 → Ω → E := fun t ω ↦ S (1 + t) ω - S 1 ω
  let ζ : Ω → ℕ → E := fun ω n ↦ W (v n) ω - W 1 ω
  have hζm : AEMeasurable ζ P := aemeasurable_pi_iff.2 fun n ↦
    (hW.aemeasurable (v n)).sub (hW.aemeasurable 1)
  have hRm : AEMeasurable (fun ω n ↦ R (v n) ω) P := aemeasurable_sample hR.toIsPreBrownian v
  have hind₁ : IndepFun ζ (fun ω ↦ (S 1 ω, fun n ↦ R (v n) ω)) P :=
    (hW.indepFun_shift 1).symm.comp
      (φ := fun (x : Iic (1 : ℝ≥0) → E) n ↦ x (denseSeq (Iic (1 : ℝ≥0)) n) - x ⟨1, le_rfl⟩)
      (ψ := fun x : ℝ≥0 → E ↦ (x 1, fun n ↦ x (1 + v n) - x 1)) (by fun_prop) (by fun_prop)
  have hind₂ : IndepFun (S 1) (fun ω n ↦ R (v n) ω) P :=
    (hS.indepFun_shift 1).symm.comp (φ := fun x : Iic (1 : ℝ≥0) → E ↦ x ⟨1, le_rfl⟩)
      (ψ := fun (x : ℝ≥0 → E) n ↦ x (v n)) (by fun_prop) (by fun_prop)
  have hζ : ∀ᵐ ω ∂P, closure (range (ζ ω)) = (fun t ↦ W t ω - W 1 ω) '' Iic 1 :=
    hW.ae_continuous.mono fun ω h ↦
      closure_range_denseSeq (x := fun t ↦ W t ω - W 1 ω) (by fun_prop) 1
  have hprod := ae_measure_mul_measure_eq_zero (hS.aemeasurable 1) hζm hRm hind₁ <| by
    rw [← lintegral_volume_overlap_eq_zero hW hd]
    refine lintegral_congr_ae ?_
    filter_upwards [hζ, ae_closure_range_eq hR 1] with ω h1 h2
    simp only [h1, h2, R, S, v]
  by_cases h : ∀ᵐ y : E, P.map ζ {x | y ∈ closure (range x)} = 0
  · -- The first piece has volume zero.
    have h1 : ∫⁻ ω, volume ((W · ω) '' Iic 1) ∂P = 0 := by
      have := lintegral_congr_ae h
      rw [MeasureTheory.lintegral_measure_mem_closure_range,
        lintegral_map' (MeasureTheory.measurable_measure_closure_range volume).aemeasurable hζm,
        lintegral_zero] at this
      rw [← this]
      exact lintegral_congr_ae (hζ.mono fun ω h ↦ by simp only [h, volume_image_sub (W · ω)])
    rw [lintegral_volume_image hW] at h1
    exact (lintegral_eq_zero_iff (MeasureTheory.measurable_measure_mem_closure_range _)).1 h1
  · -- The first piece hits some point with positive probability, so the third avoids it.
    obtain ⟨y, hy, hy'⟩ := ((Filter.not_eventually.1 h).and_eventually hprod).exists
    rw [hW.map_eq_map hR.toIsPreBrownian _ (aemeasurable_sample hW.toIsPreBrownian _) hRm]
    exact ae_measure_mem_closure_range_eq_zero (hS.aemeasurable 1) hRm hind₂
      ((hS.hasLaw_eval_one).map_eq ▸ volume_absolutelyContinuous_stdGaussian)
      ((mul_eq_zero.1 hy').resolve_left hy)

omit [FiniteDimensional ℝ E] in
/-- **Points are polar for Brownian motion in dimension at least two.** For every deterministic
start `x` and every target `a`, including `a = x`, the path `x + W` almost surely does not visit `a`
at any positive time. -/
theorem IsBrownian.ae_forall_pos_add_ne (hW : IsBrownian W P) (hd : 2 ≤ finrank ℝ E) (x a : E) :
    ∀ᵐ ω ∂P, ∀ t, 0 < t → x + W t ω ≠ a := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (two_pos.trans_le hd)
  have := hW.isProbabilityMeasure
  -- Restart at `s > 0`, where the law of the position has a density.
  have key (s : ℝ≥0) (hs : 0 < s) : ∀ᵐ ω ∂P, ∀ t ≤ 1, x + W (s + t) ω ≠ a := by
    have hV := hW.shift s
    have hac : P.map (W s) ≪ volume := by
      rw [(hW.hasLaw_eval s).map_eq]
      simpa using (quasiMeasurePreserving_add_smul_stdGaussian (0 : E)
        (Real.sqrt_ne_zero'.2 (NNReal.coe_pos.2 hs))).absolutelyContinuous.trans
          stdGaussian_absolutelyContinuous_volume
    have hind : IndepFun (W s)
        (fun ω n ↦ W (s + denseSeq (Iic (1 : ℝ≥0)) n) ω - W s ω) P :=
      (hW.indepFun_shift s).symm.comp (φ := fun y : Iic s → E ↦ y ⟨s, le_rfl⟩)
        (ψ := fun (y : ℝ≥0 → E) n ↦ y (denseSeq (Iic (1 : ℝ≥0)) n)) (by fun_prop) (by fun_prop)
    have h0 := measure_sub_mem_closure_range (hW.aemeasurable s)
      (aemeasurable_sample hV.toIsPreBrownian _) hind (a - x)
    rw [lintegral_eq_zero_of_ae_eq_zero (hac.ae_le ((quasiMeasurePreserving_sub_left
      (volume : Measure E) (a - x)).ae (ae_map_mem_closure_range_eq_zero hV hd)))] at h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, ae_closure_range_eq hV 1]
      with ω h1 h2 t ht h
    refine h1 ?_
    rw [mem_ofPred_eq, h2]
    exact ⟨t, ht, by simp [← h]⟩
  have hall : ∀ᵐ ω ∂P, ∀ n, 0 < denseSeq ℝ≥0 n → ∀ t ≤ 1, x + W (denseSeq ℝ≥0 n + t) ω ≠ a :=
    ae_all_iff.2 fun n ↦ Filter.eventually_imp_distrib_left.2 (key _)
  filter_upwards [hall] with ω hω t ht
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (denseRange_denseSeq ℝ≥0).exists_between (tsub_lt_self ht one_pos)
  have := hω n (bot_le.trans_lt hn.1) (t - denseSeq ℝ≥0 n)
    (tsub_le_iff_tsub_le.1 hn.1.le)
  rwa [add_tsub_cancel_of_le hn.2.le] at this

omit [FiniteDimensional ℝ E] in
/-- In dimension at least two a Brownian path which starts at `x ≠ a` almost surely does not visit
`a` at any time. -/
theorem IsBrownian.ae_forall_add_ne (hW : IsBrownian W P) (hd : 2 ≤ finrank ℝ E) {x a : E}
    (hxa : x ≠ a) : ∀ᵐ ω ∂P, ∀ t, x + W t ω ≠ a := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (two_pos.trans_le hd)
  filter_upwards [hW.ae_forall_pos_add_ne hd x a, hW.eval_zero_ae_eq_zero] with ω hω h0 t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [h0] using hxa
  · exact hω t (pos_iff_ne_zero.2 ht)

/-- **Points are polar for coordinate vector Brownian motion.** If `B` has at least two coordinates,
then for all `x` and `a` the path `x + B` almost surely does not visit `a` at any positive time. -/
theorem IsBrownianVector.ae_forall_pos_add_ne {ι : Type*} [Nontrivial ι] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianVector B P) (x a : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ t, 0 < t → (fun i ↦ x i + B i t ω) ≠ a := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hg : Function.Injective ![i, j] := Matrix.injective_pair_iff_ne.2 hij
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h := ((hB.precomp hg).isBrownian_sum_smul b).ae_forall_pos_add_ne (by simp)
    (∑ k, x (![i, j] k) • b k) (∑ k, a (![i, j] k) • b k)
  filter_upwards [h] with ω hω t ht heq
  refine hω t ht ?_
  simp only [← heq, add_smul, Finset.sum_add_distrib]

/-- **The Brownian path has volume zero.** In dimension at least two the range of a Brownian path is
almost surely a null set for Lebesgue measure. -/
theorem IsBrownian.ae_volume_range_eq_zero (hW : IsBrownian W P) (hd : 2 ≤ finrank ℝ E) :
    ∀ᵐ ω ∂P, volume (range (W · ω)) = 0 := by
  have := hW.isProbabilityMeasure
  have : Nontrivial E := nontrivial_of_finrank_pos (two_pos.trans_le hd)
  have h (N : ℕ) : ∀ᵐ ω ∂P, volume ((W · ω) '' Iic (N : ℝ≥0)) = 0 := by
    refine (lintegral_eq_zero_iff' (aemeasurable_volume_image hW N)).1 ?_
    rw [lintegral_volume_image hW]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [volume.ae_ne (0 : E)] with y hy
    rw [Pi.zero_apply, Measure.map_apply_of_aemeasurable (aemeasurable_sample hW.toIsPreBrownian _)
      (MeasureTheory.measurableSet_setOf_mem_closure_range y)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hW.ae_forall_pos_add_ne hd 0 y, ae_closure_range_eq hW N,
      hW.toIsPreBrownian.eval_zero_ae_eq_zero] with ω h1 h2 h3 h4
    rw [mem_preimage, mem_ofPred_eq, h2] at h4
    obtain ⟨t, -, ht⟩ := h4
    rcases eq_zero_or_pos t with rfl | h0
    · exact hy (ht.symm.trans h3)
    · exact h1 t h0 ((zero_add _).trans ht)
  filter_upwards [ae_all_iff.2 h] with ω hω
  refine measure_mono_null ?_ (measure_iUnion_null hω)
  rintro _ ⟨t, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact mem_iUnion.2 ⟨N, t, hN, rfl⟩

/-- **The path of coordinate vector Brownian motion has volume zero.** If `B` has at least two
coordinates, finitely many, then the range of its path in `ι → ℝ` is almost surely a null set for
Lebesgue measure. -/
theorem IsBrownianVector.ae_volume_range_eq_zero {ι : Type*} [Fintype ι] [Nontrivial ι]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsBrownianVector B P) :
    ∀ᵐ ω ∂P, volume (range fun t i ↦ B i t ω) = 0 := by
  classical
  have h := (hB.isBrownian_sum_smul (EuclideanSpace.basisFun ι ℝ)).ae_volume_range_eq_zero
    (by simpa using Nat.succ_le_of_lt (Fintype.one_lt_card (α := ι)))
  filter_upwards [h] with ω hω
  refine measure_mono_null ?_
    ((PiLp.volume_preserving_toLp ι).quasiMeasurePreserving.preimage_null hω)
  rintro _ ⟨t, rfl⟩
  exact ⟨t, by ext i; simp [Pi.single_apply]⟩

end Polar

end TauCeti.Probability
