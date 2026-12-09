/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
-- `TauCeti.Analysis.Normed.Lp.PiLp.Basic` is imported privately: its comparisons of the Euclidean
-- and the sup distance are used only inside the proofs.
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
-- `TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables` is imported privately: its change of
-- variables for averages is used only inside the proof of the pointwise comparison.
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# The dyadic maximal function and Euclidean balls

The dyadic cubes live in coordinates, on `ι → ℝ`, while Lebesgue measure on `ℝⁿ` and the centred
Hardy–Littlewood maximal function `TauCeti.maximalFunction` are taken on `EuclideanSpace ℝ ι`, with
balls of the Euclidean distance. For `f : EuclideanSpace ℝ ι → F`, the dyadic maximal function of
`f` at `x` is that of `f` read in coordinates, `y ↦ f (WithLp.toLp 2 y)`, at `WithLp.ofLp x`.
This file shows that it is comparable to the centred maximal function for Euclidean balls, with
constants depending only on the dimension `n = #ι`:

* pointwise, `M_d f ≤ √nⁿ |B(0, 1)| M f`, since a dyadic cube of side `2ᵏ` containing `x` lies in
  the Euclidean ball of radius `√n 2ᵏ` about `x`
  (`TauCeti.dyadicMaximalFunction_comp_toLp_le_mul_maximalFunction`);
* in measure, `|{M f > 3ⁿ √nⁿ t}| ≤ 3ⁿ |{M_d f > t}|` in positive dimension, for `f` with finite
  `L¹` norm and `t ≠ 0`
  (`TauCeti.volume_lt_maximalFunction_le_mul_volume_lt_dyadicMaximalFunction_comp_toLp`).

These are the comparisons `TauCeti.dyadicMaximalFunction_le_two_pow_mul_maximalFunction` and
`TauCeti.volume_lt_maximalFunction_le_mul_volume_lt_dyadicMaximalFunction` for balls of the sup
distance, transported to Euclidean balls. In positive dimension the factor `√nⁿ |B(0, 1)|` of the
first comparison is the volume of the Euclidean ball of radius `√n`, the diameter of the unit
cube. The factor `√nⁿ` of the second comparison comes from the Euclidean ball of radius `r`
lying between the cubes of half-sides `r / √n` and `r` about its centre, whose volumes differ by
that factor: the centred maximal function for Euclidean balls is at most `√nⁿ` times the one for
balls of the sup distance read in coordinates
(`TauCeti.maximalFunction_le_ofReal_mul_maximalFunction_comp_toLp`).

## References

* E. Stein, *Harmonic Analysis*, Chapter I.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F] {f : EuclideanSpace ℝ ι → F}

/-- The average of `f` read in coordinates over a dyadic cube whose preimage lies in the
Euclidean ball of radius `c 2ᵏ` about `x` is at most `cⁿ |B(0, 1)| M f x`. -/
private theorem setLAverage_dyadicCube_comp_toLp_le {x : EuclideanSpace ℝ ι} {k : ℤ}
    {m : ι → ℤ} {c : ℝ} (hc : 0 < c)
    (hsub : WithLp.ofLp ⁻¹' dyadicCube k m ⊆ ball x (c * 2 ^ k)) :
    ⨍⁻ y in dyadicCube k m, ‖f (WithLp.toLp 2 y)‖ₑ ∂volume ≤
      ENNReal.ofReal (c ^ Fintype.card ι) * volume (ball (0 : EuclideanSpace ℝ ι) 1) *
        maximalFunction volume f x := by
  have he : volume.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
    rw [one_smul, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).map_eq]
  have havg := setLAverage_comp_preimage_of_map_eq_smul he one_ne_zero ENNReal.one_ne_top
    (fun y => ‖f (WithLp.toLp 2 y)‖ₑ) (dyadicCube k m)
  simp only [MeasurableEquiv.toLp_symm_apply, WithLp.toLp_ofLp] at havg
  have hS : volume (WithLp.ofLp ⁻¹' dyadicCube k m : Set (EuclideanSpace ℝ ι)) =
      volume (dyadicCube k m) :=
    (PiLp.volume_preserving_ofLp ι).measure_preimage
      (measurableSet_dyadicCube k m).nullMeasurableSet
  have hB : volume (ball x (c * 2 ^ k)) = ENNReal.ofReal (c ^ Fintype.card ι) *
      volume (ball (0 : EuclideanSpace ℝ ι) 1) * volume (dyadicCube k m) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), volume_dyadicCube, finrank_euclideanSpace,
      mul_pow, ENNReal.ofReal_mul (by positivity)]
    ring
  rw [← havg]
  calc ⨍⁻ y in WithLp.ofLp ⁻¹' dyadicCube k m, ‖f y‖ₑ ∂volume
      ≤ volume (ball x (c * 2 ^ k)) / volume (WithLp.ofLp ⁻¹' dyadicCube k m) *
          ⨍⁻ y in ball x (c * 2 ^ k), ‖f y‖ₑ ∂volume :=
        setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne
    _ ≤ ENNReal.ofReal (c ^ Fintype.card ι) * volume (ball (0 : EuclideanSpace ℝ ι) 1) *
          maximalFunction volume f x := by
        rw [hS, hB, ENNReal.mul_div_cancel_right (volume_dyadicCube_pos k m).ne'
          (volume_dyadicCube_ne_top k m)]
        gcongr
        exact setLAverage_le_maximalFunction volume f x (by positivity)

/-- **The dyadic maximal function is controlled by the centred one, for Euclidean balls**:
`M_d f ≤ √nⁿ |B(0, 1)| M f` on `EuclideanSpace ℝ ι`, `n = #ι`, where the dyadic maximal function
is that of `f` read in coordinates. A dyadic cube of side `2ᵏ` containing `x` lies in the
Euclidean ball of radius `√n 2ᵏ` about `x`, whose volume is `√nⁿ |B(0, 1)|` times that of the
cube. In dimension `0` the constant is `1`. -/
theorem dyadicMaximalFunction_comp_toLp_le_mul_maximalFunction (f : EuclideanSpace ℝ ι → F)
    (x : EuclideanSpace ℝ ι) :
    dyadicMaximalFunction (fun y => f (WithLp.toLp 2 y)) (WithLp.ofLp x) ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
        volume (ball (0 : EuclideanSpace ℝ ι) 1) * maximalFunction volume f x := by
  refine dyadicMaximalFunction_le fun k m hx => ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero the space is a point, which lies in every ball of positive radius.
    have hsub : WithLp.ofLp ⁻¹' dyadicCube k m ⊆ ball x (1 * 2 ^ k) := fun y _ => by
      rw [mem_ball, show y = x from PiLp.ext fun i => isEmptyElim i, dist_self]
      positivity
    simpa only [Fintype.card_eq_zero, pow_zero] using
      setLAverage_dyadicCube_comp_toLp_le one_pos hsub
  · refine setLAverage_dyadicCube_comp_toLp_le
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) fun y hy => ?_
    exact PiLp.preimage_ofLp_ball_subset_ball x (2 ^ k)
      (mem_ball.2 (dist_lt_of_mem_dyadicCube hy hx))

/-- **The centred maximal function for Euclidean balls is controlled by the one for balls of the
sup distance**: on `EuclideanSpace ℝ ι` of positive dimension `n = #ι`,
`M f x ≤ √nⁿ M (f ∘ toLp) (ofLp x)`, where the right-hand maximal function is taken on `ι → ℝ`
with balls of the sup distance. The coordinate map `WithLp.ofLp` is `1`-Lipschitz and preserves
volume, and its inverse is `√n`-Lipschitz, so this is
`TauCeti.maximalFunction_le_ofReal_mul_maximalFunction_map`. -/
theorem maximalFunction_le_ofReal_mul_maximalFunction_comp_toLp [Nonempty ι]
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    maximalFunction volume f x ≤ ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      maximalFunction volume (fun y => f (WithLp.toLp 2 y)) (WithLp.ofLp x) := by
  have hs : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have h := maximalFunction_le_ofReal_mul_maximalFunction_map volume
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)) one_pos hs
    (fun y => by
      rw [PiLp.coe_continuousLinearEquiv, one_mul, ← dist_zero_right, ← dist_zero_right,
        ← WithLp.ofLp_zero]
      exact PiLp.dist_ofLp_le y 0)
    (fun z => by
      rw [PiLp.coe_symm_continuousLinearEquiv, ← dist_zero_right, ← dist_zero_right,
        ← WithLp.toLp_zero]
      simpa only [WithLp.ofLp_toLp] using
        PiLp.dist_le_sqrt_card_mul_dist_ofLp (WithLp.toLp 2 z) (WithLp.toLp 2 0)) f x
  rwa [PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv,
    (PiLp.volume_preserving_ofLp ι).map_eq, one_mul, finrank_euclideanSpace] at h

/-- **The centred maximal function is controlled by the dyadic one in measure, for Euclidean
balls**: on `EuclideanSpace ℝ ι` of positive dimension `n = #ι`, for `f` with finite `L¹` norm and
`t ≠ 0`,

`|{M f > 3ⁿ √nⁿ t}| ≤ 3ⁿ |{M_d f > t}|`,

where the dyadic maximal function is that of `f` read in coordinates. In coordinates, the
centred maximal function for Euclidean balls is at most `√nⁿ` times the one for balls of the sup
distance, to which `TauCeti.volume_lt_maximalFunction_le_mul_volume_lt_dyadicMaximalFunction`
applies. -/
theorem volume_lt_maximalFunction_le_mul_volume_lt_dyadicMaximalFunction_comp_toLp [Nonempty ι]
    (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) {t : ℝ≥0∞} (ht : t ≠ 0) :
    volume {x | 3 ^ Fintype.card ι * ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) * t <
        maximalFunction volume f x} ≤
      3 ^ Fintype.card ι *
        volume {y | t < dyadicMaximalFunction (fun y => f (WithLp.toLp 2 y)) y} := by
  set n := Fintype.card ι
  set g : (ι → ℝ) → F := fun y => f (WithLp.toLp 2 y)
  set K := ENNReal.ofReal (√(n : ℝ) ^ n)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hK : K ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hs n)).ne'
  have hsub : {x | 3 ^ n * K * t < maximalFunction volume f x} ⊆
      WithLp.ofLp ⁻¹' {y | 3 ^ n * t < maximalFunction volume g y} := fun x hx => by
    refine (ENNReal.mul_lt_mul_iff_right hK ENNReal.ofReal_ne_top).1 ?_
    rw [mul_left_comm, ← mul_assoc]
    exact hx.trans_le (maximalFunction_le_ofReal_mul_maximalFunction_comp_toLp f x)
  have hg : ∫⁻ y, ‖g y‖ₑ ≠ ∞ := by
    exact ne_of_eq_of_ne ((PiLp.volume_preserving_toLp ι).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding fun x => ‖f x‖ₑ) hf
  calc volume {x | 3 ^ n * K * t < maximalFunction volume f x}
      ≤ volume (WithLp.ofLp ⁻¹' {y | 3 ^ n * t < maximalFunction volume g y} :
          Set (EuclideanSpace ℝ ι)) := measure_mono hsub
    _ = volume {y | 3 ^ n * t < maximalFunction volume g y} :=
        (PiLp.volume_preserving_ofLp ι).measure_preimage (measurableSet_lt measurable_const
          (measurable_maximalFunction volume g)).nullMeasurableSet
    _ ≤ 3 ^ n * volume {y | t < dyadicMaximalFunction g y} :=
        volume_lt_maximalFunction_le_mul_volume_lt_dyadicMaximalFunction hg ht

end TauCeti
