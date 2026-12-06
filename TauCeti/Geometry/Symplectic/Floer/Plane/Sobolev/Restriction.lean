/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# Reading sections of a PSS plane along its end lift

The linearized Floer operator of a PSS plane is realized on the Sobolev space `W^{1,2}(ℂ, V)` of
the metric that is Euclidean near the pole and cylindrical on the end
(`TauCeti.ConformalSobolev.H1 V univ ρ` for the cylindrical weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`), and the operators of the Floer cylinders glued
to its end on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). The far-end transfer
(`TauCeti.Floer.PSSPlane.farEndTransfer`) moves sections of the cylinder to the plane. This file
constructs the map in the other direction: a section `ξ` of the plane is read along the end lift
`φ(s, t) = exp (2π (s + i t))` (`TauCeti.Floer.PSSPlane.endLiftBandChart`) and cut off by a
cutoff `χ(s)` supported in `[0, ∞)` (`TauCeti.Floer.PSSPlane.endRestrictL`).

Unlike an end chart of the pair of pants, whose center is a puncture, the end lift sends
`s → -∞` to the pole `0` of the plane, which lies in the domain: a section of the plane read along
the end lift does not decay as `s → -∞`, and the weighted conformal scale `r √ρ` tends to `0`
there. The cutoff removes the part `s < 0`, which covers the open unit disc, and beyond the
height `0` the weighted conformal scale is at least `1`
(`TauCeti.Floer.PSSPlane.one_le_endLiftScale_mul_sqrt_cylindricalWeight`). So the restriction
along a conformal band chart with a cutoff (`TauCeti.ConformalBandChart.restrictL`) applies with
the constant `c = 1`. Its remaining hypotheses are that the end lift is smooth
(`TauCeti.Floer.PSSPlane.contDiff_endLiftBandChart_chart`) and leaves every compact subset of the
plane as `s → +∞`, since `|φ(s, t)| = exp (2π s)`
(`TauCeti.Floer.PSSPlane.exists_forall_le_fst_endLiftBandChart_chart_notMem`), so that far out on
the cylinder either the cutoff vanishes or the end lift misses a given compact set
(`TauCeti.Floer.PSSPlane.exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem`).

* **The restriction.** For a `C²` cutoff `χ` supported in `[0, ∞)` with `|χ|, |χ'| ≤ B`, the
  restriction `TauCeti.Floer.PSSPlane.endRestrictL` is a bounded operator from `W^{1,2}(ℂ, V)` to
  `W^{1,2}(ℝ × S¹, V)` of norm at most `3 B`
  (`TauCeti.Floer.PSSPlane.norm_endRestrictL_apply_le`), which sends the conformal jet of a test
  section `ξ` of the plane to the jet of `χ(s) (ξ ∘ φ)`
  (`TauCeti.Floer.PSSPlane.endRestrictL_jet_ae_eq`).
* **Transfer after restriction, on jets.** Beyond the height `T + 1`, a conformal jet read along
  the end lift with the cutoff `χ` and transferred back with the end cutoff at the height `T` is
  `χ(s)` times the jet, plus `χ'(s)` times the transfer of the value of the read jet placed in the
  `s`-derivative slot
  (`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_restrictCoeff_of_add_one_le`).

This is the cutting operation of linear gluing at the end of a PSS plane. An element of the kernel
of an operator glued from a plane operator and a cylinder operator along a long neck is cut into a
piece on the plane and the piece on the cylinder read along the end lift and cut off by the slowly
varying cutoff `TauCeti.slowCutoff R`, which vanishes below `R / 2`; for the pair of pants this is
`TauCeti.Floer.endRestrictL`, used in
`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`.

## Main definitions

* `TauCeti.Floer.PSSPlane.endRestrictL`: a section of the plane read along the end lift and cut
  off, as a bounded operator from `W^{1,2}(ℂ, V)` to `W^{1,2}(ℝ × S¹, V)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti.Floer.PSSPlane

/-! ### The end lift as a chart for the restriction -/

/-- The end lift of the positive plane is smooth. -/
theorem contDiff_endLiftBandChart_chart {n : WithTop ℕ∞} :
    ContDiff ℝ n endLiftBandChart.chart := by
  rw [endLiftBandChart_chart]
  exact contDiff_realChart positive.contDiff_cylindricalEndLift

/-- **The end lift leaves every compact set.** Since `|φ(s, t)| = exp (2π s)`, for every compact
subset `K` of the plane there is a height beyond which the end lift misses `K`. -/
theorem exists_forall_le_fst_endLiftBandChart_chart_notMem (K : Set (ℝ × ℝ))
    (hK : IsCompact K) : ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → endLiftBandChart.chart ζ ∉ K := by
  obtain ⟨M, hM⟩ := (hK.image Complex.equivRealProdCLM.symm.continuous).isBounded.exists_norm_le
  refine ⟨|M| + 1, fun ζ hζ hmem ↦ ?_⟩
  have hlt : Real.exp (2 * π * |M|) <
      ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  have hmem' : realChart positive.cylindricalEndLift ζ ∈ K := by
    rwa [endLiftBandChart_chart] at hmem
  have hle := hM _ (mem_image_of_mem _ hmem')
  have hexp : |M| < Real.exp (2 * π * |M|) := by
    nlinarith [Real.add_one_le_exp (2 * π * |M|), abs_nonneg M, Real.two_le_pi]
  linarith [le_abs_self M]

/-- Beyond the height `0` of the end lift, its weighted conformal scale is at least `1`. -/
theorem one_le_scale_mul_sqrt_endLiftBandChart {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    1 ≤ endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) := by
  rw [endLiftBandChart_scale, endLiftBandChart_chart]
  exact one_le_endLiftScale_mul_sqrt_cylindricalWeight hζ

/-- For a cutoff `χ` supported in `[0, ∞)`, far out on the cylinder either `χ(s)` vanishes or the
end lift misses a given compact subset of the plane: for `s < 0` the cutoff vanishes, and for `s`
large the end lift leaves every compact set. -/
theorem exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem {χ : ℝ → ℝ}
    (hχ0 : tsupport χ ⊆ Ici 0) (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → χ ζ.1 = 0 ∨ endLiftBandChart.chart ζ ∉ K := by
  obtain ⟨N, hN⟩ := exists_forall_le_fst_endLiftBandChart_chart_notMem K hK
  refine ⟨N, fun ζ hζ ↦ ?_⟩
  rcases le_or_gt 0 ζ.1 with h0 | h0
  · exact Or.inr (hN ζ (by rwa [abs_of_nonneg h0] at hζ))
  · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h ↦ (not_le.2 h0) (hχ0 h))

/-! ### The restriction along the end lift -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {χ : ℝ → ℝ} {B : ℝ}

/-- **A section of the plane read along the end lift and cut off.** For a `C²` cutoff `χ`
supported in `[0, ∞)`, with `|χ|, |χ'| ≤ B`, an element of `W^{1,2}(ℂ, V)` read along the end lift
`φ(s, t) = exp (2π (s + i t))` and multiplied by `χ(s)`, as a bounded operator into
`W^{1,2}(ℝ × S¹, V)`. On the conformal jet of a test section `ξ` of the plane it is the jet of
`χ(s) (ξ ∘ φ)` (`TauCeti.Floer.PSSPlane.endRestrictL_jet_ae_eq`). -/
def endRestrictL (hχ : ContDiff ℝ 2 χ) (hχ0 : tsupport χ ⊆ Ici 0) (hB : ∀ s, |χ s| ≤ B)
    (hB' : ∀ s, |deriv χ s| ≤ B) :
    ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ] CylinderSobolev.H1 V :=
  endLiftBandChart.restrictL continuous_cylindricalWeight.measurable
    contDiff_endLiftBandChart_chart hχ
    (fun K _ hK ↦ exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem hχ0 K hK) one_pos
    (fun _ hζ ↦ one_le_scale_mul_sqrt_endLiftBandChart (hχ0 hζ)) hB hB'

/-- As an `L²` jet, `endRestrictL` is the restriction along the end lift with the cutoff `χ`. -/
@[simp]
theorem coe_endRestrictL (hχ : ContDiff ℝ 2 χ) (hχ0 : tsupport χ ⊆ Ici 0) (hB : ∀ s, |χ s| ≤ B)
    (hB' : ∀ s, |deriv χ s| ≤ B) (x : ConformalSobolev.H1 V univ cylindricalWeight) :
    (endRestrictL hχ hχ0 hB hB' x : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      endLiftBandChart.restrict cylindricalWeight χ
        (x : Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :=
  endLiftBandChart.coe_restrictL _ _ _ _ _ _ _ _ x

/-- **The restriction of the jet of a test section** of the plane along the end lift is the jet of
the test section read along the end lift and cut off. -/
theorem endRestrictL_jet_ae_eq (hχ : ContDiff ℝ 2 χ) (hχ0 : tsupport χ ⊆ Ici 0)
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V univ)
    {x : ConformalSobolev.H1 V univ cylindricalWeight}
    (hx : (x : Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ)))) =ᵐ[volume.restrict univ]
      ConformalSobolev.jet cylindricalWeight ξ) :
    (endRestrictL hχ hχ0 hB hB' x : Lp (V × V × V) 2 StripSobolev.stripMeasure) =ᵐ[
      StripSobolev.stripMeasure] StripSobolev.jet fun ζ : ℝ × ℝ ↦ χ ζ.1 •
        ξ (realChart positive.cylindricalEndLift ζ) := by
  rw [coe_endRestrictL, ← endLiftBandChart_chart]
  exact endLiftBandChart.restrict_jet_ae_eq continuous_cylindricalWeight.measurable
    (hχ.of_le one_le_two) one_pos (fun _ hζ ↦ one_le_scale_mul_sqrt_endLiftBandChart (hχ0 hζ))
    hB hB' hξ hx

/-- The restriction along the end lift with the cutoff `χ` has norm at most `3 B`. -/
theorem norm_endRestrictL_apply_le (hχ : ContDiff ℝ 2 χ) (hχ0 : tsupport χ ⊆ Ici 0)
    (hB : ∀ s, |χ s| ≤ B) (hB' : ∀ s, |deriv χ s| ≤ B)
    (x : ConformalSobolev.H1 V univ cylindricalWeight) :
    ‖endRestrictL hχ hχ0 hB hB' x‖ ≤ 3 * B * ‖x‖ := by
  have h := endLiftBandChart.norm_restrictL_apply_le continuous_cylindricalWeight.measurable
    contDiff_endLiftBandChart_chart hχ
    (fun K _ hK ↦ exists_forall_le_abs_eq_zero_or_endLiftBandChart_chart_notMem hχ0 K hK) one_pos
    (fun _ hζ ↦ one_le_scale_mul_sqrt_endLiftBandChart (hχ0 hζ)) hB hB' x
  rw [inv_one, show B * (1 + 2) = 3 * B by ring] at h
  exact h

/-- **The far-end transfer inverts the restriction on jets, up to the cutoff.** Beyond the height
`T + 1`, a conformal jet read along the end lift with the cutoff `χ` and transferred back with the
end cutoff at the height `T` is `χ(s)` times the jet, plus `χ'(s)` times the transfer with the
cutoff `1` of the value of the read jet placed in the `s`-derivative slot. -/
theorem transferCoeff_endCutoff_restrictCoeff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) (χ : ℝ → ℝ) (v : V × V × V) :
    endLiftBandChart.transferCoeff cylindricalWeight (endCutoff T) ζ
        (endLiftBandChart.restrictCoeff cylindricalWeight χ ζ v) =
      χ ζ.1 • v + deriv χ ζ.1 • endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ
        (0, (endLiftBandChart.scale ζ *
          √(cylindricalWeight (endLiftBandChart.chart ζ)))⁻¹ • v.1, 0) := by
  rw [transferCoeff_endCutoff_of_add_one_le hζ]
  exact endLiftBandChart.transferCoeff_one_restrictCoeff_apply χ
    (mul_pos (endLiftBandChart.scale_pos ζ)
      (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ (mem_univ _)))).ne' v

end TauCeti.Floer.PSSPlane
