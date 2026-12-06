/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus

/-!
# The area of a cap lifted along the core and the output end of a pair of pants

Let `u` be a smooth map of the pair of pants `S = ℂ ∖ {0, 1}` into a compact manifold `M`, read
in the real coordinates `ℝ × ℝ ≃ ℂ`, whose loops along the output end converge to a loop `γ`.
The core of `u` followed by its output end is a free homotopy of loops from the collared
concatenation of the loops of `u` along the two input circles at height `0` to `γ`
(`TauCeti.Floer.pairOfPantsOutputHomotopy`). Gluing caps of the two input loops side by side and
lifting the result along this homotopy gives a cap of `γ`; this is the last step of gluing caps
along the seamed pair of pants of `u`
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`). This file computes the area of that
cap for a closed `C¹` two-form `φ`.

Write `v (s, t) = u (φ_∞ (-s, t))` for the output end of `u` read with the height `s ≥ 0` growing
towards the puncture `∞`, where `φ_∞ = TauCeti.Floer.endChart .inf`, and suppose that the loops of
`v` converge in `C¹`, read through a chart `Φ`, to a smooth loop, as for a Floer solution at a
nondegenerate orbit (the hypotheses of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`). For raw caps `D₀`,
`D₁` of the input loops at height `0`, the integrals of `φ` over `v` on `[0, S] × [0, 1]` converge
as `S → ∞`, and

`area D₀ + area D₁ + ∫_{S₀} u^* φ - area (transportAlong F (D₀ ⊔ D₁))
  = lim ∫_{[0, S] × [0, 1]} v^* φ`,

where `S₀ = TauCeti.ThricePuncturedSphere.truncation 0` is the core of `S`, `F` is the free
homotopy of the core and the output end, and `D₀ ⊔ D₁` is the side-by-side gluing
`TauCeti.Floer.RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁`
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy`). If `v^* φ` is
integrable over the half-cylinder, the limit is its integral there
(`TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsOutputHomotopy`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsOutputHomotopy`). So the
glued cap has the area of the two input caps plus the integral of `u^* φ` over the core, minus the
integral of `v^* φ` over the half-cylinder `[0, ∞) × [0, 1]`.

**The proof.** The cylinder traced by `F` is the output chart
(`TauCeti.Floer.pairOfPantsOutputChart`): it runs through the core chart, the output cylinder and
the output end in turn. It is continuous but not smooth where these pieces meet.
Reparametrizing its height by a function which pauses at each junction, where the cylinder is
constant in the height, makes it smooth; the reparametrization
deforms the cylinder continuously with fixed asymptotic loops, so the lifted cap does not change
(`TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`). The law for convergent ends
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`) applies to the
smooth cylinder. Its integral splits into that over the core chart, which is minus the integral
of `u^* φ` over `S₀` (`TauCeti.Floer.rectangleIntegral_comp_pairOfPantsCoreChart`), that over the
output cylinder, which vanishes since the output cylinder runs in a circle
(`TauCeti.Floer.rectangleIntegral_comp_pairOfPantsOutputCylinder`), and that over the output
end, which is that over `v` after a translation of the height. The area of the side-by-side
gluing is the sum of the areas (`TauCeti.Floer.RawCap.area_pantsGlue_inv_collaredTransHom`).

Together with the area of caps lifted along the input ends, this computes the area of the cap
glued along the seamed pair of pants of `u`, the area term of the energy identity of capped pairs
of pants.

## Main results

* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy`: the integrals over
  the output end converge to the change of area of the glued cap.
* `TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsOutputHomotopy`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsOutputHomotopy`: for an
  integrable pullback over the output end, the area of the glued raw cap and cap class.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Set Filter Function Real MeasureTheory ThricePuncturedSphere
open scoped Topology _root_.Manifold ContDiff Interval Topology.Homotopy

/-! ### The sweep of the core and the output end -/

/-- The height of the output end along the smoothed sweep: `0` up to `7/2`, then smoothly
increasing to `s - 7/2` from `9/2` on. -/
private def endHeight (s : ℝ) : ℝ :=
  (s - 7 / 2) * smoothTransition (s - 7 / 2)

private theorem endHeight_of_le {s : ℝ} (hs : s ≤ 7 / 2) : endHeight s = 0 := by
  rw [endHeight, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem endHeight_of_ge {s : ℝ} (hs : 9 / 2 ≤ s) : endHeight s = s - 7 / 2 := by
  rw [endHeight, smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem endHeight_nonneg (s : ℝ) : 0 ≤ endHeight s := by
  rcases le_or_gt s (7 / 2) with hs | hs
  · rw [endHeight_of_le hs]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

private theorem contDiff_endHeight {n : ℕ∞} : ContDiff ℝ n endHeight :=
  (contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The reparametrization of the height which makes the sweep smooth: the identity up to `1`,
then pausing at the junction with the output cylinder, crossing it smoothly, pausing at the
junction with the output end and running along the end. -/
private def sweepHeight (s : ℝ) : ℝ :=
  min s 1 + smoothTransition (s - 3 / 2) + endHeight s

private theorem continuous_sweepHeight : Continuous sweepHeight :=
  ((continuous_id.min continuous_const).add
    (smoothTransition.continuous.comp (continuous_id.sub continuous_const))).add
    (contDiff_endHeight (n := 0)).continuous

private theorem sweepHeight_of_le {s : ℝ} (hs : s ≤ 1) : sweepHeight s = s := by
  rw [sweepHeight, min_eq_left hs, smoothTransition.zero_of_nonpos (by linarith),
    endHeight_of_le (by linarith)]
  ring

private theorem sweepHeight_of_ge {s : ℝ} (hs : 9 / 2 ≤ s) : sweepHeight s = s - 3 / 2 := by
  rw [sweepHeight, min_eq_right (by linarith), smoothTransition.one_of_one_le (by linarith),
    endHeight_of_ge hs]
  ring

/-- Up to the height `5/4` the smoothed sweep is the core chart. -/
private theorem pairOfPantsOutputChart_sweepHeight_of_le {s : ℝ} (hs : s ≤ 5 / 4) (t : ℝ) :
    pairOfPantsOutputChart (sweepHeight s, t) = pairOfPantsCoreChart (s, t) := by
  have h : sweepHeight s = min s 1 := by
    rw [sweepHeight, smoothTransition.zero_of_nonpos (by linarith), endHeight_of_le (by linarith)]
    ring
  rw [h, pairOfPantsOutputChart_of_le_one (min_le_right _ _)]
  rcases le_or_gt s 1 with h₁ | h₁
  · rw [min_eq_left h₁]
  · rw [min_eq_right h₁.le, pairOfPantsCoreChart_mk_of_one_le h₁.le]

/-- Between the heights `1` and `3` the smoothed sweep is the output cylinder, reparametrized. -/
private theorem pairOfPantsOutputChart_sweepHeight_of_mem {s : ℝ} (hs₁ : 1 ≤ s) (hs₃ : s ≤ 3)
    (t : ℝ) : pairOfPantsOutputChart (sweepHeight s, t) =
      pairOfPantsOutputCylinder (smoothTransition (s - 3 / 2), t) := by
  have h : sweepHeight s = 1 + smoothTransition (s - 3 / 2) := by
    rw [sweepHeight, min_eq_right hs₁, endHeight_of_le (by linarith), add_zero]
  have h₂ := smoothTransition.le_one (s - 3 / 2)
  rw [h]
  rcases (smoothTransition.nonneg (s - 3 / 2)).eq_or_lt with h₀ | h₀
  · rw [← h₀, add_zero, pairOfPantsOutputChart_of_le_one le_rfl, pairOfPantsOutputCylinder_mk_zero]
  · rw [pairOfPantsOutputChart_of_mem_Ioc ⟨by linarith, by linarith⟩, add_sub_cancel_left]

/-- From the height `5/2` on the smoothed sweep is the output end at the height `-endHeight s`. -/
private theorem pairOfPantsOutputChart_sweepHeight_of_ge {s : ℝ} (hs : 5 / 2 ≤ s) (t : ℝ) :
    pairOfPantsOutputChart (sweepHeight s, t) = endChart .inf (-endHeight s, t) := by
  have h : sweepHeight s = 2 + endHeight s := by
    rw [sweepHeight, min_eq_right (by linarith), smoothTransition.one_of_one_le (by linarith)]
    ring
  rw [h]
  rcases (endHeight_nonneg s).eq_or_lt with h₀ | h₀
  · rw [← h₀, add_zero, neg_zero, pairOfPantsOutputChart_of_mem_Ioc ⟨one_lt_two, le_rfl⟩]
    norm_num [pairOfPantsOutputCylinder_mk_one]
  · rw [pairOfPantsOutputChart_of_two_lt (by linarith)]
    congr 2
    ring

/-- A smooth function of the height which is the identity on `[0, ∞)` and stays above `-1/20`, so
that the output end read through it stays in the pair of pants. -/
private def endClamp (s : ℝ) : ℝ :=
  s * smoothTransition (20 * s + 1)

private theorem endClamp_of_nonneg {s : ℝ} (hs : 0 ≤ s) : endClamp s = s := by
  rw [endClamp, smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem neg_le_endClamp (s : ℝ) : -(1 / 20) ≤ endClamp s := by
  rcases le_or_gt 0 s with hs | hs
  · rw [endClamp_of_nonneg hs]
    linarith
  rcases le_or_gt s (-(1 / 20)) with hs' | hs'
  · rw [endClamp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    linarith
  · have h := smoothTransition.le_one (20 * s + 1)
    rw [endClamp]
    nlinarith [smoothTransition.nonneg (20 * s + 1)]

private theorem contDiff_endClamp {n : ℕ∞} : ContDiff ℝ n endClamp :=
  contDiff_id.mul (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const))

/-- The output end read through `endClamp` lies in the pair of pants. -/
private theorem endChart_endClamp_mem (z : ℝ × ℝ) :
    endChart .inf (-endClamp z.1, z.2) ∈ thricePuncturedSphereReal := by
  refine endChart_mem_thricePuncturedSphereReal_of_neg_log_two_lt ?_
  have h₁ := neg_le_endClamp z.1
  have h₂ := Real.log_two_gt_d9
  have h₃ := Real.pi_lt_four
  simp only [Puncture.endSign_inf, neg_mul, one_mul, neg_neg]
  nlinarith [Real.pi_pos]

section Sweep

variable {X : Type*} {u : ℝ × ℝ → X}

/-- The cylinder of the core and the output end of `u`, with its height reparametrized by
`sweepHeight`. -/
private def sweepMap (u : ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  u (pairOfPantsOutputChart (sweepHeight z.1, z.2))

private theorem sweepMap_of_le {z : ℝ × ℝ} (hz : z.1 ≤ 5 / 4) :
    sweepMap u z = u (pairOfPantsCoreChart z) :=
  congrArg u (pairOfPantsOutputChart_sweepHeight_of_le hz z.2)

private theorem sweepMap_of_mem {z : ℝ × ℝ} (hz₁ : 1 ≤ z.1) (hz₃ : z.1 ≤ 3) :
    sweepMap u z = u (pairOfPantsOutputCylinder (smoothTransition (z.1 - 3 / 2), z.2)) :=
  congrArg u (pairOfPantsOutputChart_sweepHeight_of_mem hz₁ hz₃ z.2)

private theorem sweepMap_of_ge {z : ℝ × ℝ} (hz : 5 / 2 ≤ z.1) :
    sweepMap u z = u (endChart .inf (-endHeight z.1, z.2)) :=
  congrArg u (pairOfPantsOutputChart_sweepHeight_of_ge hz z.2)

/-- Far out, the smoothed sweep is the output end translated in the height. -/
private theorem sweepMap_of_ge_nine_halves {z : ℝ × ℝ} (hz : 9 / 2 ≤ z.1) :
    sweepMap u z = u (endChart .inf (-(z.1 - 7 / 2), z.2)) := by
  rw [sweepMap_of_ge (by linarith), endHeight_of_ge hz]

private theorem sweepMap_apply_add_one (z : ℝ × ℝ) : sweepMap u (z.1, z.2 + 1) = sweepMap u z := by
  exact congrArg u (pairOfPantsOutputChart_apply_add_one _ _)

/-- The smoothed sweep does not change at the nonpositive heights, where the core chart is
constant. -/
private theorem sweepMap_max_zero (s t : ℝ) : sweepMap u (max s 0, t) = sweepMap u (s, t) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, sweepMap_of_le (by norm_num), sweepMap_of_le (by dsimp only; linarith),
      pairOfPantsCoreChart_mk_of_nonpos hs]
  · rw [max_eq_left hs.le]

/-- The family of cylinders deforming the cylinder of the core and the output end into the
smoothed sweep: its height at `s` is the convex combination of `s` and `sweepHeight s`. -/
private def sweepFamily (u : ℝ × ℝ → X) (μ : unitInterval) (z : ℝ × ℝ) : X :=
  u (pairOfPantsOutputChart ((1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1, z.2))

private theorem sweepFamily_of_nonpos (μ : unitInterval) {z : ℝ × ℝ} (hz : z.1 ≤ 0) :
    sweepFamily u μ z = u (pairOfPantsCoreChart (0, z.2)) := by
  have h₁ : z.1 ≤ 1 := hz.trans zero_le_one
  have h : (1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1 = z.1 := by
    rw [sweepHeight_of_le h₁]
    ring
  rw [sweepFamily, h, pairOfPantsOutputChart_of_le_one h₁]
  exact congrArg u (pairOfPantsCoreChart_mk_of_nonpos hz z.2)

private theorem sweepFamily_of_ge (μ : unitInterval) {z : ℝ × ℝ} (hz : 9 / 2 ≤ z.1) :
    sweepFamily u μ z = u (endChart .inf (2 - z.1 + 3 / 2 * μ, z.2)) := by
  have hμ := μ.property.2
  have h : (1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1 = z.1 - 3 / 2 * μ := by
    rw [sweepHeight_of_ge hz]
    ring
  rw [sweepFamily, h, pairOfPantsOutputChart_of_two_lt (by linarith)]
  congr 3
  ring

end Sweep

section Deformation

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

/-- The free homotopy of the core and the output end of `u` may be replaced by a free homotopy
traced by the smoothed sweep of `u`, without changing the transport of raw caps. -/
private theorem exists_transportAlong_pairOfPantsOutputHomotopy_eq
    (hu : ContinuousOn u thricePuncturedSphereReal) {y : X} {γ : Path y y}
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (D : RawCap ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
      (pairOfPantsInputLoop hu (q := .one) (by decide)))) :
    ∃ G : ContinuousMap.HomotopyWith
        ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
          (pairOfPantsInputLoop hu (q := .one) (by decide))).toContinuousMap
        γ.toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
        G (r, t) = sweepMap u (Real.log (r / (1 - r)), t)) ∧
      RawCap.transportAlong (pairOfPantsOutputHomotopy hu hγ) D = RawCap.transportAlong G D := by
  have hW : Continuous fun q : unitInterval × ℝ × ℝ ↦ sweepFamily u q.1 q.2 :=
    hu.comp_continuous (continuous_pairOfPantsOutputChart.comp
      ((((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_fst.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_sweepHeight.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))) fun _ ↦
        pairOfPantsOutputChart_mem_thricePuncturedSphereReal _
  have hloop (μ : unitInterval) (s : ℝ) : sweepFamily u μ (s, 0) = sweepFamily u μ (s, 1) :=
    congrArg u (by simpa using (pairOfPantsOutputChart_apply_add_one _ 0).symm)
  -- At the nonpositive heights every member is the collared concatenation of the input loops.
  have H₀ (μ : unitInterval) (t : unitInterval) :
      Tendsto (fun q : unitInterval × ℝ × ℝ ↦ sweepFamily u q.1 q.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
        (𝓝 ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
          (pairOfPantsInputLoop hu (q := .one) (by decide)) t)) := by
    have hc : Continuous fun t : ℝ ↦ u (pairOfPantsCoreChart (0, t)) :=
      hu.comp_continuous ((contDiff_pairOfPantsCoreChart (n := 0)).continuous.comp (by fun_prop))
        fun _ ↦ pairOfPantsCoreChart_mem_thricePuncturedSphereReal _
    rw [← apply_pairOfPantsCoreChart_mk_zero hu t]
    refine ((hc.tendsto (t : ℝ)).comp (tendsto_snd.comp tendsto_snd)).congr' ?_
    filter_upwards [((eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with q hq
    exact (sweepFamily_of_nonpos q.1 hq).symm
  -- Far out every member is the output end, translated by at most `3/2`.
  have H₁ (μ : unitInterval) (t : unitInterval) :
      Tendsto (fun q : unitInterval × ℝ × ℝ ↦ sweepFamily u q.1 q.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
        (𝓝 (γ t)) := by
    have hσ : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.1) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
        atTop := tendsto_fst.comp tendsto_snd
    have hb : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ 2 - q.2.1 + 3 / 2 * (q.1 : ℝ))
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) atBot :=
      tendsto_atBot_mono (fun q ↦ by have := q.1.property.2; simp only [comp_apply]; linarith)
        (tendsto_atBot_add_const_left _ (7 / 2) (tendsto_neg_atTop_atBot.comp hσ))
    refine ((hγ t).comp (hb.prodMk (tendsto_snd.comp tendsto_snd))).congr' ?_
    filter_upwards [((eventually_ge_atTop (9 / 2 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)]
      with q hq
    exact (sweepFamily_of_ge q.1 hq).symm
  have hF (r t : unitInterval) (hr : (r : ℝ) ∈ Ioo 0 1) :
      pairOfPantsOutputHomotopy hu hγ (r, t) = sweepFamily u 0 (Real.log (r / (1 - r)), t) := by
    rw [pairOfPantsOutputHomotopy_apply_of_mem_Ioo hu hγ hr t]
    simp [sweepFamily]
  obtain ⟨G, hG, e⟩ := RawCap.exists_transportAlong_eq_of_continuous (sweepFamily u) hW hloop H₀ H₁
    (pairOfPantsOutputHomotopy hu hγ) hF D
  refine ⟨G, fun r t hr ↦ ?_, e⟩
  rw [hG r t hr]
  simp [sweepFamily, sweepMap]

end Deformation

section Main

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {u : ℝ × ℝ → M}

/-- The smoothed sweep of a smooth map of the pair of pants is smooth. -/
private theorem contMDiff_sweepMap {n : ℕ∞}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (sweepMap u) := by
  have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (u ∘ pairOfPantsCoreChart) :=
    hu.comp_contMDiff contDiff_pairOfPantsCoreChart.contMDiff
      pairOfPantsCoreChart_mem_thricePuncturedSphereReal
  have h₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ u (pairOfPantsOutputCylinder (smoothTransition (z.1 - 3 / 2), z.2))) :=
    hu.comp_contMDiff (contDiff_pairOfPantsOutputCylinder.comp
      ((smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).prodMk
        contDiff_snd)).contMDiff fun _ ↦ pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal _
  have h₃ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ u (endChart .inf (-endHeight z.1, z.2))) :=
    hu.comp_contMDiff ((contDiff_endChart .inf n).comp
      ((contDiff_endHeight.comp contDiff_fst).neg.prodMk contDiff_snd)).contMDiff
      fun z ↦ endChart_mem_thricePuncturedSphereReal (by simp [endHeight_nonneg])
  intro z
  rcases lt_or_ge z.1 (5 / 4) with hz | hz
  · refine (h₁ z).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hz)] with z' hz'
    exact sweepMap_of_le hz'.le
  rcases lt_or_ge z.1 3 with hz' | hz'
  · refine (h₂ z).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith : 1 < z.1)),
      continuous_fst.continuousAt.eventually (gt_mem_nhds hz')] with z' h₁ h₃
    exact sweepMap_of_mem h₁.le h₃.le
  · refine (h₃ z).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      (lt_mem_nhds (by linarith : 5 / 2 < z.1))] with z' hz''
    exact sweepMap_of_ge hz''.le

/-- The first coordinates of the points of a rectangle with ordered corners lie between those of
the corners. -/
private theorem fst_mem_Icc_of_mem {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {z : ℝ × ℝ}
    (hz : z ∈ [[(a, c).1, (b, d).1]] ×ˢ [[(a, c).2, (b, d).2]]) : a ≤ z.1 ∧ z.1 ≤ b := by
  rw [mem_prod, uIcc_of_le hab, uIcc_of_le hcd] at hz
  exact hz.1

variable [IsManifold I 1 M] {φ : RoughForm I M W 2}

/-- Up to the height `5/4` the integral over the smoothed sweep is that over the core chart, which
is constant beyond the height `1`. -/
private theorem rectangleIntegral_sweepMap_core (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    rectangleIntegral φ (sweepMap u) (0, 0) (5 / 4, 1) =
      rectangleIntegral φ (u ∘ pairOfPantsCoreChart) (0, 0) (1, 1) := by
  have hcore : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ pairOfPantsCoreChart) :=
    hu.comp_contMDiff contDiff_pairOfPantsCoreChart.contMDiff
      pairOfPantsCoreChart_mem_thricePuncturedSphereReal
  rw [rectangleIntegral_congr (v := u ∘ pairOfPantsCoreChart)
    fun z hz ↦ sweepMap_of_le (fst_mem_Icc_of_mem (by norm_num) zero_le_one hz).2]
  have e := rectangleIntegral_add_adjacent_fst hφ hcore ((0 : ℝ), (0 : ℝ))
    ((5 / 4 : ℝ), (1 : ℝ)) 1
  dsimp only at e
  rw [← e, rectangleIntegral_congr (a := (1, 0)) (b := (5 / 4, 1))
    (v := (fun t ↦ u (pairOfPantsCoreChart (1, t))) ∘ Prod.snd) fun z hz ↦ ?_,
    rectangleIntegral_comp_snd, add_zero]
  obtain ⟨s, t⟩ := z
  exact congrArg u
    (pairOfPantsCoreChart_mk_of_one_le (fst_mem_Icc_of_mem (by norm_num) zero_le_one hz).1 t)

/-- Between the heights `5/4` and `11/4` the smoothed sweep runs in the output circle, so its
integral vanishes. -/
private theorem rectangleIntegral_sweepMap_cylinder (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    rectangleIntegral φ (sweepMap u) (5 / 4, 0) (11 / 4, 1) = 0 := by
  have hcyl : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ pairOfPantsOutputCylinder) :=
    hu.comp_contMDiff contDiff_pairOfPantsOutputCylinder.contMDiff
      fun _ ↦ pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal _
  rw [rectangleIntegral_congr (v := (u ∘ pairOfPantsOutputCylinder) ∘
      Prod.map (fun s ↦ smoothTransition (s - 3 / 2)) id) fun z hz ↦ ?_,
    rectangleIntegral_comp_prodMap_of_contDiff (σ := fun s ↦ smoothTransition (s - 3 / 2)) hφ
      hcyl (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)),
    rectangleIntegral_comp_pairOfPantsOutputCylinder hu]
  have h := fst_mem_Icc_of_mem (by norm_num) zero_le_one hz
  exact sweepMap_of_mem (by linarith) (by linarith)

/-- From the height `11/4` to `T ≥ 9/2` the integral over the smoothed sweep is that over the
output end, read with the height `s ≥ 0` growing towards the puncture, on
`[0, T - 7/2] × [0, 1]`. -/
private theorem rectangleIntegral_sweepMap_end (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {T : ℝ} (hT : 9 / 2 ≤ T) :
    rectangleIntegral φ (sweepMap u) (11 / 4, 0) (T, 1) =
      rectangleIntegral φ (fun z ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (T - 7 / 2, 1) := by
  -- The output end read through `endClamp` is a `C¹` map of the whole plane.
  have hend : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ u (endChart .inf (-endClamp z.1, z.2)) :=
    hu.comp_contMDiff ((contDiff_endChart .inf 1).comp
      ((contDiff_endClamp.comp contDiff_fst).neg.prodMk contDiff_snd)).contMDiff
      endChart_endClamp_mem
  rw [rectangleIntegral_congr (v := (fun z : ℝ × ℝ ↦ u (endChart .inf (-endClamp z.1, z.2))) ∘
      Prod.map endHeight id) fun z hz ↦ ?_,
    rectangleIntegral_comp_prodMap_of_contDiff hφ hend contDiff_endHeight,
    endHeight_of_le (by norm_num), endHeight_of_ge hT]
  · refine rectangleIntegral_congr fun z hz ↦ ?_
    have h := fst_mem_Icc_of_mem (by linarith) zero_le_one hz
    simp [endClamp_of_nonneg h.1]
  · have h := fst_mem_Icc_of_mem (by linarith) zero_le_one hz
    simp [sweepMap_of_ge (by linarith : 5 / 2 ≤ z.1), endClamp_of_nonneg (endHeight_nonneg _)]

/-- **The integral of the smoothed sweep.** Beyond the height `9/2`, the integral of a continuous
form over the smoothed sweep of `u` on `[0, T] × [0, 1]` is its integral over the core chart plus
its integral over the output end, read with the height `s ≥ 0` growing towards the puncture, on
`[0, T - 7/2] × [0, 1]`. -/
private theorem rectangleIntegral_sweepMap (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {T : ℝ} (hT : 9 / 2 ≤ T) :
    rectangleIntegral φ (sweepMap u) (0, 0) (T, 1) =
      rectangleIntegral φ (u ∘ pairOfPantsCoreChart) (0, 0) (1, 1) +
        rectangleIntegral φ (fun z ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (T - 7 / 2, 1) := by
  have hW : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (sweepMap u) := contMDiff_sweepMap (n := 1) hu
  have e₁ := rectangleIntegral_add_adjacent_fst hφ hW ((0 : ℝ), (0 : ℝ)) (T, (1 : ℝ)) (5 / 4)
  have e₂ := rectangleIntegral_add_adjacent_fst hφ hW ((5 / 4 : ℝ), (0 : ℝ)) (T, (1 : ℝ)) (11 / 4)
  dsimp only at e₁ e₂
  rw [← e₁, ← e₂, rectangleIntegral_sweepMap_core hφ hu, rectangleIntegral_sweepMap_cylinder hφ hu,
    rectangleIntegral_sweepMap_end hφ hu hT, zero_add]

/-- For `S ≥ 0`, the integral of the pullback of a continuous form by the output end of `u` over
the rectangle `[0, S] × [0, 1]` is its rectangle integral. The output end is only `C¹` near the
half-plane `s ≥ 0`, so this compares it with the output end read through `endClamp`. -/
private theorem setIntegral_outputEnd_eq_rectangleIntegral (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Icc ((0 : ℝ), (0 : ℝ)) (S, 1), φ (u (endChart .inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] =
      rectangleIntegral φ (fun z ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (S, 1) := by
  set v : ℝ × ℝ → M := fun z ↦ u (endChart .inf (-z.1, z.2)) with hv
  set v' : ℝ × ℝ → M := fun z ↦ u (endChart .inf (-endClamp z.1, z.2)) with hv'
  have hv'd : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v' :=
    hu.comp_contMDiff ((contDiff_endChart .inf 1).comp
      ((contDiff_endClamp.comp contDiff_fst).neg.prodMk contDiff_snd)).contMDiff
      endChart_endClamp_mem
  -- The line `s = 0`, where `v` and `v'` may have different derivatives, is a null set.
  have hnull : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 := by
    rw [ae_iff]
    have hset : {z : ℝ × ℝ | ¬z.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ := by
      ext z
      simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [rectangleIntegral_congr (v := v') fun z hz ↦ ?_,
    ← IsSmoothForm.setIntegral_eq_rectangleIntegral hφ hv'd (Prod.mk_le_mk.2 ⟨hS, zero_le_one⟩)]
  · refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hnull] with z hz hzI
    have hpos : 0 < z.1 := lt_of_le_of_ne hzI.1.1 (Ne.symm hz)
    have heq : v =ᶠ[𝓝 z] v' := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hpos)] with z' hz'
      simp [hv, hv', endClamp_of_nonneg hz'.le]
    exact (mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) v φ z (1, 0) (0, 1)).symm.trans
      ((congrArg (fun η ↦ η ![(1, 0), (0, 1)]) (heq.mpullback_eq (I := 𝓘(ℝ, ℝ × ℝ)) φ)).trans
        (mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) v' φ z (1, 0) (0, 1)))
  · rw [mem_prod, uIcc_of_le hS, uIcc_of_le zero_le_one] at hz
    simp [hv, hv', endClamp_of_nonneg hz.1.1]

end Main

section Area

open CategoryTheory

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ V] {φ : RoughForm I M W 2} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {y : M} {γ : Path y y}

/-- **The area of a cap lifted along the core and the output end of a pair of pants.** Let `u` be
a smooth map of the pair of pants into a compact manifold whose loops along the output end
converge to `γ`, and whose output end `v (s, t) = u (φ_∞ (-s, t))` converges in `C¹`, read through
a chart `Φ`, to the loop `ξ` as `s → ∞`. Let `φ` be a closed `C¹` two-form. For raw caps `D₀`,
`D₁` of the loops of `u` along the input circles at height `0`, glue them side by side and lift the
result along the core and the output end of `u`. Then the integrals of `φ` over `v` on
`[0, S] × [0, 1]` converge as `S → ∞`, to the areas of `D₀` and `D₁` plus the integral of `u^* φ`
over the core `S₀ = TauCeti.ThricePuncturedSphere.truncation 0`, minus the area of the lifted
cap. -/
theorem RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (D₀ : RawCap (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)))
    (D₁ : RawCap (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) :
    Tendsto (fun S ↦ rectangleIntegral φ (fun z ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (S, 1))
      atTop (𝓝 (RawCap.area φ h₀ D₀ + RawCap.area φ h₁ D₁ +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        RawCap.area φ h (RawCap.transportAlong (pairOfPantsOutputHomotopy hu.continuousOn hγ)
          (RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁)))) := by
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  obtain ⟨G, hG, e⟩ := exists_transportAlong_pairOfPantsOutputHomotopy_eq hu.continuousOn hγ
    (RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁)
  -- Far out the smoothed sweep is the output end translated by `7/2` in the height.
  have hsrcW : ∀ᶠ s in atTop, ∀ t, sweepMap u (s, t) ∈ Φ.source := by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hsrc
    filter_upwards [eventually_ge_atTop (max (9 / 2) (s₀ + 7 / 2))] with s hs t
    rw [sweepMap_of_ge_nine_halves (le_of_max_le_left hs)]
    exact hs₀ _ (by linarith [le_of_max_le_right hs]) t
  have hconvW : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (sweepMap u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ sweepMap u) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
    intro ε hε
    set g : ℝ × ℝ → V := fun z ↦ Φ (u (endChart .inf (-z.1, z.2))) with hg
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hconv ε hε)
    filter_upwards [eventually_gt_atTop (max (9 / 2) (s₀ + 7 / 2))] with s hs t
    have hs₁ : 9 / 2 < s := (le_max_left _ _).trans_lt hs
    have heq : (Φ ∘ sweepMap u) =ᶠ[𝓝 (s, t)] fun z ↦ g (z + (-(7 / 2), 0)) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs₁)] with z hz
      simp only [comp_apply, sweepMap_of_ge_nine_halves hz.le, hg, Prod.fst_add, Prod.snd_add,
        add_zero, ← sub_eq_add_neg]
    rw [heq.fderiv_eq, fderiv_comp_add_right, sweepMap_of_ge_nine_halves hs₁.le]
    simpa [← sub_eq_add_neg] using
      hs₀ (s - 7 / 2) (by linarith [le_max_right (9 / 2) (s₀ + 7 / 2)]) t
  have hlim := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hφ hdφ
    (contMDiff_sweepMap (n := ⊤) hu) (fun z ↦ sweepMap_apply_add_one z) hξ hξp hξΦ hsrcW hconvW G
    (fun r t hr ↦ by rw [hG r t hr, sweepMap_max_zero]) h₀₁ h
    (RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁)
  rw [← e, RawCap.area_pantsGlue_inv_collaredTransHom hφ hdφ h₀₁ h₀ h₁] at hlim
  have hshift := (hlim.comp (tendsto_atTop_add_const_right atTop (7 / 2) tendsto_id)).sub_const
    (rectangleIntegral φ (u ∘ pairOfPantsCoreChart) (0, 0) (1, 1))
  rw [rectangleIntegral_comp_pairOfPantsCoreChart hφ₀ hu₁] at hshift
  convert hshift.congr' ?_ using 2
  · abel
  · filter_upwards [eventually_ge_atTop 1] with S hS
    rw [Function.comp_apply, id, rectangleIntegral_sweepMap hφ₀ hu₁ (by linarith),
      rectangleIntegral_comp_pairOfPantsCoreChart hφ₀ hu₁, add_sub_cancel_right]
    abel

/-- **The area of a cap lifted along the core and the output end of a pair of pants**, for an
integrable pullback. Under the hypotheses of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy`, if the pullback of `φ`
by the output end `v (s, t) = u (φ_∞ (-s, t))` is integrable over the half-cylinder
`[0, ∞) × [0, 1]`, then gluing raw caps `D₀`, `D₁` of the input loops at height `0` side by side and
lifting the result along the core and the output end of `u` gives a cap of area
`area D₀ + area D₁ + ∫_{S₀} u^* φ - ∫_{[0, ∞) × [0, 1]} v^* φ`. -/
theorem RawCap.area_transportAlong_pairOfPantsOutputHomotopy (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ φ (u (endChart .inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (D₀ : RawCap (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)))
    (D₁ : RawCap (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) :
    RawCap.area φ h (RawCap.transportAlong (pairOfPantsOutputHomotopy hu.continuousOn hγ)
        (RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁)) =
      RawCap.area φ h₀ D₀ + RawCap.area φ h₁ D₁ +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart .inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] := by
  -- The rectangles `[0, S] × [0, 1]` exhaust the half-cylinder.
  have hU : ⋃ S : ℝ, Icc ((0 : ℝ), (0 : ℝ)) (S, 1) = Ici 0 ×ˢ Icc 0 1 := by
    ext ⟨s, t⟩
    simp only [mem_iUnion, mem_Icc, Prod.mk_le_mk, mem_prod, mem_Ici]
    exact ⟨fun ⟨_, ⟨hs, ht⟩, _, ht'⟩ ↦ ⟨hs, ht, ht'⟩,
      fun ⟨hs, ht, ht'⟩ ↦ ⟨s, ⟨hs, ht⟩, le_rfl, ht'⟩⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume)
    (s := fun S : ℝ ↦ Icc ((0 : ℝ), (0 : ℝ)) (S, 1)) (fun _ ↦ measurableSet_Icc)
    (fun _ _ hab ↦ Icc_subset_Icc le_rfl ⟨hab, le_rfl⟩) (hU ▸ hint)
  rw [hU] at hlim
  have e := tendsto_nhds_unique (hlim.congr' ?_)
    (RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy hφ hdφ hu hγ hξ hξp hξΦ hsrc hconv
      h₀₁ h₀ h₁ h D₀ D₁)
  · rw [e]
    abel
  · filter_upwards [eventually_ge_atTop 0] with S hS
    exact setIntegral_outputEnd_eq_rectangleIntegral (hφ.of_le (by norm_num)) (hu.of_le (by simp))
      hS

end Area

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open Set Filter Function MeasureTheory CategoryTheory AlgebraicTopology HomotopyGroup
  ThricePuncturedSphere
open scoped Topology _root_.Manifold

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
  {y : M} {γ : Path y y}

/-- **The area of a cap class lifted along the core and the output end of a pair of pants.** Under
the hypotheses of `TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsOutputHomotopy`, gluing cap
classes `q₀`, `q₁` of the input loops at height `0` side by side and lifting the result along the
core and the output end of `u` gives a cap class of area
`area q₀ + area q₁ + ∫_{S₀} u^* σ - ∫_{[0, ∞) × [0, 1]} v^* σ`, where `v (s, t) = u (φ_∞ (-s, t))`
is the output end of `u`. -/
theorem area_transportAlong_pairOfPantsOutputHomotopy
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart .inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    (hωx : ∀ a, ω (hurewiczIntHom M (u (1 / 2, 0)) 1 a) = sphereIntegralHom (u (1 / 2, 0)) hσ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (q₀ : SphericalCapClass ω c (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)))
    (q₁ : SphericalCapClass ω c (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) :
    area hσ hdσ hωy h (transportAlong (pairOfPantsOutputHomotopy hu.continuousOn hγ)
        (pantsGlue (inv (Path.collaredTransHom _ _)) q₀ q₁)) =
      area hσ hdσ hωx h₀ q₀ + area hσ hdσ hωx h₁ q₁ +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart .inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] := by
  induction q₀ using induction_on with | h D₀ =>
  induction q₁ using induction_on with
  | h D₁ => rw [pantsGlue_mk, transportAlong_mk, area_mk, area_mk, area_mk,
      RawCap.area_transportAlong_pairOfPantsOutputHomotopy hσ hdσ hu hγ hξ hξp hξΦ hsrc hconv hint
        h₀₁ h₀ h₁ h D₀ D₁]

end TauCeti.Floer.SphericalCapClass
