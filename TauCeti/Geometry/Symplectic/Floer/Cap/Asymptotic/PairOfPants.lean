/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The area of caps glued along a pair of pants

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
`v` converge in `C¹` to a smooth loop (`TauCeti.Floer.HasLoopLimit`), as for a Floer solution at a
nondegenerate orbit. For raw caps `D₀`, `D₁` of the input loops at height `0`, the integrals of `φ`
over `v` on `[0, S] × [0, 1]` converge as `S → ∞`, and

`area D₀ + area D₁ + ∫_{S₀} u^* φ - area (transportAlong F (D₀ ⊔ D₁))
  = lim ∫_{[0, S] × [0, 1]} v^* φ`,

where `S₀ = TauCeti.ThricePuncturedSphere.truncation 0` is the core of `S`, `F` is the free homotopy
of the core and the output end, and `D₀ ⊔ D₁` is the side-by-side gluing
`TauCeti.Floer.RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁`
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy_of_hasLoopLimit`). The
limit laws of this file are stated in this form and, with the suffix `_of_hasLoopLimit` dropped, for
ends whose convergence is given through a chart `Φ` of `M`, which have loops converging in `C¹` by
`TauCeti.Floer.HasLoopLimit.of_partialDiffeomorph`. If `v^* φ` is integrable over the half-cylinder,
the limit is its integral there
(`TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsOutputHomotopy`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsOutputHomotopy`). So the
glued cap has the area of the two input caps plus the integral of `u^* φ` over the core, minus the
integral of `v^* φ` over the half-cylinder `[0, ∞) × [0, 1]`.

**The proof.** The cylinder traced by `F` is the output sweep
(`TauCeti.Floer.pairOfPantsOutputSweep`): it runs through the core chart, the output cylinder and
the output end in turn. It is continuous but not smooth where these pieces meet. Reparametrizing its
height by a function which pauses at each junction, where the cylinder is constant in the height,
makes it smooth; the reparametrization deforms the cylinder continuously with fixed asymptotic
loops, so the lifted cap does not change
(`TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`). The law for convergent ends
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_hasLoopLimit`)
applies to the smooth cylinder.
Its integral splits into that over the core chart, which is minus the integral of `u^* φ` over `S₀`
(`TauCeti.Floer.rectangleIntegral_comp_pairOfPantsCoreChart`), that over the output cylinder, which
vanishes since the output cylinder runs in a circle
(`TauCeti.Floer.rectangleIntegral_comp_pairOfPantsOutputCylinder`), and that over the output end,
which is that over `v` after a translation of the height. The area of the side-by-side gluing is the
sum of the areas (`TauCeti.Floer.RawCap.area_pantsGlue_inv_collaredTransHom`).

**The input ends.** Along an input end `q`, the half-cylinder of `u` at the heights `s ≥ 0` runs the
other way, from the asymptotic loop `γ_q` to the loop of `u` at height `0`
(`TauCeti.Floer.pairOfPantsInputHomotopy`). If the loops of `w (s, t) = u (φ_q (s, t))` converge in
`C¹`, the integrals of `w^* φ` over `[0, S] × [0, 1]` converge as `S → ∞` to the change of area of a
cap of `γ_q` lifted along the end
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit`); if
moreover `w^* φ` is integrable over `[0, ∞) × [0, 1]`, lifting a cap of `γ_q` along the end adds the
integral of `w^* φ` there to its area
(`TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsInputHomotopy`,
`TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsInputHomotopy`). This is the law for
convergent ends applied to the reversed homotopy, which runs from the loop at height `0` to `γ_q`,
with `w` read through the clamped end chart `TauCeti.Floer.endClampChart`, a smooth map of the whole
plane that agrees with `w` at the heights `s ≥ 0`; lifting back along the reversed homotopy undoes
the lift (`TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`).

**The glued cap.** Gluing cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` along the seamed pair of
pants of `u` is lifting them along the input ends, gluing them side by side and lifting the result
along the core and the output end
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`). Combining the two laws, the glued
cap class has area

`area κ₀ + area κ₁ + ∫_{end 0} u^* φ + ∫_{end 1} u^* φ + ∫_{S₀} u^* φ - ∫_{end ∞} u^* φ`

(`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`), each end read in its end
chart. This is the area term of the energy identity of a capped pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass`): the class
`A = (κ₀ ⊔_u κ₁) -ᵥ κ_∞` of `u` relative to cap classes of its three asymptotic orbits has area
this expression minus `area κ_∞` (`TauCeti.Floer.SphericalCapClass.area_sub_area`).

**The area of the pair of pants.** The truncation `S_R` of `S` is its core and its three end
annuli of heights between `0` and `R`, each read in its end chart, the output one with the height
reversed. So the limits along the three ends give the area of `u` as an improper integral: the
integrals of `u^* φ` over `S_R` converge as `R → ∞` to the area of the glued cap class minus the
areas of `κ₀` and `κ₁`
(`TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit`),
with no integrability of `u^* φ` assumed. When `u^* φ` is integrable over `S`, the glued cap class
therefore has area `area κ₀ + area κ₁ + ∫_S u^* φ`
(`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass`).

## Main results

* `TauCeti.Floer.exists_isSmoothBasedCap_pairOfPantsInputLoop`: the loop of a smooth pair of pants
  at height `0` of an input end has a smooth cap when the asymptotic loop is contractible.
* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy_of_hasLoopLimit`,
  `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy`: the integrals over
  the output end converge to the change of area of the glued cap.
* `TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsOutputHomotopy`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsOutputHomotopy`: for an
  integrable pullback over the output end, the area of the glued raw cap and cap class.
* `TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsInputHomotopy`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_pairOfPantsInputHomotopy`: for an
  integrable pullback over an input end, the area of a raw cap or cap class lifted along it.
* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit`,
  `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy`: the integrals over an
  input end converge to the change of area of a cap lifted along it.
* `TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`: the area of the cap class
  glued along the seamed pair of pants of `u`.
* `TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom`,
  `TauCeti.Floer.SphericalCapClass.tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit`:
  the integrals of `u^* φ` over the truncations of `S` converge to the area of the glued cap class
  minus the areas of the input cap classes.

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
private theorem pairOfPantsOutputSweep_sweepHeight_of_le {s : ℝ} (hs : s ≤ 5 / 4) (t : ℝ) :
    pairOfPantsOutputSweep (sweepHeight s, t) = pairOfPantsCoreChart (s, t) := by
  have h : sweepHeight s = min s 1 := by
    rw [sweepHeight, smoothTransition.zero_of_nonpos (by linarith), endHeight_of_le (by linarith)]
    ring
  rw [h, pairOfPantsOutputSweep_mk_of_le_one (min_le_right _ _)]
  rcases le_or_gt s 1 with h₁ | h₁
  · rw [min_eq_left h₁]
  · rw [min_eq_right h₁.le, pairOfPantsCoreChart_mk_of_one_le h₁.le]

/-- Between the heights `1` and `3` the smoothed sweep is the output cylinder, reparametrized. -/
private theorem pairOfPantsOutputSweep_sweepHeight_of_mem {s : ℝ} (hs₁ : 1 ≤ s) (hs₃ : s ≤ 3)
    (t : ℝ) : pairOfPantsOutputSweep (sweepHeight s, t) =
      pairOfPantsOutputCylinder (smoothTransition (s - 3 / 2), t) := by
  have h : sweepHeight s = 1 + smoothTransition (s - 3 / 2) := by
    rw [sweepHeight, min_eq_right hs₁, endHeight_of_le (by linarith), add_zero]
  have h₂ := smoothTransition.le_one (s - 3 / 2)
  rw [h]
  rcases (smoothTransition.nonneg (s - 3 / 2)).eq_or_lt with h₀ | h₀
  · rw [← h₀, add_zero, pairOfPantsOutputSweep_mk_of_le_one le_rfl,
      pairOfPantsOutputCylinder_mk_zero]
  · rw [pairOfPantsOutputSweep_mk_of_mem_Ioc ⟨by linarith, by linarith⟩, add_sub_cancel_left]

/-- From the height `5/2` on the smoothed sweep is the output end at the height `-endHeight s`. -/
private theorem pairOfPantsOutputSweep_sweepHeight_of_ge {s : ℝ} (hs : 5 / 2 ≤ s) (t : ℝ) :
    pairOfPantsOutputSweep (sweepHeight s, t) = endChart .inf (-endHeight s, t) := by
  have h : sweepHeight s = 2 + endHeight s := by
    rw [sweepHeight, min_eq_right (by linarith), smoothTransition.one_of_one_le (by linarith)]
    ring
  rw [h]
  rcases (endHeight_nonneg s).eq_or_lt with h₀ | h₀
  · rw [← h₀, add_zero, neg_zero, pairOfPantsOutputSweep_mk_of_mem_Ioc ⟨one_lt_two, le_rfl⟩]
    norm_num [pairOfPantsOutputCylinder_mk_one]
  · rw [pairOfPantsOutputSweep_mk_of_two_lt (by linarith)]
    congr 2
    ring

section Sweep

variable {X : Type*} {u : ℝ × ℝ → X}

/-- The cylinder of the core and the output end of `u`, with its height reparametrized by
`sweepHeight`. -/
private def sweepMap (u : ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  u (pairOfPantsOutputSweep (sweepHeight z.1, z.2))

private theorem sweepMap_of_le {z : ℝ × ℝ} (hz : z.1 ≤ 5 / 4) :
    sweepMap u z = u (pairOfPantsCoreChart z) :=
  congrArg u (pairOfPantsOutputSweep_sweepHeight_of_le hz z.2)

private theorem sweepMap_of_mem {z : ℝ × ℝ} (hz₁ : 1 ≤ z.1) (hz₃ : z.1 ≤ 3) :
    sweepMap u z = u (pairOfPantsOutputCylinder (smoothTransition (z.1 - 3 / 2), z.2)) :=
  congrArg u (pairOfPantsOutputSweep_sweepHeight_of_mem hz₁ hz₃ z.2)

private theorem sweepMap_of_ge {z : ℝ × ℝ} (hz : 5 / 2 ≤ z.1) :
    sweepMap u z = u (endChart .inf (-endHeight z.1, z.2)) :=
  congrArg u (pairOfPantsOutputSweep_sweepHeight_of_ge hz z.2)

/-- Far out, the smoothed sweep is the output end translated in the height. -/
private theorem sweepMap_of_ge_nine_halves {z : ℝ × ℝ} (hz : 9 / 2 ≤ z.1) :
    sweepMap u z = u (endChart .inf (-(z.1 - 7 / 2), z.2)) := by
  rw [sweepMap_of_ge (by linarith), endHeight_of_ge hz]

private theorem sweepMap_apply_add_one (z : ℝ × ℝ) : sweepMap u (z.1, z.2 + 1) = sweepMap u z := by
  exact congrArg u (pairOfPantsOutputSweep_apply_add_one _ _)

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
  u (pairOfPantsOutputSweep ((1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1, z.2))

/-- Up to the height `1` every member of the family is the cylinder of the core and the output
end. -/
private theorem sweepFamily_of_le_one (μ : unitInterval) {z : ℝ × ℝ} (hz : z.1 ≤ 1) :
    sweepFamily u μ z = u (pairOfPantsOutputSweep z) := by
  have h : (1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1 = z.1 := by
    rw [sweepHeight_of_le hz]
    ring
  rw [sweepFamily, h]

private theorem sweepFamily_of_ge (μ : unitInterval) {z : ℝ × ℝ} (hz : 9 / 2 ≤ z.1) :
    sweepFamily u μ z = u (endChart .inf (2 - z.1 + 3 / 2 * μ, z.2)) := by
  have hμ := μ.property.2
  have h : (1 - (μ : ℝ)) * z.1 + μ * sweepHeight z.1 = z.1 - 3 / 2 * μ := by
    rw [sweepHeight_of_ge hz]
    ring
  rw [sweepFamily, h, pairOfPantsOutputSweep_mk_of_two_lt (by linarith)]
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
    hu.comp_continuous (continuous_pairOfPantsOutputSweep.comp
      ((((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_fst.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_sweepHeight.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))) fun _ ↦
        pairOfPantsOutputSweep_mem_thricePuncturedSphereReal _
  have hloop (μ : unitInterval) (s : ℝ) : sweepFamily u μ (s, 0) = sweepFamily u μ (s, 1) :=
    congrArg u (by simpa using (pairOfPantsOutputSweep_apply_add_one _ 0).symm)
  -- Up to the height `1` every member is the output sweep, whose loops start at the collared
  -- concatenation of the input loops.
  have H₀ (μ : unitInterval) (t : unitInterval) :
      Tendsto (fun q : unitInterval × ℝ × ℝ ↦ sweepFamily u q.1 q.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
        (𝓝 ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
          (pairOfPantsInputLoop hu (q := .one) (by decide)) t)) := by
    refine ((tendsto_pairOfPantsOutputSweep_atBot hu t).comp tendsto_snd).congr' ?_
    filter_upwards [((eventually_le_atBot (1 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with q hq
    exact (sweepFamily_of_le_one q.1 hq).symm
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

/-- At a time `r ∈ (0, 1)`, the reversed input homotopy of an input end is the loop of `u` along
the end at the height `max (log (r / (1 - r))) 0`, read through the clamped end chart. -/
private theorem pairOfPantsInputHomotopy_symm_apply_of_mem_Ioo
    (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf) {y : X}
    {γ : Path y y}
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (r t : unitInterval) (hr : (r : ℝ) ∈ Ioo 0 1) :
    (pairOfPantsInputHomotopy hu hq hγ).symm (r, t) =
      (u ∘ endClampChart q) (max (Real.log (r / (1 - r))) 0, t) := by
  have hr' : ((unitInterval.symm r : unitInterval) : ℝ) ∈ Ioo 0 1 := by
    rw [unitInterval.coe_symm_eq]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [ContinuousMap.HomotopyWith.symm_apply, pairOfPantsInputHomotopy_apply_of_mem_Ioo hu hq hγ hr',
    Function.comp_apply, endClampChart_of_ne_inf_of_nonneg hq (le_max_right _ _)]
  -- The heights agree: `-log ((1 - r) / r) = log (r / (1 - r))`.
  congr 4
  simp [unitInterval.coe_symm_eq, ← Real.log_inv]

end Deformation

section Main

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {u : ℝ × ℝ → M}

/-- The output end of `u`, read with the height `s ≥ 0` growing towards the puncture through the
clamped end chart, is a `C^n` map of the whole plane. -/
private theorem contMDiff_comp_endClampChart_comp_neg {n : ℕ∞}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (u ∘ endClampChart .inf ∘ Prod.map Neg.neg id) :=
  (contMDiff_comp_endClampChart hu .inf).comp (contDiff_neg.prodMap contDiff_id).contMDiff

/-- The input end `q` of a `C¹` map of the pair of pants is `C¹` at the heights `s > 0`. -/
theorem contMDiffOn_comp_endChart_pos
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ endChart q) {z | 0 < z.1} :=
  hu.comp (contDiff_endChart q 1).contMDiff.contMDiffOn fun z hz ↦
    endChart_mem_thricePuncturedSphereReal_of_nonneg hq (le_of_lt hz) z.2

/-- The output end of a `C¹` map of the pair of pants, read with the height `s` growing towards the
puncture, is `C¹` at the heights `s > 0`. -/
theorem contMDiffOn_comp_endChart_inf_neg
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) {z | 0 < z.1} :=
  hu.comp ((contDiff_endChart .inf 1).comp
    (contDiff_neg.prodMap contDiff_id)).contMDiff.contMDiffOn fun z hz ↦
      endChart_mem_thricePuncturedSphereReal (by simpa using le_of_lt hz)

/-- For `s ≥ 0`, the clamped end chart of the output end at the height `-s` is its end chart. -/
private theorem endClampChart_inf_mk_neg {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    endClampChart .inf (-z.1, z.2) = endChart .inf (-z.1, z.2) :=
  endClampChart_of_nonneg (by simpa using hz)

/-- The integral of `φ` over the output end of `u` on `[0, -R] × [0, 1]` in its end chart is the
integral over the output end read with the height `s ≥ 0` growing towards the puncture, on
`[0, R] × [0, 1]`. -/
private theorem rectangleIntegral_comp_endChart_inf_eq {φ : RoughForm I M W 2}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {R : ℝ} (hR : 0 ≤ R) :
    rectangleIntegral φ (u ∘ endChart .inf) (0, 0) (-R, 1) =
      rectangleIntegral φ (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (R, 1) := by
  have h := rectangleIntegral_comp_prodMap_neg_id φ
    ((contMDiff_comp_endClampChart hu .inf).mdifferentiable one_ne_zero) (0, 0) (R, 1)
  simp only [neg_zero] at h
  -- On the two rectangles the clamped end chart is the end chart.
  rw [rectangleIntegral_congr (v := u ∘ endClampChart .inf) fun z hz ↦ ?_, ← h]
  · refine rectangleIntegral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hR] at hz
    exact congrArg u (endClampChart_inf_mk_neg hz.1.1)
  · rw [uIcc_of_ge (neg_nonpos.2 hR)] at hz
    rw [Function.comp_apply, Function.comp_apply, endClampChart_of_nonneg]
    rw [Puncture.endSign_inf]
    linarith [hz.1.2]

/-- The smoothed sweep of a smooth map of the pair of pants is smooth. -/
private theorem contMDiff_sweepMap {n : ℕ∞}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (sweepMap u) := by
  have h₁ := contMDiff_comp_pairOfPantsCoreChart hu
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

variable [IsManifold I 1 M] {φ : RoughForm I M W 2}

/-- Up to the height `5/4` the integral over the smoothed sweep is that over the core chart, which
is constant beyond the height `1`. -/
private theorem rectangleIntegral_sweepMap_core (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    rectangleIntegral φ (sweepMap u) (0, 0) (5 / 4, 1) =
      rectangleIntegral φ (u ∘ pairOfPantsCoreChart) (0, 0) (1, 1) := by
  rw [rectangleIntegral_congr (v := u ∘ pairOfPantsCoreChart) fun z hz ↦ sweepMap_of_le
    (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5 / 4)] using hz.1 : z.1 ∈ Icc _ _).2]
  have e := rectangleIntegral_add_adjacent_fst hφ (contMDiff_comp_pairOfPantsCoreChart hu)
    ((0 : ℝ), (0 : ℝ))
    ((5 / 4 : ℝ), (1 : ℝ)) 1
  dsimp only at e
  rw [← e, rectangleIntegral_congr (a := (1, 0)) (b := (5 / 4, 1))
    (v := (fun t ↦ u (pairOfPantsCoreChart (1, t))) ∘ Prod.snd) fun z hz ↦ ?_,
    rectangleIntegral_comp_snd, add_zero]
  obtain ⟨s, t⟩ := z
  exact congrArg u (pairOfPantsCoreChart_mk_of_one_le
    (by simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5 / 4)] using hz.1 : s ∈ Icc _ _).1 t)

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
  obtain ⟨h₁, h₂⟩ : z.1 ∈ Icc (5 / 4 : ℝ) (11 / 4) := by
    simpa only [uIcc_of_le (by norm_num : (5 / 4 : ℝ) ≤ 11 / 4)] using hz.1
  exact sweepMap_of_mem (by linarith) (by linarith)

/-- From the height `11/4` to `T ≥ 9/2` the integral over the smoothed sweep is that over the
output end, read with the height `s ≥ 0` growing towards the puncture, on
`[0, T - 7/2] × [0, 1]`. -/
private theorem rectangleIntegral_sweepMap_end (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {T : ℝ} (hT : 9 / 2 ≤ T) :
    rectangleIntegral φ (sweepMap u) (11 / 4, 0) (T, 1) =
      rectangleIntegral φ (fun z ↦ u (endChart .inf (-z.1, z.2))) (0, 0) (T - 7 / 2, 1) := by
  rw [rectangleIntegral_congr (v := (u ∘ endClampChart .inf ∘ Prod.map Neg.neg id) ∘
      Prod.map endHeight id) fun z hz ↦ ?_,
    rectangleIntegral_comp_prodMap_of_contDiff hφ (contMDiff_comp_endClampChart_comp_neg hu)
      contDiff_endHeight, endHeight_of_le (by norm_num), endHeight_of_ge hT]
  · refine rectangleIntegral_congr fun z hz ↦ ?_
    have h : z.1 ∈ Icc 0 (T - 7 / 2) := by
      simpa only [uIcc_of_le (by linarith : (0 : ℝ) ≤ T - 7 / 2)] using hz.1
    exact congrArg u (endClampChart_inf_mk_neg h.1)
  · have h : z.1 ∈ Icc (11 / 4) T := by
      simpa only [uIcc_of_le (by linarith : (11 / 4 : ℝ) ≤ T)] using hz.1
    rw [sweepMap_of_ge (by linarith [h.1] : 5 / 2 ≤ z.1)]
    exact congrArg u
      (endClampChart_inf_mk_neg (z := (endHeight z.1, z.2)) (endHeight_nonneg _)).symm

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

end Main

section InputLoop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Smooth caps of the input loops of a pair of pants.** Let `u` be a map of the pair of pants
into `M`, smooth on `S`, whose loops along the input end `q` converge to a null-homotopic loop `γ`.
Then the loop `t ↦ u (φ_q (0, t))` of `u` at height `0` of this end has a smooth based cap: it is
freely homotopic to `γ` along the end, and it has a smooth periodic extension. -/
theorem exists_isSmoothBasedCap_pairOfPantsInputLoop {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf) {y : M} {γ : Path y y}
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (h : γ.Homotopic (Path.refl y)) :
    ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v := by
  obtain ⟨D⟩ := RawCap.nonempty_iff.2 h
  refine exists_isSmoothBasedCap_iff.2 ⟨RawCap.nonempty_iff.1
    ⟨RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ) D⟩,
    fun t ↦ u (endChart q (0, t)), ?_, fun t ↦ by simp only [endChart_add_one],
    fun t ↦ (pairOfPantsInputLoop_apply _ _ t).symm⟩
  refine hu.comp_contMDiff ((contDiff_endChart q _).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff fun t ↦ ?_
  exact endChart_mem_thricePuncturedSphereReal_of_neg_log_two_lt (by
    simpa using Real.log_pos one_lt_two)

end InputLoop

section Area

open CategoryTheory

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M W 2} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {y : M} {γ : Path y y}

/-- **The area of a cap lifted along the core and the output end of a pair of pants.** Let `u` be
a smooth map of the pair of pants into a compact manifold whose loops along the output end
converge to `γ`, and let the loops of the output end `v (s, t) = u (φ_∞ (-s, t))` converge in `C¹`
to a smooth loop as `s → ∞` (`TauCeti.Floer.HasLoopLimit`). Let `φ` be a closed `C¹` two-form. For
raw caps `D₀`, `D₁` of the loops of `u` along the input circles at height `0`, glue them side by
side and lift the result along the core and the output end of `u`. Then the integrals of `φ` over
`v` on `[0, S] × [0, 1]` converge as `S → ∞`, to the areas of `D₀` and `D₁` plus the integral of
`u^* φ` over the core `S₀ = TauCeti.ThricePuncturedSphere.truncation 0`, minus the area of the
lifted cap. -/
theorem RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy_of_hasLoopLimit
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g : ℝ → M} (hg : HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2))) g)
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
  have hgW : HasLoopLimit I (sweepMap u) g :=
    (hg.comp_add_left (-(7 / 2))).congr (a := 9 / 2) fun s t hs ↦ by
      rw [sweepMap_of_ge_nine_halves hs.le, ← sub_eq_add_neg]
  have hlim := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_hasLoopLimit
    hφ hdφ (contMDiff_sweepMap (n := ⊤) hu) (fun z ↦ sweepMap_apply_add_one z) hgW G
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
          (RawCap.pantsGlue (inv (Path.collaredTransHom _ _)) D₀ D₁)))) :=
  RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy_of_hasLoopLimit hφ hdφ hu hγ
    (.of_partialDiffeomorph (contMDiffOn_comp_endChart_inf_neg (hu.of_le (by simp))) hξ hξp hξΦ
      hsrc hconv) h₀₁ h₀ h₁ h D₀ D₁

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
  have e := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy hφ hdφ hu hγ hξ hξp hξΦ hsrc hconv
      h₀₁ h₀ h₁ h D₀ D₁)
  · rw [e]
    abel
  · filter_upwards [eventually_ge_atTop 0] with S hS
    rw [id, Icc_prod_Icc]
    -- The output end agrees with its clamped reading, which is `C¹` on the plane, for `s ≥ 0`.
    exact (hφ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral_of_eqOn
      (contMDiff_comp_endClampChart_comp_neg (hu.of_le (by simp)))
      (Prod.mk_le_mk.2 ⟨hS, zero_le_one⟩) fun z hz ↦
        congrArg u (endClampChart_inf_mk_neg hz.1.1).symm

/-- **The area of a cap lifted along an input end of a pair of pants.** Let `u` be a smooth map
of the pair of pants into a compact manifold whose loops along the input end `q` converge to `γ`,
and converge in `C¹` to a smooth loop (`TauCeti.Floer.HasLoopLimit`), and let `φ` be a closed `C¹`
two-form. For a raw cap `D` of `γ`, the integrals of `φ` over the end `(s, t) ↦ u (φ_q (s, t))` on
`[0, S] × [0, 1]` converge as `S → ∞`, to the area of the cap lifted along the input end of `u` to
a cap of the loop of `u` at height `0`, minus the area of `D`. -/
theorem RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g : ℝ → M} (hg : HasLoopLimit I (u ∘ endChart q) g)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (h' : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v) (D : RawCap γ) :
    Tendsto (fun S ↦ rectangleIntegral φ (u ∘ endChart q) (0, 0) (S, 1)) atTop
      (𝓝 (RawCap.area φ h' (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ)
        D) - RawCap.area φ h D)) := by
  -- Read the end through the clamped end chart, a smooth map of the plane which agrees with the
  -- end at the heights `s ≥ 0`, and lift caps back along the reversed input homotopy, from the loop
  -- at height `0` to `γ`, where the law for convergent ends applies.
  have hgv : HasLoopLimit I (u ∘ endClampChart q) g := hg.congr (a := 0) fun s t hs ↦ by
    rw [Function.comp_apply, Function.comp_apply,
      endClampChart_of_ne_inf_of_nonneg hq (z := (s, t)) hs.le]
  have e := RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong_of_hasLoopLimit hφ hdφ
    (contMDiff_comp_endClampChart hu q)
    (fun z ↦ by rw [Function.comp_apply, Function.comp_apply, endClampChart_add_one]) hgv
    (pairOfPantsInputHomotopy hu.continuousOn hq hγ).symm
    (pairOfPantsInputHomotopy_symm_apply_of_mem_Ioo hu.continuousOn hq hγ) h' h
    (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ) D)
  rw [RawCap.transportAlong_symm_transportAlong] at e
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  refine rectangleIntegral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hS] at hz
  rw [Function.comp_apply, Function.comp_apply, endClampChart_of_ne_inf_of_nonneg hq hz.1.1]

/-- **The area of a cap lifted along an input end of a pair of pants.** Let `u` be a smooth map
of the pair of pants into a compact manifold whose loops along the input end `q` converge to `γ`,
and converge in `C¹`, read through a chart `Φ`, to the loop `ξ` as `s → ∞`, and let `φ` be a
closed `C¹` two-form. For a raw cap `D` of `γ`, the integrals of `φ` over the end
`(s, t) ↦ u (φ_q (s, t))` on `[0, S] × [0, 1]` converge as `S → ∞`, to the area of the cap lifted
along the input end of `u` to a cap of the loop of `u` at height `0`, minus the area of `D`. -/
theorem RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (s, t))) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (h' : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v) (D : RawCap γ) :
    Tendsto (fun S ↦ rectangleIntegral φ (u ∘ endChart q) (0, 0) (S, 1)) atTop
      (𝓝 (RawCap.area φ h' (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ)
        D) - RawCap.area φ h D)) :=
  RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit hφ hdφ hu hq hγ
    (.of_partialDiffeomorph (contMDiffOn_comp_endChart_pos (hu.of_le (by simp)) hq) hξ hξp hξΦ hsrc
      hconv) h h' D

/-- **The area of a cap lifted along an input end of a pair of pants**, for an integrable
pullback. Under the hypotheses of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy`, if the pullback of `φ`
by the end `(s, t) ↦ u (φ_q (s, t))` is integrable over the half-cylinder `[0, ∞) × [0, 1]`, then
lifting a raw cap of `γ` along the input end of `u` to a cap of the loop of `u` at height `0` adds
the integral of this pullback to its area. -/
theorem RawCap.area_transportAlong_pairOfPantsInputHomotopy (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (s, t))) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ φ (u (endChart q z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (h' : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v) (D : RawCap γ) :
    RawCap.area φ h' (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ) D) =
      RawCap.area φ h D + ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)] := by
  have e := tendsto_nhds_unique ((tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod tendsto_id
    measurableSet_Icc hint).congr' ?_)
    (RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy hφ hdφ hu hq hγ hξ hξp hξΦ hsrc
      hconv h h' D)
  · rw [e]
    abel
  · filter_upwards [eventually_ge_atTop 0] with S hS
    rw [id, Icc_prod_Icc]
    -- The end agrees with its clamped reading, which is `C¹` on the plane, for `s ≥ 0`.
    exact (hφ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral_of_eqOn
      (contMDiff_comp_endClampChart (hu.of_le (by simp)) q)
      (Prod.mk_le_mk.2 ⟨hS, zero_le_one⟩) fun z hz ↦
        congrArg u (endClampChart_of_ne_inf_of_nonneg hq hz.1.1).symm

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
  [NormedAddCommGroup V] [NormedSpace ℝ V]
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

/-- **The area of a cap class lifted along an input end of a pair of pants.** Under the hypotheses
of `TauCeti.Floer.RawCap.area_transportAlong_pairOfPantsInputHomotopy`, lifting a cap class of
the asymptotic loop `γ` of the input end `q` along the end to a cap class of the loop of `u` at
height `0` adds the integral of `σ` over the end `(s, t) ↦ u (φ_q (s, t))`, `s ≥ 0`, to its
area. -/
theorem area_transportAlong_pairOfPantsInputHomotopy
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    {q : Puncture} (hq : q ≠ .inf)
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart q (s, t))) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u ∘ endChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart q z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hωx : ∀ a, ω (hurewiczIntHom M (u (1 / 2, 0)) 1 a) = sphereIntegralHom (u (1 / 2, 0)) hσ hdσ a)
    (h : ∃ v, IsSmoothBasedCap I γ v)
    (h' : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v)
    (κ : SphericalCapClass ω c γ) :
    area hσ hdσ hωx h' (transportAlong (pairOfPantsInputHomotopy hu.continuousOn hq hγ) κ) =
      area hσ hdσ hωy h κ + ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart q) z (0, 1)] := by
  induction κ using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_pairOfPantsInputHomotopy hσ hdσ hu hq hγ hξ hξp hξΦ hsrc hconv
        hint h h' D]

/-- **The area of the cap class glued along a pair of pants.** Let `u` be a smooth map of the pair
of pants `S = ℂ ∖ {0, 1}` into a compact manifold whose loops along the input ends `0` and `1`
converge to `γ₀` and `γ₁` and along the output end to `γ`, each in `C¹` through a chart, and let
`σ` be a closed `C¹` two-form whose pullbacks by the three ends of `u` are integrable over the
half-cylinders `[0, ∞) × [0, 1]`. Glue cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` along the seamed
pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`) into a cap class of `γ`. Its area is

`area κ₀ + area κ₁ + ∫_{end 0} u^* σ + ∫_{end 1} u^* σ + ∫_{S₀} u^* σ - ∫_{end ∞} u^* σ`,

where `S₀` is the core `TauCeti.ThricePuncturedSphere.truncation 0` of `S` and the ends are read in
the end charts `φ_q`, the output end with the height `s ≥ 0` growing towards the puncture. The
four integrals are those of `u^* σ` over the two input ends, the core and the output end, the last
with the orientation of its reading reversed. -/
theorem area_pantsGlue_pairOfPantsHom {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hint₀ : IntegrableOn (fun z ↦ σ (u (endChart .zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .zero) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hint₁ : IntegrableOn (fun z ↦ σ (u (endChart .one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .one) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart .inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ hdσ a)
    (hωx : ∀ a, ω (hurewiczIntHom M (u (1 / 2, 0)) 1 a) = sphereIntegralHom (u (1 / 2, 0)) hσ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    area hσ hdσ hωy h (pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
        (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
        (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)) =
      area hσ hdσ hω₀ hc₀ κ₀ + area hσ hdσ hω₁ hc₁ κ₁ +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart .zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .zero) z (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart .one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart .one) z (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart .inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart .inf (-z.1, z.2))) z (0, 1)] := by
  -- Gluing along the seamed pair of pants is lifting along the input ends, gluing side by side and
  -- lifting along the core and the output end.
  rw [pantsGlue_pairOfPantsHom, Groupoid.inv_eq_inv,
    area_transportAlong_pairOfPantsOutputHomotopy hu hγ hξ hξp hξΦ hsrc hconv hint hωx hωy h₀₁ h₀ h₁
      h,
    area_transportAlong_pairOfPantsInputHomotopy hu (by decide) hγ₀ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀
      hint₀ hω₀ hωx hc₀ h₀,
    area_transportAlong_pairOfPantsInputHomotopy hu (by decide) hγ₁ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁
      hint₁ hω₁ hωx hc₁ h₁]
  abel

/-- **The area of a pair of pants is the change of area of its glued caps.** Let `u` be a smooth
map of the pair of pants `S = ℂ ∖ {0, 1}` into a compact manifold whose loops along the input ends
`0` and `1` converge to `γ₀` and `γ₁` and along the output end to `γ`, each in `C¹` to a smooth
loop (`TauCeti.Floer.HasLoopLimit`), and let `σ` be a closed `C¹` two-form. Glue cap classes `κ₀`
of `γ₀` and `κ₁` of `γ₁` along the seamed pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`)
into a cap class of `γ`. Then the integrals of `u^* σ` over the truncations `S_R` converge as
`R → ∞`, to the area of the glued cap class minus the areas of `κ₀` and `κ₁`. No integrability of
`u^* σ` over `S` is assumed, and the limit loops need not lie in charts. -/
theorem tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {g₀ g₁ g : ℝ → M} (hg₀ : HasLoopLimit I (u ∘ endChart .zero) g₀)
    (hg₁ : HasLoopLimit I (u ∘ endChart .one) g₁)
    (hg : HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2))) g)
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ hωy h (pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)) -
        area hσ hdσ hω₀ hc₀ κ₀ - area hσ hdσ hω₁ hc₁ κ₁)) := by
  have hσ₀ : IsSmoothForm I 0 σ := hσ.of_le (by norm_num)
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  -- Gluing along the seamed pair of pants is lifting along the input ends, gluing side by side and
  -- lifting along the core and the output end.
  rw [pantsGlue_pairOfPantsHom, Groupoid.inv_eq_inv]
  induction κ₀ using induction_on with | h D₀ =>
  induction κ₁ using induction_on with | h D₁ =>
  rw [transportAlong_mk, transportAlong_mk, pantsGlue_mk, transportAlong_mk, area_mk, area_mk,
    area_mk]
  -- The integrals over the three ends converge to the changes of area of the lifted caps.
  have hin₀ := RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit hσ hdσ hu
    (q := .zero) (by decide) hγ₀ hg₀ hc₀ h₀ D₀
  have hin₁ := RawCap.tendsto_rectangleIntegral_pairOfPantsInputHomotopy_of_hasLoopLimit hσ hdσ hu
    (q := .one) (by decide) hγ₁ hg₁ hc₁ h₁ D₁
  have hout := RawCap.tendsto_rectangleIntegral_pairOfPantsOutputHomotopy_of_hasLoopLimit hσ hdσ hu
    hγ hg h₀₁ h₀ h₁ h
    (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn (by decide) hγ₀) D₀)
    (RawCap.transportAlong (pairOfPantsInputHomotopy hu.continuousOn (by decide) hγ₁) D₁)
  have hlim := ((hin₀.add hin₁).sub hout).const_add
    (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
      σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
  convert hlim.congr' ?_ using 2
  · abel
  -- The truncation `S_R` is its core and its three end annuli, each read in its end chart.
  · filter_upwards [eventually_ge_atTop 0] with R hR
    rw [setIntegral_preimage_truncation_eq_neg_rectangleIntegral_add_sum hσ₀ hu₁ hR,
      rectangleIntegral_comp_pairOfPantsCoreChart hσ₀ hu₁, neg_neg]
    simp only [Puncture.sum_univ, Puncture.endSign_zero, Puncture.endSign_one,
      Puncture.endSign_inf, one_mul, neg_one_mul, one_smul, neg_smul]
    rw [rectangleIntegral_comp_endChart_inf_eq hu₁ hR]
    abel

/-- **The area of a pair of pants is the change of area of its glued caps.** Let `u` be a smooth
map of the pair of pants `S = ℂ ∖ {0, 1}` into a compact manifold whose loops along the input ends
`0` and `1` converge to `γ₀` and `γ₁` and along the output end to `γ`, each in `C¹` through a
chart, and let `σ` be a closed `C¹` two-form. Glue cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁` along
the seamed pair of pants of `u` (`TauCeti.Floer.pairOfPantsHom`) into a cap class of `γ`. Then the
integrals of `u^* σ` over the truncations `S_R` converge as `R → ∞`, to the area of the glued cap
class minus the areas of `κ₀` and `κ₁`. No integrability of `u^* σ` over `S` is assumed. -/
theorem tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom {V₀ V₁ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁]
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hω₀ : ∀ a, ω (hurewiczIntHom M y₀ 1 a) = sphereIntegralHom y₀ hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y₁ 1 a) = sphereIntegralHom y₁ hσ hdσ a)
    (hωy : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass ω c γ₀)
    (κ₁ : SphericalCapClass ω c γ₁) :
    Tendsto (fun R : ℝ ↦ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) atTop
      (𝓝 (area hσ hdσ hωy h (pantsGlue (pairOfPantsHom hu.continuousOn hγ₀ hγ₁ hγ)
          (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)) -
        area hσ hdσ hω₀ hc₀ κ₀ - area hσ hdσ hω₁ hc₁ κ₁)) :=
  have hu₁ := hu.of_le (m := 1) (by simp)
  tendsto_setIntegral_truncation_area_pantsGlue_pairOfPantsHom_of_hasLoopLimit hu hγ₀ hγ₁ hγ
    (.of_partialDiffeomorph (contMDiffOn_comp_endChart_pos hu₁ (by decide)) hξ₀ hξp₀ hξΦ₀ hsrc₀
      hconv₀)
    (.of_partialDiffeomorph (contMDiffOn_comp_endChart_pos hu₁ (by decide)) hξ₁ hξp₁ hξΦ₁ hsrc₁
      hconv₁)
    (.of_partialDiffeomorph (contMDiffOn_comp_endChart_inf_neg hu₁) hξ hξp hξΦ hsrc hconv) hω₀ hω₁
    hωy hc₀ hc₁ h₀₁ h₀ h₁ h κ₀ κ₁

end TauCeti.Floer.SphericalCapClass
