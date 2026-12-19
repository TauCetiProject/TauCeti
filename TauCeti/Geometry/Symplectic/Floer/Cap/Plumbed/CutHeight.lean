/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Center

/-!
# The class of a pair of pants capped by a plane at its output does not depend on the cut

The comparison between the pair-of-pants product and the quantum product caps the output end of
the pair of pants `S = ℂ ∖ {0, 1}` with a positive PSS plane. A member is a map `u` of `S ∪ {∞}`:
continuous on `S` and tending to a point `y` at `∞`. It is counted in the class of its receiving
half relative to the cap of its plane half, which cuts `u` along the circle `s_∞ = h` of the
output end (`TauCeti.Floer.outputReceivingHom`, `TauCeti.Floer.outputPlaneCap`), and that cut
depends on the height `h`. This file shows that the class does not depend on it.

Since `u` tends to `y` at `∞`, it is also a map of the pair of pants whose loops along the output
end converge to the constant loop at `y`
(`TauCeti.Floer.tendsto_comp_endChart_inf_of_tendsto_cocompact`), and that loop has the trivial
cap. The main result is that the class of the receiving half relative to the cap of the plane half
is the class of `u` as a pair of pants relative to the trivial cap at its output
(`TauCeti.Floer.SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue`). The
right side does not mention `h`, so two cut heights give the same class
(`SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_mk_outputPlaneCap_vsub_pantsGlue`, in
the namespace `TauCeti.Floer`).

By the splitting of a pair of pants along a circle of its output end
(`SphericalCapClass.pantsGlue_pairOfPantsHom_eq_transportAlong_pantsGlue_outputReceivingHom`, in
the namespace `TauCeti.Floer`), gluing cap classes along `u` is gluing them along the receiving
half and lifting the result along the part of the output end beyond the circle
(`TauCeti.Floer.outputEndHomotopy`). Lifting along it preserves differences of cap classes, so it
suffices that it lifts the cap of the plane half to the trivial cap
(`TauCeti.Floer.RawCap.transportAlong_outputEndHomotopy_outputPlaneCap_eq_id`). Both the plane
half and the reversed end cylinder sweep the outside of the circle from `∞` to the circle, through
the loops of `u` along the circles of the output end: the end cylinder at the heights `min s h`,
the plane half at the clamp heights of `s` (`TauCeti.Floer.endLoopMap_positive_outputPlaneMap`).
Both heights are at most `h`, both are `h` from the height `h` on and both are `s` up to the height
`h - 1`. So the straight-line deformation between them stays on the output end and keeps both ends
of the homotopy fixed, and transport along the deformed homotopies is constant
(`TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`).

## Main results

* `TauCeti.Floer.RawCap.transportAlong_outputEndHomotopy_outputPlaneCap_eq_id`: the cap of the
  plane half lifted along the end cylinder beyond the circle `s_∞ = h` is the trivial cap of the
  constant loop at `y`.
* `TauCeti.Floer.SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue`: the
  class of the receiving half relative to the cap of the plane half is the class of `u` as a pair
  of pants relative to the trivial cap at its output.
* `SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_mk_outputPlaneCap_vsub_pantsGlue`, in
  the namespace `TauCeti.Floer`: the class does not depend on the cut height.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  positive planes of the inverse PSS map and the comparison of the pair-of-pants product with the
  quantum product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### Sweeping the outside of the circle of the cut -/

section Sweep

variable {h : ℝ}

/-- The height of the straight-line deformation, with parameter `μ`, from the height `min s h` of
the end cylinder beyond the circle `s_∞ = h` to the clamp height of `s` of the plane half. -/
private def cutSweepHeight (h μ s : ℝ) : ℝ :=
  (1 - μ) * min s h + μ * inf.clampHeight (inf.endRadius h) (inf.endRadius (h - 1)) s

/-- For `μ ∈ [0, 1]` the deformation stays beyond the circle `s_∞ = h`. -/
private theorem cutSweepHeight_le {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (s : ℝ) :
    cutSweepHeight h μ s ≤ h := by
  have h₁ := clampHeight_le (q := inf) (by linarith : h - 1 ≤ h) s
  have h₂ := min_le_right s h
  rw [cutSweepHeight]
  nlinarith

/-- Up to the height `h - 1` the deformation is the identity, whatever its parameter. -/
private theorem cutSweepHeight_of_le (μ : ℝ) {s : ℝ} (hs : s ≤ h - 1) :
    cutSweepHeight h μ s = s := by
  rw [cutSweepHeight, min_eq_left (by linarith), clampHeight_eq_self_of_le (by linarith) hs]
  ring

/-- From the height `h` on the deformation is the height `h`, whatever its parameter. -/
private theorem cutSweepHeight_of_ge (μ : ℝ) {s : ℝ} (hs : h ≤ s) : cutSweepHeight h μ s = h := by
  rw [cutSweepHeight, min_eq_right hs, clampHeight_eq_of_ge (by linarith) hs]
  ring

/-- The deformation is continuous jointly in its parameter and the height. -/
private theorem continuous_cutSweepHeight : Continuous fun p : ℝ × ℝ ↦ cutSweepHeight h p.1 p.2 :=
  ((continuous_const.sub continuous_fst).mul (continuous_snd.min continuous_const)).add
    (continuous_fst.mul (((contDiff_clampHeight (inf.endRadius_pos h)).continuous (n := 0)).comp
      continuous_snd))

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

/-- The loops of `u` along the output end at the heights of the deformation are continuous jointly
in its parameter `μ ∈ [0, 1]` and the point of the cylinder. -/
private theorem continuous_cutSweep (hu : ContinuousOn u thricePuncturedSphereReal) (hh : h ≤ 0) :
    Continuous fun p : I × ℝ × ℝ ↦ u (endChart inf (cutSweepHeight h p.1 p.2.1, p.2.2)) :=
  hu.comp_continuous ((contDiff_endChart inf 0).continuous.comp
    ((continuous_cutSweepHeight.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd.fst)).prodMk continuous_snd.snd))
    fun p ↦ endChart_inf_mem_thricePuncturedSphereReal_of_nonpos
      ((cutSweepHeight_le p.1.property.1 p.1.property.2 _).trans hh) _

/-- As `s → -∞` the loops of the deformation converge to the constant loop at `y`, locally
uniformly in its parameter: up to the height `h - 1` they are the loops of `u` along the output
end. -/
private theorem tendsto_cutSweep_atBot {y : X} (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (μ t : I) :
    Tendsto (fun p : I × ℝ × ℝ ↦ u (endChart inf (cutSweepHeight h p.1 p.2.1, p.2.2)))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (Path.refl y t)) := by
  refine ((tendsto_comp_endChart_inf_of_tendsto_cocompact hy t).comp tendsto_snd).congr' ?_
  filter_upwards [((eventually_le_atBot (h - 1)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with p hp
  rw [Function.comp_apply, Function.comp_apply, cutSweepHeight_of_le _ hp]

/-- As `s → ∞` the loops of the deformation converge to the neck loop, locally uniformly in its
parameter: from the height `h` on they are the neck loop. -/
private theorem tendsto_cutSweep_atTop (hu : ContinuousOn u thricePuncturedSphereReal)
    (hh : h ≤ 0) (μ t : I) :
    Tendsto (fun p : I × ℝ × ℝ ↦ u (endChart inf (cutSweepHeight h p.1 p.2.1, p.2.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (outputNeckLoop hu hh t)) := by
  rw [outputNeckLoop_apply]
  refine (((continuous_apply_endChart_inf_of_nonpos hu hh).tendsto (t : ℝ)).comp
    (tendsto_snd.comp tendsto_snd)).congr' ?_
  filter_upwards [((eventually_ge_atTop h).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with p hp
  rw [Function.comp_apply, Function.comp_apply, cutSweepHeight_of_ge _ hp]

end Sweep

/-! ### The cap of the plane half and the end cylinder -/

namespace RawCap

variable {X : Type*} [TopologicalSpace X] {h : ℝ} {u : ℝ × ℝ → X}

/-- **The cap of the plane half lifted along the end cylinder is the trivial cap.** Let `u` be a
map continuous on the pair of pants and tending to `y` at `∞`, so that its loops along the output
end converge to the constant loop at `y`. The cap of the neck loop at the height `h ≤ 0` swept by
the plane half of `u` (`TauCeti.Floer.outputPlaneCap`), lifted along the part of the output end
beyond the circle `s_∞ = h` (`TauCeti.Floer.outputEndHomotopy`), is the trivial cap of the
constant loop at `y`. -/
theorem transportAlong_outputEndHomotopy_outputPlaneCap_eq_id
    (hu : ContinuousOn u thricePuncturedSphereReal) {y : X}
    (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (hh : h ≤ 0) :
    transportAlong (outputEndHomotopy hu hh (tendsto_comp_endChart_inf_of_tendsto_cocompact hy))
      (outputPlaneCap hu hy hh) = 𝟙 _ := by
  set E := outputEndHomotopy hu hh (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)
  -- The reversed end cylinder is the member `0` of the deformation, whose member `1` sweeps the
  -- cap of the plane half.
  obtain ⟨G, hG, hT⟩ := exists_transportAlong_eq_of_continuous
    (fun μ z ↦ u (endChart inf (cutSweepHeight h μ z.1, z.2))) (continuous_cutSweep hu hh)
    (fun μ s ↦ by simpa using congrArg u (endChart_add_one inf (cutSweepHeight h μ s) 0).symm)
    (tendsto_cutSweep_atBot hy) (tendsto_cutSweep_atTop hu hh) E.symm (fun ρ t hρ ↦ by
      have hσ : ((σ ρ : I) : ℝ) ∈ Ioo 0 1 := by
        rw [unitInterval.coe_symm_eq]
        exact ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
      rw [ContinuousMap.HomotopyWith.symm_apply, outputEndHomotopy_apply_of_mem_Ioo _ _ _ hσ,
        unitInterval.coe_symm_eq, sub_sub_cancel, ← Real.log_inv, inv_div]
      simp [cutSweepHeight]) (𝟙 _)
  have hP : outputPlaneCap hu hy hh = transportAlong G (𝟙 _) := by
    rw [outputPlaneCap_def, PSSPlane.rawCap_def]
    refine transportAlong_id_congr (outputPlaneMap_zero h u y) fun ρ t hρ ↦ ?_
    rw [PSSPlane.endLoopHomotopy_apply_of_mem_Ioo _ _ _ hρ, hG ρ t hρ]
    refine (PSSPlane.positive.endLoopMap_apply _ (Real.log (ρ / (1 - ρ)), (t : ℝ))).symm.trans ?_
    rw [endLoopMap_positive_outputPlaneMap]
    simp [cutSweepHeight]
  rw [hP, ← hT]
  simpa only [ContinuousMap.HomotopyWith.symm_symm] using
    transportAlong_symm_transportAlong E.symm (𝟙 _)

end RawCap

/-! ### The class of a pair of pants capped by a plane at its output -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {h h' : ℝ} {u : ℝ × ℝ → X}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
  (hu : ContinuousOn u thricePuncturedSphereReal) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
  (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))

/-- **A map capped by a positive plane at its output is a pair of pants with a constant output.**
Let `u` be a map continuous on the pair of pants, tending to `y` at `∞`, whose loops along the
inputs `0` and `1` converge to `γ₀` and `γ₁`. Cut it along the circle `s_∞ = h ≤ -1` of the output
end. Then the class of the receiving half relative to cap classes `q₀`, `q₁` of the inputs and to
the cap class of the plane half at its output is the class of `u` as a pair of pants relative to
`q₀`, `q₁` and the trivial cap class of the constant loop at `y`. -/
theorem mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue (hh : h ≤ -1)
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    mk ω c (outputPlaneCap hu hy (by linarith)) -ᵥ
        pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
          (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
          (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁) =
      mk ω c (𝟙 _) -ᵥ
        pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ (tendsto_comp_endChart_inf_of_tendsto_cocompact hy))
          (transport (pairOfPantsSeam hu (by decide) hγ₀
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)) q₀)
          (transport (pairOfPantsSeam hu (by decide) hγ₁
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)) q₁) := by
  rw [pantsGlue_pairOfPantsHom_eq_transportAlong_pantsGlue_outputReceivingHom hh hu hγ₀ hγ₁,
    ← RawCap.transportAlong_outputEndHomotopy_outputPlaneCap_eq_id hu hy (by linarith : h ≤ 0),
    ← transportAlong_mk, transportAlong_vsub_transportAlong]

/-- **The class of a map capped by a positive plane at its output does not depend on the cut.** For
two heights `h, h' ≤ -1`, the classes of the receiving halves of `u` cut along the circles
`s_∞ = h` and `s_∞ = h'`, relative to cap classes `q₀`, `q₁` of the inputs and to the cap classes
of the plane halves at their outputs, are the same. -/
theorem mk_outputPlaneCap_vsub_pantsGlue_eq_mk_outputPlaneCap_vsub_pantsGlue (hh : h ≤ -1)
    (hh' : h' ≤ -1) (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    mk ω c (outputPlaneCap hu hy (by linarith : h ≤ 0)) -ᵥ
        pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
          (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
          (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁) =
      mk ω c (outputPlaneCap hu hy (by linarith : h' ≤ 0)) -ᵥ
        pantsGlue (outputReceivingHom hu hh' hγ₀ hγ₁)
          (transport (outputReceivingSeam hu hh' (by decide) hγ₀) q₀)
          (transport (outputReceivingSeam hu hh' (by decide) hγ₁) q₁) := by
  rw [mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue,
    mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue]

end SphericalCapClass

end TauCeti.Floer
