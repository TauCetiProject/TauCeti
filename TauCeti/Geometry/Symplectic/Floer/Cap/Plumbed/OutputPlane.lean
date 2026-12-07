/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Clamp
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere

/-!
# A pair of pants capped by a positive plane at its output

The comparison between the pair-of-pants product and the quantum product caps the output end of
the pair of pants `S = ℂ ∖ {0, 1}` with a positive PSS plane: the plane `ℂ` with its pole at `0`
and an input end at `∞`, whose end loops `t ↦ v(exp (2π (s + i t)))` converge as `s → +∞`. In the
coordinate `w` of `ℂ` the result is `S ∪ {∞}`, and the pole of the plane is the point `∞`, an
ordinary point. The inversion `w ↦ 2 / w` (`TauCeti.ThricePuncturedSphere.Puncture.coordInv`)
carries the end lift of the plane onto that of the output end of `S`, circle by circle and angle by
angle (`TauCeti.Floer.PSSPlane.coordInv_inf_cylindricalEndLift_positive`). This file cuts a map
`u` of `S ∪ {∞}` along the circle `s_∞ = h` of the output end into its two halves, and constructs
the seamed pair of pants of the first and the cap of the second, as
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Plane` does for a negative plane in an input end.

The map `u` is continuous on `S` and tends to a point `y` at `∞`, along the cocompact filter.

* **The receiving half** `TauCeti.Floer.outputReceivingMap` is `u` with the outside of the circle
  `s_∞ = h` pushed onto that circle by a radial clamp about `0`. It is `u` on the disc bounded by
  the circle `s_∞ = h + 1` (`TauCeti.Floer.outputReceivingMap_eq_of_le`), which contains both
  input ends for `h ≤ -1`, and beyond the circle `s_∞ = h` it takes the values of `u` on that
  circle (`TauCeti.Floer.outputReceivingMap_endChart_of_le`). So it is a map of the pair of pants
  whose input loops are those of `u` and whose output loop is the **neck loop**
  `t ↦ u(φ_∞(h, t))` (`TauCeti.Floer.outputNeckLoop`), with its seamed pair of pants
  (`TauCeti.Floer.outputReceivingHom`, an instance of `TauCeti.Floer.pairOfPantsHom`).
* **The plane half** `TauCeti.Floer.outputPlaneMap` is `u` with the inside of the circle
  `s_∞ = h` pushed onto that circle, read through the inversion `w ↦ 2 / w`, and set to `y` at the
  pole `0`. It is continuous on the whole plane (`TauCeti.Floer.continuous_outputPlaneMap`), and
  its end loops as a positive plane are the neck loop from the height `h` on
  (`TauCeti.Floer.endLoopMap_positive_outputPlaneMap_of_le`). So it is a positive plane asymptotic
  to the neck loop, with its raw cap `TauCeti.Floer.outputPlaneCap`
  (`TauCeti.Floer.PSSPlane.rawCap`).

The class of `u`, relative to cap classes `q₀` and `q₁` of its input loops, is the class of the
receiving half with the cap class of the plane at its output. It is the class of the receiving half
relative to any cap class `r₀` of the neck loop, plus the class `[u_plane] -ᵥ r₀` of the plane
(`TauCeti.Floer.SphericalCapClass.productClass_outputReceivingHom_mk_outputPlaneCap`). With the
input planes of `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Plane`, these are the classes in
which a map of the sphere with three poles splits along its three necks into a pair of pants and
three PSS planes.

## Main definitions

* `TauCeti.Floer.outputReceivingMap`, `TauCeti.Floer.outputPlaneMap`: the two halves of a map of
  the pair of pants capped at its output.
* `TauCeti.Floer.outputNeckLoop`: the loop of the map along the circle `s_∞ = h`.
* `TauCeti.Floer.outputReceivingHom`: the seamed pair of pants of the receiving half.
* `TauCeti.Floer.outputPlaneCap`: the raw cap of the neck loop swept by the plane half, read as a
  positive plane.

## Main results

* `TauCeti.Floer.continuousOn_outputReceivingMap`,
  `TauCeti.Floer.tendsto_outputReceivingMap_endChart`,
  `TauCeti.Floer.tendsto_outputReceivingMap_endChart_inf`: the receiving half is a map of the pair
  of pants with the input loops of `u` and the neck loop at its output.
* `TauCeti.Floer.continuous_outputPlaneMap`,
  `TauCeti.Floer.tendsto_endLoopMap_positive_outputPlaneMap`: the plane half is a continuous map
  of the plane whose end loops converge to the neck loop.
* `TauCeti.Floer.SphericalCapClass.productClass_outputReceivingHom_mk_outputPlaneCap`: the class
  of the map is the class of the receiving half plus the class of the plane.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  positive planes of the inverse PSS map and the comparison of the pair-of-pants product with the
  quantum product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology Bornology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply realChart_equivRealProdCLM
  equivRealProdCLM_symm_realChart contDiffAt_realChart_of_real)
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### The end of the positive plane as the output end of the pair of pants -/

namespace PSSPlane

/-- The inversion `w ↦ 2 / w` carries the end lift of the positive plane onto the end lift of the
output end of the pair of pants. -/
theorem coordInv_inf_cylindricalEndLift_positive (z : ℂ) :
    inf.coordInv (positive.cylindricalEndLift z) = inf.cylindricalEndLift z := by
  rw [cylindricalEndLift_inf_eq, cylindricalEndLift_def, endSign_positive]
  push_cast
  ring_nf

end PSSPlane

/-! ### Radial clamps about `0` -/

section Clamp

/-- Pulling the outside of a circle of radius `a > b > 1` about `0` onto it, the identity on the
disc of radius `b`, keeps the points of the pair of pants `ℂ ∖ {0, 1}` in the pair of pants. -/
private theorem radialClamp_zero_ne_zero_and_ne_one {a b : ℝ} (hb : 1 < b) (hba : b < a) {w : ℂ}
    (hw : w ≠ 0 ∧ w ≠ 1) : radialClamp 0 a b w ≠ 0 ∧ radialClamp 0 a b w ≠ 1 := by
  rcases le_or_gt ‖w‖ b with h | h
  · rwa [radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by simpa using h))]
  · have hn := lt_norm_radialClamp_sub (c := (0 : ℂ)) hba (by simpa using h)
    rw [sub_zero] at hn
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h0, norm_zero] at hn
      linarith
    · rw [h1, norm_one] at hn
      linarith

/-- The circles `s_∞ = x ≤ 0` of the output end have radius at least `2`. -/
private theorem two_le_endRadius_inf {x : ℝ} (hx : x ≤ 0) : 2 ≤ inf.endRadius x := by
  rw [endRadius_def, endScale_inf, Complex.norm_ofNat]
  nlinarith [Real.one_le_exp (by nlinarith [Real.pi_pos] : 0 ≤ -(2 * π * x))]

/-- A radial clamp about `0` to the circle `s_∞ = h` moves the point `φ_∞(s, t)` of the output end,
on the side of that circle where the clamp is constant along its ray, onto `φ_∞(h, t)`. -/
private theorem realChart_radialClamp_endChart_inf {h b s : ℝ}
    (hs : (inf.endRadius s - inf.endRadius h) / (b - inf.endRadius h) ≤ 0) (t : ℝ) :
    realChart (radialClamp inf.endCenter (inf.endRadius h) b) (endChart inf (s, t)) =
      endChart inf (h, t) := by
  rw [endChart_mk, endChart_mk, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    radialClamp_cylindricalEndLift (by simpa using hs)]
  simp

/-- The inversion `w ↦ 2 / w`, read in real coordinates, sends the punctured neighbourhoods of `0`
to the point at infinity. -/
private theorem tendsto_realChart_coordInv_inf :
    Tendsto (realChart inf.coordInv) (𝓝[≠] 0) (cocompact (ℝ × ℝ)) := by
  have h₁ : Tendsto Complex.equivRealProdCLM.symm (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine (Complex.equivRealProdCLM.symm.toHomeomorph.map_punctured_nhds_eq 0).le.trans_eq ?_
    rw [ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
  have h₂ : Tendsto inf.coordInv (𝓝[≠] 0) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, coordInv_inf]
    refine ((tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).const_mul_atTop
      two_pos).congr fun w ↦ ?_
    simp [div_eq_mul_inv]
  have h₃ : Tendsto Complex.equivRealProdCLM (cobounded ℂ) (cocompact (ℝ × ℝ)) := by
    rw [Metric.cobounded_eq_cocompact]
    exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  exact (h₃.comp (h₂.comp h₁)).congr fun z ↦ (realChart_apply _ z).symm

end Clamp

/-! ### The two halves -/

section Halves

variable {X : Type*} [TopologicalSpace X] {h : ℝ} {u : ℝ × ℝ → X}

/-- The **receiving half** of a map `u` of the pair of pants capped at its output, as a map of the
pair of pants `S = ℂ ∖ {0, 1}`: `u` composed with the radial clamp about `0` which pulls the outside
of the circle `s_∞ = h` of the output end onto that circle and is the identity inside the circle
`s_∞ = h + 1`, in real coordinates. -/
def outputReceivingMap (h : ℝ) (u : ℝ × ℝ → X) : ℝ × ℝ → X :=
  u ∘ realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h + 1)))

/-- The **plane half** of a map `u` of the pair of pants capped at its output, with the value `y`
at the point `∞`, as a map of the plane: `u` composed with the radial clamp about `0` which pushes
the inside of the circle `s_∞ = h` of the output end onto that circle and is the identity outside
the circle `s_∞ = h - 1`, read through the inversion `w ↦ 2 / w`, and `y` at the pole `0`. -/
def outputPlaneMap (h : ℝ) (u : ℝ × ℝ → X) (y : X) : ℝ × ℝ → X :=
  Function.update (u ∘ realChart (radialClamp inf.endCenter (inf.endRadius h)
    (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) 0 y

omit [TopologicalSpace X] in
theorem outputReceivingMap_apply (h : ℝ) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    outputReceivingMap h u z =
      u (realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h + 1))) z) :=
  (rfl)

omit [TopologicalSpace X] in
/-- The plane half takes the value `y` at the pole. -/
@[simp]
theorem outputPlaneMap_zero (h : ℝ) (u : ℝ × ℝ → X) (y : X) : outputPlaneMap h u y 0 = y :=
  Function.update_self _ _ _

omit [TopologicalSpace X] in
/-- Off the pole, the plane half is `u` composed with the clamp, read through the inversion. -/
theorem outputPlaneMap_of_ne_zero (u : ℝ × ℝ → X) (y : X) {z : ℝ × ℝ} (hz : z ≠ 0) :
    outputPlaneMap h u y z = u (realChart (radialClamp inf.endCenter (inf.endRadius h)
      (inf.endRadius (h - 1))) (realChart inf.coordInv z)) :=
  Function.update_of_ne hz _ _

omit [TopologicalSpace X] in
/-- **The receiving half is `u` inside the clamp annulus**: it agrees with `u` at the points of `ℂ`
within the radius of the circle `s_∞ = h + 1` of `0`. -/
theorem outputReceivingMap_eq_of_le {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ inf.endRadius (h + 1)) :
    outputReceivingMap h u z = u z := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h + 1) (y := h)).2 (by linarith)
  rw [outputReceivingMap_apply, realChart_apply,
    radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by
      simp only [endCenter_inf, sub_zero]
      linarith)),
    ContinuousLinearEquiv.apply_symm_apply]

omit [TopologicalSpace X] in
/-- **The receiving half beyond the circle `s_∞ = h`**: at the height `s ≤ h` of the output end it
takes the value of `u` at the height `h`, at the same angle. -/
theorem outputReceivingMap_endChart_of_le {s : ℝ} (hs : s ≤ h) (t : ℝ) :
    outputReceivingMap h u (endChart inf (s, t)) = u (endChart inf (h, t)) := by
  rw [outputReceivingMap_apply, realChart_radialClamp_endChart_inf]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.2 ((inf.endRadius_le_endRadius_iff).2 hs))
    (sub_nonpos.2 ((inf.endRadius_le_endRadius_iff).2 (by linarith)))

omit [TopologicalSpace X] in
/-- **The end loops of the plane half from the height `h` on**: at the height `s ≥ h` of the plane
they take the value of `u` at the height `h` of the output end, at the same angle. -/
theorem endLoopMap_positive_outputPlaneMap_of_le (y : X) {s : ℝ} (hs : h ≤ s) (t : ℝ) :
    PSSPlane.positive.endLoopMap (outputPlaneMap h u y) (s, t) = u (endChart inf (h, t)) := by
  have hne : Complex.equivRealProdCLM (PSSPlane.positive.cylindricalEndLift
      (↑(PSSPlane.positive.endSign * s) + ↑t * Complex.I)) ≠ 0 := fun h0 ↦
    PSSPlane.positive.cylindricalEndLift_ne_zero _
      (Complex.equivRealProdCLM.injective (h0.trans (map_zero _).symm))
  rw [PSSPlane.endLoopMap_apply, outputPlaneMap_of_ne_zero u y hne, realChart_equivRealProdCLM,
    PSSPlane.coordInv_inf_cylindricalEndLift_positive, PSSPlane.endSign_positive, one_mul,
    ← endChart_mk, realChart_radialClamp_endChart_inf]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 ((inf.endRadius_le_endRadius_iff).2 hs))
    (sub_nonneg.2 ((inf.endRadius_le_endRadius_iff).2 (by linarith)))

variable (hu : ContinuousOn u thricePuncturedSphereReal)
include hu

/-- The loop `t ↦ u(φ_∞(h, t))` of `u` along the circle `s_∞ = h ≤ 0` is continuous. -/
private theorem continuous_apply_endChart_inf (hh : h ≤ 0) :
    Continuous fun t : ℝ ↦ u (endChart inf (h, t)) :=
  hu.comp_continuous ((contDiff_endChart inf 0).continuous.comp (by fun_prop))
    fun _ ↦ endChart_mem_thricePuncturedSphereReal (by simp; linarith)

/-- The **neck loop** of a map `u` of the pair of pants capped at its output: the loop
`t ↦ u(φ_∞(h, t))` of `u` along the circle `s_∞ = h` of the output end, where it is cut into its
receiving half and its plane half. -/
def outputNeckLoop (hh : h ≤ 0) :
    Path (u (endChart inf (h, 0))) (u (endChart inf (h, 0))) where
  toFun t := u (endChart inf (h, t))
  continuous_toFun := (continuous_apply_endChart_inf hu hh).comp continuous_subtypeVal
  source' := rfl
  target' := by simpa using congrArg u (endChart_add_one inf h 0)

@[simp]
theorem outputNeckLoop_apply (hh : h ≤ 0) (t : I) :
    outputNeckLoop hu hh t = u (endChart inf (h, t)) :=
  (rfl)

/-- The receiving half of a map continuous on the pair of pants is continuous on the pair of
pants. -/
theorem continuousOn_outputReceivingMap (hh : h ≤ -1) :
    ContinuousOn (outputReceivingMap h u) thricePuncturedSphereReal := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h + 1) (y := h)).2 (by linarith)
  have hb := two_le_endRadius_inf (x := h + 1) (by linarith)
  refine hu.comp (fun z hz ↦ ?_) fun z hz ↦ ?_
  · exact (contDiffAt_realChart_of_real (n := 0) (contDiffAt_radialClamp _ _ _
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf))).continuousAt.continuousWithinAt
  · rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart, endCenter_inf]
    exact radialClamp_zero_ne_zero_and_ne_one (by linarith) hab
      (mem_thricePuncturedSphereReal_iff.1 hz)

omit hu in
/-- **The receiving half along an input end.** If the loops of `u` along the input end `q` converge
to `γ`, so do those of the receiving half: on the part `s ≥ 0` of that end it is `u`. -/
theorem tendsto_outputReceivingMap_endChart (hh : h ≤ -1) {q : Puncture} (hq : q ≠ inf) {y : X}
    {γ : Path y y} {t : I} (hγ : Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Tendsto (outputReceivingMap h u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, outputReceivingMap_eq_of_le]
  rw [equivRealProdCLM_symm_endChart]
  -- the input ends lie within distance `1/2` of their centers, which lie within `1` of `0`
  have hd := norm_cylindricalEndLift_sub_endCenter q (Complex.equivRealProdCLM.symm z)
  have h₁ := endRadius_le_half hq (x := (Complex.equivRealProdCLM.symm z).re) (by simpa using hz)
  have h₂ := norm_endCenter_le_one q
  have h₃ := norm_sub_norm_le (q.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    q.endCenter
  have h₄ := two_le_endRadius_inf (x := h + 1) (by linarith)
  linarith

/-- **The receiving half along the output end converges to the neck loop**: beyond the circle
`s_∞ = h` its loops are the neck loop. -/
theorem tendsto_outputReceivingMap_endChart_inf (hh : h ≤ 0) (t : I) :
    Tendsto (outputReceivingMap h u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (outputNeckLoop hu hh t)) := by
  refine (((continuous_apply_endChart_inf hu hh).tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_le_atBot h).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, outputReceivingMap_endChart_of_le (u := u) hz]

omit hu in
/-- **The plane half is continuous at the pole**: near `0` the clamp is the identity, and the
inversion carries the punctured neighbourhoods of `0` to the point at infinity, where `u` tends to
`y`. -/
private theorem continuousAt_outputPlaneMap_zero {y : X}
    (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) : ContinuousAt (outputPlaneMap h u y) 0 := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h) (y := h - 1)).2 (by linarith)
  rw [outputPlaneMap, continuousAt_update_same]
  refine (hy.comp tendsto_realChart_coordInv_inf).congr' ?_
  have hr : 0 < 2 / inf.endRadius (h - 1) := div_pos two_pos (inf.endRadius_pos _)
  have hball : Complex.equivRealProdCLM.symm ⁻¹' Metric.ball 0 (2 / inf.endRadius (h - 1)) ∈
      𝓝 (0 : ℝ × ℝ) :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hr)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with w hw hwr
  have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := fun h0 ↦ hw (by
    rw [← Complex.equivRealProdCLM.apply_symm_apply w, h0, map_zero]
    exact Set.mem_singleton _)
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, realChart_apply
    (radialClamp _ _ _), radialClamp_of_one_le, ContinuousLinearEquiv.apply_symm_apply]
  -- the point `2 / w` lies outside the circle `s_∞ = h - 1`
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    lt_div_iff₀ (inf.endRadius_pos _)] at hwr
  have hle : inf.endRadius (h - 1) ≤ 2 / ‖Complex.equivRealProdCLM.symm w‖ := by
    rw [le_div_iff₀ (norm_pos_iff.2 hw')]
    linarith
  rw [equivRealProdCLM_symm_realChart, coordInv_inf, endCenter_inf, sub_zero, norm_div,
    Complex.norm_ofNat, one_le_div (by linarith)]
  linarith

/-- **The plane half is continuous off the pole**: there it is `u` composed with the clamp and the
inversion, and the clamp moves `2 / w` at least the radius `≥ 2` of the circle `s_∞ = h` away from
`0`, into the pair of pants. -/
private theorem continuousAt_outputPlaneMap_of_ne_zero (y : X) (hh : h ≤ 0) {z : ℝ × ℝ}
    (hz : z ≠ 0) : ContinuousAt (outputPlaneMap h u y) z := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h) (y := h - 1)).2 (by linarith)
  have ha := two_le_endRadius_inf hh
  have hw : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ hz (by
    rw [← Complex.equivRealProdCLM.apply_symm_apply z, h0, map_zero])
  have hc : inf.coordInv (Complex.equivRealProdCLM.symm z) ≠ 0 := by
    rw [coordInv_inf]
    exact div_ne_zero two_ne_zero hw
  -- the clamp moves `2 / w` at least the radius `≥ 2` of the circle `s_∞ = h` away from `0`
  have hmem : realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h - 1)))
      (realChart inf.coordInv z) ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart,
      equivRealProdCLM_symm_realChart, endCenter_inf]
    have hle := le_norm_radialClamp_sub (c := (0 : ℂ)) hab hc
    rw [sub_zero] at hle
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h0, norm_zero] at hle
      linarith
    · rw [h1, norm_one] at hle
      linarith
  have hinv : ContDiffAt ℝ 0 inf.coordInv (Complex.equivRealProdCLM.symm z) := by
    rw [coordInv_inf]
    exact (contDiffAt_const.div contDiffAt_id hw).restrict_scalars ℝ
  have hc₁ : ContinuousAt (realChart inf.coordInv) z :=
    (contDiffAt_realChart_of_real hinv).continuousAt
  have hc₂ : ContinuousAt (realChart (radialClamp inf.endCenter (inf.endRadius h)
      (inf.endRadius (h - 1)))) (realChart inf.coordInv z) :=
    (contDiffAt_realChart_of_real (n := 0) (contDiffAt_radialClamp _ _ _
      (by rwa [equivRealProdCLM_symm_realChart, endCenter_inf]))).continuousAt
  have hcont : ContinuousAt (u ∘ realChart (radialClamp inf.endCenter (inf.endRadius h)
      (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) z :=
    ((hu.continuousAt (isOpen_thricePuncturedSphereReal.mem_nhds hmem)).comp hc₂).comp hc₁
  refine hcont.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (Function.update_of_ne hw _ _).symm

/-- **The plane half of a map of the pair of pants capped at its output is a continuous map of the
plane.** If `u` is continuous on the pair of pants and tends to `y` at `∞`, then the plane half of
`u` with the value `y` at the pole is continuous on all of `ℂ`, the pole included. -/
theorem continuous_outputPlaneMap {y : X} (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (hh : h ≤ 0) : Continuous (outputPlaneMap h u y) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_outputPlaneMap_zero hy
  · exact continuousAt_outputPlaneMap_of_ne_zero hu y hh hz

/-- **The end loops of the plane half converge to the neck loop**: from the height `h` on they are
the neck loop. -/
theorem tendsto_endLoopMap_positive_outputPlaneMap (hh : h ≤ 0) (y : X) (t : I) :
    Tendsto (PSSPlane.positive.endLoopMap (outputPlaneMap h u y)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (outputNeckLoop hu hh t)) := by
  refine (((continuous_apply_endChart_inf hu hh).tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_ge_atTop h).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, endLoopMap_positive_outputPlaneMap_of_le (u := u) y hz]

/-- **The cap of the plane half.** For a map `u` of the pair of pants capped at its output, tending
to `y` at `∞`, the raw cap of the neck loop swept by the plane half of `u`, read as a positive
plane (`TauCeti.Floer.PSSPlane.rawCap`). -/
def outputPlaneCap {y : X} (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (hh : h ≤ 0) :
    RawCap (outputNeckLoop hu hh) :=
  PSSPlane.positive.rawCap (continuous_outputPlaneMap hu hy hh)
    (tendsto_endLoopMap_positive_outputPlaneMap hu hh y)

theorem outputPlaneCap_def {y : X} (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (hh : h ≤ 0) :
    outputPlaneCap hu hy hh =
      PSSPlane.positive.rawCap (continuous_outputPlaneMap hu hy hh)
        (tendsto_endLoopMap_positive_outputPlaneMap hu hh y) :=
  (rfl)

end Halves

/-! ### The seamed pair of pants of the receiving half -/

section Seams

variable {X : Type*} [TopologicalSpace X] {h : ℝ} {u : ℝ × ℝ → X}
  (hu : ContinuousOn u thricePuncturedSphereReal) (hh : h ≤ -1)
  {y₀ y₁ : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- The **seam of an input** of a map `u` of the pair of pants capped at its output, at the input
`q` along which the loops of `u` converge to `γ₀`: the seam of the receiving half
(`TauCeti.Floer.pairOfPantsSeam`) from `γ₀` to its output loop, the neck loop. -/
@[expose]
def outputReceivingSeam {q : Puncture} (hq : q ≠ inf)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))) :
    Path y₀ (u (endChart inf (h, 0))) :=
  pairOfPantsSeam (continuousOn_outputReceivingMap hu hh) hq
    (fun t ↦ tendsto_outputReceivingMap_endChart hh hq (hγ₀ t))
    (tendsto_outputReceivingMap_endChart_inf hu (by linarith))

theorem outputReceivingSeam_def {q : Puncture} (hq : q ≠ inf)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))) :
    outputReceivingSeam hu hh hq hγ₀ =
      pairOfPantsSeam (continuousOn_outputReceivingMap hu hh) hq
        (fun t ↦ tendsto_outputReceivingMap_endChart hh hq (hγ₀ t))
        (tendsto_outputReceivingMap_endChart_inf hu (by linarith)) :=
  (rfl)

/-- The **seamed pair of pants of the receiving half** of a map `u` of the pair of pants capped at
its output, whose loops along the inputs `0` and `1` converge to `γ₀` and `γ₁`: the seamed pair of
pants (`TauCeti.Floer.pairOfPantsHom`) of `TauCeti.Floer.outputReceivingMap`, from the neck loop to
the concatenation of `γ₀` and `γ₁` conjugated along their seams. -/
def outputReceivingHom
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    (⟨outputNeckLoop hu (by linarith)⟩ : FundamentalGroupoid (Ω X (u (endChart inf (h, 0))))) ⟶
      ⟨((outputReceivingSeam hu hh (by decide) hγ₀).conjLoop γ₀).trans
        ((outputReceivingSeam hu hh (by decide) hγ₁).conjLoop γ₁)⟩ :=
  pairOfPantsHom (continuousOn_outputReceivingMap hu hh)
    (fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₀ t))
    (fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₁ t))
    (tendsto_outputReceivingMap_endChart_inf hu (by linarith))

theorem outputReceivingHom_def
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    outputReceivingHom hu hh hγ₀ hγ₁ =
      pairOfPantsHom (continuousOn_outputReceivingMap hu hh)
        (fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₀ t))
        (fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₁ t))
        (tendsto_outputReceivingMap_endChart_inf hu (by linarith)) :=
  (rfl)

end Seams

/-! ### The class of a map capped at its output -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {h : ℝ} {u : ℝ × ℝ → X}
  (hu : ContinuousOn u thricePuncturedSphereReal) (hh : h ≤ -1)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y y₀ y₁ : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
  (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
  (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))

/-- **The class of a map capped by a plane at its output is the sum of the classes of its
halves.** Relative to cap classes `q₀` and `q₁` of the inputs, the class of the receiving half with
the cap class of the plane half at its output is the class of the receiving half relative to `q₀`,
`q₁` and a cap class `r₀` of the neck loop, plus the class `[u_plane] -ᵥ r₀` of the plane,
whatever `r₀` is. The instance argument, which makes the cap classes of the neck loop a torsor, is
always satisfied by `⟨outputPlaneCap hu hy _⟩`. -/
theorem productClass_outputReceivingHom_mk_outputPlaneCap
    [Nonempty (RawCap (outputNeckLoop hu (by linarith : h ≤ 0)))]
    (r₀ : SphericalCapClass ω c (outputNeckLoop hu (by linarith : h ≤ 0)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    productClass (fun q₀ q₁ ↦ pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
        (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
        (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁))
        q₀ q₁ (mk ω c (outputPlaneCap hu hy (by linarith))) =
      productClass (fun q₀ q₁ ↦ pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
          (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
          (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁)) q₀ q₁ r₀ +
        (mk ω c (outputPlaneCap hu hy (by linarith)) -ᵥ r₀) := by
  rw [productClass_def, productClass_def]
  exact (vsub_add_vsub_cancel _ r₀ _).symm.trans (add_comm _ _)

end SphericalCapClass

end TauCeti.Floer
