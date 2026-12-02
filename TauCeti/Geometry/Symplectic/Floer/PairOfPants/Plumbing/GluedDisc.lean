/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
import TauCeti.Analysis.InnerProductSpace.Radial.Clamp
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Truncation
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The caps of a plumbed four-punctured sphere

Plumb the output end at `∞` of a pair of pants `S'` into the input end `q ≠ ∞` of a pair of pants
`S`, along a neck of length `L > 4`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the four-punctured
sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, whose inputs are the two inputs of `S'`, read through `ψ`, and the
other input `r` of `S`, and whose output is that of `S`; these domains are the broken compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` of the pair-of-pants product. For a map `u` of `Σ_L` into a manifold,
this file glues caps of the loops of `u` along the inputs, carried along `u`, to a cap of its loop
along the output, and writes the area of `u` through these caps, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` do for one pair of pants. This is
the form in which the area term of the energy identity of a plumbed sphere enters capped Floer
theory (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CappedOrbit`).

**The caps.** Let `D₀`, `D₁` be discs of the loops of `u ∘ ψ` along the circles at height `0` of
the inputs of `S'`, sharing their seam. The disc glued from them along `u ∘ ψ`
(`TauCeti.Floer.pairOfPantsGluedDisc`), followed by `u ∘ ψ` along the end at `∞` of `S'` out to the
middle of the neck and then by `u` along the end `q` of `S` back to its circle at height `0`, is a
cap of the loop of `u` at height `0` of the end `q`: the **neck cap**
(`TauCeti.Floer.plumbedNeckCap`). For a disc `D` of the loop of `u` at height `0` of the end `r`,
sharing its seam with the neck cap, the disc glued from the neck cap and `D` along `u` is a cap of
the loop of `u` at height `0` of the output: the **output cap** (`TauCeti.Floer.plumbedGluedDisc`).
Both are `C¹` (`TauCeti.Floer.contMDiff_plumbedNeckCap`,
`TauCeti.Floer.contMDiff_plumbedGluedDisc`), and their areas are those of their pieces: the area
of the neck cap is that of `D₀` plus that of `D₁`, minus the areas of `u ∘ ψ` over the core of
`S'` and its neck annulus and of `u` over the neck annulus of `S`
(`TauCeti.Floer.rectangleIntegral_plumbedNeckCap`), and the area of the output cap is that of the
neck cap plus that of `D`, minus the area of `u` over the core of `S`
(`TauCeti.Floer.rectangleIntegral_plumbedGluedDisc`).

**The area through the caps.** The plumbed sphere is the part of `S` inside the middle circle
`s_q = L/2` of the neck together with the image under `ψ` of the part of `S'` outside the middle
circle `s_∞ = -L/2`; each of these is a core, a neck annulus and two ends. So, if `u^*ω` is
integrable over `Σ_L` for a smooth two-form `ω`,

`∫_{Σ_L} u^*ω = ω(D₀) + ω(D₁) + ω(D) - ω(output cap) + ∑ (areas of the four ends beyond height 0)`

(`TauCeti.Floer.setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc`).

**Clamping.** The area computations for one pair of pants
(`TauCeti.Floer.rectangleIntegral_pairOfPantsGluedDisc`,
`TauCeti.Floer.rectangleIntegral_comp_endAnnulusChart`) are stated for maps defined on the whole
pair of pants, while `u` is not defined at `ψ(1)`, inside the end `q` of `S`, and `u ∘ ψ` is not
defined at the preimage of the other input of `S`, far out on the end at `∞` of `S'`. The proofs
apply them to `u` composed with a radial clamp about the center of the end `q`
(`TauCeti.radialClamp`), which agrees with `u` where those computations look.

## Main definitions

* `TauCeti.Floer.plumbedNeckCap`: the cap of the receiving input `q`, carried through the neck.
* `TauCeti.Floer.plumbedGluedDisc`: the cap of the output glued from the caps of the inputs.

## Main results

* `TauCeti.Floer.contMDiff_plumbedNeckCap`, `TauCeti.Floer.rectangleIntegral_plumbedNeckCap`: the
  neck cap is `C¹`, with the area of its pieces.
* `TauCeti.Floer.contMDiff_plumbedGluedDisc`, `TauCeti.Floer.rectangleIntegral_plumbedGluedDisc`:
  the output cap is `C¹`, with the area of its pieces.
* `TauCeti.Floer.setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc`: the area of the
  plumbed sphere through the caps of its four ends.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the caps glued along pairs of pants.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on compositions of pair-of-pants products.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart contDiff_realChart contDiffAt_realChart_of_real
  equivRealProdCLM_symm_realChart)
open scoped Topology

namespace TauCeti.Floer

/-! ### Clamping a map of the plumbed sphere to maps of the two pairs of pants

A map `u` of the plumbed four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}` is not defined on the whole
receiving pair of pants `S`, which also contains `ψ(1)`, nor, through the plumbing map `ψ`, on the
whole inserted one, whose end at `∞` runs out to the other input of the receiving pair of pants.
The core and annulus computations of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus` are stated for maps defined on the whole
of `S`. Composing `u` with a radial clamp about the center `c_q` of the end `q` gives such maps,
which agree with `u` where those computations look. -/

variable {q : Puncture} {L : ℝ}

/-- The inner clamp radius `exp (-2π(L - 1)) / 2`, the radius of the circle `s_q = L - 1`. -/
private noncomputable def innerClampLow (L : ℝ) : ℝ := Real.exp (-(2 * π * (L - 1))) / 2

/-- The inner clamp threshold `exp (-2π(L/2 + 1)) / 2`, the radius of the circle
`s_q = L/2 + 1`. -/
private noncomputable def innerClampHigh (L : ℝ) : ℝ := Real.exp (-(2 * π * (L / 2 + 1))) / 2

private theorem innerClampLow_pos (L : ℝ) : 0 < innerClampLow L := by
  unfold innerClampLow; positivity

private theorem innerClampLow_lt_innerClampHigh (hL : 4 < L) :
    innerClampLow L < innerClampHigh L := by
  unfold innerClampLow innerClampHigh
  gcongr
  nlinarith [pi_pos]

private theorem innerClampHigh_lt_half (hL : 4 < L) : innerClampHigh L < 1 / 2 := by
  have : Real.exp (-(2 * π * (L / 2 + 1))) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [pi_pos])
  unfold innerClampHigh
  linarith

/-- The inner clamp of the plumbed sphere, in real coordinates: the radial clamp about `c_q`
which is the identity outside the circle `s_q = L/2 + 1` and pushes the disc inside the circle
`s_q = L - 1`, which contains `ψ(1)`, onto that circle. -/
private noncomputable def innerClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter (innerClampLow L) (innerClampHigh L))

/-- The inner clamp sends the receiving pair of pants into the plumbed four-punctured sphere. -/
private theorem innerClamp_mem_plumbedSphere (hq : q ≠ inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    (Complex.equivRealProdCLM.symm (innerClamp q L z) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (innerClamp q L z) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (innerClamp q L z) ≠ q.plumbingMap L 1 := by
  set w := Complex.equivRealProdCLM.symm z
  have hw : w ≠ 0 ∧ w ≠ 1 := mem_thricePuncturedSphereReal_iff.1 hz
  have hwc : w ≠ q.endCenter := ne_endCenter hw q
  have hab := innerClampLow_lt_innerClampHigh hL
  rw [innerClamp, equivRealProdCLM_symm_realChart]
  rcases le_or_gt (innerClampHigh L) ‖w - q.endCenter‖ with h | h
  · rw [radialClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr hw) (by
      unfold innerClampLow at hab
      linarith)
  · -- Inside the circle `s_q = L/2 + 1` the clamp lands between the two circles.
    have hg := clampRadius_mem_uIcc (innerClampLow L) (innerClampHigh L) ‖w - q.endCenter‖
    have hlow : innerClampLow L ≤
        clampRadius (innerClampLow L) (innerClampHigh L) ‖w - q.endCenter‖ := by
      rcases le_or_gt ‖w - q.endCenter‖ (innerClampLow L) with h' | h'
      · rw [clampRadius_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      · exact (uIcc_of_le h'.le ▸ hg).1
    have hhigh : clampRadius (innerClampLow L) (innerClampHigh L) ‖w - q.endCenter‖ <
        innerClampHigh L := by
      rcases le_total (innerClampLow L) ‖w - q.endCenter‖ with h' | h'
      · exact ((uIcc_of_le h' ▸ hg).2).trans_lt h
      · exact ((uIcc_of_ge h' ▸ hg).2).trans_lt hab
    have hn := norm_radialClamp_sub (a := innerClampLow L) (b := innerClampHigh L) hwc
    rw [abs_of_pos ((innerClampLow_pos L).trans_le hlow)] at hn
    have hc' : radialClamp q.endCenter (innerClampLow L) (innerClampHigh L) w ≠ q.endCenter := by
      intro he
      rw [he, sub_self, norm_zero] at hn
      linarith [innerClampLow_pos L]
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr
      (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq hc' (by
        rw [hn]; linarith [innerClampHigh_lt_half hL]))) (by rw [hn]; exact hlow)

/-- The inner clamp is smooth on the receiving pair of pants. -/
private theorem contDiffAt_innerClamp {n : ℕ∞} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ContDiffAt ℝ n (innerClamp q L) z :=
  contDiffAt_realChart_of_real
    (contDiffAt_radialClamp _ _ _ (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q))

/-- Outside the circle `s_q = L/2 + 1` the inner clamp is the identity near every point. -/
private theorem innerClamp_eventuallyEq (hL : 4 < L) {z : ℝ × ℝ}
    (hz : innerClampHigh L < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖) :
    innerClamp q L =ᶠ[𝓝 z] id := by
  have hab := innerClampLow_lt_innerClampHigh hL
  filter_upwards [(isOpen_lt continuous_const ((Complex.equivRealProdCLM.symm.continuous.sub
    continuous_const).norm)).mem_nhds hz] with y (hy : innerClampHigh L <
      ‖Complex.equivRealProdCLM.symm y - q.endCenter‖)
  rw [innerClamp, TauCeti.Complex.realChart_apply, radialClamp_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), ContinuousLinearEquiv.apply_symm_apply, id]

/-- Points of `S` at height at most `L/2` on the end `q` lie outside the circle `s_q = L/2 + 1`. -/
private theorem innerClampHigh_lt_norm_sub_endCenter (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzq : (positiveEndCoord q z).1 ≤ L / 2) :
    innerClampHigh L < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul,
    re_endCoord_le_iff hq (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)] at hzq
  refine lt_of_lt_of_le ?_ hzq
  unfold innerClampHigh
  gcongr
  nlinarith [pi_pos]

/-- The outer clamp radius `exp (-2π) / 2`, the radius of the circle `s_q = 1`. -/
private noncomputable def outerClampFar : ℝ := Real.exp (-(2 * π)) / 2

/-- The outer clamp threshold `exp (-2π(L/2 - 1)) / 2`, the radius of the circle
`s_q = L/2 - 1`. -/
private noncomputable def outerClampNear (L : ℝ) : ℝ := Real.exp (-(2 * π * (L / 2 - 1))) / 2

private theorem outerClampNear_pos (L : ℝ) : 0 < outerClampNear L := by
  unfold outerClampNear; positivity

private theorem outerClampNear_lt_outerClampFar (hL : 4 < L) :
    outerClampNear L < outerClampFar := by
  unfold outerClampNear outerClampFar
  have := Real.exp_lt_exp.2 (by nlinarith [pi_pos] :
    -(2 * π * (L / 2 - 1)) < -(2 * π))
  linarith

private theorem outerClampFar_lt_half : outerClampFar < 1 / 2 := by
  have : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [pi_pos])
  unfold outerClampFar
  linarith

/-- The disc of `ψ(1)` lies inside the circle `s_q = L/2 - 1`. -/
private theorem exp_div_two_le_outerClampNear (hL : 0 ≤ L) :
    Real.exp (-(2 * π * (L - 1))) / 2 ≤ outerClampNear L := by
  unfold outerClampNear
  gcongr
  nlinarith [pi_pos]

/-- The outer clamp of the plumbed sphere, in real coordinates of the inserted pair of pants: the
plumbing map `ψ` followed by the radial clamp about `c_q` which is the identity inside the circle
`s_q = L/2 - 1` and pulls the part of the plane outside the circle `s_q = 1`, which contains the
other input of the receiving pair of pants, onto that circle. -/
private noncomputable def outerClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter outerClampFar (outerClampNear L) ∘ q.plumbingMap L)

/-- The outer clamp sends the inserted pair of pants into the plumbed four-punctured sphere. -/
private theorem outerClamp_mem_plumbedSphere (hq : q ≠ inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    (Complex.equivRealProdCLM.symm (outerClamp q L z) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (outerClamp q L z) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (outerClamp q L z) ≠ q.plumbingMap L 1 := by
  set w := Complex.equivRealProdCLM.symm z
  have hw : w ≠ 0 ∧ w ≠ 1 := mem_thricePuncturedSphereReal_iff.1 hz
  have hpc : q.plumbingMap L w ≠ q.endCenter := fun h ↦
    hw.1 (q.plumbingMap_injective L (h.trans (q.plumbingMap_zero L).symm))
  have hab := outerClampNear_lt_outerClampFar hL
  have hfar := outerClampFar_lt_half
  have hnear := exp_div_two_le_outerClampNear (L := L) (by linarith)
  rw [outerClamp, equivRealProdCLM_symm_realChart, comp_apply]
  set ρ := ‖q.plumbingMap L w - q.endCenter‖
  rcases le_or_gt ρ (outerClampNear L) with h | h
  · rw [radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))]
    exact ⟨ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq hpc (by linarith),
      fun h1 ↦ hw.2 (q.plumbingMap_injective L h1)⟩
  · -- Outside the circle `s_q = L/2 - 1` the clamp lands between the two circles.
    have hg := clampRadius_mem_uIcc outerClampFar (outerClampNear L) ρ
    have hlow : outerClampNear L < clampRadius outerClampFar (outerClampNear L) ρ := by
      rcases le_or_gt outerClampFar ρ with h' | h'
      · rw [clampRadius_of_nonpos (div_nonpos_iff.2 (.inl ⟨by linarith, by linarith⟩))]
        exact hab
      · exact h.trans_le (uIcc_of_ge h'.le ▸ hg).1
    have hhigh : clampRadius outerClampFar (outerClampNear L) ρ ≤ outerClampFar := by
      rcases le_total outerClampFar ρ with h' | h'
      · rw [clampRadius_of_nonpos (div_nonpos_iff.2 (.inl ⟨by linarith, by linarith⟩))]
      · exact (uIcc_of_ge h' ▸ hg).2
    have hn := norm_radialClamp_sub (a := outerClampFar) (b := outerClampNear L) hpc
    rw [abs_of_pos ((outerClampNear_pos L).trans hlow)] at hn
    have hc' : radialClamp q.endCenter outerClampFar (outerClampNear L) (q.plumbingMap L w) ≠
        q.endCenter := by
      intro he
      rw [he, sub_self, norm_zero] at hn
      linarith [outerClampNear_pos L]
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr
      (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq hc' (by rw [hn]; linarith)))
      (by rw [hn]; linarith)

/-- The outer clamp is smooth on the inserted pair of pants. -/
private theorem contDiffAt_outerClamp {n : ℕ∞} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ContDiffAt ℝ n (outerClamp q L) z := by
  have hw := (mem_thricePuncturedSphereReal_iff.1 hz).1
  refine contDiffAt_realChart_of_real ((contDiffAt_radialClamp _ _ _ fun h ↦ hw ?_).comp _
    ((q.contDiff_plumbingMap L).restrict_scalars ℝ).contDiffAt)
  exact q.plumbingMap_injective L (h.trans (q.plumbingMap_zero L).symm)

/-- Inside the circle `s_q = L/2 - 1` the outer clamp is the plumbing map near every point. -/
private theorem outerClamp_eventuallyEq (hL : 4 < L) {z : ℝ × ℝ}
    (hz : ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ < outerClampNear L) :
    outerClamp q L =ᶠ[𝓝 z] realChart (q.plumbingMap L) := by
  have hab := outerClampNear_lt_outerClampFar hL
  have hc : Continuous fun y : ℝ × ℝ ↦
      ‖q.plumbingMap L (Complex.equivRealProdCLM.symm y) - q.endCenter‖ :=
    (((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).sub continuous_const).norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with y (hy :
    ‖q.plumbingMap L (Complex.equivRealProdCLM.symm y) - q.endCenter‖ < outerClampNear L)
  rw [outerClamp, TauCeti.Complex.realChart_apply, TauCeti.Complex.realChart_apply, comp_apply,
    radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))]

/-- Points of the inserted pair of pants at height at most `L/2` on its end at `∞` are sent by the
plumbing map inside the circle `s_q = L/2 - 1`. -/
private theorem norm_plumbingMap_sub_endCenter_lt_outerClampNear (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzi : (positiveEndCoord inf z).1 ≤ L / 2) :
    ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ < outerClampNear L := by
  set w := Complex.equivRealProdCLM.symm z
  have hw : w ≠ 0 ∧ w ≠ 1 := mem_thricePuncturedSphereReal_iff.1 hz
  have hpc : q.plumbingMap L w ≠ q.endCenter := fun h ↦
    hw.1 (q.plumbingMap_injective L (h.trans (q.plumbingMap_zero L).symm))
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at hzi
  have hre := re_endCoord_plumbingMap q L hw.1
  by_contra h
  have := (re_endCoord_le_iff hq hpc (r := L / 2 - 1)).2 (not_lt.1 h)
  linarith

/-- On the inserted pair of pants, a point of norm at most `2 exp (2πR)` lies at height at most `R`
on the end at `∞`. -/
private theorem fst_positiveEndCoord_inf_le_of_norm_le {R : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0)
    (h : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * Real.exp (2 * π * R)) :
    (positiveEndCoord inf z).1 ≤ R :=
  not_lt.1 fun h' ↦ (lt_fst_positiveEndCoord_inf_iff hz).1 h' |>.not_ge h

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- A map `Cⁿ` on the plumbed sphere, composed with the inner clamp, is `Cⁿ` on the receiving pair
of pants. -/
private theorem contMDiffOn_comp_innerClamp {n : ℕ∞} (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ innerClamp q L) thricePuncturedSphereReal := fun z hz ↦
  ((hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (innerClamp_mem_plumbedSphere hq hL hz))).comp z
      (contDiffAt_innerClamp hz).contMDiffAt).contMDiffWithinAt

/-- A map `Cⁿ` on the plumbed sphere, composed with the outer clamp, is `Cⁿ` on the inserted pair
of pants. -/
private theorem contMDiffOn_comp_outerClamp {n : ℕ∞} (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ outerClamp q L) thricePuncturedSphereReal := fun z hz ↦
  ((hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (outerClamp_mem_plumbedSphere hq hL hz))).comp z
      (contDiffAt_outerClamp hz).contMDiffAt).contMDiffWithinAt

omit [TopologicalSpace M] in
/-- At a point of the receiving pair of pants at height at most `L/2` on the end `q`, a map clamped
by the inner clamp agrees with the map near the point. -/
private theorem comp_innerClamp_eventuallyEq (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (hzq : (positiveEndCoord q z).1 ≤ L / 2) :
    u ∘ innerClamp q L =ᶠ[𝓝 z] u :=
  (innerClamp_eventuallyEq hL (innerClampHigh_lt_norm_sub_endCenter hq hz hzq)).fun_comp u

omit [TopologicalSpace M] in
/-- At a point of the inserted pair of pants at height at most `L/2` on its end at `∞`, a map
clamped by the outer clamp agrees with the map read through the plumbing map near the point. -/
private theorem comp_outerClamp_eventuallyEq (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (hzi : (positiveEndCoord inf z).1 ≤ L / 2) :
    u ∘ outerClamp q L =ᶠ[𝓝 z] u ∘ realChart (q.plumbingMap L) :=
  (outerClamp_eventuallyEq hL
    (norm_plumbingMap_sub_endCenter_lt_outerClampNear hq hz hzi)).fun_comp u

/-- The end annulus chart of `p` between heights `a, b ≥ 0` takes values in `S`, at heights
between `a` and `b` on the end `p`. -/
private theorem endAnnulusChart_mem_and_fst_positiveEndCoord_mem (p : Puncture) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ × ℝ) :
    endAnnulusChart p a b y ∈ thricePuncturedSphereReal ∧
      (positiveEndCoord p (endAnnulusChart p a b y)).1 ∈ uIcc a b := by
  have hmem := add_sub_mul_smoothTransition_mem_uIcc a b y.1
  rw [endAnnulusChart_apply, fst_positiveEndCoord, re_endCoord_endChart, endSign_mul_endSign_mul]
  refine ⟨endChart_mem_thricePuncturedSphereReal ?_, hmem⟩
  rw [endSign_mul_endSign_mul]
  rcases le_total a b with h | h
  · exact ha.trans (uIcc_of_le h ▸ hmem).1
  · exact hb.trans (uIcc_of_ge h ▸ hmem).1

/-- The loops of the ends at height `0` lie in the disc `‖w‖ ≤ 2`. -/
private theorem norm_symm_endChart_zero_le (p : Puncture) (t : ℝ) :
    ‖Complex.equivRealProdCLM.symm (endChart p (0, t))‖ ≤ 2 := by
  rw [endChart_mk, ContinuousLinearEquiv.symm_apply_apply]
  have h := p.norm_cylindricalEndLift_sub_endCenter ((0 : ℝ) + t * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_zero,
    neg_zero, Real.exp_zero, mul_one] at h
  have hc := p.norm_endCenter_le_one
  have hs : ‖p.endScale‖ ≤ 1 / 2 ∨ ‖p.endScale‖ = 2 := by cases p <;> simp
  have htri := norm_le_norm_add_norm_sub' (p.cylindricalEndLift ((0 : ℝ) + t * Complex.I))
    p.endCenter
  rcases hs with hs | hs
  · linarith
  · -- The output end at height `0` is the circle `‖w‖ = 2` about its center `0`.
    have : p = inf := by cases p <;> simp_all <;> norm_num at hs
    subst this
    simpa [endCenter_inf, hs] using h.le

/-! ### The caps of the plumbed sphere -/

/-- **The cap of the receiving input of a plumbed four-punctured sphere.** Plumb the output end of a
pair of pants into the input end `q` of another, along a neck of length `L`, through the plumbing
map `ψ`, and let `u` be a map of the plumbed sphere. From discs `D₀` and `D₁` ending at the loops of
`u ∘ ψ` along the circles at height `0` of the inputs of the inserted pair of pants, this is the
disc glued from them along `u ∘ ψ`, followed by `u ∘ ψ` along the annulus of the end at `∞` of the
inserted pair of pants out to the middle of the neck, and then by `u` along the annulus of the end
`q` of the receiving pair of pants back to its circle at height `0`
(`TauCeti.Floer.plumbedNeckCap_mk_one`). -/
noncomputable def plumbedNeckCap (q : Puncture) (L : ℝ) (D₀ D₁ u : ℝ × ℝ → M) : ℝ × ℝ → M :=
  rectangleTrans
    (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L)))
      (u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2)))
    (u ∘ endAnnulusChart q (L / 2) 0)

omit [TopologicalSpace M] in
theorem plumbedNeckCap_def (q : Puncture) (L : ℝ) (D₀ D₁ u : ℝ × ℝ → M) :
    plumbedNeckCap q L D₀ D₁ u =
      rectangleTrans
        (rectangleTrans (pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L)))
          (u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2)))
        (u ∘ endAnnulusChart q (L / 2) 0) :=
  (rfl)

omit [TopologicalSpace M] in
/-- The cap of the receiving input ends at the loop of `u` along the circle at height `0` of the
end `q`. -/
@[simp]
theorem plumbedNeckCap_mk_one (q : Puncture) (L : ℝ) (D₀ D₁ u : ℝ × ℝ → M) (t : ℝ) :
    plumbedNeckCap q L D₀ D₁ u (1, t) = u (endChart q (0, t)) := by
  rw [plumbedNeckCap_def, rectangleTrans_apply_one, comp_apply, endAnnulusChart_mk_one, mul_zero]

/-- **The cap of the output of a plumbed four-punctured sphere.** For discs `D₀`, `D₁` of the loops
of `u ∘ ψ` at height `0` along the inputs of the inserted pair of pants, and a disc `D` of the loop
of `u` at height `0` along the other input of the receiving pair of pants, the disc of the output
end loop glued along `u`, as in `TauCeti.Floer.pairOfPantsGluedDisc`, from the cap of the receiving
input `q` carried through the neck (`TauCeti.Floer.plumbedNeckCap`) and from `D`. -/
noncomputable def plumbedGluedDisc (q : Puncture) (L : ℝ) (D₀ D₁ D u : ℝ × ℝ → M) :
    ℝ × ℝ → M :=
  pairOfPantsGluedDisc (if q = zero then plumbedNeckCap q L D₀ D₁ u else D)
    (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) u

omit [TopologicalSpace M] in
theorem plumbedGluedDisc_def (q : Puncture) (L : ℝ) (D₀ D₁ D u : ℝ × ℝ → M) :
    plumbedGluedDisc q L D₀ D₁ D u =
      pairOfPantsGluedDisc (if q = zero then plumbedNeckCap q L D₀ D₁ u else D)
        (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) u :=
  (rfl)

omit [TopologicalSpace M] in
/-- The cap of the output ends at the loop of `u` along the circle at height `0` of the output
end. -/
@[simp]
theorem plumbedGluedDisc_mk_one (q : Puncture) (L : ℝ) (D₀ D₁ D u : ℝ × ℝ → M) (t : ℝ) :
    plumbedGluedDisc q L D₀ D₁ D u (1, t) = u (endChart inf (0, t)) :=
  pairOfPantsGluedDisc_mk_one _ _ u t

omit [TopologicalSpace M] in
/-- The inner clamp does not change `u` at points of `S` at height at most `L/2` on the end `q`. -/
private theorem comp_innerClamp_apply (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzq : (positiveEndCoord q z).1 ≤ L / 2) :
    u (innerClamp q L z) = u z :=
  (comp_innerClamp_eventuallyEq hq hL u hz hzq).eq_of_nhds

omit [TopologicalSpace M] in
/-- The outer clamp does not change `u ∘ ψ` at points of `S` at height at most `L/2` on the end
at `∞`. -/
private theorem comp_outerClamp_apply (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzi : (positiveEndCoord inf z).1 ≤ L / 2) :
    u (outerClamp q L z) = u (realChart (q.plumbingMap L) z) :=
  (comp_outerClamp_eventuallyEq hq hL u hz hzi).eq_of_nhds

/-- Points of the core `S₀` and of the output cylinder of the core chart lie at height at most `0`
on every end. -/
private theorem pairOfPantsCoreChart_mem_and_le (y : ℝ × ℝ) (p : Puncture) :
    pairOfPantsCoreChart y ∈ thricePuncturedSphereReal ∧
      (positiveEndCoord p (pairOfPantsCoreChart y)).1 ≤ 0 :=
  have h := mem_preimage_truncation_iff.1 (pairOfPantsCoreChart_mem_preimage_truncation y)
  ⟨h.1, h.2 p⟩

private theorem pairOfPantsOutputCylinder_fst_positiveEndCoord_le (hq : q ≠ inf) (y : ℝ × ℝ) :
    (positiveEndCoord inf (pairOfPantsOutputCylinder y)).1 ≤ 0 ∧
      (positiveEndCoord q (pairOfPantsOutputCylinder y)).1 ≤ 0 := by
  have hn := norm_symm_pairOfPantsOutputCylinder y
  have h0 : Complex.equivRealProdCLM.symm (pairOfPantsOutputCylinder y) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hn; norm_num at hn
  refine ⟨fst_positiveEndCoord_inf_le_of_norm_le h0 (by rw [hn]; simp), ?_⟩
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  refine re_endCoord_nonpos_of_le_norm_sub_endCenter hq ?_
  have := norm_sub_norm_le (Complex.equivRealProdCLM.symm (pairOfPantsOutputCylinder y))
    q.endCenter
  linarith [q.norm_endCenter_le_one]

omit [TopologicalSpace M] in
/-- The disc glued along `u ∘ ψ` only sees `u ∘ ψ` where the outer clamp does not change it. -/
private theorem pairOfPantsGluedDisc_comp_outerClamp (hq : q ≠ inf) (hL : 4 < L)
    (D₀ D₁ u : ℝ × ℝ → M) :
    pairOfPantsGluedDisc D₀ D₁ (u ∘ outerClamp q L) =
      pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L)) := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have hcore : (u ∘ outerClamp q L) ∘ pairOfPantsCoreChart =
      (u ∘ realChart (q.plumbingMap L)) ∘ pairOfPantsCoreChart := funext fun y ↦ by
    have h := pairOfPantsCoreChart_mem_and_le y inf
    exact comp_outerClamp_apply hq hL u h.1 (h.2.trans hL2)
  have hout : (u ∘ outerClamp q L) ∘ pairOfPantsOutputCylinder =
      (u ∘ realChart (q.plumbingMap L)) ∘ pairOfPantsOutputCylinder := funext fun y ↦
    comp_outerClamp_apply hq hL u (pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal y)
      ((pairOfPantsOutputCylinder_fst_positiveEndCoord_le hq y).1.trans hL2)
  rw [pairOfPantsGluedDisc_def, pairOfPantsGluedDisc_def, hcore, hout]

omit [TopologicalSpace M] in
/-- The disc glued along `u` only sees `u` where the inner clamp does not change it. -/
private theorem pairOfPantsGluedDisc_comp_innerClamp (hq : q ≠ inf) (hL : 4 < L)
    (D₀ D₁ u : ℝ × ℝ → M) :
    pairOfPantsGluedDisc D₀ D₁ (u ∘ innerClamp q L) = pairOfPantsGluedDisc D₀ D₁ u := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have hcore : (u ∘ innerClamp q L) ∘ pairOfPantsCoreChart = u ∘ pairOfPantsCoreChart :=
    funext fun y ↦ by
      have h := pairOfPantsCoreChart_mem_and_le y q
      exact comp_innerClamp_apply hq hL u h.1 (h.2.trans hL2)
  have hout : (u ∘ innerClamp q L) ∘ pairOfPantsOutputCylinder = u ∘ pairOfPantsOutputCylinder :=
    funext fun y ↦
      comp_innerClamp_apply hq hL u (pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal y)
        ((pairOfPantsOutputCylinder_fst_positiveEndCoord_le hq y).2.trans hL2)
  rw [pairOfPantsGluedDisc_def, pairOfPantsGluedDisc_def, hcore, hout]

omit [TopologicalSpace M] in
/-- Along the annulus of the end at `∞` of the inserted pair of pants out to the middle of the neck,
the outer clamp does not change `u ∘ ψ`. -/
private theorem comp_outerClamp_comp_endAnnulusChart (hq : q ≠ inf) (hL : 4 < L)
    (u : ℝ × ℝ → M) :
    u ∘ outerClamp q L ∘ endAnnulusChart inf 0 (L / 2) =
      u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2) := by
  funext y
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have h := endAnnulusChart_mem_and_fst_positiveEndCoord_mem inf le_rfl hL2 y
  simp only [comp_apply]
  exact comp_outerClamp_apply hq hL u h.1 (uIcc_of_le hL2 ▸ h.2).2

omit [TopologicalSpace M] in
/-- Along the annulus of the end `q` of the receiving pair of pants between the middle of the neck
and the height `0`, the inner clamp does not change `u`. -/
private theorem comp_innerClamp_comp_endAnnulusChart (hq : q ≠ inf) (hL : 4 < L)
    (u : ℝ × ℝ → M) :
    u ∘ innerClamp q L ∘ endAnnulusChart q (L / 2) 0 = u ∘ endAnnulusChart q (L / 2) 0 := by
  funext y
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have h := endAnnulusChart_mem_and_fst_positiveEndCoord_mem q hL2 le_rfl y
  simp only [comp_apply]
  exact comp_innerClamp_apply hq hL u h.1 (uIcc_of_ge hL2 ▸ h.2).2

/-- The circle at height `0` of an end lies in `S`, at height at most `0` on the end at `∞` and at
height `0` on its own end. -/
private theorem endChart_zero_mem_and (p : Puncture) (t : ℝ) :
    endChart p (0, t) ∈ thricePuncturedSphereReal ∧
      (positiveEndCoord inf (endChart p (0, t))).1 ≤ 0 ∧
      (positiveEndCoord p (endChart p (0, t))).1 = 0 := by
  have hS : endChart p (0, t) ∈ thricePuncturedSphereReal :=
    endChart_mem_thricePuncturedSphereReal (by simp)
  refine ⟨hS, fst_positiveEndCoord_inf_le_of_norm_le (mem_thricePuncturedSphereReal_iff.1 hS).1
    (by simpa using norm_symm_endChart_zero_le p t), ?_⟩
  rw [fst_positiveEndCoord, re_endCoord_endChart, mul_zero]

/-- The circles at height `0` of the three ends lie at height at most `0` on a finite end `q`. -/
private theorem fst_positiveEndCoord_endChart_zero_le (hq : q ≠ inf) (p : Puncture) (t : ℝ) :
    (positiveEndCoord q (endChart p (0, t))).1 ≤ 0 := by
  rcases eq_or_ne p q with rfl | hpq
  · exact (endChart_zero_mem_and p t).2.2.le
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
  refine re_endCoord_nonpos_of_le_norm_sub_endCenter hq ?_
  have hw : ‖Complex.equivRealProdCLM.symm (endChart p (0, t)) - p.endCenter‖ = ‖p.endScale‖ := by
    rw [endChart_mk, ContinuousLinearEquiv.symm_apply_apply, norm_cylindricalEndLift_sub_endCenter]
    simp
  rcases eq_or_ne p inf with rfl | hp
  · -- The circle at height `0` of the output end is the circle `‖w‖ = 2`.
    rw [endCenter_inf, sub_zero, endScale_inf, show ‖(2 : ℂ)‖ = 2 by norm_num] at hw
    have := norm_sub_norm_le (Complex.equivRealProdCLM.symm (endChart inf (0, t))) q.endCenter
    linarith [q.norm_endCenter_le_one]
  · have := one_sub_norm_sub_endCenter_le hp hq hpq.symm
      (Complex.equivRealProdCLM.symm (endChart p (0, t)))
    rw [hw, norm_endScale hp] at this
    linarith

omit [TopologicalSpace M] in
/-- The outer clamp does not change `u ∘ ψ` on the circles at height `0` of the ends. -/
private theorem comp_outerClamp_endChart_zero (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    (p : Puncture) (t : ℝ) :
    (u ∘ outerClamp q L) (endChart p (0, t)) =
      u (realChart (q.plumbingMap L) (endChart p (0, t))) :=
  comp_outerClamp_apply hq hL u (endChart_zero_mem_and p t).1
    ((endChart_zero_mem_and p t).2.1.trans (by linarith))

omit [TopologicalSpace M] in
/-- The inner clamp does not change `u` on the circles at height `0` of the ends. -/
private theorem comp_innerClamp_endChart_zero (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    (p : Puncture) (t : ℝ) :
    (u ∘ innerClamp q L) (endChart p (0, t)) = u (endChart p (0, t)) :=
  comp_innerClamp_apply hq hL u (endChart_zero_mem_and p t).1
    ((fst_positiveEndCoord_endChart_zero_le hq p t).trans (by linarith))

/-- The three pieces of the cap of the receiving input are `C¹`, and they meet. -/
private theorem plumbedNeckCap_pieces (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t)))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L))) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1
        (u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ endAnnulusChart q (L / 2) 0) ∧
      (∀ t, pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L)) (1, t) =
        (u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2)) (0, t)) ∧
      ∀ t, rectangleTrans (pairOfPantsGluedDisc D₀ D₁ (u ∘ realChart (q.plumbingMap L)))
          (u ∘ realChart (q.plumbingMap L) ∘ endAnnulusChart inf 0 (L / 2)) (1, t) =
        (u ∘ endAnnulusChart q (L / 2) 0) (0, t) := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have hv := contMDiffOn_comp_outerClamp hq hL hu
  have hG := contMDiff_pairOfPantsGluedDisc hv hD₀ hD₁ h₀₁ h₁₀
    (fun t ↦ (h₀ t).trans (comp_outerClamp_endChart_zero hq hL u _ t).symm)
    (fun t ↦ (h₁ t).trans (comp_outerClamp_endChart_zero hq hL u _ t).symm)
  rw [pairOfPantsGluedDisc_comp_outerClamp hq hL] at hG
  have hA := contMDiff_comp_endAnnulusChart hv inf le_rfl hL2
  rw [comp_assoc, comp_outerClamp_comp_endAnnulusChart hq hL u] at hA
  have hB := contMDiff_comp_endAnnulusChart (contMDiffOn_comp_innerClamp hq hL hu) q hL2 le_rfl
  rw [comp_assoc, comp_innerClamp_comp_endAnnulusChart hq hL u] at hB
  refine ⟨hG, hA, hB, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [pairOfPantsGluedDisc_mk_one, comp_apply, endAnnulusChart_mk_zero, mul_zero]
  · simp only [rectangleTrans_apply_one, comp_apply, endAnnulusChart_mk_one,
      endAnnulusChart_mk_zero]
    rw [TauCeti.Complex.realChart_apply, endChart_mk, endChart_mk,
      ContinuousLinearEquiv.symm_apply_apply, plumbingMap_cylindricalEndLift_inf hq]

/-- **The cap of the receiving input is `C¹`.** For a map `u`, `C¹` on the plumbed sphere, and `C¹`
maps `D₀`, `D₁` sharing their seam and ending at the loops of `u ∘ ψ` along the circles at height
`0` of the inputs of the inserted pair of pants, the cap of the receiving input is `C¹`. -/
theorem contMDiff_plumbedNeckCap (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t)))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (plumbedNeckCap q L D₀ D₁ u) := by
  obtain ⟨hG, hA, hB, j₁, j₂⟩ := plumbedNeckCap_pieces hq hL hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
  exact contMDiff_rectangleTrans (contMDiff_rectangleTrans hG hA j₁) hB j₂

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The area of the cap of the receiving input.** Under the hypotheses of
`TauCeti.Floer.contMDiff_plumbedNeckCap`, for every continuous two-form `φ` the integral of `φ`
over the cap of the receiving input is the integral over `D₀` plus that over `D₁`, minus the
integrals of `(u ∘ ψ)^* φ` over the core `S₀` and over the annulus of the end at `∞` of the
inserted pair of pants out to the middle of the neck, minus the integral of `u^* φ` over the
annulus of the end `q` of the receiving pair of pants out to the middle of the neck. -/
theorem rectangleIntegral_plumbedNeckCap [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t)))) :
    rectangleIntegral φ (plumbedNeckCap q L D₀ D₁ u) (0, 0) (1, 1) =
      rectangleIntegral φ D₀ (0, 0) (1, 1) + rectangleIntegral φ D₁ (0, 0) (1, 1) -
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          φ ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) -
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation (L / 2) ∩
            {z | 0 < (positiveEndCoord inf z).1},
          φ ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation (L / 2) ∩
            {z | 0 < (positiveEndCoord q z).1},
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  obtain ⟨hG, hA, hB, j₁, j₂⟩ := plumbedNeckCap_pieces hq hL hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
  have hv := contMDiffOn_comp_outerClamp hq hL hu
  have hcu := contMDiffOn_comp_innerClamp hq hL hu
  -- The clamped maps have the same areas on the core, the neck annulus and the end annulus.
  have hmeas (p : Puncture) : MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' truncation (L / 2) ∩
      {z | 0 < (positiveEndCoord p z).1}) := (measurableSet_preimage_truncation _).inter
    (measurableSet_lt measurable_const (measurable_positiveEndCoord p).fst)
  have hcore := setIntegral_apply_mfderiv_congr φ (measurableSet_preimage_truncation 0)
    fun z hz ↦ have h := mem_preimage_truncation_iff.1 hz
      comp_outerClamp_eventuallyEq hq hL u h.1 ((h.2 inf).trans hL2)
  have hneck := setIntegral_apply_mfderiv_congr φ (hmeas inf) fun z hz ↦
    have h := mem_preimage_truncation_iff.1 hz.1
    comp_outerClamp_eventuallyEq hq hL u h.1 (h.2 inf)
  have hann := setIntegral_apply_mfderiv_congr φ (hmeas q) fun z hz ↦
    have h := mem_preimage_truncation_iff.1 hz.1
    comp_innerClamp_eventuallyEq hq hL u h.1 (h.2 q)
  -- The disc glued from `D₀` and `D₁` along `u ∘ ψ`.
  have hGD := rectangleIntegral_pairOfPantsGluedDisc hφ hv hD₀ hD₁ h₀₁ h₁₀
    (fun t ↦ (h₀ t).trans (comp_outerClamp_endChart_zero hq hL u _ t).symm)
    (fun t ↦ (h₁ t).trans (comp_outerClamp_endChart_zero hq hL u _ t).symm)
  rw [pairOfPantsGluedDisc_comp_outerClamp hq hL, hcore] at hGD
  -- That disc followed by `u ∘ ψ` along the neck annulus of the inserted pair of pants.
  have hGA := rectangleIntegral_rectangleTrans_comp_endAnnulusChart hφ hv inf hG
    (fun t ↦ (pairOfPantsGluedDisc_mk_one _ _ _ t).trans
      (comp_outerClamp_endChart_zero hq hL u inf t).symm) hL2
  rw [comp_assoc, comp_outerClamp_comp_endAnnulusChart hq hL u, hneck] at hGA
  -- `u` along the neck annulus of the receiving pair of pants, from the middle of the neck down.
  have hBA := rectangleIntegral_comp_endAnnulusChart hφ hcu q hL2 le_rfl
  rw [comp_assoc, comp_innerClamp_comp_endAnnulusChart hq hL u,
    rectangleIntegral_symm_fst φ _ (q.endSign * 0) 0 (q.endSign * (L / 2)) 1,
    rectangleIntegral_comp_endChart hφ hcu q le_rfl hL2, hann] at hBA
  rw [plumbedNeckCap_def, rectangleIntegral_rectangleTrans hφ (contMDiff_rectangleTrans hG hA j₁)
      hB j₂, hGA, hGD, hBA, endSign_inf, endSign_eq_one hq, neg_one_smul, one_smul]
  abel

/-- The two discs glued along `u` into the cap of the output, the cap of the receiving input and
the cap of the other input `r`, in the order of the inputs `0` and `1`, are `C¹`, share their seam
and end at the loops of `u` clamped by the inner clamp along the circles at height `0` of the
inputs. -/
private theorem plumbedGluedDisc_pieces (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hr : r ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (if q = zero then plumbedNeckCap q L D₀ D₁ u else D) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) ∧
      (∀ s, (if q = zero then plumbedNeckCap q L D₀ D₁ u else D) (s, 1) =
        (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) (s, 0)) ∧
      (∀ s, (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) (s, 1) =
        (if q = zero then plumbedNeckCap q L D₀ D₁ u else D) (s, 0)) ∧
      (∀ t, (if q = zero then plumbedNeckCap q L D₀ D₁ u else D) (1, t) =
        (u ∘ innerClamp q L) (endChart zero (0, t))) ∧
      ∀ t, (if q = zero then D else plumbedNeckCap q L D₀ D₁ u) (1, t) =
        (u ∘ innerClamp q L) (endChart one (0, t)) := by
  have hN := contMDiff_plumbedNeckCap hq hL hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
  have hNe (t : ℝ) : plumbedNeckCap q L D₀ D₁ u (1, t) = (u ∘ innerClamp q L) (endChart q (0, t)) :=
    (plumbedNeckCap_mk_one _ _ _ _ _ t).trans (comp_innerClamp_endChart_zero hq hL u q t).symm
  have hDe (t : ℝ) : D (1, t) = (u ∘ innerClamp q L) (endChart r (0, t)) :=
    (hDr t).trans (comp_innerClamp_endChart_zero hq hL u r t).symm
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true]
    exact ⟨hN, hD, fun s ↦ (hs₀ s).symm, hs₁, hNe, hDe⟩
  · simp only [reduceCtorEq, ite_false]
    exact ⟨hD, hN, hs₁, fun s ↦ (hs₀ s).symm, hDe, hNe⟩

/-- **The cap of the output is `C¹`.** Under the hypotheses of
`TauCeti.Floer.contMDiff_plumbedNeckCap`, for a `C¹` map `D` ending at the loop of `u` along the
circle at height `0` of the other input `r` of the receiving pair of pants and sharing its seam with
the cap of the receiving input, the cap of the output is `C¹`. -/
theorem contMDiff_plumbedGluedDisc (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (plumbedGluedDisc q L D₀ D₁ D u) := by
  obtain ⟨hA, hB, hAB, hBA, hAe, hBe⟩ :=
    plumbedGluedDisc_pieces hq hrq hr hL hu hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
  rw [plumbedGluedDisc_def, ← pairOfPantsGluedDisc_comp_innerClamp hq hL]
  exact contMDiff_pairOfPantsGluedDisc (contMDiffOn_comp_innerClamp hq hL hu) hA hB hAB hBA hAe hBe

/-- **The area of the cap of the output.** Let `D` be a `C¹` map ending at the loop of `u` along the
circle at height `0` of the other input `r` of the receiving pair of pants, sharing its seam with
the cap of the receiving input. Then, under the hypotheses of
`TauCeti.Floer.rectangleIntegral_plumbedNeckCap`, the integral of a continuous two-form `φ` over
the cap of the output is its integral over the cap of the receiving input plus that over `D`,
minus the integral of `u^* φ` over the core `S₀` of the receiving pair of pants. -/
theorem rectangleIntegral_plumbedGluedDisc [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    rectangleIntegral φ (plumbedGluedDisc q L D₀ D₁ D u) (0, 0) (1, 1) =
      rectangleIntegral φ (plumbedNeckCap q L D₀ D₁ u) (0, 0) (1, 1) +
        rectangleIntegral φ D (0, 0) (1, 1) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  obtain ⟨hA, hB, hAB, hBA, hAe, hBe⟩ :=
    plumbedGluedDisc_pieces hq hrq hr hL hu hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
  have hcore := setIntegral_apply_mfderiv_congr φ (measurableSet_preimage_truncation 0)
    fun z hz ↦ have h := mem_preimage_truncation_iff.1 hz
      comp_innerClamp_eventuallyEq hq hL u h.1 ((h.2 q).trans hL2)
  rw [plumbedGluedDisc_def, ← pairOfPantsGluedDisc_comp_innerClamp hq hL,
    rectangleIntegral_pairOfPantsGluedDisc hφ (contMDiffOn_comp_innerClamp hq hL hu) hA hB hAB hBA
      hAe hBe, hcore]
  split_ifs <;> abel

/-- **The area over the inserted piece.** The area of `u` over the image under `ψ` of the part of
the inserted pair of pants at height at most `L/2` on its end at `∞` is the area of `u ∘ ψ` over
that part, which is integrable there; the image is measurable and lies in the plumbed sphere. -/
private theorem setIntegral_image_plumbingMap [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hL : 0 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    (∫ z in realChart (q.plumbingMap L) ''
        (thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2}),
        ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) =
      (∫ z in thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2},
        ω.val ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) ∧
      IntegrableOn (fun z ↦ ω.val ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)])
        (thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2}) ∧
      MeasurableSet (realChart (q.plumbingMap L) ''
        (thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2})) ∧
      realChart (q.plumbingMap L) ''
          (thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2}) ⊆
        {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  set B := thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2}
  have hBm : MeasurableSet B := isOpen_thricePuncturedSphereReal.measurableSet.inter
    (measurableSet_le (measurable_positiveEndCoord inf).fst measurable_const)
  have hψB : realChart (q.plumbingMap L) '' B ⊆ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
    rintro _ ⟨w, ⟨hw, hwi⟩, rfl⟩
    exact realChart_plumbingMap_mem_plumbedSphere hq hL (mem_thricePuncturedSphereReal_iff.1 hw)
      (by rwa [mem_ofPred_eq, fst_positiveEndCoord] at hwi)
  have hinj : InjOn (realChart (q.plumbingMap L)) B :=
    (TauCeti.Complex.realChart_injective (q.plumbingMap_injective L)).injOn
  have hψd (w : ℝ × ℝ) (_ : w ∈ B) : DifferentiableAt ℝ (realChart (q.plumbingMap L)) w :=
    (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w
  have hmd (w : ℝ × ℝ) (hw : w ∈ B) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u
      (realChart (q.plumbingMap L) w) :=
    (hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds (hψB ⟨w, hw, rfl⟩))).mdifferentiableAt
      one_ne_zero
  have hcv := ω.integral_eval₂_mfderiv_stdComplexLine_image hBm hinj hψd
    (fun w _ ↦ det_fderiv_realChart_plumbingMap_nonneg q L w) hmd
  have hAu : IntegrableOn (fun z ↦ SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)) (realChart (q.plumbingMap L) '' B) := by
    refine IntegrableOn.mono_set ?_ hψB
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  have hAv := (integrableOn_image_iff_of_eq_abs_det_smul (g := fun z ↦ SmoothBundleForm.eval₂ ω
      (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag))
    (f := fun w ↦ SmoothBundleForm.eval₂ ω ((u ∘ realChart (q.plumbingMap L)) w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) w stdComplexLineImag))
    hBm hinj hψd fun w hw ↦ by
      rw [abs_of_nonneg (det_fderiv_realChart_plumbingMap_nonneg q L w), smul_eq_mul,
        ω.eval₂_mfderiv_comp_stdComplexLine (hψd w hw) (hmd w hw)]).1 hAu
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] at hcv hAv
  refine ⟨hcv, hAv, ?_, hψB⟩
  rw [image_eq_preimage_of_inverse (leftInverse_realChart_plumbingMap q L)
    (rightInverse_realChart_plumbingMap q L)]
  exact hBm.preimage (contDiff_realChart (n := 0)
    ((contDiff_id.sub contDiff_const).div_const _)).continuous.measurable

/-- **The area of a plumbed sphere through caps carried out along its ends.** Plumb the output end
of a pair of pants into the input end `q ≠ ∞` of another, along a neck of length `L > 4`, through
the plumbing map `ψ`, and let `u` be a map of the plumbed sphere `ℂ ∖ {0, 1, ψ(1)}`, `C¹` there,
with `u^* ω` integrable for a smooth two-form `ω`. Let `D₀`, `D₁` be `C¹` maps sharing their seam
and ending at the loops of `u ∘ ψ` along the circles at height `0` of the inputs of the inserted
pair of pants, and `D` a `C¹` map ending at the loop of `u` along the circle at height `0` of the
other input `r` of the receiving pair of pants and sharing its seam with the cap of the receiving
input (`TauCeti.Floer.plumbedNeckCap`). Then the area of `u` is the integrals of `ω` over `D₀`, `D₁`
and `D`, minus that over the cap of the output (`TauCeti.Floer.plumbedGluedDisc`), plus the areas of
`u ∘ ψ` over the parts of the inserted pair of pants beyond the height `0` on its inputs and the
areas of `u` over the parts of the receiving one beyond the height `0` on its ends `r` and `∞`. -/
theorem setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hq : q ≠ inf)
    {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
        ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      rectangleIntegral ω.val D₀ (0, 0) (1, 1) + rectangleIntegral ω.val D₁ (0, 0) (1, 1) +
        rectangleIntegral ω.val D (0, 0) (1, 1) -
        rectangleIntegral ω.val (plumbedGluedDisc q L D₀ D₁ D u) (0, 0) (1, 1) +
        (∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord zero z).1},
          ω.val ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) +
        (∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord one z).1},
          ω.val ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) +
        (∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord r z).1},
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1},
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hL0 : 0 < L := by linarith
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have hφ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  obtain ⟨hcv, hAv, himm, hψB⟩ := setIntegral_image_plumbingMap ω hq hL0 hu hA
  -- The plumbed sphere is its two pieces, which meet in a null set.
  have hU := plumbedSphere_eq_union (L := L) hq hL0
  have hd := aedisjoint_inter_image_plumbingMap (L := L) hq
  simp only [← thricePuncturedSphereReal_def, ← fst_positiveEndCoord] at hU hd
  rw [hU, setIntegral_union₀ hd himm.nullMeasurableSet (hA.mono_set (hU ▸ subset_union_left))
      (hA.mono_set hψB), hcv,
    setIntegral_inter_fst_positiveEndCoord_le hrq hq.symm hr hL2
      (hA.mono_set (hU ▸ subset_union_left)),
    setIntegral_inter_fst_positiveEndCoord_le (p := inf) (by simp : zero ≠ inf)
      (by simp : one ≠ inf) (by simp) hL2 hAv,
    rectangleIntegral_plumbedGluedDisc hφ hq hrq hr hL hu hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁,
    rectangleIntegral_plumbedNeckCap hφ hq hL hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁]
  ring

end TauCeti.Floer
