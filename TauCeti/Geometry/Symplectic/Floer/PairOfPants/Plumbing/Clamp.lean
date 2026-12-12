/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Truncation
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing.Clamp

/-!
# Clamping a map of a plumbed four-punctured sphere to maps of its two pairs of pants

Plumb the output end at `∞` of a pair of pants `S'` into the input end `q ≠ ∞` of a pair of pants
`S`, along a neck of length `L > 4`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. A map `u` of the plumbed
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}` is not defined on the whole receiving pair of pants
`S`, which also contains `ψ(1)`, nor, through `ψ`, on the whole inserted one, whose end at `∞` runs
out to the other input of the receiving pair of pants. Results stated for maps defined on the whole
of `S`, such as the core and annulus computations of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart.GluedDisc` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus` or compactness on exhausting
truncations, apply instead to `u` composed with a radial clamp about the center `c_q` of the end
`q` (`TauCeti.radialClamp`), which agrees with `u` near the points where those results look.

* **The inner clamp** `TauCeti.Floer.plumbedInnerClamp q L` is the identity outside the circle
  `s_q = L/2 + 1` and pushes the disc inside the circle `s_q = L - 1`, which contains `ψ(1)`, onto
  that circle. It sends `S` into `Σ_L` (`TauCeti.Floer.plumbedInnerClamp_mem_plumbedSphere`). A
  map `Cⁿ` on `Σ_L`, composed with it, is `Cⁿ` on `S`
  (`TauCeti.Floer.contMDiffOn_comp_plumbedInnerClamp`), and near every point of `S` at height at
  most `L/2` on the end `q` it is the map itself
  (`TauCeti.Floer.comp_plumbedInnerClamp_eventuallyEq`).
* **The outer clamp** `TauCeti.Floer.plumbedOuterClamp q L` is `ψ` followed by the radial clamp
  which is the identity inside the circle `s_q = L/2 - 1` and pulls the part of the plane outside
  the circle `s_q = 1`, which contains the other input of `S`, onto that circle. It sends the
  inserted pair of pants into `Σ_L` (`TauCeti.Floer.plumbedOuterClamp_mem_plumbedSphere`). A map
  `Cⁿ` on `Σ_L`, composed with it, is `Cⁿ` on the inserted pair of pants
  (`TauCeti.Floer.contMDiffOn_comp_plumbedOuterClamp`), and near every point of the inserted pair
  of pants at height at most `L/2` on its end at `∞` it is the map read through `ψ`
  (`TauCeti.Floer.comp_plumbedOuterClamp_eventuallyEq`).
* **The neck clamp** `TauCeti.Floer.plumbedNeckClamp q L`, for necks of length `L > 2`, is the
  radial clamp pulling the part `s_q ≤ 1` of the plane onto the circle `s_q = 1`, followed by the
  one pushing the disc inside the circle `s_q = L - 1`, which contains `ψ(1)`, onto that circle.
  It sends every point other than `c_q` into `Σ_L`
  (`TauCeti.Floer.plumbedNeckClamp_mem_plumbedSphere`) and is smooth there
  (`TauCeti.Floer.contDiffAt_plumbedNeckClamp`), so a map `Cⁿ` on `Σ_L`, composed with it, is `Cⁿ`
  off `c_q` (`TauCeti.Floer.contMDiffAt_comp_plumbedNeckClamp`). It is the identity near every
  point of the open neck `2 < s_q < L - 2` (`TauCeti.Floer.plumbedOpenNeck`,
  `TauCeti.Floer.plumbedNeckClamp_eventuallyEq`), which on the end `q` is the band `2 < s < L - 2`
  of the positive end chart (`TauCeti.Floer.positiveEndChart_mem_plumbedOpenNeck_iff`).
-/

public section

open Set Real Function Filter TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart contDiffAt_realChart_of_real equivRealProdCLM_symm_realChart)
open scoped Topology Manifold

namespace TauCeti.Floer

variable {q : Puncture} {L : ℝ}

/-- The inner clamp of the plumbed sphere, in real coordinates: the radial clamp about `c_q`
which is the identity outside the circle `s_q = L/2 + 1` and pushes the disc inside the circle
`s_q = L - 1`, which contains `ψ(1)`, onto that circle. -/
noncomputable def plumbedInnerClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter (q.endRadius (L - 1)) (q.endRadius (L / 2 + 1)))

/-- The inner clamp sends the receiving pair of pants into the plumbed four-punctured sphere. -/
theorem plumbedInnerClamp_mem_plumbedSphere (hq : q ≠ inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    (Complex.equivRealProdCLM.symm (plumbedInnerClamp q L z) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (plumbedInnerClamp q L z) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (plumbedInnerClamp q L z) ≠ q.plumbingMap L 1 := by
  rw [plumbedInnerClamp, equivRealProdCLM_symm_realChart]
  exact radialClamp_mem_plumbedSphere hq le_rfl ((q.endRadius_lt_endRadius_iff).2 (by linarith))
    (endRadius_lt_half hq (by linarith)) (mem_thricePuncturedSphereReal_iff.1 hz)

/-- The inner clamp is smooth on the receiving pair of pants. -/
private theorem contDiffAt_plumbedInnerClamp {n : ℕ∞} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ContDiffAt ℝ n (plumbedInnerClamp q L) z :=
  contDiffAt_realChart_of_real
    (contDiffAt_radialClamp _ _ _ (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q))

/-- Outside the circle `s_q = L/2 + 1` the inner clamp is the identity near every point. -/
private theorem plumbedInnerClamp_eventuallyEq (hL : 4 < L) {z : ℝ × ℝ}
    (hz : q.endRadius (L / 2 + 1) < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖) :
    plumbedInnerClamp q L =ᶠ[𝓝 z] id := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L - 1) (y := L / 2 + 1)).2 (by linarith)
  filter_upwards [(isOpen_lt continuous_const ((Complex.equivRealProdCLM.symm.continuous.sub
    continuous_const).norm)).mem_nhds hz] with y (hy : q.endRadius (L / 2 + 1) <
      ‖Complex.equivRealProdCLM.symm y - q.endCenter‖)
  rw [plumbedInnerClamp, TauCeti.Complex.realChart_apply, radialClamp_of_one_le
    ((one_le_div (by linarith)).2 (by linarith)), ContinuousLinearEquiv.apply_symm_apply, id]

/-- Points of `S` at height at most `L/2` on the end `q` lie outside the circle `s_q = L/2 + 1`. -/
private theorem endRadius_lt_norm_sub_endCenter (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzq : (positiveEndCoord q z).1 ≤ L / 2) :
    q.endRadius (L / 2 + 1) < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul,
    re_endCoord_le_iff hq (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q),
    ← endRadius_of_ne_inf hq] at hzq
  exact ((q.endRadius_lt_endRadius_iff).2 (by linarith)).trans_le hzq

/-- The outer clamp of the plumbed sphere, in real coordinates of the inserted pair of pants: the
plumbing map `ψ` followed by the radial clamp about `c_q` which is the identity inside the circle
`s_q = L/2 - 1` and pulls the part of the plane outside the circle `s_q = 1`, which contains the
other input of the receiving pair of pants, onto that circle. -/
noncomputable def plumbedOuterClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter (q.endRadius 1) (q.endRadius (L / 2 - 1)) ∘ q.plumbingMap L)

/-- The outer clamp sends the inserted pair of pants into the plumbed four-punctured sphere. -/
theorem plumbedOuterClamp_mem_plumbedSphere (hq : q ≠ inf) (hL : 4 < L) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    (Complex.equivRealProdCLM.symm (plumbedOuterClamp q L z) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (plumbedOuterClamp q L z) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (plumbedOuterClamp q L z) ≠ q.plumbingMap L 1 := by
  rw [plumbedOuterClamp, equivRealProdCLM_symm_realChart, comp_apply]
  exact radialClamp_plumbingMap_mem_plumbedSphere hq ((q.endRadius_le_endRadius_iff).2
    (by linarith)) ((q.endRadius_lt_endRadius_iff).2 (by linarith))
    (endRadius_lt_half hq one_pos) (mem_thricePuncturedSphereReal_iff.1 hz)

/-- The outer clamp is smooth on the inserted pair of pants. -/
private theorem contDiffAt_plumbedOuterClamp {n : ℕ∞} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ContDiffAt ℝ n (plumbedOuterClamp q L) z := by
  have hw := (mem_thricePuncturedSphereReal_iff.1 hz).1
  exact contDiffAt_realChart_of_real ((contDiffAt_radialClamp _ _ _
    (q.plumbingMap_ne_endCenter L hw)).comp _
    ((q.contDiff_plumbingMap L).restrict_scalars ℝ).contDiffAt)

/-- Inside the circle `s_q = L/2 - 1` the outer clamp is the plumbing map near every point. -/
private theorem plumbedOuterClamp_eventuallyEq (hL : 4 < L) {z : ℝ × ℝ}
    (hz : ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ <
      q.endRadius (L / 2 - 1)) :
    plumbedOuterClamp q L =ᶠ[𝓝 z] realChart (q.plumbingMap L) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 - 1) (y := 1)).2 (by linarith)
  have hc : Continuous fun y : ℝ × ℝ ↦
      ‖q.plumbingMap L (Complex.equivRealProdCLM.symm y) - q.endCenter‖ :=
    (((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).sub continuous_const).norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with y (hy :
    ‖q.plumbingMap L (Complex.equivRealProdCLM.symm y) - q.endCenter‖ <
      q.endRadius (L / 2 - 1))
  rw [plumbedOuterClamp, TauCeti.Complex.realChart_apply, TauCeti.Complex.realChart_apply,
    comp_apply,
    radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))]

/-- Points of the inserted pair of pants at height at most `L/2` on its end at `∞` are sent by the
plumbing map inside the circle `s_q = L/2 - 1`. -/
private theorem norm_plumbingMap_sub_endCenter_lt_endRadius (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzi : (positiveEndCoord inf z).1 ≤ L / 2) :
    ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ <
      q.endRadius (L / 2 - 1) := by
  set w := Complex.equivRealProdCLM.symm z
  have hw : w ≠ 0 ∧ w ≠ 1 := mem_thricePuncturedSphereReal_iff.1 hz
  have hpc := q.plumbingMap_ne_endCenter L hw.1
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at hzi
  have hre := re_endCoord_plumbingMap q L hw.1
  by_contra h
  rw [not_lt, endRadius_of_ne_inf hq] at h
  have := (re_endCoord_le_iff hq hpc (r := L / 2 - 1)).2 h
  linarith

/-- The neck clamp of the plumbed sphere, in real coordinates: the radial clamp about `c_q` which
pulls the part `s_q ≤ 1` of the plane onto the circle `s_q = 1` and is the identity on `s_q ≥ 2`,
followed by the radial clamp about `c_q` which pushes the disc `s_q ≥ L - 1`, containing `ψ(1)`,
onto the circle `s_q = L - 1` and is the identity on `s_q ≤ L - 2`. -/
noncomputable def plumbedNeckClamp (q : Puncture) (L : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  realChart (radialClamp q.endCenter (q.endRadius (L - 1)) (q.endRadius (L - 2)) ∘
    radialClamp q.endCenter (q.endRadius 1) (q.endRadius 2))

/-- The first clamp of the neck clamp moves every point `w ≠ c_q` into the punctured disc of
radius `r(1)` about `c_q`, `r(1)` the radius of the circle `s_q = 1`. -/
private theorem norm_radialClamp_sub_endCenter_mem_Ioc {w : ℂ} (hw : w ≠ q.endCenter) :
    ‖radialClamp q.endCenter (q.endRadius 1) (q.endRadius 2) w - q.endCenter‖ ∈
      Ioc 0 (q.endRadius 1) :=
  norm_radialClamp_sub_mem_Ioc (q.endRadius_pos 1) ((q.endRadius_le_endRadius_iff).2 one_le_two) hw

/-- The neck clamp sends every point other than `c_q` into the plumbed four-punctured sphere. -/
theorem plumbedNeckClamp_mem_plumbedSphere (hq : q ≠ inf) (hL : 2 < L) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    (Complex.equivRealProdCLM.symm (plumbedNeckClamp q L z) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (plumbedNeckClamp q L z) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (plumbedNeckClamp q L z) ≠ q.plumbingMap L 1 := by
  obtain ⟨h0, h1⟩ := norm_radialClamp_sub_endCenter_mem_Ioc hz
  rw [plumbedNeckClamp, equivRealProdCLM_symm_realChart, comp_apply]
  exact radialClamp_mem_plumbedSphere hq le_rfl ((q.endRadius_lt_endRadius_iff).2 (by linarith))
    (endRadius_lt_half hq (by linarith))
    (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq (sub_ne_zero.1 (norm_pos_iff.1 h0))
      (h1.trans_lt ((endRadius_lt_half hq one_pos).trans (by norm_num))))

/-- The neck clamp is smooth away from `c_q`. -/
theorem contDiffAt_plumbedNeckClamp {n : ℕ∞} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContDiffAt ℝ n (plumbedNeckClamp q L) z :=
  contDiffAt_realChart_of_real ((contDiffAt_radialClamp _ _ _
    (sub_ne_zero.1 (norm_pos_iff.1 (norm_radialClamp_sub_endCenter_mem_Ioc hz).1))).comp _
      (contDiffAt_radialClamp _ _ _ hz))

/-- The open neck `2 < s_q < L - 2` of the plumbed sphere, in real coordinates: the open annulus
about `c_q` between the circles `s_q = L - 2` and `s_q = 2`. -/
def plumbedOpenNeck (q : Puncture) (L : ℝ) : Set (ℝ × ℝ) :=
  {y | q.endRadius (L - 2) < ‖Complex.equivRealProdCLM.symm y - q.endCenter‖ ∧
    ‖Complex.equivRealProdCLM.symm y - q.endCenter‖ < q.endRadius 2}

/-- A point lies in the open neck when its distance to `c_q` lies strictly between the radii of
the circles `s_q = L - 2` and `s_q = 2`. -/
@[simp] theorem mem_plumbedOpenNeck {y : ℝ × ℝ} :
    y ∈ plumbedOpenNeck q L ↔
      q.endRadius (L - 2) < ‖Complex.equivRealProdCLM.symm y - q.endCenter‖ ∧
        ‖Complex.equivRealProdCLM.symm y - q.endCenter‖ < q.endRadius 2 :=
  Iff.rfl

/-- On a finite end, the point `φ'_q(s, t)` lies in the open neck exactly on the band
`2 < s < L - 2`. -/
theorem positiveEndChart_mem_plumbedOpenNeck_iff (hq : q ≠ inf) {ζ : ℝ × ℝ} :
    positiveEndChart q ζ ∈ plumbedOpenNeck q L ↔ 2 < ζ.1 ∧ ζ.1 < L - 2 := by
  rw [mem_plumbedOpenNeck, norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter_of_ne_inf hq,
    q.endRadius_lt_endRadius_iff, q.endRadius_lt_endRadius_iff, and_comm]

/-- The open neck is open. -/
theorem isOpen_plumbedOpenNeck (q : Puncture) (L : ℝ) : IsOpen (plumbedOpenNeck q L) := by
  have hc : Continuous fun y : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm y - q.endCenter‖ :=
    (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- On the open neck `2 < s_q < L - 2` the neck clamp is the identity near every point. -/
theorem plumbedNeckClamp_eventuallyEq {z : ℝ × ℝ} (hz : z ∈ plumbedOpenNeck q L) :
    plumbedNeckClamp q L =ᶠ[𝓝 z] id := by
  have h21 : q.endRadius 2 < q.endRadius 1 := (q.endRadius_lt_endRadius_iff).2 one_lt_two
  have hL : q.endRadius (L - 1) < q.endRadius (L - 2) :=
    (q.endRadius_lt_endRadius_iff).2 (by linarith)
  filter_upwards [(isOpen_plumbedOpenNeck q L).mem_nhds hz] with y hy
  obtain ⟨hy₁, hy₂⟩ := mem_plumbedOpenNeck.1 hy
  rw [plumbedNeckClamp, TauCeti.Complex.realChart_apply, comp_apply,
    radialClamp_of_one_le (a := q.endRadius 1) (b := q.endRadius 2)
      ((one_le_div_of_neg (by linarith)).2 (by linarith)),
    radialClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    ContinuousLinearEquiv.apply_symm_apply, id]

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- A map `Cⁿ` on the plumbed sphere, composed with the inner clamp, is `Cⁿ` on the receiving pair
of pants. -/
theorem contMDiffOn_comp_plumbedInnerClamp {n : ℕ∞} (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ plumbedInnerClamp q L) thricePuncturedSphereReal := fun z hz ↦
  ((hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (plumbedInnerClamp_mem_plumbedSphere hq hL hz))).comp z
      (contDiffAt_plumbedInnerClamp hz).contMDiffAt).contMDiffWithinAt

/-- A map `Cⁿ` on the plumbed sphere, composed with the outer clamp, is `Cⁿ` on the inserted pair
of pants. -/
theorem contMDiffOn_comp_plumbedOuterClamp {n : ℕ∞} (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ plumbedOuterClamp q L) thricePuncturedSphereReal := fun z hz ↦
  ((hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (plumbedOuterClamp_mem_plumbedSphere hq hL hz))).comp z
      (contDiffAt_plumbedOuterClamp hz).contMDiffAt).contMDiffWithinAt

/-- A map `Cⁿ` on the plumbed sphere, composed with the neck clamp, is `Cⁿ` off `c_q`. -/
theorem contMDiffAt_comp_plumbedNeckClamp {n : ℕ∞} (hq : q ≠ inf) (hL : 2 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {y : ℝ × ℝ} (hy : Complex.equivRealProdCLM.symm y ≠ q.endCenter) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (u ∘ plumbedNeckClamp q L) y :=
  (hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds
    (plumbedNeckClamp_mem_plumbedSphere hq hL hy))).comp y
      (contDiffAt_plumbedNeckClamp hy).contMDiffAt

omit [TopologicalSpace M] in
/-- At a point of the receiving pair of pants at height at most `L/2` on the end `q`, a map clamped
by the inner clamp agrees with the map near the point. -/
theorem comp_plumbedInnerClamp_eventuallyEq (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (hzq : (positiveEndCoord q z).1 ≤ L / 2) :
    u ∘ plumbedInnerClamp q L =ᶠ[𝓝 z] u :=
  (plumbedInnerClamp_eventuallyEq hL (endRadius_lt_norm_sub_endCenter hq hz hzq)).fun_comp u

omit [TopologicalSpace M] in
/-- At a point of the inserted pair of pants at height at most `L/2` on its end at `∞`, a map
clamped by the outer clamp agrees with the map read through the plumbing map near the point. -/
theorem comp_plumbedOuterClamp_eventuallyEq (hq : q ≠ inf) (hL : 4 < L) (u : ℝ × ℝ → M)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (hzi : (positiveEndCoord inf z).1 ≤ L / 2) :
    u ∘ plumbedOuterClamp q L =ᶠ[𝓝 z] u ∘ realChart (q.plumbingMap L) :=
  (plumbedOuterClamp_eventuallyEq hL
    (norm_plumbingMap_sub_endCenter_lt_endRadius hq hz hzi)).fun_comp u

end TauCeti.Floer
