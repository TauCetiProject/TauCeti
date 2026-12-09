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
  the circle `s_∞ = h + 1` (`TauCeti.Floer.outputReceivingMap_eq_of_le`), which contains the parts
  `s ≥ 0` of both input ends for `h ≤ -1`, and beyond the circle `s_∞ = h` it takes the values of
  `u` on that circle (`TauCeti.Floer.outputReceivingMap_endChart_of_le`). So it is a map of the
  pair of pants whose input loops are those of `u` and whose output loop is the **neck loop**
  `t ↦ u(φ_∞(h, t))` (`TauCeti.Floer.outputNeckLoop`), with its seamed pair of pants
  (`TauCeti.Floer.outputReceivingHom`, an instance of `TauCeti.Floer.pairOfPantsHom`).
* **The plane half** `TauCeti.Floer.outputPlaneMap` is `u` with the inside of the circle
  `s_∞ = h` pushed onto that circle, read through the inversion `w ↦ 2 / w`, and set to `y` at the
  pole `0`. It is continuous on the whole plane (`TauCeti.Floer.continuous_outputPlaneMap`), and
  its end loops as a positive plane are the neck loop from the height `h` on
  (`TauCeti.Floer.endLoopMap_positive_outputPlaneMap_of_le`). So it is a positive plane asymptotic
  to the neck loop, with its raw cap `TauCeti.Floer.outputPlaneCap`
  (`TauCeti.Floer.PSSPlane.rawCap`).

These are the pieces from which the class of the receiving half with the plane at its output is
formed: relative to cap classes `q₀`, `q₁` of the inputs, the difference
`[outputPlaneCap] -ᵥ pantsGlue (outputReceivingHom) q₀ q₁` of the cap class of the plane half and
the cap class glued from `q₀` and `q₁` along the receiving half, both cap classes of the neck loop.
It is the class of the sphere glued from `u` and discs of the classes `q₀` and `q₁`, and on a
path-connected target it is the `TauCeti.Floer.productClass` of the gluing along
`TauCeti.Floer.outputReceivingHom`, with the cap class of `TauCeti.Floer.outputPlaneCap` as its
output cap class.

**Continuous families.** The class does not change along a continuous family of maps `u μ`,
`μ ∈ [0, 1]`, continuous jointly in `μ` and the point and tending to `y μ` at `∞`, with `y`
continuous, whose loops along the inputs converge to fixed loops locally uniformly in `μ`, as along
a path in a moduli space of the comparison family
(`TauCeti.Floer.SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_of_continuous`). The neck
loops, the caps of the plane halves and the receiving halves all move with `μ`, and no loop at an
end of the receiving halves other than the inputs is fixed. So the two cap classes are compared at
the core loops of the receiving halves instead, a continuous family of loops: there the input caps,
lifted along the input ends and glued side by side, and the caps of the plane halves, lifted back
along the core and output ends of the receiving halves, are the classes of two continuous families
of paths of loops, and such families differ by a constant class
(`TauCeti.Floer.SphericalCapClass.mk_vsub_mk_eq_of_continuous`). The halves of the family are
continuous families (`TauCeti.Floer.continuousOn_outputReceivingMap_family`,
`TauCeti.Floer.continuous_outputPlaneMap_family`) converging along their ends locally uniformly in
the member. This file does not identify the class with a class of `u` itself, nor combine it with
the input planes of `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Plane`.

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
* `TauCeti.Floer.continuousOn_outputReceivingMap_family`,
  `TauCeti.Floer.continuous_outputPlaneMap_family`,
  `TauCeti.Floer.continuous_outputNeckLoop_family`: the halves and the neck loops of a continuous
  family of maps form continuous families.
* `TauCeti.Floer.SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_of_continuous`: the class
  of a map capped by a positive plane at its output, relative to cap classes of its inputs, is
  constant along a continuous family of maps with fixed asymptotic input loops.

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
open TauCeti.Complex (realChart realChart_apply realChart_equivRealProdCLM
  equivRealProdCLM_symm_realChart contDiffAt_realChart_of_real)
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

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
  rw [outputReceivingMap_apply, endChart_eq_realChart,
    realChart_radialClamp_realChart_cylindricalEndLift]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.2 ((inf.endRadius_le_endRadius_iff).2 hs))
    (sub_nonpos.2 ((inf.endRadius_le_endRadius_iff).2 (by linarith)))

omit [TopologicalSpace X] in
/-- **The end loops of the plane half from the height `h` on**: at the height `s ≥ h` of the plane
they take the value of `u` at the height `h` of the output end, at the same angle. -/
theorem endLoopMap_positive_outputPlaneMap_of_le (y : X) {s : ℝ} (hs : h ≤ s) (t : ℝ) :
    PSSPlane.positive.endLoopMap (outputPlaneMap h u y) (s, t) = u (endChart inf (h, t)) := by
  have hne : Complex.equivRealProdCLM (PSSPlane.positive.cylindricalEndLift
      (↑(PSSPlane.positive.endSign * s) + ↑t * Complex.I)) ≠ 0 :=
    EmbeddingLike.map_ne_zero_iff.2 (PSSPlane.positive.cylindricalEndLift_ne_zero _)
  rw [PSSPlane.endLoopMap_apply, outputPlaneMap_of_ne_zero u y hne, realChart_equivRealProdCLM,
    PSSPlane.coordInv_inf_cylindricalEndLift_positive, PSSPlane.endSign_positive, one_mul,
    ← endChart_mk, endChart_eq_realChart, realChart_radialClamp_realChart_cylindricalEndLift]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 ((inf.endRadius_le_endRadius_iff).2 hs))
    (sub_nonneg.2 ((inf.endRadius_le_endRadius_iff).2 (by linarith)))

omit [TopologicalSpace X] in
/-- **The receiving half along an input end**: on the part `s ≥ 0` of an input end it is `u`, since
for `h ≤ -1` that part lies inside the circle `s_∞ = h + 1`. -/
theorem outputReceivingMap_endChart_of_nonneg (hh : h ≤ -1) {q : Puncture} (hq : q ≠ inf) {s : ℝ}
    (hs : 0 ≤ s) (t : ℝ) : outputReceivingMap h u (endChart q (s, t)) = u (endChart q (s, t)) := by
  rw [outputReceivingMap_eq_of_le]
  rw [equivRealProdCLM_symm_endChart]
  -- the input ends lie within distance `1/2` of their centers, which lie within `1` of `0`
  have hd := norm_cylindricalEndLift_sub_endCenter q (Complex.equivRealProdCLM.symm (s, t))
  have h₁ := endRadius_le_half hq (x := (Complex.equivRealProdCLM.symm (s, t)).re)
    (by simpa using hs)
  have h₂ := norm_endCenter_le_one q
  have h₃ := norm_sub_norm_le (q.cylindricalEndLift (Complex.equivRealProdCLM.symm (s, t)))
    q.endCenter
  have h₄ := two_le_endRadius_inf (x := h + 1) (by linarith)
  linarith

omit [TopologicalSpace X] in
/-- Near the pole and off it, the clamp of the plane half is the identity: the inversion
`w ↦ 2 / w` carries the points of the punctured ball of radius `2 / R` about `0`, for the radius
`R` of the circle `s_∞ = h - 1`, outside that circle. -/
private theorem realChart_radialClamp_realChart_coordInv_of_norm_lt {w : ℝ × ℝ} (hw : w ≠ 0)
    (hwr : ‖Complex.equivRealProdCLM.symm w‖ < 2 / inf.endRadius (h - 1)) :
    realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h - 1)))
      (realChart inf.coordInv w) = realChart inf.coordInv w := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h) (y := h - 1)).2 (by linarith)
  have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hw
  rw [realChart_apply (radialClamp _ _ _), radialClamp_of_one_le,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [lt_div_iff₀ (inf.endRadius_pos _)] at hwr
  have hle : inf.endRadius (h - 1) ≤ 2 / ‖Complex.equivRealProdCLM.symm w‖ := by
    rw [le_div_iff₀ (norm_pos_iff.2 hw')]
    linarith
  rw [equivRealProdCLM_symm_realChart, coordInv_inf, endCenter_inf, sub_zero, norm_div,
    Complex.norm_ofNat, one_le_div (by linarith)]
  linarith

omit [TopologicalSpace X] in
/-- Off the pole, the clamp of the plane half moves `2 / w` at least the radius `≥ 2` of the circle
`s_∞ = h` away from `0`, into the pair of pants. -/
private theorem realChart_radialClamp_realChart_coordInv_mem (hh : h ≤ 0) {w : ℝ × ℝ}
    (hw : w ≠ 0) :
    realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h - 1)))
      (realChart inf.coordInv w) ∈ thricePuncturedSphereReal := by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h) (y := h - 1)).2 (by linarith)
  have ha := two_le_endRadius_inf hh
  have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hw
  have hc : inf.coordInv (Complex.equivRealProdCLM.symm w) ≠ 0 := by
    rw [coordInv_inf]
    exact div_ne_zero two_ne_zero hw'
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart,
    equivRealProdCLM_symm_realChart, endCenter_inf]
  have hle := le_norm_radialClamp_sub (c := (0 : ℂ)) hab.le hc
  rw [sub_zero] at hle
  exact ne_zero_and_ne_one_of_one_lt_norm (by linarith)

omit [TopologicalSpace X] in
/-- Off the pole, the clamp of the plane half followed by the inversion is continuous. -/
private theorem continuousAt_realChart_radialClamp_realChart_coordInv {w : ℝ × ℝ} (hw : w ≠ 0) :
    ContinuousAt (realChart (radialClamp inf.endCenter (inf.endRadius h)
      (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) w := by
  have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hw
  have hc : inf.coordInv (Complex.equivRealProdCLM.symm w) ≠ 0 := by
    rw [coordInv_inf]
    exact div_ne_zero two_ne_zero hw'
  have hinv : ContDiffAt ℝ 0 inf.coordInv (Complex.equivRealProdCLM.symm w) := by
    rw [coordInv_inf]
    exact (contDiffAt_const.div contDiffAt_id hw').restrict_scalars ℝ
  exact (contDiffAt_realChart_of_real (n := 0) (contDiffAt_radialClamp _ _ _
    (by rwa [equivRealProdCLM_symm_realChart, endCenter_inf]))).continuousAt.comp
    (contDiffAt_realChart_of_real hinv).continuousAt

/-- The clamp of the receiving half is continuous on the pair of pants. -/
private theorem continuousOn_realChart_radialClamp_receiving :
    ContinuousOn (realChart (radialClamp inf.endCenter (inf.endRadius h)
      (inf.endRadius (h + 1)))) thricePuncturedSphereReal := fun _ hz ↦
  (contDiffAt_realChart_of_real (n := 0) (contDiffAt_radialClamp _ _ _
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf))).continuousAt.continuousWithinAt

/-- The clamp of the receiving half maps the pair of pants into itself. -/
private theorem mapsTo_realChart_radialClamp_receiving (hh : h ≤ -1) :
    MapsTo (realChart (radialClamp inf.endCenter (inf.endRadius h) (inf.endRadius (h + 1))))
      thricePuncturedSphereReal thricePuncturedSphereReal := fun _ hz ↦ by
  have hab := (inf.endRadius_lt_endRadius_iff (x := h + 1) (y := h)).2 (by linarith)
  have hb := two_le_endRadius_inf (x := h + 1) (by linarith)
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
  exact radialClamp_endCenter_inf_ne_zero_and_ne_one (by linarith) hab
    (mem_thricePuncturedSphereReal_iff.1 hz)

/-! ### The halves of a continuous family of maps -/

section Family

variable {Λ : Type*} [TopologicalSpace Λ] {u : Λ → ℝ × ℝ → X}
  (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
include hU

/-- The loops `t ↦ u μ (φ_∞(h, t))` of a continuous family of maps along the circle `s_∞ = h ≤ 0`
are continuous jointly in the member and the angle. -/
private theorem continuous_apply_endChart_inf_family (hh : h ≤ 0) :
    Continuous fun w : Λ × ℝ ↦ u w.1 (endChart inf (h, w.2)) :=
  hU.comp_continuous (continuous_fst.prodMk ((contDiff_endChart inf 0).continuous.comp
    (by fun_prop))) fun _ ↦ ⟨mem_univ _, endChart_mem_thricePuncturedSphereReal (by simp; linarith)⟩

/-- Along any filter of heights, the loops of a continuous family of maps at the height `h` of the
output end converge to the loop of the member `μ`, locally uniformly in the member. -/
private theorem tendsto_apply_endChart_inf_family (hh : h ≤ 0) (μ : Λ) (l : Filter ℝ) (t : ℝ) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf (h, z.2.2))) (𝓝 μ ×ˢ (l ×ˢ 𝓝 t))
      (𝓝 (u μ (endChart inf (h, t)))) :=
  ((continuous_apply_endChart_inf_family hU hh).tendsto (μ, t)).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))

/-- **The receiving halves of a continuous family of maps** of the pair of pants capped at its
output form a continuous family of maps of the pair of pants. -/
theorem continuousOn_outputReceivingMap_family (hh : h ≤ -1) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ outputReceivingMap h (u z.1) z.2)
      (univ ×ˢ thricePuncturedSphereReal) :=
  hU.comp (continuousOn_fst.prodMk (continuousOn_realChart_radialClamp_receiving.comp
    continuousOn_snd mapsTo_snd_prod))
    fun _ hz ↦ ⟨mem_univ _, mapsTo_realChart_radialClamp_receiving hh hz.2⟩

omit hU [TopologicalSpace Λ] in
/-- **The receiving halves along an input end, for a family.** If the loops of a family of maps
along the input end `q` converge to `γ` along a filter of members, so do those of the receiving
halves: on the part `s ≥ 0` of that end they are the maps themselves. -/
theorem tendsto_outputReceivingMap_endChart_family (hh : h ≤ -1) {q : Puncture} (hq : q ≠ inf)
    {l : Filter Λ} {y : X} {γ : Path y y} {t : I}
    (Hγ : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart q z.2)) (l ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ t))) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ outputReceivingMap h (u z.1) (endChart q z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)) := by
  refine Hγ.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr l] with z hz
  exact (outputReceivingMap_endChart_of_nonneg hh hq hz z.2.2).symm

/-- **The receiving halves along the output end, for a family**: their loops converge to the neck
loops, locally uniformly in the member. -/
theorem tendsto_outputReceivingMap_endChart_inf_family (hh : h ≤ 0) (μ : Λ) (t : ℝ) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ outputReceivingMap h (u z.1) (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 (u μ (endChart inf (h, t)))) := by
  refine (tendsto_apply_endChart_inf_family hU hh μ atBot t).congr' ?_
  filter_upwards [((eventually_le_atBot h).prod_inl (𝓝 t)).prod_inr (𝓝 μ)] with z hz
  exact (outputReceivingMap_endChart_of_le hz z.2.2).symm

omit hU in
/-- At the pole, the plane halves of a family of maps tending to `y μ` at `∞`, locally uniformly in
the member, with `y` continuous, are continuous jointly in the member and the point: the values at
the pole are `y`, and near it, off it, the plane halves are the maps read through the inversion,
which sends the punctured neighbourhoods of `0` to `∞`. -/
private theorem continuousAt_outputPlaneMap_family_zero {y : Λ → X} (hy : Continuous y)
    (HY : ∀ μ, Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ ×ˢ cocompact (ℝ × ℝ)) (𝓝 (y μ)))
    (μ : Λ) : ContinuousAt (fun z : Λ × ℝ × ℝ ↦ outputPlaneMap h (u z.1) (y z.1) z.2) (μ, 0) := by
  simp only [ContinuousAt]
  rw [outputPlaneMap_zero, ← nhdsWithin_univ, ← union_compl_self {z : Λ × ℝ × ℝ | z.2 = 0},
    nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · refine (((hy.tendsto μ).comp (continuous_fst.tendsto (μ, (0 : ℝ × ℝ)))).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z.2 = 0 := hz
    rw [Function.comp_apply, hz0, outputPlaneMap_zero]
  have hinv : Tendsto (realChart inf.coordInv) (𝓝[≠] 0) (cocompact (ℝ × ℝ)) :=
    ((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isClosedEmbedding.tendsto_cocompact.comp
      TauCeti.Complex.tendsto_realChart_inv_nhdsNE_zero).congr fun w ↦ by
        simp [realChart_apply, coordInv_inf, div_eq_mul_inv]
  have hsnd : Tendsto Prod.snd (𝓝[{z : Λ × ℝ × ℝ | z.2 = 0}ᶜ] (μ, 0)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz ↦ hz⟩
  refine ((HY μ).comp (((continuous_fst.tendsto (μ, (0 : ℝ × ℝ))).mono_left
    nhdsWithin_le_nhds).prodMk (hinv.comp hsnd))).congr' ?_
  have hr : 0 < 2 / inf.endRadius (h - 1) := div_pos two_pos (inf.endRadius_pos _)
  have hball : ∀ᶠ z : Λ × ℝ × ℝ in 𝓝 (μ, 0),
      ‖Complex.equivRealProdCLM.symm z.2‖ < 2 / inf.endRadius (h - 1) :=
    (continuous_norm.comp (Complex.equivRealProdCLM.symm.continuous.comp
      continuous_snd)).continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with z hz hzr
  have hz0 : z.2 ≠ 0 := hz
  rw [Function.comp_apply, outputPlaneMap_of_ne_zero _ _ hz0,
    realChart_radialClamp_realChart_coordInv_of_norm_lt hz0 hzr]
  rfl

/-- Off the pole, the plane halves of a continuous family of maps are continuous jointly in the
member and the point: there they are the maps composed with the clamp and the inversion. -/
private theorem continuousAt_outputPlaneMap_family_of_ne_zero (hh : h ≤ 0) (y : Λ → X) (μ : Λ)
    {w : ℝ × ℝ} (hw : w ≠ 0) :
    ContinuousAt (fun z : Λ × ℝ × ℝ ↦ outputPlaneMap h (u z.1) (y z.1) z.2) (μ, w) := by
  have hmem := realChart_radialClamp_realChart_coordInv_mem hh hw
  have hκ : ContinuousAt (fun z : Λ × ℝ × ℝ ↦ (realChart (radialClamp inf.endCenter
      (inf.endRadius h) (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) z.2) (μ, w) :=
    ContinuousAt.comp (f := Prod.snd) (g := realChart (radialClamp inf.endCenter
      (inf.endRadius h) (inf.endRadius (h - 1))) ∘ realChart inf.coordInv)
      (continuousAt_realChart_radialClamp_realChart_coordInv hw) continuous_snd.continuousAt
  have hc : ContinuousAt (fun z : Λ × ℝ × ℝ ↦ u z.1 ((realChart (radialClamp inf.endCenter
      (inf.endRadius h) (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) z.2)) (μ, w) :=
    ContinuousAt.comp (x := (μ, w)) (g := fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (f := fun z : Λ × ℝ × ℝ ↦ (z.1, (realChart (radialClamp inf.endCenter (inf.endRadius h)
        (inf.endRadius (h - 1))) ∘ realChart inf.coordInv) z.2))
      (hU.continuousAt (prod_mem_nhds univ_mem (isOpen_thricePuncturedSphereReal.mem_nhds hmem)))
      (continuous_fst.continuousAt.prodMk hκ)
  refine hc.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hw)]
    with z hz
  exact (outputPlaneMap_of_ne_zero _ _ hz).symm

/-- **The plane halves of a continuous family of maps** of the pair of pants capped at its output
form a continuous family of maps of the plane. If the maps `u μ`, continuous jointly in `μ` and the
point of the pair of pants, tend to `y μ` at `∞` locally uniformly in the member, and `y` is
continuous, then the plane halves of `u μ` with the values `y μ` at the pole are continuous jointly
in `μ` and the point of the plane, the pole included. -/
theorem continuous_outputPlaneMap_family {y : Λ → X} (hy : Continuous y)
    (HY : ∀ μ, Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ ×ˢ cocompact (ℝ × ℝ)) (𝓝 (y μ)))
    (hh : h ≤ 0) : Continuous fun z : Λ × ℝ × ℝ ↦ outputPlaneMap h (u z.1) (y z.1) z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨μ, w⟩ ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · exact continuousAt_outputPlaneMap_family_zero hy HY μ
  · exact continuousAt_outputPlaneMap_family_of_ne_zero hU hh y μ hw

/-- **The end loops of the plane halves of a family converge to the neck loops**, locally
uniformly in the member: from the height `h` on they are the neck loops. -/
theorem tendsto_endLoopMap_positive_outputPlaneMap_family (hh : h ≤ 0) (y : Λ → X) (μ : Λ)
    (t : ℝ) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦
        PSSPlane.positive.endLoopMap (outputPlaneMap h (u z.1) (y z.1)) z.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 (u μ (endChart inf (h, t)))) := by
  refine (tendsto_apply_endChart_inf_family hU hh μ atTop t).congr' ?_
  filter_upwards [((eventually_ge_atTop h).prod_inl (𝓝 t)).prod_inr (𝓝 μ)] with z hz
  exact (endLoopMap_positive_outputPlaneMap_of_le (y z.1) hz z.2.2).symm

end Family

variable (hu : ContinuousOn u thricePuncturedSphereReal)
include hu

/-- The loop `t ↦ u(φ_∞(h, t))` of `u` along the circle `s_∞ = h ≤ 0` is continuous. -/
private theorem continuous_apply_endChart_inf (hh : h ≤ 0) :
    Continuous fun t : ℝ ↦ u (endChart inf (h, t)) :=
  (continuous_apply_endChart_inf_family (u := fun _ : Unit ↦ u)
    (hu.comp continuousOn_snd mapsTo_snd_prod) hh).comp
    ((continuous_const (y := ())).prodMk continuous_id)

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

omit hu in
/-- **The neck loops of a continuous family of maps** of the pair of pants capped at its output
form a continuous family of loops. -/
theorem continuous_outputNeckLoop_family {Λ : Type*} [TopologicalSpace Λ] {u : Λ → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal) (hh : h ≤ 0) :
    Continuous fun w : Λ × I ↦ outputNeckLoop (hu w.1) hh w.2 :=
  (continuous_apply_endChart_inf_family hU hh).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- The receiving half of a map continuous on the pair of pants is continuous on the pair of
pants. -/
theorem continuousOn_outputReceivingMap (hh : h ≤ -1) :
    ContinuousOn (outputReceivingMap h u) thricePuncturedSphereReal :=
  hu.comp continuousOn_realChart_radialClamp_receiving (mapsTo_realChart_radialClamp_receiving hh)

omit hu in
/-- **The receiving half along an input end.** If the loops of `u` along the input end `q` converge
to `γ`, so do those of the receiving half: on the part `s ≥ 0` of that end it is `u`. -/
theorem tendsto_outputReceivingMap_endChart (hh : h ≤ -1) {q : Puncture} (hq : q ≠ inf) {y : X}
    {γ : Path y y} {t : I} (hγ : Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Tendsto (outputReceivingMap h u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  exact (outputReceivingMap_endChart_of_nonneg hh hq hz z.2).symm

/-- **The receiving half along the output end converges to the neck loop**: beyond the circle
`s_∞ = h` its loops are the neck loop. -/
theorem tendsto_outputReceivingMap_endChart_inf (hh : h ≤ 0) (t : I) :
    Tendsto (outputReceivingMap h u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (outputNeckLoop hu hh t)) := by
  refine (((continuous_apply_endChart_inf hu hh).tendsto (t : ℝ)).comp tendsto_snd).congr' ?_
  filter_upwards [(eventually_le_atBot h).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, outputReceivingMap_endChart_of_le (u := u) hz]

omit hu in
/-- **The plane half of a map of the pair of pants capped at its output is a continuous map of the
plane.** If `u` is continuous on the pair of pants and tends to `y` at `∞`, then the plane half of
`u` with the value `y` at the pole is continuous on all of `ℂ`, the pole included. -/
theorem continuous_outputPlaneMap (hu : ContinuousOn u thricePuncturedSphereReal) {y : X}
    (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (hh : h ≤ 0) :
    Continuous (outputPlaneMap h u y) :=
  (continuous_outputPlaneMap_family (u := fun _ : Unit ↦ u) (y := fun _ ↦ y)
    (hu.comp continuousOn_snd mapsTo_snd_prod) continuous_const (fun _ ↦ hy.comp tendsto_snd)
    hh).comp ((continuous_const (y := ())).prodMk continuous_id)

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

/-! ### The class along a continuous family of maps -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {h : ℝ} (hh : h ≤ -1)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₀ y₁ : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- The class of a map capped by a positive plane at its output, written out at the core: the cap
class of the plane, lifted back along the core and output end of the receiving half, minus the cap
classes of the inputs, lifted along the input ends of the receiving half and glued side by side. -/
private theorem mk_outputPlaneCap_vsub_pantsGlue_eq {u : ℝ × ℝ → X} {y : X}
    (hu : ContinuousOn u thricePuncturedSphereReal) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    mk ω c (outputPlaneCap hu hy (by linarith)) -ᵥ
        pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
          (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
          (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁) =
      transportAlong (pairOfPantsOutputHomotopy (continuousOn_outputReceivingMap hu hh)
          (tendsto_outputReceivingMap_endChart_inf hu (by linarith))).symm
          (mk ω c (outputPlaneCap hu hy (by linarith))) -ᵥ
        pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy (continuousOn_outputReceivingMap hu hh)
            (q := zero) (by decide)
            fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₀ t)) q₀)
          (transportAlong (pairOfPantsInputHomotopy (continuousOn_outputReceivingMap hu hh)
            (q := one) (by decide)
            fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₁ t)) q₁) := by
  set O := pairOfPantsOutputHomotopy (continuousOn_outputReceivingMap hu hh)
    (tendsto_outputReceivingMap_endChart_inf hu (by linarith))
  have hG : pantsGlue (outputReceivingHom hu hh hγ₀ hγ₁)
      (transport (outputReceivingSeam hu hh (by decide) hγ₀) q₀)
      (transport (outputReceivingSeam hu hh (by decide) hγ₁) q₁) =
      transportAlong O (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
        (transportAlong (pairOfPantsInputHomotopy (continuousOn_outputReceivingMap hu hh)
          (q := zero) (by decide)
          fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₀ t)) q₀)
        (transportAlong (pairOfPantsInputHomotopy (continuousOn_outputReceivingMap hu hh)
          (q := one) (by decide)
          fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₁ t)) q₁)) :=
    pantsGlue_pairOfPantsHom _ _ _ _ _ _
  have hP : mk ω c (outputPlaneCap hu hy (by linarith)) =
      transportAlong O (transportAlong O.symm (mk ω c (outputPlaneCap hu hy (by linarith)))) := by
    simpa only [ContinuousMap.HomotopyWith.symm_symm] using
      (transportAlong_symm_transportAlong O.symm (mk ω c (outputPlaneCap hu hy (by linarith)))).symm
  rw [hG]
  conv_lhs => rw [hP]
  exact transportAlong_vsub_transportAlong _ _ _

/-- The cap classes of the inputs of a continuous family of maps capped at its output, lifted along
the input ends of the receiving halves and glued side by side at the core, are the classes of a
continuous family of paths of loops from the core loops of the receiving halves. -/
private theorem exists_continuous_pantsGlue_outputReceivingMap {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal)
    (hγ₀ : ∀ μ (t : I), Tendsto (u μ ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ μ (t : I), Tendsto (u μ ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (d₀ : Path γ₀ (Path.refl y₀)) (d₁ : Path γ₁ (Path.refl y₁)) :
    ∃ f : ∀ μ, Path ((pairOfPantsInputLoop (continuousOn_outputReceivingMap (hu μ) hh)
          (q := zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop (continuousOn_outputReceivingMap (hu μ) hh) (q := one) (by decide)))
        (Path.refl (outputReceivingMap h (u μ) (1 / 2, 0))),
      (Continuous fun q : Λ × I × I ↦ f q.1 q.2.1 q.2.2) ∧
      ∀ μ, RawCap.pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (RawCap.transportAlong (pairOfPantsInputHomotopy
            (continuousOn_outputReceivingMap (hu μ) hh) (q := zero) (by decide)
            fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₀ μ t))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₀)))
          (RawCap.transportAlong (pairOfPantsInputHomotopy
            (continuousOn_outputReceivingMap (hu μ) hh) (q := one) (by decide)
            fun t ↦ tendsto_outputReceivingMap_endChart hh (by decide) (hγ₁ μ t))
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (f μ)) := by
  have h₀ : zero ≠ inf := by decide
  have h₁ : one ≠ inf := by decide
  have hR := continuousOn_outputReceivingMap_family hU hh
  have hRμ (μ : Λ) := continuousOn_outputReceivingMap (hu μ) hh
  -- The input caps lifted along the input ends are the classes of continuous families of paths
  -- of loops, and so is the cap glued from them at the core.
  obtain ⟨e₀, he₀, hE₀⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun _ ↦ d₀) ((Path.continuous_uncurry_iff.2 d₀.continuous).comp continuous_snd)
    (fun μ ↦ pairOfPantsInputHomotopy (hRμ μ) h₀
      fun t ↦ tendsto_outputReceivingMap_endChart hh h₀ (hγ₀ μ t))
    (continuous_pairOfPantsInputHomotopy_family hR hRμ h₀ (γ := fun _ ↦ γ₀)
      (γ₀.continuous.comp continuous_snd)
      (fun μ t ↦ tendsto_outputReceivingMap_endChart hh h₀ (hγ₀ μ t))
      fun μ t ↦ tendsto_outputReceivingMap_endChart_family hh h₀ (Hγ₀ μ t))
  obtain ⟨e₁, he₁, hE₁⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd)
    (fun μ ↦ pairOfPantsInputHomotopy (hRμ μ) h₁
      fun t ↦ tendsto_outputReceivingMap_endChart hh h₁ (hγ₁ μ t))
    (continuous_pairOfPantsInputHomotopy_family hR hRμ h₁ (γ := fun _ ↦ γ₁)
      (γ₁.continuous.comp continuous_snd)
      (fun μ t ↦ tendsto_outputReceivingMap_endChart hh h₁ (hγ₁ μ t))
      fun μ t ↦ tendsto_outputReceivingMap_endChart_family hh h₁ (Hγ₁ μ t))
  obtain ⟨f, hf, hF⟩ := RawCap.exists_continuous_pantsGlue_inv_collaredTransHom
    (ℓ₀ := fun μ ↦ pairOfPantsInputLoop (hRμ μ) h₀) (ℓ₁ := fun μ ↦ pairOfPantsInputLoop (hRμ μ) h₁)
    (continuous_pairOfPantsInputLoop_family hR hRμ h₀)
    (continuous_pairOfPantsInputLoop_family hR hRμ h₁) e₀ he₀ e₁ he₁
  exact ⟨f, hf, fun μ ↦ (congrArg₂ (RawCap.pantsGlue _) (hE₀ μ) (hE₁ μ)).trans (hF μ)⟩

/-- The caps of the plane halves of a continuous family of maps capped at its output, lifted back
along the core and output ends of the receiving halves, are the classes of a continuous family of
paths of loops from the core loops of the receiving halves. -/
private theorem exists_continuous_transportAlong_symm_outputPlaneCap {Λ : Type*}
    [TopologicalSpace Λ] {u : Λ → ℝ × ℝ → X} {y : Λ → X}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hu : ∀ μ, ContinuousOn (u μ) thricePuncturedSphereReal) (hy : Continuous y)
    (HY : ∀ μ, Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ ×ˢ cocompact (ℝ × ℝ)) (𝓝 (y μ)))
    (hyμ : ∀ μ, Tendsto (u μ) (cocompact (ℝ × ℝ)) (𝓝 (y μ))) :
    ∃ g : ∀ μ, Path ((pairOfPantsInputLoop (continuousOn_outputReceivingMap (hu μ) hh)
          (q := zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop (continuousOn_outputReceivingMap (hu μ) hh) (q := one) (by decide)))
        (Path.refl (outputReceivingMap h (u μ) (1 / 2, 0))),
      (Continuous fun q : Λ × I × I ↦ g q.1 q.2.1 q.2.2) ∧
      ∀ μ, RawCap.transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_outputReceivingMap (hu μ) hh)
          (tendsto_outputReceivingMap_endChart_inf (hu μ) (by linarith))).symm
          (outputPlaneCap (hu μ) (hyμ μ) (by linarith)) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (g μ)) := by
  have hh₀ : h ≤ 0 := by linarith
  have hP := continuous_outputPlaneMap_family hU hy HY hh₀
  have hN := continuous_outputNeckLoop_family hU hu hh₀
  -- The caps of the plane halves are the classes of a continuous family of paths of loops.
  obtain ⟨e, he, hE⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun μ ↦ Path.refl (Path.refl (outputPlaneMap h (u μ) (y μ) 0)))
    ((hP.comp (continuous_fst.prodMk (continuous_const : Continuous fun _ ↦ (0 : ℝ × ℝ)))).congr
      fun _ ↦ by simp)
    (fun μ ↦ PSSPlane.positive.endLoopHomotopy (continuous_outputPlaneMap (hu μ) (hyμ μ) hh₀)
      (tendsto_endLoopMap_positive_outputPlaneMap (hu μ) hh₀ (y μ)))
    (PSSPlane.positive.continuous_endLoopHomotopy_family
      (u := fun μ ↦ outputPlaneMap h (u μ) (y μ)) hP
      (fun μ ↦ continuous_outputPlaneMap (hu μ) (hyμ μ) hh₀)
      (γ := fun μ ↦ outputNeckLoop (hu μ) hh₀) hN
      (fun μ ↦ tendsto_endLoopMap_positive_outputPlaneMap (hu μ) hh₀ (y μ))
      fun μ t ↦ tendsto_endLoopMap_positive_outputPlaneMap_family hU hh₀ y μ t)
  -- Lifted back along the continuous family of core and output ends, they still are.
  have hO := continuous_pairOfPantsOutputHomotopy_family
    (continuousOn_outputReceivingMap_family hU hh)
    (fun μ ↦ continuousOn_outputReceivingMap (hu μ) hh)
    (γ := fun μ ↦ outputNeckLoop (hu μ) hh₀) hN
    (fun μ t ↦ tendsto_outputReceivingMap_endChart_inf (hu μ) hh₀ t)
    fun μ t ↦ tendsto_outputReceivingMap_endChart_inf_family hU hh₀ μ t
  obtain ⟨g, hg, hG⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk e
    (he.comp (f := fun x : Λ × I × I ↦ ((x.1, x.2.1), x.2.2)) (by fun_prop))
    (fun μ ↦ (pairOfPantsOutputHomotopy (continuousOn_outputReceivingMap (hu μ) hh)
      fun t ↦ tendsto_outputReceivingMap_endChart_inf (hu μ) hh₀ t).symm)
    ((hO.comp (continuous_fst.prodMk ((unitInterval.continuous_symm.comp
      continuous_snd.fst).prodMk continuous_snd.snd))).congr fun _ ↦ by simp)
  refine ⟨g, hg.comp (f := fun x : Λ × I × I ↦ ((x.1, x.2.1), x.2.2)) (by fun_prop), fun μ ↦ ?_⟩
  rw [outputPlaneCap_def, PSSPlane.rawCap_def, ← hG μ]
  exact congrArg _ (hE μ)

/-- **The class of a map capped by a positive plane at its output is constant along a continuous
family of maps** with fixed asymptotic input loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the
pair of pants `S = ℂ ∖ {0, 1}`, continuous jointly in `μ` and the point, tending to points `y μ` at
`∞` locally uniformly in `μ`, with `y` continuous, so that they extend to continuous maps of
`S ∪ {∞}`, and whose loops along the inputs `0` and `1` converge to `γ₀` and `γ₁`, jointly with the
angular coordinate and locally uniformly in `μ`, as along a path in a moduli space of the
comparison family. Cut each `u μ` along the circle `s_∞ = h` of the output end into its receiving
half and its plane half. Then the class of the receiving half relative to cap classes `q₀` and
`q₁` of the inputs and to the cap class of the plane half at its output, the class of the sphere
glued from `u μ` and the two input caps, is the same for `u 0` and `u 1`. The neck loop, the cap
of the plane half and the receiving half all move with `μ`; only the class is constant. -/
theorem mk_outputPlaneCap_vsub_pantsGlue_eq_of_continuous {u : I → ℝ × ℝ → X} {y : I → X}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (hy : Continuous y)
    (HY : ∀ μ, Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ ×ˢ cocompact (ℝ × ℝ)) (𝓝 (y μ)))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (hu₀ : ContinuousOn (u 0) thricePuncturedSphereReal)
    (hy₀ : Tendsto (u 0) (cocompact (ℝ × ℝ)) (𝓝 (y 0)))
    (h₀γ₀ : ∀ t : I, Tendsto (u 0 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hu₁ : ContinuousOn (u 1) thricePuncturedSphereReal)
    (hy₁ : Tendsto (u 1) (cocompact (ℝ × ℝ)) (𝓝 (y 1)))
    (h₁γ₀ : ∀ t : I, Tendsto (u 1 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (q₀ : SphericalCapClass ω c γ₀) (q₁ : SphericalCapClass ω c γ₁) :
    mk ω c (outputPlaneCap hu₀ hy₀ (by linarith)) -ᵥ
        pantsGlue (outputReceivingHom hu₀ hh h₀γ₀ h₀γ₁)
          (transport (outputReceivingSeam hu₀ hh (by decide) h₀γ₀) q₀)
          (transport (outputReceivingSeam hu₀ hh (by decide) h₀γ₁) q₁) =
      mk ω c (outputPlaneCap hu₁ hy₁ (by linarith)) -ᵥ
        pantsGlue (outputReceivingHom hu₁ hh h₁γ₀ h₁γ₁)
          (transport (outputReceivingSeam hu₁ hh (by decide) h₁γ₀) q₀)
          (transport (outputReceivingSeam hu₁ hh (by decide) h₁γ₁) q₁) := by
  -- Every member is continuous on the pair of pants and converges along its ends and at `∞`.
  have hu (μ : I) : ContinuousOn (u μ) thricePuncturedSphereReal := hU.uncurry_left μ (mem_univ _)
  have hyμ (μ : I) : Tendsto (u μ) (cocompact (ℝ × ℝ)) (𝓝 (y μ)) :=
    (HY μ).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₀ (μ : I) (t : I) : Tendsto (u μ ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)) :=
    (Hγ₀ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₁ (μ : I) (t : I) : Tendsto (u μ ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  -- Both sides compare two caps of the core loop of the receiving half.
  rw [mk_outputPlaneCap_vsub_pantsGlue_eq hh hu₀ hy₀ h₀γ₀ h₀γ₁,
    mk_outputPlaneCap_vsub_pantsGlue_eq hh hu₁ hy₁ h₁γ₀ h₁γ₁]
  induction q₀ using induction_on with | h D₀ =>
  induction q₁ using induction_on with | h D₁ =>
  induction D₀ using Path.Homotopic.Quotient.ind with | mk d₀ =>
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  -- Both caps are the classes of continuous families of paths of loops, which differ by a
  -- constant class.
  obtain ⟨f, hf, hF⟩ := exists_continuous_pantsGlue_outputReceivingMap hh hU hu hγ₀ Hγ₀ hγ₁ Hγ₁
    d₀ d₁
  obtain ⟨g, hg, hG⟩ := exists_continuous_transportAlong_symm_outputPlaneCap hh hU hu hy HY hyμ
  have key := mk_vsub_mk_eq_of_continuous (ω := ω) (c := c) f g hf hg
  rw [← hF 0, ← hF 1, ← hG 0, ← hG 1] at key
  exact key

end SphericalCapClass

end TauCeti.Floer
