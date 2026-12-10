/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere

/-!
# The seamed cylinder of a map of a pair of pants capped by a plane

The unit of the pair-of-pants product is proved with the capping families: the negative PSS plane,
the plane `ℂ` with its pole at `0` and an output end at `∞`, is plumbed into an input end
`q ∈ {0, 1}` of the pair of pants `S = ℂ ∖ {0, 1}` along a neck of length `L`, through the plumbing
map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the cylinder
`ℂ ∖ {c_r}`, whose ends are the remaining input `r` and the output at `∞`. The pole of the plane is
the point `ψ(0) = c_q` of the cylinder, an ordinary point. This file constructs the seamed cylinder
of an actual map `u` of `ℂ ∖ {c_r}` whose loops converge along its two ends, and the class of `u`
relative to cap classes of those loops, as `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere`
does for a pair of pants plumbed into a pair of pants.

**The two halves.** The receiving half `TauCeti.Floer.plumbedReceivingMap` is `u` with the disc
inside the middle circle `s_q = L/2` of the neck pushed onto that circle; it is a map of the pair of
pants with its seamed pair of pants (`TauCeti.Floer.plumbedReceivingHomLeft`,
`TauCeti.Floer.plumbedReceivingHomRight`), whose input loop at `q` is the neck loop
`TauCeti.Floer.plumbedNeckLoop`. The inserted half `TauCeti.Floer.plumbedInsertedMap` is `u ∘ ψ`
with the outside of the middle circle pulled onto it. Since `u` is continuous at `c_q`, the inserted
half is continuous on the whole plane (`TauCeti.Floer.continuous_plumbedInsertedMap`). The negative
plane reads its end through `z ↦ exp (-2πz)` and the pair of pants its output end through
`z ↦ 2 exp (-2πz)`, which differ by the shift `log 2 / (2π)` of the cylinder
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative_eq_inf_add`), so the end loops of the
inserted half as a plane are its loops along the output end of the pair of pants
(`TauCeti.Floer.PSSPlane.endLoopMap_negative_eq_comp_endChart_inf`). Beyond the middle circle they
are the neck loop, so they converge to it
(`TauCeti.Floer.tendsto_endLoopMap_negative_plumbedInsertedMap`), and the inserted half is a
negative plane asymptotic to the neck loop, with its raw cap `TauCeti.Floer.plumbedPlaneCap`
(`TauCeti.Floer.PSSPlane.rawCap`).

**The seamed cylinder.** Capping the input `q` of the seamed pair of pants of the receiving half
with the cap of the plane, moved along the neck seam (`TauCeti.Floer.RawCap.pantsCapLeft`,
`TauCeti.Floer.RawCap.pantsCapRight`), leaves the **seamed cylinder of `u`**
(`TauCeti.Floer.plumbedPlaneHomLeft` for `q = 0`, `TauCeti.Floer.plumbedPlaneHomRight` for
`q = 1`), from the output loop to the loop of the remaining input conjugated along its seam.

Gluing a cap class of the remaining input along the seamed cylinder of `u` is gluing it, with the
cap class of the plane moved along the neck seam, along the receiving half
(`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft`,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight`). Consequently the class of `u`
relative to cap classes of its two boundary loops is the class of the receiving half, relative to
any cap class `r₀` of the neck loop, plus the class `r₀ -ᵥ [u_plane]` in which the plane is counted
(`TauCeti.Floer.SphericalCapClass.cylinderClass_glue_plumbedPlaneHomLeft`,
`TauCeti.Floer.SphericalCapClass.cylinderClass_glue_plumbedPlaneHomRight`). These are the classes
of the members of the capping families relative to caps of their orbits, split along the neck into
the classes of the pair of pants and of the plane in which the product and the unit are counted.

**Continuous families.** The class does not change along a continuous family of maps `u μ`,
`μ ∈ [0, 1]`, of the capped cylinder with neck lengths `L μ > 4`, both continuous in `μ`, whose
loops along the remaining input and the output converge to fixed loops locally uniformly in `μ`, as
along a path in a moduli space of the capping family, whose parameter is the neck length and whose
members are counted by their class: gluing a cap class along the seamed cylinder of `u 0`, cut at
its neck of length `L 0`, and along that of `u 1`, cut at its neck of length `L 1`, gives the same
cap class (`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_continuous`). In particular the
class of a single map does not depend on the neck length at which it is cut
(`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_four_lt`,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_four_lt`). The neck loops, the
caps of the inserted planes and the receiving halves all move with `μ`, and so do the middle circles
of the necks along which the maps are cut: the radial clamps and the plumbing maps that cut them
depend continuously on the neck length (`TauCeti.continuousAt_radialClamp_of_lt`,
`TauCeti.continuousAt_radialClamp_of_ne`,
`TauCeti.ThricePuncturedSphere.Puncture.continuous_uncurry_plumbingMap`). The inserted halves form a
continuous family of planes (`TauCeti.Floer.continuous_plumbedInsertedMap_family`) whose end loops
converge to the moving neck loops locally uniformly in `μ`
(`TauCeti.Floer.tendsto_endLoopMap_negative_plumbedInsertedMap_family`), so their caps are the
classes of a continuous family of paths of loops
(`TauCeti.Floer.PSSPlane.continuous_endLoopHomotopy_family`,
`TauCeti.Floer.RawCap.exists_continuous_transportAlong_fromPath_mk`). Lifted along the input ends
of the receiving halves, whose asymptotic loops at the capped input are the neck loops
(`TauCeti.Floer.continuous_pairOfPantsInputHomotopy_family`), and glued with the lifted caps of the
remaining input, they are transported along the core and output ends of the receiving halves to the
fixed output loop, and transport along such a continuous family is constant
(`TauCeti.Floer.RawCap.transportAlong_fromPath_mk_eq_of_continuous`). This is the counterpart for
the capping families of the constancy of the class of a pair of pants,
`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`.

## Main definitions

* `TauCeti.Floer.plumbedPlaneCap`: the raw cap of the neck loop swept by the inserted half, read
  as a negative plane.
* `TauCeti.Floer.plumbedPlaneHomLeft`, `TauCeti.Floer.plumbedPlaneHomRight`: the seamed cylinder of
  a map of the pair of pants capped by a plane at the input `0`, respectively `1`.

## Main results

* `TauCeti.Floer.continuous_plumbedInsertedMap`,
  `TauCeti.Floer.tendsto_endLoopMap_negative_plumbedInsertedMap`: the inserted half is a continuous
  map of the plane whose end loops converge to the neck loop.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight`: gluing a cap class along the seamed
  cylinder is gluing it along the receiving half with the input `q` capped by the plane.
* `TauCeti.Floer.SphericalCapClass.cylinderClass_glue_plumbedPlaneHomLeft`,
  `TauCeti.Floer.SphericalCapClass.cylinderClass_glue_plumbedPlaneHomRight`: the class of the map
  is the class of the receiving half plus the class of the plane.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_continuous`: gluing caps along
  the seamed cylinder, and so the class of the map, is constant along a continuous family of maps
  and neck lengths with fixed asymptotic loops.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_four_lt`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_four_lt`: the class of a map
  does not depend on the neck length `L > 4` at which its seamed cylinder is cut.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps, their classes, and the unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the unit of the pair-of-pants product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (equivRealProdCLM_symm_realChart realChart realChart_apply)
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### The end of the negative plane as the output end of the pair of pants -/

namespace PSSPlane

/-- **The end loops of a map of the negative plane** are its loops along the output end of the
pair of pants: the loop at the height `s` of the plane is the loop at the height
`-s + log 2 / (2π)` of the end chart `φ_∞`. -/
theorem endLoopMap_negative_eq_comp_endChart_inf {X : Type*} (v : ℝ × ℝ → X) (z : ℝ × ℝ) :
    negative.endLoopMap v z = (v ∘ endChart inf) (-z.1 + Real.log 2 / (2 * π), z.2) := by
  rw [endLoopMap_apply, Function.comp_apply, endChart_mk, cylindricalEndLift_negative_eq_inf_add]
  congr 3
  push_cast [endSign_negative]
  ring

end PSSPlane

/-! ### The inserted half as a plane -/

section Plane

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- A map continuous on the cylinder `ℂ ∖ {c_r}` obtained by capping the end `q` is continuous on
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, whose maps have the two halves of
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere`. -/
theorem continuousOn_plumbedSphere (q : Puncture) (L : ℝ)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
  hu.mono fun _ hz ↦ Puncture.ne_endCenter hz.1 r

/-- The real chart of the clamped plumbing map of the inserted half is continuous. -/
private theorem continuous_realChart_radialClamp_plumbingMap (q : Puncture) (L : ℝ) :
    Continuous (realChart (radialClamp q.endCenter (q.endRadius (L / 2))
      (q.endRadius (L / 2 + 1)) ∘ q.plumbingMap L)) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  have hclamp := continuous_radialClamp q.endCenter (q.endRadius_pos (L / 2 + 1)) hab
  have hψ : Continuous (q.plumbingMap L) :=
    ((q.contDiff_plumbingMap L (n := 0)).restrict_scalars ℝ).continuous
  -- the real chart of the clamped plumbing map is a composition of continuous maps
  exact (Complex.equivRealProdCLM.continuous.comp ((hclamp.comp hψ).comp
    Complex.equivRealProdCLM.symm.continuous)).congr fun z ↦ (realChart_apply _ z).symm

/-- The clamped plumbing map of the inserted half lands in the cylinder `ℂ ∖ {c_r}`. -/
private theorem realChart_radialClamp_plumbingMap_mem (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hL : 0 < L) (z : ℝ × ℝ) :
    realChart (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) ∘
      q.plumbingMap L) z ∈ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter} := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  -- the clamp lands within the radius `1/2` of the middle circle about `c_q`, away from `c_r`
  rw [Set.mem_ofPred_eq, equivRealProdCLM_symm_realChart, Function.comp_apply]
  intro he
  have h₁ := norm_radialClamp_sub_le (c := q.endCenter) (q.endRadius_pos (L / 2)) hab.le
    (q.plumbingMap L (Complex.equivRealProdCLM.symm z))
  have h₂ := endRadius_lt_half hq (x := L / 2) (by linarith)
  have h₃ := norm_endCenter_sub_endCenter hr hq hrq.symm
  rw [he] at h₁
  linarith

/-- **The inserted half of a map of the capped cylinder is a continuous map of the plane.** If `u`
is continuous on the cylinder `ℂ ∖ {c_r}`, for the input `r` other than the capped input `q`, then
the inserted half of `u`, `u ∘ ψ` with the outside of the middle circle of the neck pulled onto
that circle, is continuous on all of `ℂ`, the pole included. -/
theorem continuous_plumbedInsertedMap (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    Continuous (plumbedInsertedMap q L u) :=
  (hu.comp_continuous (continuous_realChart_radialClamp_plumbingMap q L)
    (realChart_radialClamp_plumbingMap_mem hq hr hrq hL)).congr
      fun z ↦ (plumbedInsertedMap_apply q L u z).symm

/-- **The end loops of the inserted half converge to the neck loop.** Read as a map of the negative
plane, the inserted half of a map `u` of the plumbed sphere has end loops which are, beyond the
middle circle of the neck, the neck loop `t ↦ u(φ_q(L/2, t))`. -/
theorem tendsto_endLoopMap_negative_plumbedInsertedMap
    (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf) (hL : 0 < L) (t : I) :
    Tendsto (PSSPlane.negative.endLoopMap (plumbedInsertedMap q L u)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (plumbedNeckLoop hu hq hL t)) := by
  have hshift : Tendsto (fun z : ℝ × ℝ ↦ (-z.1 + Real.log 2 / (2 * π), z.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (atBot ×ˢ 𝓝 (t : ℝ)) :=
    ((tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot).comp tendsto_fst).prodMk
      tendsto_snd
  refine ((tendsto_plumbedInsertedMap_endChart_inf hu hq hL t).comp hshift).congr fun z ↦ ?_
  rw [PSSPlane.endLoopMap_negative_eq_comp_endChart_inf]
  rfl

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})

/-- **The cap of the inserted plane.** For a map `u` of the cylinder `ℂ ∖ {c_r}` obtained by
plumbing the negative plane into the input `q ≠ r` of the pair of pants, the raw cap of the neck
loop swept by the inserted half of `u`, read as a negative plane
(`TauCeti.Floer.PSSPlane.rawCap`). -/
def plumbedPlaneCap (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L) :
    RawCap (plumbedNeckLoop (continuousOn_plumbedSphere q L hu) hq hL) :=
  PSSPlane.negative.rawCap (continuous_plumbedInsertedMap hq hr hrq hL hu)
    (tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL)

theorem plumbedPlaneCap_def (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L) :
    plumbedPlaneCap hu hq hr hrq hL =
      PSSPlane.negative.rawCap (continuous_plumbedInsertedMap hq hr hrq hL hu)
        (tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL) :=
  (rfl)

end Plane

/-! ### Continuous families of inserted planes -/

section PlaneFamily

/-! Along a path in a moduli space of a capping family the neck length is one of the moving
parameters, so in this section the neck lengths `L μ` depend continuously on the member. -/

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {Λ : Type*} [TopologicalSpace Λ]
  {u : Λ → ℝ × ℝ → X} {L : Λ → ℝ}

/-- The radius of the circle of the end `q` at a height depending continuously on the member
depends continuously on the member. -/
private theorem continuous_endRadius_comp {f : Λ → ℝ} (hf : Continuous f) :
    Continuous fun μ ↦ q.endRadius (f μ) := by
  simp only [endRadius_def]
  fun_prop

/-- The real charts of the clamped plumbing maps of the inserted halves, for neck lengths `L μ`
depending continuously on the member, are continuous jointly in the member and the point. -/
private theorem continuous_realChart_radialClamp_plumbingMap_family (q : Puncture)
    (hLc : Continuous L) :
    Continuous fun z : Λ × ℝ × ℝ ↦ realChart (radialClamp q.endCenter (q.endRadius (L z.1 / 2))
      (q.endRadius (L z.1 / 2 + 1)) ∘ q.plumbingMap (L z.1)) z.2 := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  simp only [realChart_apply, Function.comp_apply]
  have hab := (q.endRadius_lt_endRadius_iff (x := L z.1 / 2 + 1) (y := L z.1 / 2)).2 (by linarith)
  -- The radii and the plumbed point depend continuously on `z`, and the clamp is jointly
  -- continuous in them.
  have hp : Continuous fun z : Λ × ℝ × ℝ ↦ (q.endRadius (L z.1 / 2),
      q.endRadius (L z.1 / 2 + 1), q.plumbingMap (L z.1) (Complex.equivRealProdCLM.symm z.2)) :=
    (continuous_endRadius_comp ((hLc.comp continuous_fst).div_const 2)).prodMk
      ((continuous_endRadius_comp (((hLc.comp continuous_fst).div_const 2).add
        continuous_const)).prodMk ((q.continuous_uncurry_plumbingMap).comp
          ((hLc.comp continuous_fst).prodMk
            (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd))))
  exact Complex.equivRealProdCLM.continuous.continuousAt.comp
    ((continuousAt_radialClamp_of_lt (q.endRadius_pos _) hab _).comp_of_eq hp.continuousAt rfl)

/-- **The inserted halves of a continuous family of maps** of the capped cylinder `ℂ ∖ {c_r}`, for
neck lengths `L μ > 0` depending continuously on the member, are continuous jointly in the member
and the point of the plane. -/
theorem continuous_plumbedInsertedMap_family (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hLc : Continuous L) (hL : ∀ μ, 0 < L μ)
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})) :
    Continuous fun z : Λ × ℝ × ℝ ↦ plumbedInsertedMap q (L z.1) (u z.1) z.2 :=
  (hU.comp_continuous (continuous_fst.prodMk
    (continuous_realChart_radialClamp_plumbingMap_family q hLc))
    fun z ↦ ⟨mem_univ _, realChart_radialClamp_plumbingMap_mem hq hr hrq (hL z.1) z.2⟩).congr
      fun z ↦ (plumbedInsertedMap_apply q (L z.1) (u z.1) z.2).symm

/-- The point of the end `q ≠ ∞` at a positive height lies in the capped cylinder `ℂ ∖ {c_r}`. -/
private theorem endChart_mem_cappedCylinder (hq : q ≠ inf) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    endChart q (s, t) ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ r.endCenter} :=
  Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1
    (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hs.le t)) r

/-- **The loops of a continuous family of maps along the middle circles of the necks**,
`(μ, t) ↦ u μ (φ_q(L μ / 2, t))`, are continuous jointly in the member and the angle. -/
private theorem continuous_apply_endChart_half_neck_family (hq : q ≠ inf) (hLc : Continuous L)
    (hL : ∀ μ, 0 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})) :
    Continuous fun w : Λ × ℝ ↦ u w.1 (endChart q (L w.1 / 2, w.2)) :=
  hU.comp_continuous (continuous_fst.prodMk ((contDiff_endChart q 0).continuous.comp
    (((hLc.comp continuous_fst).div_const 2).prodMk continuous_snd)))
    fun w ↦ ⟨mem_univ _, endChart_mem_cappedCylinder hq (half_pos (hL w.1)) w.2⟩

/-- **The neck loops of a continuous family of maps** of the capped cylinder, for neck lengths
depending continuously on the member, form a continuous family of loops. -/
private theorem continuous_plumbedNeckLoop_neck_family (hq : q ≠ inf) (hLc : Continuous L)
    (hL : ∀ μ, 0 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    (hu : ∀ μ, ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    Continuous fun w : Λ × I ↦
      plumbedNeckLoop (continuousOn_plumbedSphere q (L w.1) (hu w.1)) hq (hL w.1) w.2 :=
  ((continuous_apply_endChart_half_neck_family hq hLc hL hU).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
      fun w ↦ (plumbedNeckLoop_apply _ hq (hL w.1) w.2).symm

/-- Near a member `μ` the neck lengths stay below `L μ + 1`, so eventually along
`𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)` the height `s` of a point exceeds `L μ' / 2 + a` for its member `μ'`:
the points lie beyond the middle circles of the necks of all nearby members. -/
private theorem eventually_half_add_le (hLc : Continuous L) (μ : Λ) (a : ℝ) {t : ℝ} :
    ∀ᶠ z : Λ × ℝ × ℝ in 𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t), L z.1 / 2 + a ≤ z.2.1 := by
  filter_upwards [((eventually_ge_atTop ((L μ + 1) / 2 + a)).prod_inl (𝓝 t)).prod_inr (𝓝 μ),
    (hLc.continuousAt.eventually (gt_mem_nhds (lt_add_one (L μ)))).prod_inl
      (atTop ×ˢ 𝓝 t)] with z hz hzμ
  linarith

/-- **The end loops of the inserted halves of a continuous family converge to the neck loops**,
locally uniformly in the member. Read as maps of the negative plane, the inserted halves of maps
`u μ` of the capped cylinder `ℂ ∖ {c_r}`, for neck lengths `L μ > 0` depending continuously on the
member, have end loops which are, beyond the middle circles of the necks, the neck loops
`t ↦ u μ (φ_q(L μ / 2, t))`. -/
theorem tendsto_endLoopMap_negative_plumbedInsertedMap_family (hq : q ≠ inf) (hLc : Continuous L)
    (hL : ∀ μ, 0 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    (hu : ∀ μ, ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) (μ : Λ)
    (t : I) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦
        PSSPlane.negative.endLoopMap (plumbedInsertedMap q (L z.1) (u z.1)) z.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere q (L μ) (hu μ)) hq (hL μ) t)) := by
  rw [plumbedNeckLoop_apply]
  refine (((continuous_apply_endChart_half_neck_family hq hLc hL hU).tendsto (μ, (t : ℝ))).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [eventually_half_add_le hLc μ (Real.log 2 / (2 * π))] with z hz
  rw [Function.comp_apply, PSSPlane.endLoopMap_negative_eq_comp_endChart_inf]
  exact (plumbedInsertedMap_endChart_of_le (u := u z.1) (by linarith) z.2.2).symm

/-- **The caps of the inserted planes of a continuous family of maps** of the capped cylinder
`ℂ ∖ {c_r}`, for neck lengths `L μ > 0` depending continuously on the member, are the classes of a
continuous family of paths of loops: of paths `e μ` from the neck loop of `u μ` to the constant
loop, continuous jointly in the member and their two variables. The neck loops move with the member,
and so do the caps. -/
theorem exists_continuous_plumbedPlaneCap_family (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hLc : Continuous L) (hL : ∀ μ, 0 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    (hu : ∀ μ, ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ∃ e : ∀ μ, Path (plumbedNeckLoop (continuousOn_plumbedSphere q (L μ) (hu μ)) hq (hL μ))
        (Path.refl (u μ (endChart q (L μ / 2, 0)))),
      (Continuous fun x : Λ × I × I ↦ e x.1 x.2.1 x.2.2) ∧
      ∀ μ, plumbedPlaneCap (hu μ) hq hr hrq (hL μ) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ)) := by
  have hSμ (μ : Λ) := continuousOn_plumbedSphere q (L μ) (hu μ)
  have hI := continuous_plumbedInsertedMap_family hq hr hrq hLc hL hU
  -- Each cap is the trivial cap at the image of the pole transported along the end loops.
  obtain ⟨e, he, hE⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun μ ↦ Path.refl (Path.refl (plumbedInsertedMap q (L μ) (u μ) 0)))
    ((hI.comp (continuous_fst.prodMk (continuous_const : Continuous fun _ ↦ (0 : ℝ × ℝ)))).congr
      fun _ ↦ by simp)
    (fun μ ↦ PSSPlane.negative.endLoopHomotopy
      (continuous_plumbedInsertedMap hq hr hrq (hL μ) (hu μ))
      (tendsto_endLoopMap_negative_plumbedInsertedMap (hSμ μ) hq (hL μ)))
    (PSSPlane.negative.continuous_endLoopHomotopy_family
      (u := fun μ ↦ plumbedInsertedMap q (L μ) (u μ)) hI
      (fun μ ↦ continuous_plumbedInsertedMap hq hr hrq (hL μ) (hu μ))
      (γ := fun μ ↦ plumbedNeckLoop (hSμ μ) hq (hL μ))
      (continuous_plumbedNeckLoop_neck_family hq hLc hL hU hu)
      (fun μ ↦ tendsto_endLoopMap_negative_plumbedInsertedMap (hSμ μ) hq (hL μ))
      (tendsto_endLoopMap_negative_plumbedInsertedMap_family hq hLc hL hU hu))
  refine ⟨e, he.comp (f := fun x : Λ × I × I ↦ ((x.1, x.2.1), x.2.2)) (by fun_prop), fun μ ↦ ?_⟩
  rw [plumbedPlaneCap_def, PSSPlane.rawCap_def]
  exact hE μ

/-- The radial clamps of the receiving halves, for neck lengths `L μ` depending continuously on
the member, are continuous jointly in the member and the point of the pair of pants. -/
private theorem continuousOn_realChart_radialClamp_receiving_family (q : Puncture)
    (hLc : Continuous L) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ realChart (radialClamp q.endCenter
      (q.endRadius (L z.1 / 2)) (q.endRadius (L z.1 / 2 - 1))) z.2)
      (univ ×ˢ thricePuncturedSphereReal) := by
  refine fun z hz ↦ ContinuousAt.continuousWithinAt ?_
  simp only [realChart_apply]
  have hab := (q.endRadius_lt_endRadius_iff (x := L z.1 / 2) (y := L z.1 / 2 - 1)).2 (by linarith)
  have hp : Continuous fun z : Λ × ℝ × ℝ ↦ (q.endRadius (L z.1 / 2),
      q.endRadius (L z.1 / 2 - 1), Complex.equivRealProdCLM.symm z.2) :=
    (continuous_endRadius_comp ((hLc.comp continuous_fst).div_const 2)).prodMk
      ((continuous_endRadius_comp (((hLc.comp continuous_fst).div_const 2).sub
        continuous_const)).prodMk (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd))
  -- Off the center `c_q`, which is not a point of the pair of pants, the clamp is jointly
  -- continuous in its radii and the point.
  exact Complex.equivRealProdCLM.continuous.continuousAt.comp
    ((continuousAt_radialClamp_of_ne hab.ne
      (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.2) q)).comp_of_eq
        hp.continuousAt rfl)

/-- **The receiving halves of a continuous family of maps** of the capped cylinder `ℂ ∖ {c_r}`,
for neck lengths `L μ > 2` depending continuously on the member, form a continuous family of maps
of the pair of pants. -/
private theorem continuousOn_plumbedReceivingMap_neck_family (hq : q ≠ inf) (hLc : Continuous L)
    (hL : ∀ μ, 2 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) z.2)
      (univ ×ˢ thricePuncturedSphereReal) := by
  refine (hU.comp (continuousOn_fst.prodMk (continuousOn_realChart_radialClamp_receiving_family q
    hLc)) fun z hz ↦ ⟨mem_univ _, ?_⟩).congr fun z _ ↦ plumbedReceivingMap_apply _ _ _ _
  -- The clamp keeps the points of the pair of pants in the plumbed sphere, away from `c_r`.
  rw [Set.mem_ofPred_eq, equivRealProdCLM_symm_realChart]
  exact Puncture.ne_endCenter (radialClamp_mem_plumbedSphere (L := L z.1) hq
    ((q.endRadius_le_endRadius_iff).2 (by linarith [hL z.1]))
    ((q.endRadius_lt_endRadius_iff).2 (by linarith)) (endRadius_lt_half hq (by linarith [hL z.1]))
    (mem_thricePuncturedSphereReal_iff.1 hz.2)).1 r

/-- **The receiving halves of a continuous family along the end `q`** converge to the neck loops,
locally uniformly in the member, for neck lengths depending continuously on the member. -/
private theorem tendsto_plumbedReceivingMap_endChart_self_neck_family (hq : q ≠ inf)
    (hLc : Continuous L) (hL : ∀ μ, 0 < L μ) (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    (hu : ∀ μ, ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) (μ : Λ)
    (t : I) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart q z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere q (L μ) (hu μ)) hq (hL μ) t)) := by
  rw [plumbedNeckLoop_apply]
  refine (((continuous_apply_endChart_half_neck_family hq hLc hL hU).tendsto (μ, (t : ℝ))).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [eventually_half_add_le hLc μ 0] with z hz
  exact (plumbedReceivingMap_endChart_of_le (u := u z.1) (by linarith) z.2.2).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along another input end**, for neck lengths `L μ > 2`: if
the loops of the maps `u μ` along the input end `r ≠ q` converge to `a` along a filter `l` of
members, so do those of their receiving halves. -/
private theorem tendsto_plumbedReceivingMap_endChart_of_ne_neck_family (hq : q ≠ inf)
    (hL : ∀ μ, 2 < L μ) {p : Puncture} (hp : p ≠ inf) (hpq : p ≠ q) {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart p z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart p z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedReceivingMap_endChart_of_ne hq (hL z.1) hp hpq hz).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along the output end**, for neck lengths `L μ ≥ 2`: if the
loops of the maps `u μ` along the output end converge to `a` along a filter `l` of members, so do
those of their receiving halves. -/
private theorem tendsto_plumbedReceivingMap_endChart_inf_neck_family (hL : ∀ μ, 2 ≤ L μ)
    {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart inf z.2))
      (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedReceivingMap_endChart_inf (le_min hz (by linarith [hL z.1]))).symm

end PlaneFamily

/-! ### The seamed cylinders -/

section Cylinder

variable {X : Type*} [TopologicalSpace X] {L : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {y₁ y : X} {γ₁ : Path y₁ y₁} {γ : Path y y}

section Left

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})

/-- **The seamed cylinder of a map of the pair of pants capped by a plane at the input `0`.** For a
map `u` of the cylinder `ℂ ∖ {1}`, obtained by plumbing the negative plane into the input `0` of
the pair of pants, whose loops along the input `1` and the output converge to `γ₁` and `γ`: the
seamed pair of pants of the receiving half (`TauCeti.Floer.plumbedReceivingHomLeft`) with its
first input capped by the cap of the inserted plane (`TauCeti.Floer.plumbedPlaneCap`) moved along
the neck seam. It runs from `γ` to `γ₁` conjugated along the seam of the remaining input. -/
def plumbedPlaneHomLeft
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨(plumbedReceivingSeam (continuousOn_plumbedSphere zero L hu) (by decide) hL
        (by decide) (by decide) hγ₁ hγ).conjLoop γ₁⟩ :=
  RawCap.pantsCapLeft (plumbedReceivingHomLeft hL
      (continuousOn_plumbedSphere zero L hu) hγ₁ hγ)
    (RawCap.transport (plumbedNeckSeam
        (continuousOn_plumbedSphere zero L hu) (by decide) hL hγ)
      (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide) (by linarith)))

theorem plumbedPlaneHomLeft_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedPlaneHomLeft hL hu hγ₁ hγ =
      RawCap.pantsCapLeft (plumbedReceivingHomLeft hL
        (continuousOn_plumbedSphere zero L hu) hγ₁ hγ)
        (RawCap.transport (plumbedNeckSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL hγ)
          (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide) (by linarith))) :=
  (rfl)

end Left

section Right

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})

/-- **The seamed cylinder of a map of the pair of pants capped by a plane at the input `1`.** For a
map `u` of the cylinder `ℂ ∖ {0}`, obtained by plumbing the negative plane into the input `1` of
the pair of pants, whose loops along the input `0` and the output converge to `γ₁` and `γ`: the
seamed pair of pants of the receiving half (`TauCeti.Floer.plumbedReceivingHomRight`) with its
second input capped by the cap of the inserted plane (`TauCeti.Floer.plumbedPlaneCap`) moved along
the neck seam. It runs from `γ` to `γ₁` conjugated along the seam of the remaining input. -/
def plumbedPlaneHomRight
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨(plumbedReceivingSeam (continuousOn_plumbedSphere one L hu) (by decide) hL
        (by decide) (by decide) hγ₁ hγ).conjLoop γ₁⟩ :=
  RawCap.pantsCapRight (plumbedReceivingHomRight hL
      (continuousOn_plumbedSphere one L hu) hγ₁ hγ)
    (RawCap.transport (plumbedNeckSeam
        (continuousOn_plumbedSphere one L hu) (by decide) hL hγ)
      (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide) (by linarith)))

theorem plumbedPlaneHomRight_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedPlaneHomRight hL hu hγ₁ hγ =
      RawCap.pantsCapRight (plumbedReceivingHomRight hL
        (continuousOn_plumbedSphere one L hu) hγ₁ hγ)
        (RawCap.transport (plumbedNeckSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL hγ)
          (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide) (by linarith))) :=
  (rfl)

end Right

end Cylinder

/-! ### Gluing caps along the seamed cylinders -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y : X} {γ₁ : Path y₁ y₁} {γ : Path y y}

section Left

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing a cap class along the seamed cylinder of a map capped by a plane at the input `0`** is
gluing it along the seamed pair of pants of the receiving half, with the first input capped by the
cap class of the inserted plane moved along the neck seam. -/
theorem glue_plumbedPlaneHomLeft (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomLeft hL
        (continuousOn_plumbedSphere zero L hu) hγ₁ hγ)
        (transport (plumbedNeckSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL hγ)
          (mk ω c (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide)
            (by linarith))))
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  rw [transport_mk, pantsGlue_mk_left, plumbedPlaneHomLeft_def]

/-- **The class of a map capped by a plane at the input `0` is the sum of the classes of its
halves.** Relative to cap classes `q₁` of the remaining input and `q₀` of the output, the class of
the seamed cylinder of `u` is the class of the receiving half, relative to a cap class `r₀` of the
neck loop, `q₁` and `q₀`, plus the class `r₀ -ᵥ [u_plane]` in which the inserted plane is counted,
whatever `r₀` is. -/
theorem cylinderClass_glue_plumbedPlaneHomLeft [PathConnectedSpace X] [Nonempty (RawCap γ)]
    (r₀ : SphericalCapClass ω c (plumbedNeckLoop
      (continuousOn_plumbedSphere zero L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₁ : SphericalCapClass ω c γ₁) (q₀ : SphericalCapClass ω c γ) :
    cylinderClass (fun q₁ ↦ glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)) q₁ q₀ =
      productClass (fun q q₁ ↦ pantsGlue (plumbedReceivingHomLeft hL
            (continuousOn_plumbedSphere zero L hu) hγ₁ hγ)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere zero L hu) (by decide) hL hγ) q)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere zero L hu) (by decide) hL
            (by decide) (by decide) hγ₁ hγ) q₁)) r₀ q₁ q₀ +
        (r₀ -ᵥ mk ω c (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide)
          (by linarith))) := by
  have : Nonempty (RawCap (plumbedNeckLoop (continuousOn_plumbedSphere zero L hu)
      (by decide) (by linarith : (0 : ℝ) < L))) :=
    ⟨plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide) (by linarith)⟩
  simp_rw [glue_plumbedPlaneHomLeft]
  rw [cylinderClass_def, productClass_def]
  conv_lhs => rw [← vsub_vadd (mk ω c _) r₀]
  rw [transport_vadd, pantsGlue_vadd_left, vsub_vadd_eq_vsub_sub, sub_eq_add_neg,
    neg_vsub_eq_vsub_rev]

end Left

section Right

variable (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing a cap class along the seamed cylinder of a map capped by a plane at the input `1`** is
gluing it along the seamed pair of pants of the receiving half, with the second input capped by
the cap class of the inserted plane moved along the neck seam. -/
theorem glue_plumbedPlaneHomRight (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomRight hL
        (continuousOn_plumbedSphere one L hu) hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)
        (transport (plumbedNeckSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL hγ)
          (mk ω c (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide)
            (by linarith)))) := by
  rw [transport_mk, pantsGlue_mk_right, plumbedPlaneHomRight_def]

/-- **The class of a map capped by a plane at the input `1` is the sum of the classes of its
halves.** Relative to cap classes `q₁` of the remaining input and `q₀` of the output, the class of
the seamed cylinder of `u` is the class of the receiving half, relative to `q₁`, a cap class `r₀`
of the neck loop and `q₀`, plus the class `r₀ -ᵥ [u_plane]` in which the inserted plane is counted,
whatever `r₀` is. -/
theorem cylinderClass_glue_plumbedPlaneHomRight [PathConnectedSpace X] [Nonempty (RawCap γ)]
    (r₀ : SphericalCapClass ω c (plumbedNeckLoop
      (continuousOn_plumbedSphere one L hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₁ : SphericalCapClass ω c γ₁) (q₀ : SphericalCapClass ω c γ) :
    cylinderClass (fun q₁ ↦ glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)) q₁ q₀ =
      productClass (fun q₁ q ↦ pantsGlue (plumbedReceivingHomRight hL
            (continuousOn_plumbedSphere one L hu) hγ₁ hγ)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere one L hu) (by decide) hL
            (by decide) (by decide) hγ₁ hγ) q₁)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere one L hu) (by decide) hL hγ) q))
          q₁ r₀ q₀ +
        (r₀ -ᵥ mk ω c (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide)
          (by linarith))) := by
  have : Nonempty (RawCap (plumbedNeckLoop (continuousOn_plumbedSphere one L hu)
      (by decide) (by linarith : (0 : ℝ) < L))) :=
    ⟨plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide) (by linarith)⟩
  simp_rw [glue_plumbedPlaneHomRight]
  rw [cylinderClass_def, productClass_def]
  conv_lhs => rw [← vsub_vadd (mk ω c _) r₀]
  rw [transport_vadd, pantsGlue_vadd_right, vsub_vadd_eq_vsub_sub, sub_eq_add_neg,
    neg_vsub_eq_vsub_rev]

end Right

/-! ### The class along a continuous family of maps -/

section Family

variable {X : Type} [TopologicalSpace X]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y : X} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- Gluing a cap class along the seamed cylinder of a map capped by a plane at the input `0`,
written out: the cap of the plane and the cap class of the remaining input are lifted along the
input ends of the receiving half, glued side by side, and lifted along its core and output end. -/
private theorem glue_plumbedPlaneHomLeft_eq_transportAlong {L : ℝ} (hL : 4 < L) {u : ℝ × ℝ → X}
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere zero L hu) (by decide)
            (by linarith)) fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere zero L hu) (by decide)
                (by linarith)) (q := zero) (by decide)
              (tendsto_plumbedReceivingMap_endChart_self (continuousOn_plumbedSphere zero L hu)
                (by decide) (by linarith)))
            (mk ω c (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide)
              (by linarith))))
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere zero L hu) (by decide)
                (by linarith)) (q := one) (by decide)
              fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
                (by decide) (by decide) (hγ₁ t)) q₁)) := by
  rw [glue_plumbedPlaneHomLeft, plumbedReceivingHomLeft_def]
  exact pantsGlue_pairOfPantsHom _ _ _ _ _ _

/-- **The class of a map capped by a plane at the input `0` is constant along a continuous family
of maps and neck lengths** with fixed asymptotic loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the
cylinder `ℂ ∖ {1}`, obtained by plumbing the negative plane into the input `0` of the pair of pants
along necks of lengths `L μ > 4` depending continuously on `μ`. Let the maps be continuous jointly
in `μ` and the point, and let their loops along the input `1` and the output converge to `γ₁` and
`γ`, jointly with the angular coordinate and locally uniformly in `μ`, as along a path in a moduli
space of the capping family, whose parameter is the neck length. Then gluing a cap class of `γ₁`
along the seamed cylinder of `u 0`, cut at the middle circle of its neck of length `L 0`, and along
that of `u 1`, cut at its neck of length `L 1`, gives the same cap class of `γ`. So `u 0` and `u 1`
have the same class relative to any cap classes of `γ₁` and `γ`. The neck loop, the cap of the
inserted plane and the input loop of the receiving half all move with `μ`; only the glued cap class
is constant. -/
theorem glue_plumbedPlaneHomLeft_eq_of_continuous {u : I → ℝ × ℝ → X} {L : I → ℝ}
    (hLc : Continuous L) (hL : ∀ μ, 4 < L μ)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter}))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft (hL 0) hu₀ h₀γ₁ h₀γ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero (L 0) hu₀) (by decide) (hL 0)
          (by decide) (by decide) h₀γ₁ h₀γ) q₁) =
      glue (plumbedPlaneHomLeft (hL 1) hu₁ h₁γ₁ h₁γ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero (L 1) hu₁) (by decide) (hL 1)
          (by decide) (by decide) h₁γ₁ h₁γ) q₁) := by
  have hL₀ (μ : I) : 0 < L μ := by linarith [hL μ]
  have hL₂ (μ : I) : 2 < L μ := by linarith [hL μ]
  have hq : zero ≠ inf := by decide
  have hr : one ≠ inf := by decide
  have hrq : one ≠ zero := by decide
  -- Every member is continuous on the cylinder and converges along its two ends.
  have hu (μ : I) : ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter} :=
    hU.uncurry_left μ (mem_univ _)
  have hγ₁ (μ : I) (t : I) :
      Tendsto (u μ ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  -- The family of receiving halves, cut at the moving middle circles of the necks.
  have hR := continuousOn_plumbedReceivingMap_neck_family hq hLc hL₂ hU
  have hSμ (μ : I) := continuousOn_plumbedSphere zero (L μ) (hu μ)
  have hRμ (μ : I) := continuousOn_plumbedReceivingMap (hSμ μ) hq (hL₂ μ)
  rw [glue_plumbedPlaneHomLeft_eq_transportAlong, glue_plumbedPlaneHomLeft_eq_transportAlong]
  induction q₁ using induction_on with | h D₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  -- The caps of the inserted planes are the classes of a continuous family of paths of loops.
  obtain ⟨eP, heP, hEP⟩ := exists_continuous_plumbedPlaneCap_family hq hr hrq hLc hL₀ hU hu
  rw [hEP 0, hEP 1]
  -- Glued with the cap of the remaining input along the receiving halves, they give one cap.
  exact RawCap.transportAlong_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap zero (L μ) (u μ)) hR hRμ
    (continuous_plumbedNeckLoop_neck_family hq hLc hL₀ hU hu) (γ₁.continuous.comp continuous_snd)
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (hSμ μ) hq (hL₀ μ))
    (tendsto_plumbedReceivingMap_endChart_self_neck_family hq hLc hL₀ hU hu)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq (hL₂ μ) hr hrq (hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_neck_family hq hL₂ hr hrq (Hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_neck_family (fun μ ↦ (hL₂ μ).le)
      (Hγ μ t))
    eP heP (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd)

/-- The segment `μ ↦ L + μ (L' - L)` of neck lengths from `L` to `L'` stays above `4` when its
endpoints do. -/
private theorem four_lt_add_mul_sub {L L' : ℝ} (hL : 4 < L) (hL' : 4 < L') (μ : I) :
    4 < L + μ * (L' - L) := by
  rcases le_total L L' with h | h
  · nlinarith [unitInterval.nonneg μ]
  · nlinarith [unitInterval.le_one μ]

/-- **The class of a map capped by a plane at the input `0` does not depend on the neck length.**
For a map `u` of the cylinder `ℂ ∖ {1}` whose loops along the input `1` and the output converge to
`γ₁` and `γ`, and two neck lengths `L, L' > 4`, gluing a cap class of `γ₁` along the seamed
cylinder of `u` cut at the middle circle of the neck of length `L` gives the same cap class of `γ`
as cutting it at the middle circle of the neck of length `L'`. -/
theorem glue_plumbedPlaneHomLeft_eq_of_four_lt {u : ℝ × ℝ → X} {L L' : ℝ} (hL : 4 < L)
    (hL' : 4 < L') (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      glue (plumbedPlaneHomLeft hL' hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L' hu) (by decide) hL'
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  -- The glued cap class as a function of the neck length.
  let G (ℓ : ℝ) (h : 4 < ℓ) : SphericalCapClass ω c γ :=
    glue (plumbedPlaneHomLeft h hu hγ₁ hγ) (transport (plumbedReceivingSeam
      (continuousOn_plumbedSphere zero ℓ hu) (by decide) h (by decide) (by decide) hγ₁ hγ) q₁)
  have hG (a b : ℝ) (ha : 4 < a) (hb : 4 < b) (hab : a = b) : G a ha = G b hb := by
    subst hab
    rfl
  -- Move the neck length along the segment from `L` to `L'`, keeping the map fixed.
  have key : G (L + (0 : I) * (L' - L)) (four_lt_add_mul_sub hL hL' 0) =
      G (L + (1 : I) * (L' - L)) (four_lt_add_mul_sub hL hL' 1) :=
    glue_plumbedPlaneHomLeft_eq_of_continuous (u := fun _ ↦ u) (by fun_prop)
      (four_lt_add_mul_sub hL hL') (hu.comp continuousOn_snd fun _ hz ↦ hz.2)
      (fun _ t ↦ (hγ₁ t).comp tendsto_snd) (fun _ t ↦ (hγ t).comp tendsto_snd) hu hγ₁ hγ hu hγ₁ hγ
      q₁
  exact (hG _ _ _ _ (by simp)).trans (key.trans (hG _ _ _ _ (by simp)))

/-- Gluing a cap class along the seamed cylinder of a map capped by a plane at the input `1`,
written out: the cap of the plane and the cap class of the remaining input are lifted along the
input ends of the receiving half, glued side by side, and lifted along its core and output end. -/
private theorem glue_plumbedPlaneHomRight_eq_transportAlong {L : ℝ} (hL : 4 < L) {u : ℝ × ℝ → X}
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere one L hu) (by decide)
            (by linarith)) fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere one L hu) (by decide)
                (by linarith)) (q := zero) (by decide)
              fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
                (by decide) (by decide) (hγ₁ t)) q₁)
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere one L hu) (by decide)
                (by linarith)) (q := one) (by decide)
              (tendsto_plumbedReceivingMap_endChart_self (continuousOn_plumbedSphere one L hu)
                (by decide) (by linarith)))
            (mk ω c (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide)
              (by linarith))))) := by
  rw [glue_plumbedPlaneHomRight, plumbedReceivingHomRight_def]
  exact pantsGlue_pairOfPantsHom _ _ _ _ _ _

/-- **The class of a map capped by a plane at the input `1` is constant along a continuous family
of maps and neck lengths** with fixed asymptotic loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the
cylinder `ℂ ∖ {0}`, obtained by plumbing the negative plane into the input `1` of the pair of pants
along necks of lengths `L μ > 4` depending continuously on `μ`. Let the maps be continuous jointly
in `μ` and the point, and let their loops along the input `0` and the output converge to `γ₁` and
`γ`, jointly with the angular coordinate and locally uniformly in `μ`, as along a path in a moduli
space of the capping family, whose parameter is the neck length. Then gluing a cap class of `γ₁`
along the seamed cylinder of `u 0`, cut at the middle circle of its neck of length `L 0`, and along
that of `u 1`, cut at its neck of length `L 1`, gives the same cap class of `γ`. So `u 0` and `u 1`
have the same class relative to any cap classes of `γ₁` and `γ`. The neck loop, the cap of the
inserted plane and the input loop of the receiving half all move with `μ`; only the glued cap class
is constant. -/
theorem glue_plumbedPlaneHomRight_eq_of_continuous {u : I → ℝ × ℝ → X} {L : I → ℝ}
    (hLc : Continuous L) (hL : ∀ μ, 4 < L μ)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter}))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight (hL 0) hu₀ h₀γ₁ h₀γ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one (L 0) hu₀) (by decide) (hL 0)
          (by decide) (by decide) h₀γ₁ h₀γ) q₁) =
      glue (plumbedPlaneHomRight (hL 1) hu₁ h₁γ₁ h₁γ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one (L 1) hu₁) (by decide) (hL 1)
          (by decide) (by decide) h₁γ₁ h₁γ) q₁) := by
  have hL₀ (μ : I) : 0 < L μ := by linarith [hL μ]
  have hL₂ (μ : I) : 2 < L μ := by linarith [hL μ]
  have hq : one ≠ inf := by decide
  have hr : zero ≠ inf := by decide
  have hrq : zero ≠ one := by decide
  -- Every member is continuous on the cylinder and converges along its two ends.
  have hu (μ : I) : ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter} :=
    hU.uncurry_left μ (mem_univ _)
  have hγ₁ (μ : I) (t : I) :
      Tendsto (u μ ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  -- The family of receiving halves, cut at the moving middle circles of the necks.
  have hR := continuousOn_plumbedReceivingMap_neck_family hq hLc hL₂ hU
  have hSμ (μ : I) := continuousOn_plumbedSphere one (L μ) (hu μ)
  have hRμ (μ : I) := continuousOn_plumbedReceivingMap (hSμ μ) hq (hL₂ μ)
  rw [glue_plumbedPlaneHomRight_eq_transportAlong, glue_plumbedPlaneHomRight_eq_transportAlong]
  induction q₁ using induction_on with | h D₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  -- The caps of the inserted planes are the classes of a continuous family of paths of loops.
  obtain ⟨eP, heP, hEP⟩ := exists_continuous_plumbedPlaneCap_family hq hr hrq hLc hL₀ hU hu
  rw [hEP 0, hEP 1]
  -- Glued with the cap of the remaining input along the receiving halves, they give one cap.
  exact RawCap.transportAlong_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap one (L μ) (u μ)) hR hRμ
    (γ₁.continuous.comp continuous_snd) (continuous_plumbedNeckLoop_neck_family hq hLc hL₀ hU hu)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq (hL₂ μ) hr hrq (hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_neck_family hq hL₂ hr hrq (Hγ₁ μ t))
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (hSμ μ) hq (hL₀ μ))
    (tendsto_plumbedReceivingMap_endChart_self_neck_family hq hLc hL₀ hU hu)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_neck_family (fun μ ↦ (hL₂ μ).le)
      (Hγ μ t))
    (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd) eP heP

/-- **The class of a map capped by a plane at the input `1` does not depend on the neck length.**
For a map `u` of the cylinder `ℂ ∖ {0}` whose loops along the input `0` and the output converge to
`γ₁` and `γ`, and two neck lengths `L, L' > 4`, gluing a cap class of `γ₁` along the seamed
cylinder of `u` cut at the middle circle of the neck of length `L` gives the same cap class of `γ`
as cutting it at the middle circle of the neck of length `L'`. -/
theorem glue_plumbedPlaneHomRight_eq_of_four_lt {u : ℝ × ℝ → X} {L L' : ℝ} (hL : 4 < L)
    (hL' : 4 < L') (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) :
    glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      glue (plumbedPlaneHomRight hL' hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L' hu) (by decide) hL'
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  -- The glued cap class as a function of the neck length.
  let G (ℓ : ℝ) (h : 4 < ℓ) : SphericalCapClass ω c γ :=
    glue (plumbedPlaneHomRight h hu hγ₁ hγ) (transport (plumbedReceivingSeam
      (continuousOn_plumbedSphere one ℓ hu) (by decide) h (by decide) (by decide) hγ₁ hγ) q₁)
  have hG (a b : ℝ) (ha : 4 < a) (hb : 4 < b) (hab : a = b) : G a ha = G b hb := by
    subst hab
    rfl
  -- Move the neck length along the segment from `L` to `L'`, keeping the map fixed.
  have key : G (L + (0 : I) * (L' - L)) (four_lt_add_mul_sub hL hL' 0) =
      G (L + (1 : I) * (L' - L)) (four_lt_add_mul_sub hL hL' 1) :=
    glue_plumbedPlaneHomRight_eq_of_continuous (u := fun _ ↦ u) (by fun_prop)
      (four_lt_add_mul_sub hL hL') (hu.comp continuousOn_snd fun _ hz ↦ hz.2)
      (fun _ t ↦ (hγ₁ t).comp tendsto_snd) (fun _ t ↦ (hγ t).comp tendsto_snd) hu hγ₁ hγ hu hγ₁ hγ
      q₁
  exact (hG _ _ _ _ (by simp)).trans (key.trans (hG _ _ _ _ (by simp)))

end Family

end SphericalCapClass

end TauCeti.Floer
