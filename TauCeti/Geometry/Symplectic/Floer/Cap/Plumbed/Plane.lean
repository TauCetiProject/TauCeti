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

**Continuous families.** The glued cap class does not change along a continuous family of maps
`u μ`, `μ ∈ [0, 1]`, of the cylinder `ℂ ∖ {c_r}` with a fixed neck length `L`, continuous jointly
in `μ` and the point, whose loops along the remaining input and the output converge to fixed loops
locally uniformly in `μ`, as along a path in a moduli space of maps capped by a plane with fixed
asymptotic orbits (`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_continuous`), so the members
`u 0` and `u 1` have the same class relative to any caps of those loops. The neck loops move with
`μ`, and so do the caps of the inserted planes. These caps are the classes of a continuous family
of paths of loops (`TauCeti.Floer.exists_continuous_plumbedPlaneCap_eq`), obtained by transporting
the trivial caps of the images of the pole along the continuous family of end homotopies of the
inserted halves (`TauCeti.Floer.PSSPlane.continuous_endLoopHomotopy_family`). The receiving halves
form a continuous family of maps of the pair of pants
(`TauCeti.Floer.continuousOn_plumbedReceivingMap_family`) whose input loops at `q` are the moving
neck loops, and gluing continuous families of caps along such a family is constant
(`TauCeti.Floer.RawCap.transportAlong_pairOfPantsOutputHomotopy_pantsGlue_eq_of_continuous`).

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
* `TauCeti.Floer.continuous_plumbedInsertedMap_family`,
  `TauCeti.Floer.exists_continuous_plumbedPlaneCap_eq`: the inserted halves of a continuous family
  form a continuous family of planes, whose caps are a continuous family of paths of loops.
* `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`,
  `TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomRight_eq_of_continuous`: gluing a cap class
  along the seamed cylinder is constant along a continuous family of maps with fixed asymptotic
  loops.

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

/-- **The inserted halves of a continuous family of maps of the capped cylinder form a continuous
family of maps of the plane.** If the maps `v μ` are continuous jointly in the member and the point
of the cylinder `ℂ ∖ {c_r}`, for the input `r` other than the capped input `q`, then their inserted
halves are continuous jointly in the member and the point of `ℂ`, the pole included. -/
theorem continuous_plumbedInsertedMap_family {Λ : Type*} [TopologicalSpace Λ]
    {v : Λ → ℝ × ℝ → X} (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L)
    (hv : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ v z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})) :
    Continuous fun z : Λ × ℝ × ℝ ↦ plumbedInsertedMap q L (v z.1) z.2 := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  have hclamp := continuous_radialClamp q.endCenter (q.endRadius_pos (L / 2 + 1)) hab
  have hψ : Continuous (q.plumbingMap L) :=
    ((q.contDiff_plumbingMap L (n := 0)).restrict_scalars ℝ).continuous
  -- the real chart of the clamped plumbing map is a composition of continuous maps
  have hchart : Continuous (realChart (radialClamp q.endCenter (q.endRadius (L / 2))
      (q.endRadius (L / 2 + 1)) ∘ q.plumbingMap L)) :=
    (Complex.equivRealProdCLM.continuous.comp ((hclamp.comp hψ).comp
      Complex.equivRealProdCLM.symm.continuous)).congr fun z ↦ (realChart_apply _ z).symm
  refine (hv.comp_continuous (continuous_fst.prodMk (hchart.comp continuous_snd))
    fun z ↦ ⟨mem_univ _, ?_⟩).congr fun z ↦ (plumbedInsertedMap_apply q L (v z.1) z.2).symm
  -- the clamp lands within the radius `1/2` of the middle circle about `c_q`, away from `c_r`
  rw [Set.mem_ofPred_eq, Function.comp_apply, equivRealProdCLM_symm_realChart,
    Function.comp_apply]
  intro he
  have h₁ := norm_radialClamp_sub_le (c := q.endCenter) (q.endRadius_pos (L / 2)) hab.le
    (q.plumbingMap L (Complex.equivRealProdCLM.symm z.2))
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
  (continuous_plumbedInsertedMap_family (v := fun _ : Unit ↦ u) hq hr hrq hL
    (hu.comp continuousOn_snd fun _ hz ↦ hz.2)).comp (Continuous.prodMk_right ())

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

/-! ### The caps of the inserted planes of a continuous family -/

section PlaneFamily

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {L : ℝ} {Λ : Type*} [TopologicalSpace Λ]
  {u : Λ → ℝ × ℝ → X}

/-- The neck loops `t ↦ u μ (φ_q(L/2, t))` of a family of maps continuous jointly in the member
and the point of the cylinder `ℂ ∖ {c_r}` are continuous jointly in the member and the angle. -/
private theorem continuous_apply_endChart_half_family (hq : q ≠ inf) (hL : 0 < L)
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter})) :
    Continuous fun w : Λ × ℝ ↦ u w.1 (endChart q (L / 2, w.2)) :=
  hU.comp_continuous (continuous_fst.prodMk ((contDiff_endChart q 0).continuous.comp
    (by fun_prop))) fun _ ↦ ⟨mem_univ _, ne_endCenter (mem_thricePuncturedSphereReal_iff.1
      (endChart_mem_thricePuncturedSphereReal (by rw [endSign_eq_one hq, one_mul]; linarith))) r⟩

/-- **The caps of the inserted planes of a continuous family are a continuous family of paths of
loops.** Let `u μ` be maps of the cylinder `ℂ ∖ {c_r}`, continuous jointly in the member and the
point, obtained by plumbing the negative plane into the input `q ≠ r` of the pair of pants. Then
the caps `TauCeti.Floer.plumbedPlaneCap` of their neck loops, which move with `μ`, are the classes
of paths of loops `p μ` from the neck loop to the constant loop, continuous jointly in the member,
the time of the path and the time of the loop. -/
theorem exists_continuous_plumbedPlaneCap_eq (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q)
    (hL : 0 < L)
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2)
      (univ ×ˢ {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}))
    (hu : ∀ μ, ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ∃ p : ∀ μ, Path (plumbedNeckLoop (continuousOn_plumbedSphere q L (hu μ)) hq hL)
        (Path.refl (u μ (endChart q (L / 2, 0)))),
      (Continuous fun w : Λ × I × I ↦ p w.1 w.2.1 w.2.2) ∧
        ∀ μ, plumbedPlaneCap (hu μ) hq hr hrq hL =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p μ)) := by
  have hP := continuous_plumbedInsertedMap_family hq hr hrq hL hU
  have hN := continuous_apply_endChart_half_family hq hL hU
  -- Beyond the middle circle, the end loops of the inserted halves are the neck loops.
  have hlim (μ : Λ) (t : I) : Tendsto
      (fun w : Λ × ℝ × ℝ ↦ PSSPlane.negative.endLoopMap (plumbedInsertedMap q L (u w.1)) w.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (plumbedNeckLoop (continuousOn_plumbedSphere q L (hu μ)) hq hL t)) := by
    rw [plumbedNeckLoop_apply]
    refine ((hN.tendsto (μ, (t : ℝ))).comp (tendsto_fst.prodMk_nhds
      (tendsto_snd.comp tendsto_snd))).congr' ?_
    filter_upwards [((eventually_ge_atTop (L / 2 + Real.log 2 / (2 * π))).prod_inl
      (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with w hw
    rw [PSSPlane.endLoopMap_negative_eq_comp_endChart_inf]
    simp only [Function.comp_apply]
    rw [plumbedInsertedMap_endChart_of_le (by linarith)]
  obtain ⟨p, hp, hpE⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun μ ↦ Path.refl (Path.refl (plumbedInsertedMap q L (u μ) 0)))
    ((hP.comp (continuous_fst.prodMk (continuous_const (y := (0 : ℝ × ℝ))))).congr
      fun _ ↦ by simp)
    (fun μ ↦ PSSPlane.negative.endLoopHomotopy (continuous_plumbedInsertedMap hq hr hrq hL (hu μ))
      (tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL))
    (PSSPlane.negative.continuous_endLoopHomotopy_family hP
      ((hN.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
        fun w ↦ (plumbedNeckLoop_apply _ hq hL w.2).symm)
      (fun μ ↦ continuous_plumbedInsertedMap hq hr hrq hL (hu μ))
      (fun μ ↦ tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL) hlim)
  refine ⟨p, hp.comp (by fun_prop : Continuous fun w : Λ × I × I ↦ ((w.1, w.2.1), w.2.2)),
    fun μ ↦ ?_⟩
  rw [plumbedPlaneCap_def, PSSPlane.rawCap_def]
  exact hpE μ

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

/-! ### The receiving halves of a continuous family -/

section ReceivingFamily

variable {X : Type*} [TopologicalSpace X] {q r : Puncture} {L : ℝ} {Z : Type*} {l : Filter Z}
  {v : Z → ℝ × ℝ → X} {t : ℝ} {a : X}

/-- Along another input end, the receiving halves of a family of maps converge along a filter of
members wherever the maps do, since there they are the maps. -/
private theorem tendsto_plumbedReceivingMap_endChart_of_ne_family (hq : q ≠ inf) (hL : 2 < L)
    (hr : r ≠ inf) (hrq : r ≠ q)
    (h : Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (endChart r z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ plumbedReceivingMap q L (v z.1) (endChart r z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedReceivingMap_endChart_of_ne hq hL hr hrq hz).symm

/-- Along the output end, the receiving halves of a family of maps converge along a filter of
members wherever the maps do, since there they are the maps. -/
private theorem tendsto_plumbedReceivingMap_endChart_inf_family
    (h : Tendsto (fun z : Z × ℝ × ℝ ↦ v z.1 (endChart inf z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Z × ℝ × ℝ ↦ plumbedReceivingMap q L (v z.1) (endChart inf z.2))
      (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_le_atBot (min 0 (L / 2 - 1))).prod_inl (𝓝 t)).prod_inr l]
    with z hz
  exact (plumbedReceivingMap_endChart_inf hz).symm

/-- Along the capped end `q`, the receiving halves of a family of maps whose neck loops are
continuous jointly in the member and the angle converge to the neck loops, locally uniformly in
the member: beyond the middle circle their loops are the neck loops. -/
private theorem tendsto_plumbedReceivingMap_endChart_self_family {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} (hN : Continuous fun w : Λ × ℝ ↦ u w.1 (endChart q (L / 2, w.2)))
    (μ : Λ) (t : ℝ) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q L (u z.1) (endChart q z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 (u μ (endChart q (L / 2, t)))) := by
  refine ((hN.tendsto (μ, t)).comp (tendsto_fst.prodMk_nhds
    (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [((eventually_ge_atTop (L / 2)).prod_inl (𝓝 t)).prod_inr (𝓝 μ)] with z hz
  exact (plumbedReceivingMap_endChart_of_le hz _).symm

end ReceivingFamily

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

/-! ### Continuous families -/

section Family

variable {u : I → ℝ × ℝ → X}

/-- **The glued cap class is constant along a continuous family of maps capped by a plane at the
input `0`.** Let `u μ`, for `μ ∈ [0, 1]`, be maps of the cylinder `ℂ ∖ {1}`, obtained by plumbing
the negative plane into the input `0` of the pair of pants, continuous jointly in `μ` and the
point, whose loops along the input `1` and the output converge to `γ₁` and `γ`, jointly with the
angular coordinate and locally uniformly in `μ`. Then gluing a cap class of `γ₁` along the seamed
cylinders of `u 0` and of `u 1` gives the same cap class of `γ`, although the neck loops, and the
caps of the inserted planes, move with `μ`. The continuity and convergence of `u 0` and `u 1`,
which follow from the joint hypotheses, are arguments because the statement involves them. -/
theorem glue_plumbedPlaneHomLeft_eq_of_continuous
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
    glue (plumbedPlaneHomLeft hL hu₀ h₀γ₁ h₀γ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere zero L hu₀) (by decide) hL
          (by decide) (by decide) h₀γ₁ h₀γ) q₁) =
      glue (plumbedPlaneHomLeft hL hu₁ h₁γ₁ h₁γ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere zero L hu₁) (by decide) hL
          (by decide) (by decide) h₁γ₁ h₁γ) q₁) := by
  -- Every member is continuous and converges along the ends.
  have hu (μ : I) : ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ one.endCenter} :=
    hU.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hγ₁ (μ : I) (t : I) : Tendsto (u μ ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hN := continuous_apply_endChart_half_family (q := zero) (L := L) (by decide)
    (by linarith) hU
  -- The caps of the inserted planes are a continuous family of paths of loops.
  obtain ⟨p, hp, hpE⟩ := exists_continuous_plumbedPlaneCap_eq (q := zero) (by decide)
    (by decide) (by decide) (by linarith) hU hu
  rw [glue_plumbedPlaneHomLeft, glue_plumbedPlaneHomLeft, plumbedReceivingHomLeft_def,
    plumbedReceivingHomLeft_def]
  refine (pantsGlue_pairOfPantsHom _ _ _ _ _ _).trans
    (Eq.trans ?_ (pantsGlue_pairOfPantsHom _ _ _ _ _ _).symm)
  rw [hpE 0, hpE 1]
  induction q₁ using induction_on with | h D₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  -- Glue the plane caps and the cap of `γ₁` along the continuous family of receiving halves.
  exact RawCap.transportAlong_pairOfPantsOutputHomotopy_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap zero L (u μ))
    (continuousOn_plumbedReceivingMap_family
      (hU.mono fun _ hz ↦ ⟨mem_univ _, ne_endCenter hz.2.1 one⟩) (by decide) (by linarith))
    (fun μ ↦ continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere zero L (hu μ))
      (by decide) (by linarith))
    ((hN.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
      fun w ↦ (plumbedNeckLoop_apply _ _ _ w.2).symm)
    (γ₁.continuous.comp continuous_snd)
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (continuousOn_plumbedSphere zero L (hu μ))
      (by decide) (by linarith))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ by
      rw [plumbedNeckLoop_apply]
      exact tendsto_plumbedReceivingMap_endChart_self_family hN μ t)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_family (by decide) (by linarith)
      (by decide) (by decide) (Hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_family (Hγ μ t))
    p hp (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd)

/-- **The glued cap class is constant along a continuous family of maps capped by a plane at the
input `1`.** Let `u μ`, for `μ ∈ [0, 1]`, be maps of the cylinder `ℂ ∖ {0}`, obtained by plumbing
the negative plane into the input `1` of the pair of pants, continuous jointly in `μ` and the
point, whose loops along the input `0` and the output converge to `γ₁` and `γ`, jointly with the
angular coordinate and locally uniformly in `μ`. Then gluing a cap class of `γ₁` along the seamed
cylinders of `u 0` and of `u 1` gives the same cap class of `γ`, as in
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`. -/
theorem glue_plumbedPlaneHomRight_eq_of_continuous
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
    glue (plumbedPlaneHomRight hL hu₀ h₀γ₁ h₀γ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere one L hu₀) (by decide) hL
          (by decide) (by decide) h₀γ₁ h₀γ) q₁) =
      glue (plumbedPlaneHomRight hL hu₁ h₁γ₁ h₁γ)
        (transport (plumbedReceivingSeam (continuousOn_plumbedSphere one L hu₁) (by decide) hL
          (by decide) (by decide) h₁γ₁ h₁γ) q₁) := by
  -- Every member is continuous and converges along the ends.
  have hu (μ : I) : ContinuousOn (u μ) {z | Complex.equivRealProdCLM.symm z ≠ zero.endCenter} :=
    hU.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hγ₁ (μ : I) (t : I) : Tendsto (u μ ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hN := continuous_apply_endChart_half_family (q := one) (L := L) (by decide)
    (by linarith) hU
  -- The caps of the inserted planes are a continuous family of paths of loops.
  obtain ⟨p, hp, hpE⟩ := exists_continuous_plumbedPlaneCap_eq (q := one) (by decide)
    (by decide) (by decide) (by linarith) hU hu
  rw [glue_plumbedPlaneHomRight, glue_plumbedPlaneHomRight, plumbedReceivingHomRight_def,
    plumbedReceivingHomRight_def]
  refine (pantsGlue_pairOfPantsHom _ _ _ _ _ _).trans
    (Eq.trans ?_ (pantsGlue_pairOfPantsHom _ _ _ _ _ _).symm)
  rw [hpE 0, hpE 1]
  induction q₁ using induction_on with | h D₁ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  -- Glue the cap of `γ₁` and the plane caps along the continuous family of receiving halves.
  exact RawCap.transportAlong_pairOfPantsOutputHomotopy_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap one L (u μ))
    (continuousOn_plumbedReceivingMap_family
      (hU.mono fun _ hz ↦ ⟨mem_univ _, ne_endCenter hz.2.1 zero⟩) (by decide) (by linarith))
    (fun μ ↦ continuousOn_plumbedReceivingMap (continuousOn_plumbedSphere one L (hu μ))
      (by decide) (by linarith))
    (γ₁.continuous.comp continuous_snd)
    ((hN.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
      fun w ↦ (plumbedNeckLoop_apply _ _ _ w.2).symm)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₁ μ t))
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (continuousOn_plumbedSphere one L (hu μ))
      (by decide) (by linarith))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_family (by decide) (by linarith)
      (by decide) (by decide) (Hγ₁ μ t))
    (fun μ t ↦ by
      rw [plumbedNeckLoop_apply]
      exact tendsto_plumbedReceivingMap_endChart_self_family hN μ t)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_family (Hγ μ t))
    (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd) p hp

end Family

end SphericalCapClass

end TauCeti.Floer
