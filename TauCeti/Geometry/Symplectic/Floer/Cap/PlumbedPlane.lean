/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane
public import TauCeti.Geometry.Symplectic.Floer.Cap.PlumbedSphere

/-!
# The seamed cylinder of a map of a pair of pants capped by a plane

The unit of the pair-of-pants product is proved with the capping families: the negative PSS plane,
the plane `ℂ` with its pole at `0` and an output end at `∞`, is plumbed into an input end
`q ∈ {0, 1}` of the pair of pants `S = ℂ ∖ {0, 1}` along a neck of length `L`, through the plumbing
map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the cylinder
`ℂ ∖ {c_r}`, whose ends are the remaining input `r` and the output at `∞`. The pole of the plane is
the point `ψ(0) = c_q` of the cylinder, an ordinary point. This file constructs the seamed cylinder
of an actual map `u` of `ℂ ∖ {c_r}` whose loops converge along its two ends, and the class of `u`
relative to cap classes of those loops, as `TauCeti.Geometry.Symplectic.Floer.Cap.PlumbedSphere`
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
open TauCeti.Complex (realChart realChart_apply)
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### The end of the negative plane as the output end of the pair of pants -/

namespace PSSPlane

/-- **The end of the negative plane is the output end of the pair of pants, shifted.** The end
lift `z ↦ exp (-2πz)` of the negative plane is the end lift `z ↦ 2 exp (-2πz)` of the output end
at `∞` of the pair of pants shifted by `log 2 / (2π)`. -/
theorem cylindricalEndLift_negative_eq_inf_add (z : ℂ) :
    negative.cylindricalEndLift z = inf.cylindricalEndLift (z + (Real.log 2 / (2 * π) : ℝ)) := by
  have h2 : Complex.exp (-((Real.log 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    push_cast
    ring
  have he : -(2 * (π : ℂ)) * (z + ((Real.log 2 / (2 * π) : ℝ) : ℂ)) =
      ((2 * π * negative.endSign : ℝ) : ℂ) * z + -((Real.log 2 : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast [endSign_negative]
    field_simp
    ring
  simp only [cylindricalEndLift_def, cylindricalEndLift_inf]
  rw [he, Complex.exp_add, h2]
  ring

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

/-- The plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}` lies in the cylinder `ℂ ∖ {c_r}` obtained
by capping the end `q`, for every finite end `r`. -/
theorem setOf_plumbedSphere_subset_setOf_ne_endCenter (hr : r ≠ inf) :
    {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ⊆
      {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ r.endCenter} := fun z hz ↦ by
  cases r with
  | zero => simpa using hz.1.1
  | one => simpa using hz.1.2
  | inf => exact absurd rfl hr

/-- A map continuous on the cylinder `ℂ ∖ {c_r}` obtained by capping the end `q` is continuous on
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, whose maps have the two halves of
`TauCeti.Geometry.Symplectic.Floer.Cap.PlumbedSphere`. -/
theorem continuousOn_plumbedSphere (q : Puncture) (L : ℝ) (hr : r ≠ inf)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
  hu.mono (setOf_plumbedSphere_subset_setOf_ne_endCenter hr)

/-- **The inserted half of a map of the capped cylinder is a continuous map of the plane.** If `u`
is continuous on the cylinder `ℂ ∖ {c_r}`, for the input `r` other than the capped input `q`, then
the inserted half of `u`, `u ∘ ψ` with the outside of the middle circle of the neck pulled onto
that circle, is continuous on all of `ℂ`, the pole included. -/
theorem continuous_plumbedInsertedMap (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L)
    (hu : ContinuousOn u {z | Complex.equivRealProdCLM.symm z ≠ r.endCenter}) :
    Continuous (plumbedInsertedMap q L u) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  have hclamp := continuous_radialClamp q.endCenter (q.endRadius_pos (L / 2 + 1)) hab
  have hψ : Continuous (q.plumbingMap L) :=
    ((q.contDiff_plumbingMap L (n := 0)).restrict_scalars ℝ).continuous
  rw [show plumbedInsertedMap q L u = u ∘ fun z ↦ Complex.equivRealProdCLM
      (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1))
        (q.plumbingMap L (Complex.equivRealProdCLM.symm z))) from
    funext fun z ↦ (plumbedInsertedMap_apply q L u z).trans (congrArg u (realChart_apply _ z))]
  refine hu.comp_continuous (Complex.equivRealProdCLM.continuous.comp
    ((hclamp.comp hψ).comp Complex.equivRealProdCLM.symm.continuous)) fun z ↦ ?_
  -- the clamp lands within the radius `1/2` of the middle circle about `c_q`, away from `c_r`
  rw [Set.mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]
  intro he
  have h₁ := norm_radialClamp_sub_le (c := q.endCenter) (q.endRadius_pos (L / 2 + 1)).le hab
    (q.plumbingMap L (Complex.equivRealProdCLM.symm z))
  have h₂ := endRadius_lt_half hq (x := L / 2) (by linarith)
  have h₃ := norm_endCenter_sub_endCenter hr hq hrq.symm
  rw [he] at h₁
  linarith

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
    RawCap (plumbedNeckLoop (continuousOn_plumbedSphere q L hr hu) hq hL) :=
  PSSPlane.negative.rawCap (continuous_plumbedInsertedMap hq hr hrq hL hu)
    (tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL)

theorem plumbedPlaneCap_def (hq : q ≠ inf) (hr : r ≠ inf) (hrq : r ≠ q) (hL : 0 < L) :
    plumbedPlaneCap hu hq hr hrq hL =
      PSSPlane.negative.rawCap (continuous_plumbedInsertedMap hq hr hrq hL hu)
        (tendsto_endLoopMap_negative_plumbedInsertedMap _ hq hL) :=
  (rfl)

end Plane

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
      ⟨(plumbedReceivingSeam (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL
        (by decide) (by decide) hγ₁ hγ).conjLoop γ₁⟩ :=
  RawCap.pantsCapLeft (plumbedReceivingHomLeft hL
      (continuousOn_plumbedSphere zero L (by decide) hu) hγ₁ hγ)
    (RawCap.transport (plumbedNeckSeam
        (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL hγ)
      (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide) (by linarith)))

theorem plumbedPlaneHomLeft_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedPlaneHomLeft hL hu hγ₁ hγ =
      RawCap.pantsCapLeft (plumbedReceivingHomLeft hL
        (continuousOn_plumbedSphere zero L (by decide) hu) hγ₁ hγ)
        (RawCap.transport (plumbedNeckSeam
          (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL hγ)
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
      ⟨(plumbedReceivingSeam (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL
        (by decide) (by decide) hγ₁ hγ).conjLoop γ₁⟩ :=
  RawCap.pantsCapRight (plumbedReceivingHomRight hL
      (continuousOn_plumbedSphere one L (by decide) hu) hγ₁ hγ)
    (RawCap.transport (plumbedNeckSeam
        (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL hγ)
      (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide) (by linarith)))

theorem plumbedPlaneHomRight_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedPlaneHomRight hL hu hγ₁ hγ =
      RawCap.pantsCapRight (plumbedReceivingHomRight hL
        (continuousOn_plumbedSphere one L (by decide) hu) hγ₁ hγ)
        (RawCap.transport (plumbedNeckSeam
          (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL hγ)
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
          (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomLeft hL
        (continuousOn_plumbedSphere zero L (by decide) hu) hγ₁ hγ)
        (transport (plumbedNeckSeam
          (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL hγ)
          (mk ω c (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide)
            (by linarith))))
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) := by
  rw [transport_mk, pantsGlue_mk_left, plumbedPlaneHomLeft_def]

/-- **The class of a map capped by a plane at the input `0` is the sum of the classes of its
halves.** Relative to cap classes `q₁` of the remaining input and `q₀` of the output, the class of
the seamed cylinder of `u` is the class of the receiving half, relative to a cap class `r₀` of the
neck loop, `q₁` and `q₀`, plus the class `r₀ -ᵥ [u_plane]` in which the inserted plane is counted,
whatever `r₀` is. -/
theorem cylinderClass_glue_plumbedPlaneHomLeft [PathConnectedSpace X] [Nonempty (RawCap γ)]
    (r₀ : SphericalCapClass ω c (plumbedNeckLoop
      (continuousOn_plumbedSphere zero L (by decide) hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₁ : SphericalCapClass ω c γ₁) (q₀ : SphericalCapClass ω c γ) :
    cylinderClass (fun q₁ ↦ glue (plumbedPlaneHomLeft hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)) q₁ q₀ =
      productClass (fun q q₁ ↦ pantsGlue (plumbedReceivingHomLeft hL
            (continuousOn_plumbedSphere zero L (by decide) hu) hγ₁ hγ)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL hγ) q)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere zero L (by decide) hu) (by decide) hL
            (by decide) (by decide) hγ₁ hγ) q₁)) r₀ q₁ q₀ +
        (r₀ -ᵥ mk ω c (plumbedPlaneCap (q := zero) hu (by decide) (by decide) (by decide)
          (by linarith))) := by
  have : Nonempty (RawCap (plumbedNeckLoop (continuousOn_plumbedSphere zero L (by decide) hu)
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
          (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁) =
      pantsGlue (plumbedReceivingHomRight hL
        (continuousOn_plumbedSphere one L (by decide) hu) hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)
        (transport (plumbedNeckSeam
          (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL hγ)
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
      (continuousOn_plumbedSphere one L (by decide) hu) (by decide)
      (by linarith : (0 : ℝ) < L)))
    (q₁ : SphericalCapClass ω c γ₁) (q₀ : SphericalCapClass ω c γ) :
    cylinderClass (fun q₁ ↦ glue (plumbedPlaneHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam
          (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL
          (by decide) (by decide) hγ₁ hγ) q₁)) q₁ q₀ =
      productClass (fun q₁ q ↦ pantsGlue (plumbedReceivingHomRight hL
            (continuousOn_plumbedSphere one L (by decide) hu) hγ₁ hγ)
          (transport (plumbedReceivingSeam
            (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL
            (by decide) (by decide) hγ₁ hγ) q₁)
          (transport (plumbedNeckSeam
            (continuousOn_plumbedSphere one L (by decide) hu) (by decide) hL hγ) q))
          q₁ r₀ q₀ +
        (r₀ -ᵥ mk ω c (plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide)
          (by linarith))) := by
  have : Nonempty (RawCap (plumbedNeckLoop (continuousOn_plumbedSphere one L (by decide) hu)
      (by decide) (by linarith : (0 : ℝ) < L))) :=
    ⟨plumbedPlaneCap (q := one) hu (by decide) (by decide) (by decide) (by linarith)⟩
  simp_rw [glue_plumbedPlaneHomRight]
  rw [cylinderClass_def, productClass_def]
  conv_lhs => rw [← vsub_vadd (mk ω c _) r₀]
  rw [transport_vadd, pantsGlue_vadd_right, vsub_vadd_eq_vsub_sub, sub_eq_add_neg,
    neg_vsub_eq_vsub_rev]

end Right

end SphericalCapClass

end TauCeti.Floer
