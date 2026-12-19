/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.CutHeight

/-!
# The class of a map of the three-pole sphere

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is the sphere
`ℂ ∪ {∞}` with three poles `0`, `1` and `∞`, the punctures of `S`, which are ordinary points of the
sphere. A member of the comparison family is a map `u` of this sphere: a continuous map of the
plane `ℂ ≅ ℝ × ℝ` which tends to a point `y` at `∞`. Its loops along the three ends of `S` then
converge to the constant loops at `u(0)`, `u(1)` and `y`
(`TauCeti.Floer.tendsto_comp_endChart_of_continuousAt`,
`TauCeti.Floer.tendsto_comp_endChart_inf_of_tendsto_cocompact`), and the counts of the comparison
are indexed by the class of `u`.

This file defines that class, `TauCeti.Floer.threePoleSphereClass ω c hu hy`, as the class of `u`
as a pair of pants relative to the trivial cap classes of the three constant loops: the trivial cap
classes of the inputs, glued along the seamed pair of pants of `u`
(`TauCeti.Floer.SphericalCapClass.pantsGlue`, `TauCeti.Floer.pairOfPantsHom`), minus the trivial
cap class of the output, in the period group `Γ = TauCeti.Floer.SphericalPeriodGroup ω c`. In the
orientation of `TauCeti.Floer.SphericalCapClass`, which orients caps from the loop to their centre,
this is the class `A = D_∞ + u - D₀ - D₁` of a pair of pants for caps oriented from their centre
to the loop, with all three caps constant. For smooth `u` into a compact manifold which is `C¹`
at `∞`, whose symplectic area density is integrable, and whose input loops at height `0` and their
collared concatenation have smooth based caps, its area is the symplectic area `∫ u^* σ` for a
closed two-form `σ` whose integral on spherical classes is `ω`
(`TauCeti.Floer.area_threePoleSphereClass`).

At the long-neck end of the comparison family the positive plane at the output separates from the
pair of pants. The class can be read there: for every cut height `h ≤ -1` of the output end it is
the class of the receiving half of `u`, relative to the trivial cap classes of the inputs and the
cap class of the plane half at its output
(`TauCeti.Floer.threePoleSphereClass_eq_pantsGlue_vsub_mk_outputPlaneCap`), the class through which
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.CutHeight` counts a pair of pants capped by a
positive plane.

## Main definitions

* `TauCeti.Floer.threePoleSphereClass`: the class of a map of the three-pole sphere.

## Main results

* `TauCeti.Floer.threePoleSphereClass_def`: the defining formula.
* `TauCeti.Floer.threePoleSphereClass_eq_pantsGlue_vsub_mk_outputPlaneCap`: the class read at any
  cut of the output end, with the positive plane split off.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {X : Type} [TopologicalSpace X] {u : ℝ × ℝ → X} {y : X}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

/-- **The class of a map of the three-pole sphere.** Let `u` be a continuous map of the plane which
tends to `y` at `∞`, a map of the sphere `ℂ ∪ {∞}` with poles `0`, `1` and `∞`. Its class is the
class of `u` as a pair of pants relative to the trivial cap classes of its three constant
asymptotic loops, at `u(0)`, `u(1)` and `y`: the trivial cap classes of the inputs glued along the
seamed pair of pants of `u`, minus the trivial cap class of the output. -/
def threePoleSphereClass (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) :
    SphericalPeriodGroup ω c :=
  SphericalCapClass.pantsGlue
      (pairOfPantsHom hu.continuousOn (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
        (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
        (tendsto_comp_endChart_inf_of_tendsto_cocompact hy))
      (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
        (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
        (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)) (SphericalCapClass.mk ω c (𝟙 _)))
      (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
        (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
        (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)) (SphericalCapClass.mk ω c (𝟙 _))) -ᵥ
    SphericalCapClass.mk ω c (𝟙 _)

/-- The defining formula of `TauCeti.Floer.threePoleSphereClass`. -/
theorem threePoleSphereClass_def (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) :
    threePoleSphereClass ω c hu hy =
      SphericalCapClass.pantsGlue
          (pairOfPantsHom hu.continuousOn
            (tendsto_comp_endChart_of_continuousAt (q := zero) hu.continuousAt)
            (tendsto_comp_endChart_of_continuousAt (q := one) hu.continuousAt)
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)) (SphericalCapClass.mk ω c (𝟙 _)))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy))
            (SphericalCapClass.mk ω c (𝟙 _))) -ᵥ
        SphericalCapClass.mk ω c (𝟙 _) :=
  (rfl)

/-- **The class of a map of the three-pole sphere, with the positive plane split off.** On a
path-connected space, cut a map `u` of the three-pole sphere along the circle `s_∞ = h ≤ -1` of the
output end into its receiving half, a map of the pair of pants, and its plane half, a positive PSS
plane. Then the class of `u` is the class of the receiving half relative to the trivial cap
classes of the inputs and the cap class of the plane half at its output: the trivial cap classes of
the inputs, glued along the receiving half, minus the cap class of the plane half. -/
theorem threePoleSphereClass_eq_pantsGlue_vsub_mk_outputPlaneCap [PathConnectedSpace X]
    (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) {h : ℝ} (hh : h ≤ -1) :
    threePoleSphereClass ω c hu hy =
      SphericalCapClass.pantsGlue
          (outputReceivingHom hu.continuousOn hh
            (tendsto_comp_endChart_of_continuousAt (q := zero) hu.continuousAt)
            (tendsto_comp_endChart_of_continuousAt (q := one) hu.continuousAt))
          (SphericalCapClass.transport (outputReceivingSeam hu.continuousOn hh (by decide)
            (tendsto_comp_endChart_of_continuousAt hu.continuousAt))
            (SphericalCapClass.mk ω c (𝟙 _)))
          (SphericalCapClass.transport (outputReceivingSeam hu.continuousOn hh (by decide)
            (tendsto_comp_endChart_of_continuousAt hu.continuousAt))
            (SphericalCapClass.mk ω c (𝟙 _))) -ᵥ
        SphericalCapClass.mk ω c (outputPlaneCap hu.continuousOn hy (by linarith)) := by
  -- The neck loop is capped by the plane half, so its cap classes form a torsor.
  have : Nonempty (RawCap (outputNeckLoop hu.continuousOn (by linarith : h ≤ 0))) :=
    ⟨outputPlaneCap hu.continuousOn hy (by linarith)⟩
  rw [threePoleSphereClass_def]
  refine neg_injective ?_
  rw [neg_vsub_eq_vsub_rev, neg_vsub_eq_vsub_rev,
    SphericalCapClass.mk_outputPlaneCap_vsub_pantsGlue_eq_mk_id_vsub_pantsGlue]

end TauCeti.Floer
