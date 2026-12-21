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
at `∞`, whose symplectic area density is integrable, and whose input loops at height `0` have
smooth based caps, its area is the symplectic area `∫ u^* σ` for a closed two-form `σ` whose
integral on spherical classes is `ω` (`TauCeti.Floer.area_threePoleSphereClass`).

At the long-neck end of the comparison family the positive plane at the output separates from the
pair of pants. The class can be read there: for every cut height `h ≤ -1` of the output end it is
the class of the receiving half of `u`, relative to the trivial cap classes of the inputs and the
cap class of the plane half at its output
(`TauCeti.Floer.threePoleSphereClass_eq_pantsGlue_vsub_mk_outputPlaneCap`), the class through which
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.CutHeight` counts a pair of pants capped by a
positive plane.

The comparison family is counted class by class, so the class must not change along a path in one
of its moduli spaces, along which the values of the maps at the three poles move. It does not: for
a family `u μ`, `μ ∈ [0, 1]`, of maps of the plane, continuous jointly in `μ` and the point and
tending to points `y μ` at `∞` locally uniformly in `μ`, the class of `u 0` is the class of `u 1`
(`TauCeti.Floer.threePoleSphereClass_eq_of_continuous`). Gluing the trivial caps of the moving
constant input loops along `u μ` gives a continuous family of caps of the constant loops at `y μ`
(`TauCeti.Floer.RawCap.exists_continuous_transportAlong_pantsGlue`), and so do the trivial caps of
these loops; two continuous families of caps of a moving loop differ by a constant class
(`TauCeti.Floer.SphericalCapClass.mk_vsub_mk_eq_of_continuous`).

## Main definitions

* `TauCeti.Floer.threePoleSphereClass`: the class of a map of the three-pole sphere.

## Main results

* `TauCeti.Floer.threePoleSphereClass_def`: the defining formula.
* `TauCeti.Floer.threePoleSphereClass_eq_pantsGlue_vsub_mk_outputPlaneCap`: the class read at any
  cut of the output end, with the positive plane split off.
* `TauCeti.Floer.threePoleSphereClass_eq_of_continuous`: the class is constant along continuous
  families of maps of the sphere.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped unitInterval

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

/-- **The class of a map of the three-pole sphere is constant along continuous families.** Let
`u μ`, for `μ ∈ [0, 1]`, be maps of the plane, continuous jointly in `μ` and the point, tending to
points `y μ` at `∞` locally uniformly in `μ`, with `y` continuous, so that together they form a
continuous family of maps of the sphere `ℂ ∪ {∞}`, as along a path in a moduli space of the
comparison family. Then `u 0` and `u 1` have the same class. The values of `u μ` at the three
poles, and with them the constant asymptotic loops and their trivial caps, move with `μ`; only the
class is constant. The continuity of `u 0` and `u 1` and their limits at `∞`, which follow from
the joint hypotheses, are arguments because the statement involves them. -/
theorem threePoleSphereClass_eq_of_continuous {u : I → ℝ × ℝ → X} {y : I → X}
    (hU : Continuous fun z : I × ℝ × ℝ ↦ u z.1 z.2) (hy : Continuous y)
    (HY : ∀ μ, Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (𝓝 μ ×ˢ cocompact (ℝ × ℝ)) (𝓝 (y μ)))
    (hu₀ : Continuous (u 0)) (hy₀ : Tendsto (u 0) (cocompact (ℝ × ℝ)) (𝓝 (y 0)))
    (hu₁ : Continuous (u 1)) (hy₁ : Tendsto (u 1) (cocompact (ℝ × ℝ)) (𝓝 (y 1))) :
    threePoleSphereClass ω c hu₀ hy₀ = threePoleSphereClass ω c hu₁ hy₁ := by
  -- Every member is continuous and tends to its value at `∞`.
  have hu (μ : I) : Continuous (u μ) := hU.comp (continuous_const.prodMk continuous_id)
  have hyμ (μ : I) : Tendsto (u μ) (cocompact (ℝ × ℝ)) (𝓝 (y μ)) :=
    (HY μ).comp (tendsto_const_nhds.prodMk tendsto_id)
  -- The values at the input poles move continuously with `μ`.
  have hp (q : Puncture) :
      Continuous fun w : I × I ↦ u w.1 (Complex.equivRealProdCLM q.endCenter) :=
    hU.comp (continuous_fst.prodMk continuous_const)
  -- Gluing the trivial caps of the moving constant input loops along `u μ` gives the classes of a
  -- continuous family of paths of loops from the constant loops at `y μ`.
  obtain ⟨e, he, hE⟩ := RawCap.exists_continuous_transportAlong_pantsGlue hU.continuousOn
    (fun μ ↦ (hu μ).continuousOn) (y₀ := fun μ ↦ u μ (Complex.equivRealProdCLM zero.endCenter))
    (y₁ := fun μ ↦ u μ (Complex.equivRealProdCLM one.endCenter)) (γ₀ := fun μ ↦ Path.refl _)
    (γ₁ := fun μ ↦ Path.refl _) (γ := fun μ ↦ Path.refl (y μ)) (hp zero) (hp one)
    (hy.comp continuous_fst)
    (fun μ ↦ tendsto_comp_endChart_of_continuousAt (q := zero) (hu μ).continuousAt)
    (fun μ ↦ tendsto_comp_endChart_of_continuousAt_family hU.continuousAt)
    (fun μ ↦ tendsto_comp_endChart_of_continuousAt (q := one) (hu μ).continuousAt)
    (fun μ ↦ tendsto_comp_endChart_of_continuousAt_family hU.continuousAt)
    (fun μ ↦ tendsto_comp_endChart_inf_of_tendsto_cocompact (hyμ μ))
    (fun μ ↦ tendsto_comp_endChart_inf_of_tendsto_cocompact_family (HY μ))
    (fun μ ↦ Path.refl _) ((hp zero).comp (continuous_fst.prodMk continuous_snd.fst))
    (fun μ ↦ Path.refl _) ((hp one).comp (continuous_fst.prodMk continuous_snd.fst))
  -- The trivial caps of the constant loops at `y μ` form a continuous family too, and the class is
  -- the difference of the two families.
  have key := SphericalCapClass.mk_vsub_mk_eq_of_continuous (ω := ω) (c := c)
    (fun μ ↦ Path.refl (Path.refl (y μ))) e (hy.comp continuous_fst)
    (he.comp (f := fun q : I × I × I ↦ ((q.1, q.2.1), q.2.2)) (by fun_prop))
  have hclass (μ : I) : threePoleSphereClass ω c (hu μ) (hyμ μ) =
      SphericalCapClass.mk ω c (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ))) -ᵥ
        SphericalCapClass.mk ω c (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.refl (Path.refl (y μ))))) := by
    rw [threePoleSphereClass_def, SphericalCapClass.pantsGlue_pairOfPantsHom,
      SphericalCapClass.transportAlong_mk, SphericalCapClass.transportAlong_mk,
      SphericalCapClass.pantsGlue_mk, SphericalCapClass.transportAlong_mk, ← hE μ]
    -- The trivial caps `𝟙 _` are the classes of the constant paths of loops, by definition of the
    -- identities of the fundamental groupoid (`FundamentalGroupoid.id_eq_path_refl`).
    rfl
  exact (hclass 0).trans (key.trans (hclass 1).symm)

end TauCeti.Floer
