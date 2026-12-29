/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing.Clamp
public import TauCeti.Geometry.Symplectic.Floer.Cap.SeamedFourHoledSphere
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere

/-!
# The seamed four-holed sphere of a map of the plumbed four-punctured sphere

Composing two pair-of-pants products plumbs the output end at `∞` of a pair of pants `S'` into an
input end `q ∈ {0, 1}` of another pair of pants `S`, along a neck of length `L`, through the
plumbing map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, the union of the part `s_q ≤ L/2` of the end `q` of
`S` with the image under `ψ` of the part `s_∞ ≥ -L/2` of the end at `∞` of `S'`, which meet along
the middle circle of the neck (`TauCeti.ThricePuncturedSphere.Puncture.plumbedSphere_eq_union`).
The cap-class API takes a four-holed sphere as a *seamed four-holed sphere*: seams from the base
points of the three input loops to that of the output loop, and a homotopy class of homotopies of
loops from the output loop to the concatenation of the input loops conjugated along the seams
(`TauCeti.Floer.SphericalCapClass.glue₃`, `TauCeti.Floer.OrbitCapClass.glue₃`). This file
constructs the seamed four-holed sphere of an actual map `u` of `Σ_L` whose loops converge along
its four ends, as `TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere` does for one pair
of pants.

**The two halves.** Cut `Σ_L` along the middle circle `s_q = L/2` of the neck. A radial clamp
about the center `c_q` of the end `q` (`TauCeti.radialClamp`) which pushes the disc inside that
circle onto it, and is the identity outside the circle `s_q = L/2 - 1`, turns `u` into a map of the
whole receiving pair of pants `S` (`TauCeti.Floer.plumbedReceivingMap`). The plumbing map followed
by the radial clamp which pulls the outside of the middle circle onto it, and is the identity inside
the circle `s_q = L/2 + 1`, turns `u` into a map of the whole inserted pair of pants
(`TauCeti.Floer.plumbedInsertedMap`). Off the annuli where the clamps move points the halves are
`u` and `u ∘ ψ` (`TauCeti.Floer.plumbedReceivingMap_eq_of_le`,
`TauCeti.Floer.plumbedInsertedMap_eq_of_le`), and beyond the middle circle, on the end `q` of the
receiving half and the end at `∞` of the inserted half, both take the values of `u` on the middle
circle (`TauCeti.Floer.plumbedReceivingMap_endChart_of_le`,
`TauCeti.Floer.plumbedInsertedMap_endChart_of_le`): the plumbing map is the translation by `L` in
the end coordinates (`TauCeti.ThricePuncturedSphere.Puncture.cylindricalEndLift_add_ofReal`), so
the circle `s_∞ = -L/2` of `S'` is carried onto the circle `s_q = L/2` of `S`, angle by angle.
Both halves are continuous on `S` (`TauCeti.Floer.continuousOn_plumbedReceivingMap`,
`TauCeti.Floer.continuousOn_plumbedInsertedMap`) and agree with `u` along the ends of `Σ_L`, while
along those two ends both are eventually the loop of `u` along the middle circle
(`TauCeti.Floer.plumbedNeckLoop`, `TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_self`,
`TauCeti.Floer.tendsto_plumbedInsertedMap_endChart_inf`).

**The seamed four-holed sphere.** So the two halves are maps of the pair of pants with convergent
ends, and each has its seamed pair of pants (`TauCeti.Floer.pairOfPantsHom`); the neck loop is the
asymptotic loop of the input `q` of the receiving half and of the output of the inserted half.
Sewing the seamed pair of pants of the inserted half into the input `q` of that of the receiving
half gives the **seamed four-holed sphere of `u`**: into the first input for `q = 0`, the
composition `(x₁ x₂) x₃` (`TauCeti.Floer.plumbedSphereHomLeft`), and into the second input for
`q = 1`, the composition `x₁ (x₂ x₃)` (`TauCeti.Floer.plumbedSphereHomRight`). Its seams are the
seams of the inserted half followed by the seam of the receiving half at `q`, and the seam of the
receiving half at its other input.

Gluing caps along the seamed four-holed sphere of `u` is gluing them along the inserted half, moving
the glued cap of the neck loop along the seam of the receiving half, and gluing it with the cap of
the remaining input along the receiving half
(`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft`,
`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomRight`). Consequently the class of `u`
relative to cap classes of its four boundary loops is the class of the receiving half plus the class
of the inserted half, for any cap class of the neck loop
(`SphericalCapClass.vsub_glue₃_plumbedSphereHomLeft_eq_productClass_add_productClass`,
`SphericalCapClass.vsub_glue₃_plumbedSphereHomRight_eq_productClass_add_productClass`).
Plumbed four-punctured spheres are the members of the associativity family near its two ends, so
these are the classes of its plumbed members relative to caps of their orbits, split along the
neck.

**Continuous families.** The class does not change along a continuous family of maps `u μ`,
`μ ∈ [0, 1]`, of `Σ_L`, continuous jointly in `μ` and the point, whose loops along the four ends
converge to fixed loops locally uniformly in `μ`, as along a path in a moduli space of the plumbed
members of the associativity family, which are counted by their class: gluing cap classes along the
seamed four-holed spheres of `u 0` and `u 1` gives the same cap class
(`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_eq_of_continuous`,
`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomRight_eq_of_continuous`). The receiving and
inserted halves form continuous families of maps of the pair of pants
(`TauCeti.Floer.continuousOn_plumbedReceivingMap_family`,
`TauCeti.Floer.continuousOn_plumbedInsertedMap_family`) and the neck loops a continuous family of
loops (`TauCeti.Floer.continuous_plumbedNeckLoop_family`). The halves converge, locally uniformly
in `μ`, to the moving neck loops along the end `q` of the receiving halves and the output end of the
inserted halves, and to the fixed limits of the loops of `u μ` along their other ends
(`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_self_family`,
`TauCeti.Floer.tendsto_plumbedInsertedMap_endChart_inf_family` and their companions). So the cap
classes glued along the inserted halves are the classes of a continuous family of paths of loops
from the moving neck loops
(`TauCeti.Floer.exists_continuous_transportAlong_pantsGlue_plumbedInsertedMap_family`), and
gluing them with the cap of the remaining input along the receiving halves gives a constant cap
(`TauCeti.Floer.RawCap.transportAlong_pantsGlue_eq_of_continuous`). This is the counterpart for
the associativity family of the constancy of the class of a pair of pants,
`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`, and of a pair of
pants capped by a plane,
`TauCeti.Floer.SphericalCapClass.glue_plumbedPlaneHomLeft_eq_of_continuous`.

A map `C^n` on `Σ_L` has `C^n` halves (`TauCeti.Floer.contMDiffOn_plumbedReceivingMap`,
`TauCeti.Floer.contMDiffOn_plumbedInsertedMap`) and a `C^n` neck loop
(`TauCeti.Floer.contMDiff_plumbedNeckLoop`). The area of the glued cap classes, which relates
the class of `u` to its energy, is computed in
`TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Area`.

## Main definitions

* `TauCeti.Floer.plumbedReceivingMap`, `TauCeti.Floer.plumbedInsertedMap`: the two halves of a map
  of the plumbed sphere, as maps of the pair of pants.
* `TauCeti.Floer.plumbedNeckLoop`: the loop of the map along the middle circle of the neck.
* `TauCeti.Floer.plumbedSphereHomLeft`, `TauCeti.Floer.plumbedSphereHomRight`: the seamed
  four-holed sphere of the map, for `q = 0` and `q = 1`.

## Main results

* `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft`,
  `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomRight`: gluing caps along the seamed
  four-holed sphere is gluing them along the two halves.
* `TauCeti.Floer.contMDiffOn_plumbedReceivingMap`, `TauCeti.Floer.contMDiffOn_plumbedInsertedMap`,
  `TauCeti.Floer.contMDiff_plumbedNeckLoop`: the halves and the neck loop of a smooth map are
  smooth.
* `TauCeti.Floer.endChart_mem_plumbedSphere`: the neck, the circles of the end `q` at the heights
  `0 ≤ s ≤ L`, lies in `Σ_L`.
* `TauCeti.Floer.plumbedInsertedMap_endChart_of_nonneg`: on the part `s ≥ 0` of its input ends the
  inserted half is `u ∘ ψ`.
* `TauCeti.Floer.plumbedReceivingMap_endChart_self`,
  `TauCeti.Floer.plumbedInsertedMap_endChart_inf`: along the neck the two halves are `u` with the
  height reparametrized by the clamp height.
* `TauCeti.Floer.plumbedReceivingMap_eq_of_le`, `TauCeti.Floer.plumbedInsertedMap_eq_of_le`,
  `TauCeti.Floer.plumbedReceivingMap_endChart_of_le`,
  `TauCeti.Floer.plumbedInsertedMap_endChart_of_le`: the two halves are `u` and `u ∘ ψ` off the
  clamp annuli, and beyond the middle circle they take the values of `u` on it. In particular the
  receiving half is `u` at the points of the pair of pants of height at most `0` on the end `q`
  (`TauCeti.Floer.plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos`).
* `TauCeti.Floer.plumbedInsertedMap_eq_comp`, `TauCeti.Floer.plumbedInsertedMap_zero`,
  `TauCeti.Floer.norm_symm_plumbedInsertedMap_id_sub_le`: the inserted half is `u` composed with
  the clamped plumbing map, which sends the pole to the center `c_q` and takes values in the
  closed disc of the middle circle about `c_q`.
* `SphericalCapClass.vsub_glue₃_plumbedSphereHomLeft_eq_productClass_add_productClass`,
  `SphericalCapClass.vsub_glue₃_plumbedSphereHomRight_eq_productClass_add_productClass`:
  the class of the map is the sum of the classes of its two halves.
* `TauCeti.Floer.SphericalCapClass.pantsGlue_plumbedInsertedHom`,
  `TauCeti.Floer.SphericalCapClass.pantsGlue_plumbedReceivingHomLeft`,
  `TauCeti.Floer.SphericalCapClass.pantsGlue_plumbedReceivingHomRight`: gluing caps along the
  seamed pairs of pants of the halves is lifting them along the input ends, gluing them side by
  side and lifting the result along the core and output end.
* `TauCeti.Floer.exists_continuous_transportAlong_pantsGlue_plumbedInsertedMap_family`: the caps
  glued along the inserted halves of a continuous family of maps form a continuous family of paths
  of loops.
* `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_eq_of_continuous`,
  `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomRight_eq_of_continuous`: gluing caps
  along the seamed four-holed sphere, and so the class of the map, is constant along a continuous
  family of maps with fixed asymptotic loops.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory ContinuousMap AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart contDiffAt_realChart_of_real)
open scoped Real unitInterval Topology.Homotopy

namespace TauCeti.Floer

/-! ### The two halves of a map of the plumbed sphere -/

section Halves

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}

/-- The **receiving half** of a map `u` of the plumbed four-punctured sphere
`Σ_L = ℂ ∖ {0, 1, ψ(1)}`, as a map of the receiving pair of pants `S = ℂ ∖ {0, 1}`: `u` composed
with the radial clamp about the center `c_q` of the end `q` which pushes the disc inside the middle
circle `s_q = L/2` of the neck onto that circle and is the identity outside the circle
`s_q = L/2 - 1`, in real coordinates. -/
def plumbedReceivingMap (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) : ℝ × ℝ → X :=
  u ∘ realChart (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)))

/-- The **inserted half** of a map `u` of the plumbed four-punctured sphere
`Σ_L = ℂ ∖ {0, 1, ψ(1)}`, as a map of the inserted pair of pants `S' = ℂ ∖ {0, 1}`: `u` composed
with the plumbing map `ψ` followed by the radial clamp about the center `c_q` of the end `q` which
pulls the outside of the middle circle `s_q = L/2` of the neck onto that circle and is the identity
inside the circle `s_q = L/2 + 1`, in real coordinates. -/
def plumbedInsertedMap (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) : ℝ × ℝ → X :=
  u ∘ realChart (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) ∘
    q.plumbingMap L)

omit [TopologicalSpace X] in
theorem plumbedReceivingMap_apply (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    plumbedReceivingMap q L u z = u (realChart (radialClamp q.endCenter
      (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))) z) :=
  (rfl)

omit [TopologicalSpace X] in
theorem plumbedInsertedMap_apply (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    plumbedInsertedMap q L u z = u (realChart (radialClamp q.endCenter
      (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) ∘ q.plumbingMap L) z) :=
  (rfl)

omit [TopologicalSpace X] in
/-- **The receiving half is `u` off the clamp annulus**: it agrees with `u` at the points of `ℂ` at
distance at least the radius of the circle `s_q = L/2 - 1` from the center `c_q`. -/
theorem plumbedReceivingMap_eq_of_le {z : ℝ × ℝ}
    (hz : q.endRadius (L / 2 - 1) ≤ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖) :
    plumbedReceivingMap q L u z = u z := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2) (y := L / 2 - 1)).2 (by linarith)
  rw [plumbedReceivingMap_apply, TauCeti.Complex.realChart_apply,
    radialClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    ContinuousLinearEquiv.apply_symm_apply]

omit [TopologicalSpace X] in
/-- **The receiving half along the end `q`.** Read in the end chart of `q`, the receiving half is
`u` with the height reparametrized by the clamp height. -/
theorem plumbedReceivingMap_endChart_self (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    plumbedReceivingMap q L u (endChart q z) =
      u (endChart q (q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) z.1, z.2)) := by
  rw [plumbedReceivingMap_apply, TauCeti.Complex.realChart_apply, equivRealProdCLM_symm_endChart,
    radialClamp_cylindricalEndLift_clampHeight (q.endRadius_pos _), endChart_mk]
  simp [Complex.equivRealProdCLM_symm_apply]

omit [TopologicalSpace X] in
/-- **The receiving half is `u` off the end `q`**: it agrees with `u` at every point lying at height
at most `0` on the end `q`, such as the points of the core, of the output end and of the other
input end of the pair of pants. -/
theorem plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos (hq : q ≠ inf) (hL : 2 ≤ L)
    {z : ℝ × ℝ} (h : (positiveEndCoord q z).1 ≤ 0) : plumbedReceivingMap q L u z = u z := by
  by_cases hc : Complex.equivRealProdCLM.symm z = q.endCenter
  · -- The radial clamp fixes its center.
    rw [plumbedReceivingMap_apply, TauCeti.Complex.realChart_apply, hc, radialClamp_self, ← hc,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  have h₁ := (re_endCoord_le_iff hq hc).1 h
  have h₂ := endRadius_le_half hq (x := L / 2 - 1) (by linarith)
  refine plumbedReceivingMap_eq_of_le ?_
  simp only [mul_zero, neg_zero, Real.exp_zero] at h₁
  linarith

omit [TopologicalSpace X] in
/-- **The receiving half beyond the middle circle**: at the height `s ≥ L/2` of the end `q` it
takes the value of `u` at the height `L/2`, at the same angle. -/
theorem plumbedReceivingMap_endChart_of_le {s : ℝ} (hs : L / 2 ≤ s) (t : ℝ) :
    plumbedReceivingMap q L u (endChart q (s, t)) = u (endChart q (L / 2, t)) := by
  rw [plumbedReceivingMap_endChart_self, clampHeight_eq_of_ge (by linarith) hs]

omit [TopologicalSpace X] in
/-- **The inserted half is `u ∘ ψ` off the clamp annulus**: it agrees with `u` read through the
plumbing map `ψ` at the points which `ψ` carries within the radius of the circle `s_q = L/2 + 1`
of the center `c_q`. -/
theorem plumbedInsertedMap_eq_of_le {z : ℝ × ℝ}
    (hz : ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ ≤
      q.endRadius (L / 2 + 1)) :
    plumbedInsertedMap q L u z = u (realChart (q.plumbingMap L) z) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  rw [plumbedInsertedMap_apply, TauCeti.Complex.realChart_apply, TauCeti.Complex.realChart_apply,
    Function.comp_apply, radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))]

omit [TopologicalSpace X] in
/-- **The inserted half along its output end.** Read in the end chart of the output end with its
height reversed, the inserted half is `u` read in the end chart of `q`, with the height `s` sent to
`L - s` and then reparametrized by the clamp height. -/
theorem plumbedInsertedMap_endChart_inf (q : Puncture) (L : ℝ) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    plumbedInsertedMap q L u (endChart inf (-z.1, z.2)) =
      u (endChart q
        (q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - z.1), z.2)) := by
  rw [plumbedInsertedMap_apply, TauCeti.Complex.realChart_apply, Function.comp_apply,
    equivRealProdCLM_symm_endChart, ← cylindricalEndLift_add_ofReal,
    radialClamp_cylindricalEndLift_clampHeight (q.endRadius_pos _), endChart_mk]
  simp [Complex.equivRealProdCLM_symm_apply, neg_add_eq_sub]

omit [TopologicalSpace X] in
/-- The inserted half of a map is the map composed with the clamped plumbing map, the inserted half
of the identity. -/
theorem plumbedInsertedMap_eq_comp (u : ℝ × ℝ → X) :
    plumbedInsertedMap q L u = u ∘ plumbedInsertedMap q L id := by
  ext z
  rw [plumbedInsertedMap_apply, Function.comp_apply, plumbedInsertedMap_apply, id]

omit [TopologicalSpace X] in
/-- **The inserted half at the pole**: the clamped plumbing map sends the pole of the inserted pair
of pants to the center `c_q`, so the inserted half takes there the value of `u` at `c_q`. -/
theorem plumbedInsertedMap_zero :
    plumbedInsertedMap q L u 0 = u (Complex.equivRealProdCLM q.endCenter) := by
  rw [plumbedInsertedMap_apply, TauCeti.Complex.realChart_apply, Function.comp_apply, map_zero,
    plumbingMap_zero, radialClamp_self]

/-- **The clamped plumbing map lies in the disc of the middle circle**: the inserted half of the
identity takes values in the closed disc of radius that of the middle circle `s_q = L/2` of the
neck about the center `c_q`. -/
theorem norm_symm_plumbedInsertedMap_id_sub_le (w : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (plumbedInsertedMap q L id w) - q.endCenter‖ ≤
      q.endRadius (L / 2) := by
  have hab := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  rw [plumbedInsertedMap_apply, id, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    Function.comp_apply]
  exact norm_radialClamp_sub_le (q.endRadius_pos _) hab.le _

omit [TopologicalSpace X] in
/-- **The inserted half beyond the middle circle**: at the height `s ≤ -L/2` of the output end of
the inserted pair of pants it takes the value of `u` at the height `L/2` of the end `q`, at the
same angle, since the plumbing map carries the circle `s_∞ = s` onto the circle `s_q = s + L`. -/
theorem plumbedInsertedMap_endChart_of_le {s : ℝ} (hs : s ≤ -(L / 2)) (t : ℝ) :
    plumbedInsertedMap q L u (endChart inf (s, t)) = u (endChart q (L / 2, t)) := by
  have h := plumbedInsertedMap_endChart_inf q L u (-s, t)
  rw [neg_neg, clampHeight_eq_of_le (by linarith) (by linarith)] at h
  exact h

/-- The radial clamp of the receiving half is continuous on the pair of pants. -/
private theorem continuousOn_realChart_radialClamp_receiving (q : Puncture) (L : ℝ) :
    ContinuousOn (realChart (radialClamp q.endCenter (q.endRadius (L / 2))
      (q.endRadius (L / 2 - 1)))) thricePuncturedSphereReal := fun _ hz ↦
  (contDiffAt_realChart_of_real (n := 0) (contDiffAt_radialClamp _ _ _
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q))).continuousAt.continuousWithinAt

/-- The radial clamp of the receiving half maps the pair of pants into the plumbed sphere. -/
private theorem mapsTo_realChart_radialClamp_receiving (hq : q ≠ inf) (hL : 2 < L) :
    MapsTo (realChart (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))))
      thricePuncturedSphereReal {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := fun z hz ↦ by
  rw [Set.mem_ofPred_eq, equivRealProdCLM_symm_realChart]
  exact radialClamp_mem_plumbedSphere hq ((q.endRadius_le_endRadius_iff).2 (by linarith))
    ((q.endRadius_lt_endRadius_iff).2 (by linarith)) (endRadius_lt_half hq (by linarith))
    (mem_thricePuncturedSphereReal_iff.1 hz)

/-- The plumbing map followed by the radial clamp of the inserted half maps the pair of pants into
the plumbed sphere. -/
private theorem mapsTo_realChart_radialClamp_inserted (hq : q ≠ inf) (hL : 4 < L) :
    MapsTo (realChart (radialClamp q.endCenter (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) ∘
      q.plumbingMap L)) thricePuncturedSphereReal {z : ℝ × ℝ |
        (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := fun z hz ↦ by
  rw [Set.mem_ofPred_eq, equivRealProdCLM_symm_realChart, Function.comp_apply]
  exact radialClamp_plumbingMap_mem_plumbedSphere hq
    ((q.endRadius_le_endRadius_iff).2 (by linarith))
    ((q.endRadius_lt_endRadius_iff).2 (by linarith)) (endRadius_lt_half hq (by linarith))
    (mem_thricePuncturedSphereReal_iff.1 hz)

omit [TopologicalSpace X] in
/-- **The neck lies in the plumbed sphere**: the circles of the end `q` at the heights
`0 ≤ ρ ≤ L` lie in the plumbed sphere `Σ_L`. -/
theorem endChart_mem_plumbedSphere (hq : q ≠ inf) (hL : 0 < L) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 L) (t : ℝ) :
    endChart q (ρ, t) ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  rcases le_total ρ (L / 2) with h | h
  · exact mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq hL
      (mem_thricePuncturedSphereReal_iff.1 (endChart_mem_thricePuncturedSphereReal
        (by rw [endSign_eq_one hq, one_mul]; exact hρ.1)))
      (by rw [re_endCoord_endChart, endSign_eq_one hq, one_mul]; exact h)
  -- Beyond the middle circle the neck is the image under the plumbing map of the output end of
  -- the inserted pair of pants.
  · have hw : endChart inf (ρ - L, t) ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal (by rw [endSign_inf]; linarith [hρ.2])
    have he : Complex.equivRealProdCLM.symm (endChart q (ρ, t)) =
        q.plumbingMap L (Complex.equivRealProdCLM.symm (endChart inf (ρ - L, t))) := by
      rw [equivRealProdCLM_symm_endChart, equivRealProdCLM_symm_endChart,
        ← cylindricalEndLift_add_ofReal]
      congr 1
      simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_sub]
      ring
    simp only [mem_ofPred_eq, he]
    exact plumbingMap_mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq hL
      (mem_thricePuncturedSphereReal_iff.1 hw)
      (by rw [re_endCoord_endChart, endSign_inf]; linarith)


/-- A map continuous on the pair of pants is continuous on the plumbed four-punctured sphere
`ℂ ∖ {0, 1, ψ(1)}`, so it has the two halves, the neck loop and the seamed pairs of pants of this
file. -/
theorem continuousOn_plumbedSphere_of_thricePuncturedSphereReal (q : Puncture) (L : ℝ)
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} :=
  hu.mono fun _ hz ↦ mem_thricePuncturedSphereReal_iff.2 hz.1

variable (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
  Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
include hu

/-- The loop `t ↦ u(φ_q(L/2, t))` of `u` along the middle circle of the neck is continuous. -/
private theorem continuous_apply_endChart_half (hq : q ≠ inf) (hL : 0 < L) :
    Continuous fun t : ℝ ↦ u (endChart q (L / 2, t)) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    fun t ↦ endChart_mem_plumbedSphere hq hL ⟨by linarith, by linarith⟩ t

/-- The **neck loop** of a map `u` of the plumbed four-punctured sphere: the loop
`t ↦ u(φ_q(L/2, t))` of `u` along the middle circle `s_q = L/2` of the neck, which the plumbing map
identifies with the circle `s_∞ = -L/2` of the inserted pair of pants. -/
def plumbedNeckLoop (hq : q ≠ inf) (hL : 0 < L) :
    Path (u (endChart q (L / 2, 0))) (u (endChart q (L / 2, 0))) where
  toFun t := u (endChart q (L / 2, t))
  continuous_toFun := (continuous_apply_endChart_half hu hq hL).comp continuous_subtypeVal
  source' := rfl
  target' := by simpa using congrArg u (endChart_add_one q (L / 2) 0)

@[simp]
theorem plumbedNeckLoop_apply (hq : q ≠ inf) (hL : 0 < L) (t : I) :
    plumbedNeckLoop hu hq hL t = u (endChart q (L / 2, t)) :=
  (rfl)

/-- The receiving half of a map continuous on the plumbed sphere is continuous on the pair of
pants. -/
theorem continuousOn_plumbedReceivingMap (hq : q ≠ inf) (hL : 2 < L) :
    ContinuousOn (plumbedReceivingMap q L u) thricePuncturedSphereReal :=
  hu.comp (continuousOn_realChart_radialClamp_receiving q L)
    (mapsTo_realChart_radialClamp_receiving hq hL)

/-- The inserted half of a map continuous on the plumbed sphere is continuous on the pair of
pants. -/
theorem continuousOn_plumbedInsertedMap (hq : q ≠ inf) (hL : 4 < L) :
    ContinuousOn (plumbedInsertedMap q L u) thricePuncturedSphereReal :=
  hu.comp (continuous_realChart_radialClamp_plumbingMap q L).continuousOn
    (mapsTo_realChart_radialClamp_inserted hq hL)

/-- **The receiving half along the end `q` converges to the neck loop**: beyond the middle circle
its loops are the neck loop. -/
theorem tendsto_plumbedReceivingMap_endChart_self (hq : q ≠ inf) (hL : 0 < L) (t : I) :
    Tendsto (plumbedReceivingMap q L u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (plumbedNeckLoop hu hq hL t)) := by
  refine (((continuous_apply_endChart_half hu hq hL).tendsto (t : ℝ)).comp
    tendsto_snd).congr' ?_
  filter_upwards [(eventually_ge_atTop (L / 2)).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, plumbedReceivingMap_endChart_of_le (u := u) hz]

omit hu [TopologicalSpace X] in
/-- **The receiving half on another input end**: on the part `s ≥ 0` of the input end `r ≠ q` it
is `u`. -/
theorem plumbedReceivingMap_endChart_of_ne (hq : q ≠ inf) (hL : 2 < L) {r : Puncture}
    (hr : r ≠ inf) (hrq : r ≠ q) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    plumbedReceivingMap q L u (endChart r z) = u (endChart r z) := by
  rw [plumbedReceivingMap_eq_of_le (u := u)]
  rw [equivRealProdCLM_symm_endChart]
  have hd := norm_cylindricalEndLift_sub_endCenter r (Complex.equivRealProdCLM.symm z)
  have h₁ := endRadius_le_half hr (x := (Complex.equivRealProdCLM.symm z).re) (by simpa using hz)
  have h₂ := endRadius_le_half hq (x := L / 2 - 1) (by linarith)
  have := one_sub_norm_sub_endCenter_le hr hq hrq.symm
    (r.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
  linarith

omit hu in
/-- **The receiving half along another input end.** If the loops of `u` along the input end
`r ≠ q` converge to `γ`, so do those of the receiving half: on the part `s ≥ 0` of that end it is
`u`. -/
theorem tendsto_plumbedReceivingMap_endChart_of_ne (hq : q ≠ inf) (hL : 2 < L) {r : Puncture}
    (hr : r ≠ inf) (hrq : r ≠ q) {y : X} {γ : Path y y} {t : I}
    (hγ : Tendsto (u ∘ endChart r) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Tendsto (plumbedReceivingMap q L u ∘ endChart r) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, plumbedReceivingMap_endChart_of_ne hq hL hr hrq hz]

omit hu [TopologicalSpace X] in
/-- **The receiving half on the output end**: on the part `s ≤ min 0 (L/2 - 1)` of the output end
it is `u`. -/
theorem plumbedReceivingMap_endChart_inf {z : ℝ × ℝ} (hz : z.1 ≤ min 0 (L / 2 - 1)) :
    plumbedReceivingMap q L u (endChart inf z) = u (endChart inf z) := by
  rw [plumbedReceivingMap_eq_of_le (u := u)]
  rw [equivRealProdCLM_symm_endChart]
  have hd := two_mul_exp_le_norm_cylindricalEndLift_inf (R := -min 0 (L / 2 - 1))
    (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  -- The circle `s_q = L/2 - 1` has radius at most `‖b_q‖ E` for `E = exp (-2π min 0 (L/2 - 1))`,
  -- `1 ≤ E`, and `‖b_q‖ + ‖c_q‖ ≤ 2`.
  have h₂ := (q.endRadius_le_endRadius_iff (x := L / 2 - 1) (y := min 0 (L / 2 - 1))).2
    (min_le_right _ _)
  rw [endRadius_def (x := min 0 (L / 2 - 1)), ← mul_neg] at h₂
  have h₃ := norm_sub_norm_le (inf.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
    q.endCenter
  have h₄ : ‖q.endScale‖ + ‖q.endCenter‖ ≤ 2 := by cases q <;> norm_num
  have h₅ : 1 ≤ Real.exp (2 * π * -min 0 (L / 2 - 1)) :=
    Real.one_le_exp (by nlinarith [min_le_left 0 (L / 2 - 1), Real.pi_pos])
  nlinarith [mul_nonneg (sub_nonneg.2 h₅) (by linarith [norm_nonneg q.endCenter] :
    0 ≤ 2 - ‖q.endScale‖)]

omit hu [TopologicalSpace X] in
/-- **The inserted half along an input end is `u ∘ ψ`**: on the part `s ≥ 0` of an input end `p`
of the inserted pair of pants the inserted half is `u` read through the plumbing map, since the
plumbing map carries that part inside the circle `s_q = L/2 + 1`. -/
theorem plumbedInsertedMap_endChart_of_nonneg (hq : q ≠ inf) (hL : 2 < L) {p : Puncture}
    (hp : p ≠ inf) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    plumbedInsertedMap q L u (endChart p z) = u (realChart (q.plumbingMap L) (endChart p z)) := by
  rw [plumbedInsertedMap_eq_of_le (u := u)]
  set w := p.cylindricalEndLift (Complex.equivRealProdCLM.symm z)
  have hw : ‖w‖ ≤ 2 := by
    simpa using norm_cylindricalEndLift_sub_le hp (c := 0) le_rfl zero_le_one
      (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  rw [equivRealProdCLM_symm_endChart]
  exact (norm_plumbingMap_sub_endCenter_lt hq hL hw).le

omit hu in
/-- **The receiving half along the output end.** If the loops of `u` along the output end converge
to `γ`, so do those of the receiving half: on the part `s ≤ min 0 (L/2 - 1)` of that end it is
`u`. -/
theorem tendsto_plumbedReceivingMap_endChart_inf {y : X} {γ : Path y y} {t : I}
    (hγ : Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Tendsto (plumbedReceivingMap q L u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_le_atBot (min 0 (L / 2 - 1))).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, plumbedReceivingMap_endChart_inf hz]

omit hu in
/-- **The inserted half along an input end.** If the loops of `u ∘ ψ` along the input end `p` of
the inserted pair of pants converge to `γ`, so do those of the inserted half: on the part `s ≥ 0`
of that end it is `u ∘ ψ`. -/
theorem tendsto_plumbedInsertedMap_endChart (hq : q ≠ inf) (hL : 2 < L) {p : Puncture}
    (hp : p ≠ inf) {y : X} {γ : Path y y} {t : I}
    (hγ : Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    Tendsto (plumbedInsertedMap q L u ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  exact (plumbedInsertedMap_endChart_of_nonneg hq hL hp hz).symm

/-- **The inserted half along its output end converges to the neck loop**: beyond the middle circle
its loops are the neck loop. -/
theorem tendsto_plumbedInsertedMap_endChart_inf (hq : q ≠ inf) (hL : 0 < L) (t : I) :
    Tendsto (plumbedInsertedMap q L u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (plumbedNeckLoop hu hq hL t)) := by
  refine (((continuous_apply_endChart_half hu hq hL).tendsto (t : ℝ)).comp
    tendsto_snd).congr' ?_
  filter_upwards [(eventually_le_atBot (-(L / 2))).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, plumbedInsertedMap_endChart_of_le (u := u) hz]

end Halves

section Smooth

open scoped _root_.Manifold

-- `I` is the unit interval here, so the model of `M` is `IM`.

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞} {q : Puncture}
  {L : ℝ} {u : ℝ × ℝ → M}
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IM n u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
include hu

/-- The receiving half of a map `C^n` on the plumbed sphere is `C^n` on the pair of pants. -/
theorem contMDiffOn_plumbedReceivingMap (hq : q ≠ inf) (hL : 2 < L) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IM n (plumbedReceivingMap q L u) thricePuncturedSphereReal :=
  hu.comp (fun _ hz ↦ (contDiffAt_realChart_of_real (contDiffAt_radialClamp _ _ _
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q))).contMDiffAt.contMDiffWithinAt)
    (mapsTo_realChart_radialClamp_receiving hq hL)

/-- The inserted half of a map `C^n` on the plumbed sphere is `C^n` on the pair of pants. -/
theorem contMDiffOn_plumbedInsertedMap (hq : q ≠ inf) (hL : 4 < L) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IM n (plumbedInsertedMap q L u) thricePuncturedSphereReal :=
  hu.comp (fun _ hz ↦ (contDiffAt_realChart_of_real ((contDiffAt_radialClamp _ _ _
      (q.plumbingMap_ne_endCenter L (mem_thricePuncturedSphereReal_iff.1 hz).1)).comp _
      ((q.contDiff_plumbingMap L).restrict_scalars ℝ).contDiffAt)).contMDiffAt.contMDiffWithinAt)
    (mapsTo_realChart_radialClamp_inserted hq hL)

/-- The loop `t ↦ u(φ_q(L/2, t))` of a map `C^n` on the plumbed sphere along the middle circle of
its neck is `C^n`. -/
theorem contMDiff_plumbedNeckLoop (hq : q ≠ inf) (hL : 0 < L) :
    ContMDiff 𝓘(ℝ) IM n fun t ↦ u (endChart q (L / 2, t)) :=
  hu.comp_contMDiff ((contDiff_endChart q _).comp (contDiff_const.prodMk contDiff_id)).contMDiff
    fun t ↦ endChart_mem_plumbedSphere hq hL ⟨by linarith, by linarith⟩ t

end Smooth

/-! ### Continuous families of maps of the plumbed sphere

Along a path in a moduli space of plumbed or capped maps the maps `u μ` vary continuously, and so do
their halves and their neck loops; the neck loop, the input loop of the receiving half at the
plumbed end, moves with the member. These are the inputs from which the classes of the members are
shown to be constant along such a path. -/

section Family

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {Λ : Type*} [TopologicalSpace Λ]
  {u : Λ → ℝ × ℝ → X}

/-- **The receiving halves of a continuous family of maps** of the plumbed sphere form a continuous
family of maps of the pair of pants. -/
theorem continuousOn_plumbedReceivingMap_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hq : q ≠ inf) (hL : 2 < L) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q L (u z.1) z.2)
      (univ ×ˢ thricePuncturedSphereReal) :=
  hU.comp (continuousOn_fst.prodMk ((continuousOn_realChart_radialClamp_receiving q L).comp
      continuousOn_snd fun (z : Λ × ℝ × ℝ) (hz : z ∈ univ ×ˢ thricePuncturedSphereReal) ↦ hz.2))
    fun _ hz ↦ ⟨mem_univ _, mapsTo_realChart_radialClamp_receiving hq hL hz.2⟩

/-- **The loops of a continuous family of maps along the middle circle of the neck**,
`(μ, t) ↦ u μ (φ_q(L/2, t))`, are continuous jointly in the member and the angle. -/
theorem continuous_apply_endChart_half_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hq : q ≠ inf) (hL : 0 < L) : Continuous fun w : Λ × ℝ ↦ u w.1 (endChart q (L / 2, w.2)) :=
  hU.comp_continuous (continuous_fst.prodMk ((contDiff_endChart q 0).continuous.comp
    (by fun_prop))) fun w ↦
      ⟨mem_univ _, endChart_mem_plumbedSphere hq hL ⟨by linarith, by linarith⟩ w.2⟩

/-- **The neck loops of a continuous family of maps** of the plumbed sphere form a continuous
family of loops. -/
theorem continuous_plumbedNeckLoop_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf) (hL : 0 < L) : Continuous fun w : Λ × I ↦ plumbedNeckLoop (hu w.1) hq hL w.2 :=
  (continuous_apply_endChart_half_family hU hq hL).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- **The receiving halves of a continuous family along the end `q`** converge to the neck loops,
locally uniformly in the member: beyond the middle circle their loops are the neck loops. -/
theorem tendsto_plumbedReceivingMap_endChart_self_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf) (hL : 0 < L) (μ : Λ) (t : I) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q L (u z.1) (endChart q z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (plumbedNeckLoop (hu μ) hq hL t)) := by
  refine (((continuous_apply_endChart_half_family hU hq hL).tendsto (μ, (t : ℝ))).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [((eventually_ge_atTop (L / 2)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with z hz
  exact (plumbedReceivingMap_endChart_of_le (u := u z.1) hz z.2.2).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along another input end.** If the loops of the maps `u μ`
along the input end `r ≠ q` converge to `a` along a filter `l` of members, so do those of their
receiving halves. -/
theorem tendsto_plumbedReceivingMap_endChart_of_ne_family (hq : q ≠ inf) (hL : 2 < L)
    {r : Puncture} (hr : r ≠ inf) (hrq : r ≠ q) {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart r z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q L (u z.1) (endChart r z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedReceivingMap_endChart_of_ne hq hL hr hrq hz).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along the output end.** If the loops of the maps `u μ`
along the output end converge to `a` along a filter `l` of members, so do those of their receiving
halves. -/
theorem tendsto_plumbedReceivingMap_endChart_inf_family {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q L (u z.1) (endChart inf z.2))
      (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_le_atBot (min 0 (L / 2 - 1))).prod_inl (𝓝 t)).prod_inr l]
    with z hz
  exact (plumbedReceivingMap_endChart_inf hz).symm

/-- **The inserted halves of a continuous family of maps** of the plumbed sphere form a continuous
family of maps of the pair of pants. -/
theorem continuousOn_plumbedInsertedMap_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hq : q ≠ inf) (hL : 4 < L) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ plumbedInsertedMap q L (u z.1) z.2)
      (univ ×ˢ thricePuncturedSphereReal) :=
  hU.comp (continuousOn_fst.prodMk
      ((continuous_realChart_radialClamp_plumbingMap q L).comp_continuousOn continuousOn_snd))
    fun _ hz ↦ ⟨mem_univ _, mapsTo_realChart_radialClamp_inserted hq hL hz.2⟩

omit [TopologicalSpace Λ] in
/-- **The inserted halves of a family along an input end.** If the loops of the maps `u μ ∘ ψ`
along the input end `p` of the inserted pair of pants converge to `a` along a filter `l` of
members, so do those of their inserted halves. -/
theorem tendsto_plumbedInsertedMap_endChart_family (hq : q ≠ inf) (hL : 2 < L) {p : Puncture}
    (hp : p ≠ inf) {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (q.plumbingMap L) (endChart p z.2)))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedInsertedMap q L (u z.1) (endChart p z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedInsertedMap_endChart_of_nonneg hq hL hp hz).symm

/-- **The inserted halves of a continuous family along their output end** converge to the neck
loops, locally uniformly in the member: beyond the middle circle their loops are the neck loops. -/
theorem tendsto_plumbedInsertedMap_endChart_inf_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf) (hL : 0 < L) (μ : Λ) (t : I) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedInsertedMap q L (u z.1) (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (plumbedNeckLoop (hu μ) hq hL t)) := by
  refine (((continuous_apply_endChart_half_family hU hq hL).tendsto (μ, (t : ℝ))).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [((eventually_le_atBot (-(L / 2))).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)]
    with z hz
  exact (plumbedInsertedMap_endChart_of_le (u := u z.1) hz z.2.2).symm

/-- **The caps glued along the inserted halves of a continuous family of maps** of the plumbed
sphere are the classes of a continuous family of paths of loops. Let the loops of the maps
`u μ ∘ ψ` along the inputs `0` and `1` of the inserted pair of pants converge to fixed loops `γ₁`
and `γ₂`, locally uniformly in `μ`, and let `d₁`, `d₂` be paths of loops from `γ₁`, `γ₂` to the
constant loops. Lifting their raw caps along the input ends of the inserted half of `u μ`, gluing
them side by side and lifting the result along its core and output end gives the class of a path
`e μ` from the neck loop of `u μ` to the constant loop, continuous jointly in the member and its
two variables. The neck loops move with the member, and so do the glued caps. -/
theorem exists_continuous_transportAlong_pantsGlue_plumbedInsertedMap_family
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}))
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf) (hL : 4 < L) {y₁ y₂ : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂}
    (hγ₁ : ∀ μ (t : I), Tendsto (u μ ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto
      (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (q.plumbingMap L) (endChart zero z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ μ (t : I), Tendsto (u μ ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (Hγ₂ : ∀ μ (t : I), Tendsto
      (fun z : Λ × ℝ × ℝ ↦ u z.1 (realChart (q.plumbingMap L) (endChart one z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₂ t)))
    (d₁ : Path γ₁ (Path.refl y₁)) (d₂ : Path γ₂ (Path.refl y₂)) :
    ∃ e : ∀ μ, Path (plumbedNeckLoop (hu μ) hq (by linarith))
        (Path.refl (u μ (endChart q (L / 2, 0)))),
      Continuous (↿fun v : Λ × I ↦ e v.1 v.2) ∧
      ∀ μ, RawCap.transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_plumbedInsertedMap (hu μ) hq hL)
          (tendsto_plumbedInsertedMap_endChart_inf (hu μ) hq (by linarith)))
          (RawCap.pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
            (RawCap.transportAlong (pairOfPantsInputHomotopy
                (continuousOn_plumbedInsertedMap (hu μ) hq hL) (q := zero) (by decide)
                fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide)
                  (hγ₁ μ t))
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁)))
            (RawCap.transportAlong (pairOfPantsInputHomotopy
                (continuousOn_plumbedInsertedMap (hu μ) hq hL) (q := one) (by decide)
                fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide)
                  (hγ₂ μ t))
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₂)))) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ)) :=
  RawCap.exists_continuous_transportAlong_pantsGlue
    (u := fun μ ↦ plumbedInsertedMap q L (u μ)) (continuousOn_plumbedInsertedMap_family hU hq hL)
    (fun μ ↦ continuousOn_plumbedInsertedMap (hu μ) hq hL) (γ₀ := fun _ ↦ γ₁)
    (γ₁ := fun _ ↦ γ₂) (γ₁.continuous.comp continuous_snd) (γ₂.continuous.comp continuous_snd)
    (continuous_plumbedNeckLoop_family hU hu hq (by linarith))
    (fun μ t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedInsertedMap_endChart_family hq (by linarith) (by decide) (Hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ μ t))
    (fun μ t ↦ tendsto_plumbedInsertedMap_endChart_family hq (by linarith) (by decide) (Hγ₂ μ t))
    (fun μ ↦ tendsto_plumbedInsertedMap_endChart_inf (hu μ) hq (by linarith))
    (tendsto_plumbedInsertedMap_endChart_inf_family hU hu hq (by linarith)) (fun _ ↦ d₁)
    ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd) (fun _ ↦ d₂)
    ((Path.continuous_uncurry_iff.2 d₂.continuous).comp continuous_snd)

end Family

/-! ### The seams and the seamed pairs of pants of the two halves -/

section Seams

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → X}
  (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
  (hq : q ≠ inf) (hL : 4 < L)
  {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- The **neck seam** of a map `u` of the plumbed sphere whose loops along the output end converge
to `γ`: the seam of the receiving half (`TauCeti.Floer.pairOfPantsSeam`) from its input loop at
`q`, the neck loop, to its output loop `γ`. -/
@[expose]
def plumbedNeckSeam (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    Path (u (endChart q (L / 2, 0))) y :=
  pairOfPantsSeam (continuousOn_plumbedReceivingMap hu hq (by linarith)) hq
    (tendsto_plumbedReceivingMap_endChart_self hu hq (by linarith))
    fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t)

theorem plumbedNeckSeam_def
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedNeckSeam hu hq hL hγ =
      pairOfPantsSeam (continuousOn_plumbedReceivingMap hu hq (by linarith)) hq
        (tendsto_plumbedReceivingMap_endChart_self hu hq (by linarith))
        fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t) :=
  (rfl)

/-- The **seam of the remaining receiving input** of a map `u` of the plumbed sphere, at the input
`r ≠ q` of the receiving pair of pants along which the loops of `u` converge to `γ₀`: the seam of
the receiving half from `γ₀` to the output loop `γ`. -/
@[expose]
def plumbedReceivingSeam {r : Puncture} (hr : r ≠ inf) (hrq : r ≠ q)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart r) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) : Path y₀ y :=
  pairOfPantsSeam (continuousOn_plumbedReceivingMap hu hq (by linarith)) hr
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq (by linarith) hr hrq (hγ₀ t))
    fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t)

theorem plumbedReceivingSeam_def {r : Puncture} (hr : r ≠ inf) (hrq : r ≠ q)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart r) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedReceivingSeam hu hq hL hr hrq hγ₀ hγ =
      pairOfPantsSeam (continuousOn_plumbedReceivingMap hu hq (by linarith)) hr
        (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq (by linarith) hr hrq (hγ₀ t))
        fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t) :=
  (rfl)

/-- The **seam of an inserted input** of a map `u` of the plumbed sphere, at the input `p` of the
inserted pair of pants along which the loops of `u ∘ ψ` converge to `γ₀`: the seam of the inserted
half from `γ₀` to its output loop, the neck loop. -/
@[expose]
def plumbedInsertedSeam {p : Puncture} (hp : p ≠ inf)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₀ t))) :
    Path y₀ (u (endChart q (L / 2, 0))) :=
  pairOfPantsSeam (continuousOn_plumbedInsertedMap hu hq hL) hp
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) hp (hγ₀ t))
    (tendsto_plumbedInsertedMap_endChart_inf hu hq (by linarith))

theorem plumbedInsertedSeam_def {p : Puncture} (hp : p ≠ inf)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₀ t))) :
    plumbedInsertedSeam hu hq hL hp hγ₀ =
      pairOfPantsSeam (continuousOn_plumbedInsertedMap hu hq hL) hp
        (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) hp (hγ₀ t))
        (tendsto_plumbedInsertedMap_endChart_inf hu hq (by linarith)) :=
  (rfl)

/-- The **seamed pair of pants of the inserted half** of a map `u` of the plumbed sphere whose
loops `u ∘ ψ` along the inputs `0` and `1` of the inserted pair of pants converge to `γ₀` and `γ₁`:
the seamed pair of pants (`TauCeti.Floer.pairOfPantsHom`) of `TauCeti.Floer.plumbedInsertedMap`,
from the neck loop to the concatenation of `γ₀` and `γ₁` conjugated along their seams. -/
def plumbedInsertedHom
    (hγ₀ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    (⟨plumbedNeckLoop hu hq (by linarith)⟩ :
        FundamentalGroupoid (Ω X (u (endChart q (L / 2, 0))))) ⟶
      ⟨((plumbedInsertedSeam hu hq hL (by decide) hγ₀).conjLoop γ₀).trans
        ((plumbedInsertedSeam hu hq hL (by decide) hγ₁).conjLoop γ₁)⟩ :=
  pairOfPantsHom (continuousOn_plumbedInsertedMap hu hq hL)
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₀ t))
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t))
    (tendsto_plumbedInsertedMap_endChart_inf hu hq (by linarith))

theorem plumbedInsertedHom_def
    (hγ₀ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    plumbedInsertedHom hu hq hL hγ₀ hγ₁ =
      pairOfPantsHom (continuousOn_plumbedInsertedMap hu hq hL)
        (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₀ t))
        (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t))
        (tendsto_plumbedInsertedMap_endChart_inf hu hq (by linarith)) :=
  (rfl)

end Seams

/-! ### The seamed four-holed spheres -/

section FourHoledSphere

variable {X : Type*} [TopologicalSpace X] {L : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {y₁ y₂ y₃ y : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

section Left

variable (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})

/-- The **seamed pair of pants of the receiving half** of a map `u` of the sphere plumbed at the
input `0`, whose loops along the input `1` and the output converge to `γ₃` and `γ`: the seamed pair
of pants of `TauCeti.Floer.plumbedReceivingMap`, from `γ` to the concatenation of the neck loop
and `γ₃` conjugated along their seams. -/
def plumbedReceivingHomLeft
    (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨((plumbedNeckSeam hu (by decide) hL hγ).conjLoop (plumbedNeckLoop hu (by decide)
          (by linarith))).trans
        ((plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ).conjLoop γ₃)⟩ :=
  pairOfPantsHom (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
    (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₃ t))
    fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t)

theorem plumbedReceivingHomLeft_def
    (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedReceivingHomLeft hL hu hγ₃ hγ =
      pairOfPantsHom (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
        (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith))
        (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
          (by decide) (hγ₃ t))
        fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t) :=
  (rfl)

/-- **The seamed four-holed sphere of a map of the sphere plumbed at the input `0`.** For a map `u`
of the plumbed four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, `ψ` plumbing the output of an
inserted pair of pants into the input `0` of a receiving one, whose loops `u ∘ ψ` along the inputs
`0` and `1` of the inserted pair of pants converge to `γ₁` and `γ₂`, and whose loops along the
input `1` and the output of the receiving pair of pants converge to `γ₃` and `γ`: the seamed pair
of pants of the receiving half (`TauCeti.Floer.plumbedReceivingHomLeft`) with that of the inserted
half (`TauCeti.Floer.plumbedInsertedHom`) sewn into its first input along the neck seam
(`Path.pantsConjHom`). It runs from `γ` to the concatenation `(γ₁ γ₂) γ₃` of the inputs conjugated
along the seams of the inserted half followed by the neck seam, and along the seam of the remaining
receiving input. -/
def plumbedSphereHomLeft
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨((((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₁).trans
          (plumbedNeckSeam hu (by decide) hL hγ)).conjLoop γ₁).trans
        (((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)).conjLoop γ₂)).trans
        ((plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ).conjLoop γ₃)⟩ :=
  plumbedReceivingHomLeft hL hu hγ₃ hγ ≫
    HSpace.pathHmul ((plumbedNeckSeam hu (by decide) hL hγ).pantsConjHom _ _
      (plumbedInsertedHom hu (by decide) hL hγ₁ hγ₂)) (𝟙 _)

theorem plumbedSphereHomLeft_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedSphereHomLeft hL hu hγ₁ hγ₂ hγ₃ hγ =
      plumbedReceivingHomLeft hL hu hγ₃ hγ ≫
        HSpace.pathHmul ((plumbedNeckSeam hu (by decide) hL hγ).pantsConjHom _ _
          (plumbedInsertedHom hu (by decide) hL hγ₁ hγ₂)) (𝟙 _) :=
  (rfl)

end Left

section Right

variable (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})

/-- The **seamed pair of pants of the receiving half** of a map `u` of the sphere plumbed at the
input `1`, whose loops along the input `0` and the output converge to `γ₁` and `γ`: the seamed pair
of pants of `TauCeti.Floer.plumbedReceivingMap`, from `γ` to the concatenation of `γ₁` and the
neck loop conjugated along their seams. -/
def plumbedReceivingHomRight
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨((plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ).conjLoop γ₁).trans
        ((plumbedNeckSeam hu (by decide) hL hγ).conjLoop (plumbedNeckLoop hu (by decide)
          (by linarith)))⟩ :=
  pairOfPantsHom (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₁ t))
    (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith))
    fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t)

theorem plumbedReceivingHomRight_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedReceivingHomRight hL hu hγ₁ hγ =
      pairOfPantsHom (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
        (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
          (by decide) (hγ₁ t))
        (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith))
        fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t) :=
  (rfl)

/-- **The seamed four-holed sphere of a map of the sphere plumbed at the input `1`.** For a map `u`
of the plumbed four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, `ψ` plumbing the output of an
inserted pair of pants into the input `1` of a receiving one, whose loops along the input `0` of
the receiving pair of pants converge to `γ₁`, whose loops `u ∘ ψ` along the inputs `0` and `1` of
the inserted pair of pants converge to `γ₂` and `γ₃`, and whose loops along the output converge to
`γ`: the seamed pair of pants of the receiving half (`TauCeti.Floer.plumbedReceivingHomRight`) with
that of the inserted half (`TauCeti.Floer.plumbedInsertedHom`) sewn into its second input along the
neck seam, followed by the associator of the loop space (`Path.loopTransAssoc`). It runs from `γ`
to the concatenation `(γ₁ γ₂) γ₃` of the inputs conjugated along the seam of the remaining receiving
input, and along the seams of the inserted half followed by the neck seam. -/
def plumbedSphereHomRight
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    (⟨γ⟩ : FundamentalGroupoid (Ω X y)) ⟶
      ⟨(((plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ).conjLoop γ₁).trans
        (((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)).conjLoop γ₂)).trans
        (((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₃).trans
          (plumbedNeckSeam hu (by decide) hL hγ)).conjLoop γ₃)⟩ :=
  plumbedReceivingHomRight hL hu hγ₁ hγ ≫
    HSpace.pathHmul (𝟙 _) ((plumbedNeckSeam hu (by decide) hL hγ).pantsConjHom _ _
      (plumbedInsertedHom hu (by decide) hL hγ₂ hγ₃)) ≫ Path.loopTransAssoc _ _ _

theorem plumbedSphereHomRight_def
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    plumbedSphereHomRight hL hu hγ₁ hγ₂ hγ₃ hγ =
      plumbedReceivingHomRight hL hu hγ₁ hγ ≫
        HSpace.pathHmul (𝟙 _) ((plumbedNeckSeam hu (by decide) hL hγ).pantsConjHom _ _
          (plumbedInsertedHom hu (by decide) hL hγ₂ hγ₃)) ≫ Path.loopTransAssoc _ _ _ :=
  (rfl)

end Right

end FourHoledSphere

/-! ### Gluing caps along the seamed four-holed spheres -/

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L : ℝ} {u : ℝ × ℝ → X} (hL : 4 < L)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y₂ y₃ y : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

section Left

variable (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
  (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing caps along the seamed four-holed sphere of a map of the sphere plumbed at the input
`0`** is gluing cap classes `q₁` of `γ₁` and `q₂` of `γ₂` along the seamed pair of pants of the
inserted half into a cap class of the neck loop, moving it along the neck seam, and gluing it with
the cap class `q₃` of `γ₃` along the seamed pair of pants of the receiving half. -/
theorem glue₃_plumbedSphereHomLeft (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomLeft hL hu hγ₁ hγ₂ hγ₃ hγ)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₁).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₁)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₂)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ) q₃) =
      pantsGlue (plumbedReceivingHomLeft hL hu hγ₃ hγ)
        (transport (plumbedNeckSeam hu (by decide) hL hγ)
          (pantsGlue (plumbedInsertedHom hu (by decide) hL hγ₁ hγ₂)
            (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₁) q₁)
            (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂) q₂)))
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ) q₃) := by
  rw [transport_pantsGlue_transport]
  -- the sewing law is applied as a term, as in `TauCeti.Floer.OrbitCapClass`: the codomain of
  -- `HSpace.pathHmul` is the concatenation only after unfolding the H-space structure
  exact glue₃_eq_pantsGlue_pantsGlue_left _ _ _ rfl _ _ _

/-- **The class of a map of the sphere plumbed at the input `0` is the sum of the classes of its
halves.** Relative to cap classes `q₁`, `q₂`, `q₃` of the inputs and `q₀` of the output, the class
of the seamed four-holed sphere of `u` is the class of the receiving half, relative to `q₃`, `q₀`
and a cap class `q` of the neck loop, plus the class of the inserted half, relative to `q₁`, `q₂`
and `q`, whatever `q` is. -/
theorem vsub_glue₃_plumbedSphereHomLeft_eq_productClass_add_productClass
    [PathConnectedSpace X] [Nonempty (RawCap γ)]
    [Nonempty (RawCap (plumbedNeckLoop hu (by decide) (by linarith)))]
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃)
    (q : SphericalCapClass ω c (plumbedNeckLoop hu (by decide) (by linarith)))
    (q₀ : SphericalCapClass ω c γ) :
    q₀ -ᵥ glue₃ (plumbedSphereHomLeft hL hu hγ₁ hγ₂ hγ₃ hγ)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₁).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₁)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₂)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ) q₃) =
      productClass (fun q q₃ ↦ pantsGlue (plumbedReceivingHomLeft hL hu hγ₃ hγ)
          (transport (plumbedNeckSeam hu (by decide) hL hγ) q)
          (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ) q₃))
          q q₃ q₀ +
        productClass (fun q₁ q₂ ↦ pantsGlue (plumbedInsertedHom hu (by decide) hL hγ₁ hγ₂)
          (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₁) q₁)
          (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂) q₂)) q₁ q₂ q := by
  rw [← productClass_comp_fst _ _ (fun g q q₃ ↦ by rw [transport_vadd, pantsGlue_vadd_left]),
    productClass_def, glue₃_plumbedSphereHomLeft]

end Left

section Right

variable (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
  (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
  (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
  (hγ₃ : ∀ t : I, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
    (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
  (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))

/-- **Gluing caps along the seamed four-holed sphere of a map of the sphere plumbed at the input
`1`** is gluing cap classes `q₂` of `γ₂` and `q₃` of `γ₃` along the seamed pair of pants of the
inserted half into a cap class of the neck loop, moving it along the neck seam, and gluing the cap
class `q₁` of `γ₁` with it along the seamed pair of pants of the receiving half. -/
theorem glue₃_plumbedSphereHomRight (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomRight hL hu hγ₁ hγ₂ hγ₃ hγ)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ) q₁)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₂)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₃).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₃) =
      pantsGlue (plumbedReceivingHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ) q₁)
        (transport (plumbedNeckSeam hu (by decide) hL hγ)
          (pantsGlue (plumbedInsertedHom hu (by decide) hL hγ₂ hγ₃)
            (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂) q₂)
            (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₃) q₃))) := by
  rw [transport_pantsGlue_transport]
  -- as in `glue₃_plumbedSphereHomLeft`, the sewing law is applied as a term
  exact glue₃_eq_pantsGlue_pantsGlue_right _ _ _ rfl _ _ _

/-- **The class of a map of the sphere plumbed at the input `1` is the sum of the classes of its
halves.** Relative to cap classes `q₁`, `q₂`, `q₃` of the inputs and `q₀` of the output, the class
of the seamed four-holed sphere of `u` is the class of the receiving half, relative to `q₁`, `q₀`
and a cap class `q` of the neck loop, plus the class of the inserted half, relative to `q₂`, `q₃`
and `q`, whatever `q` is. -/
theorem vsub_glue₃_plumbedSphereHomRight_eq_productClass_add_productClass
    [PathConnectedSpace X] [Nonempty (RawCap γ)]
    [Nonempty (RawCap (plumbedNeckLoop hu (by decide) (by linarith)))]
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃)
    (q : SphericalCapClass ω c (plumbedNeckLoop hu (by decide) (by linarith)))
    (q₀ : SphericalCapClass ω c γ) :
    q₀ -ᵥ glue₃ (plumbedSphereHomRight hL hu hγ₁ hγ₂ hγ₃ hγ)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ) q₁)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₂)
        (transport ((plumbedInsertedSeam hu (by decide) hL (by decide) hγ₃).trans
          (plumbedNeckSeam hu (by decide) hL hγ)) q₃) =
      productClass (fun q₁ q ↦ pantsGlue (plumbedReceivingHomRight hL hu hγ₁ hγ)
          (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ) q₁)
          (transport (plumbedNeckSeam hu (by decide) hL hγ) q))
          q₁ q q₀ +
        productClass (fun q₂ q₃ ↦ pantsGlue (plumbedInsertedHom hu (by decide) hL hγ₂ hγ₃)
          (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₂) q₂)
          (transport (plumbedInsertedSeam hu (by decide) hL (by decide) hγ₃) q₃)) q₂ q₃ q := by
  rw [← productClass_comp_snd _ _ (fun g q₁ q ↦ by rw [transport_vadd, pantsGlue_vadd_right]),
    productClass_def, glue₃_plumbedSphereHomRight]

end Right

/-! ### Gluing caps along the two halves -/

section Halves

/-- **Gluing caps along the seamed pair of pants of the inserted half** is lifting cap classes `q₁`
of `γ₁` and `q₂` of `γ₂` along the input ends of the inserted half, gluing them side by side, and
lifting the result along its core and output end to a cap class of the neck loop. -/
theorem pantsGlue_plumbedInsertedHom {q : Puncture} {u : ℝ × ℝ → X}
    (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hq : q ≠ inf)
    (hγ₁ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : I, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    pantsGlue (plumbedInsertedHom hu hq hL hγ₁ hγ₂)
        (transport (plumbedInsertedSeam hu hq hL (by decide) hγ₁) q₁)
        (transport (plumbedInsertedSeam hu hq hL (by decide) hγ₂) q₂) =
      transportAlong (pairOfPantsOutputHomotopy (continuousOn_plumbedInsertedMap hu hq hL)
          (tendsto_plumbedInsertedMap_endChart_inf hu hq (by linarith)))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy (continuousOn_plumbedInsertedMap hu hq hL)
              (q := zero) (by decide)
              fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t)) q₁)
          (transportAlong (pairOfPantsInputHomotopy (continuousOn_plumbedInsertedMap hu hq hL)
              (q := one) (by decide)
              fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ t))
            q₂)) := by
  rw [plumbedInsertedHom_def]
  exact pantsGlue_pairOfPantsHom _ _ _ _ _ _

/-- **Gluing caps along the seamed pair of pants of the receiving half of a map of the sphere
plumbed at the input `0`** is lifting a cap class `r` of the neck loop and the cap class `q₃` of the
remaining input along the input ends of the receiving half, gluing them side by side, and lifting
the result along its core and output end. -/
theorem pantsGlue_plumbedReceivingHomLeft {u : ℝ × ℝ → X}
    (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₃ : ∀ t : I, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (r : SphericalCapClass ω c (plumbedNeckLoop hu (by decide) (by linarith)))
    (q₃ : SphericalCapClass ω c γ₃) :
    pantsGlue (plumbedReceivingHomLeft hL hu hγ₃ hγ)
        (transport (plumbedNeckSeam hu (by decide) hL hγ) r)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₃ hγ) q₃) =
      transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
          fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap hu (by decide) (by linarith)) (q := zero)
              (by decide) (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith)))
            r)
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap hu (by decide) (by linarith)) (q := one)
              (by decide) fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide)
                (by linarith) (by decide) (by decide) (hγ₃ t)) q₃)) := by
  rw [plumbedReceivingHomLeft_def]
  exact pantsGlue_pairOfPantsHom _ _ _ _ _ _

/-- **Gluing caps along the seamed pair of pants of the receiving half of a map of the sphere
plumbed at the input `1`** is lifting the cap class `q₁` of the remaining input and a cap class `r`
of the neck loop along the input ends of the receiving half, gluing them side by side, and lifting
the result along its core and output end. -/
theorem pantsGlue_plumbedReceivingHomRight {u : ℝ × ℝ → X}
    (hu : ContinuousOn u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁)
    (r : SphericalCapClass ω c (plumbedNeckLoop hu (by decide) (by linarith))) :
    pantsGlue (plumbedReceivingHomRight hL hu hγ₁ hγ)
        (transport (plumbedReceivingSeam hu (by decide) hL (by decide) (by decide) hγ₁ hγ) q₁)
        (transport (plumbedNeckSeam hu (by decide) hL hγ) r) =
      transportAlong (pairOfPantsOutputHomotopy
          (continuousOn_plumbedReceivingMap hu (by decide) (by linarith))
          fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
        (pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap hu (by decide) (by linarith)) (q := zero)
              (by decide) fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide)
                (by linarith) (by decide) (by decide) (hγ₁ t)) q₁)
          (transportAlong (pairOfPantsInputHomotopy
              (continuousOn_plumbedReceivingMap hu (by decide) (by linarith)) (q := one)
              (by decide) (tendsto_plumbedReceivingMap_endChart_self hu (by decide) (by linarith)))
            r)) := by
  rw [plumbedReceivingHomRight_def]
  exact pantsGlue_pairOfPantsHom _ _ _ _ _ _

end Halves

/-! ### The class along a continuous family of maps -/

section Family

/-- **The class of a map of the sphere plumbed at the input `0` is constant along a continuous
family of maps** with fixed asymptotic loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the plumbed
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, `ψ` plumbing the output of an inserted pair of pants
into the input `0` of a receiving one, continuous jointly in `μ` and the point, whose loops
`u μ ∘ ψ` along the inputs `0` and `1` of the inserted pair of pants converge to `γ₁` and `γ₂`, and
whose loops along the input `1` and the output of the receiving pair of pants converge to `γ₃` and
`γ`, jointly with the angular coordinate and locally uniformly in `μ`, as along a path in a moduli
space of the plumbed members of the associativity family. Then gluing cap classes of `γ₁`, `γ₂`,
`γ₃` along the seamed four-holed spheres of `u 0` and of `u 1` gives the same cap class of `γ`, so
`u 0` and `u 1` have the same class relative to any cap classes of their four loops. The neck loop
and the cap class glued along the inserted half move with `μ`; only the cap class glued along the
whole sphere is constant. The continuity and convergence of `u 0` and `u 1`, which follow from the
joint hypotheses, are arguments because the statement involves them. -/
theorem glue₃_plumbedSphereHomLeft_eq_of_continuous {u : I → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1}))
    (Hγ₁ : ∀ μ (t : I), Tendsto
      (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (zero.plumbingMap L) (endChart zero z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ₂ : ∀ μ (t : I), Tendsto
      (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (zero.plumbingMap L) (endChart one z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₂ t)))
    (Hγ₃ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₃ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ₂ : ∀ t : I, Tendsto (u 0 ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₀γ₃ : ∀ t : I, Tendsto (u 0 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ₂ : ∀ t : I, Tendsto (u 1 ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₁γ₃ : ∀ t : I, Tendsto (u 1 ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomLeft hL hu₀ h₀γ₁ h₀γ₂ h₀γ₃ h₀γ)
        (transport ((plumbedInsertedSeam hu₀ (by decide) hL (by decide) h₀γ₁).trans
          (plumbedNeckSeam hu₀ (by decide) hL h₀γ)) q₁)
        (transport ((plumbedInsertedSeam hu₀ (by decide) hL (by decide) h₀γ₂).trans
          (plumbedNeckSeam hu₀ (by decide) hL h₀γ)) q₂)
        (transport (plumbedReceivingSeam hu₀ (by decide) hL (by decide) (by decide) h₀γ₃ h₀γ)
          q₃) =
      glue₃ (plumbedSphereHomLeft hL hu₁ h₁γ₁ h₁γ₂ h₁γ₃ h₁γ)
        (transport ((plumbedInsertedSeam hu₁ (by decide) hL (by decide) h₁γ₁).trans
          (plumbedNeckSeam hu₁ (by decide) hL h₁γ)) q₁)
        (transport ((plumbedInsertedSeam hu₁ (by decide) hL (by decide) h₁γ₂).trans
          (plumbedNeckSeam hu₁ (by decide) hL h₁γ)) q₂)
        (transport (plumbedReceivingSeam hu₁ (by decide) hL (by decide) (by decide) h₁γ₃ h₁γ)
          q₃) := by
  have hL₀ : (0 : ℝ) < L := by linarith
  have hL₂ : (2 : ℝ) < L := by linarith
  have hq : zero ≠ inf := by decide
  -- Every member is continuous on the plumbed sphere and converges along its four ends.
  have hu (μ : I) : ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} :=
    hU.uncurry_left μ (mem_univ _)
  have hγ₁ (μ : I) (t : I) : Tendsto (u μ ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₂ (μ : I) (t : I) : Tendsto (u μ ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)) :=
    (Hγ₂ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₃ (μ : I) (t : I) : Tendsto (u μ ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)) :=
    (Hγ₃ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [glue₃_plumbedSphereHomLeft, glue₃_plumbedSphereHomLeft, pantsGlue_plumbedInsertedHom,
    pantsGlue_plumbedInsertedHom, pantsGlue_plumbedReceivingHomLeft,
    pantsGlue_plumbedReceivingHomLeft]
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with | h D₃ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  induction D₂ using Path.Homotopic.Quotient.ind with | mk d₂ =>
  induction D₃ using Path.Homotopic.Quotient.ind with | mk d₃ =>
  -- The caps glued along the inserted halves form a continuous family of paths of loops.
  obtain ⟨e, he, hE⟩ :=
    exists_continuous_transportAlong_pantsGlue_plumbedInsertedMap_family hU hu hq hL hγ₁ Hγ₁
      hγ₂ Hγ₂ d₁ d₂
  rw [hE 0, hE 1]
  -- Glued with the cap of the remaining input along the receiving halves, they give one cap.
  exact RawCap.transportAlong_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap zero L (u μ))
    (continuousOn_plumbedReceivingMap_family hU hq hL₂)
    (fun μ ↦ continuousOn_plumbedReceivingMap (hu μ) hq hL₂)
    (continuous_plumbedNeckLoop_family hU hu hq hL₀) (γ₃.continuous.comp continuous_snd)
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (hu μ) hq hL₀)
    (tendsto_plumbedReceivingMap_endChart_self_family hU hu hq hL₀)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq hL₂ (by decide) (by decide)
      (hγ₃ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_family hq hL₂ (by decide) (by decide)
      (Hγ₃ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_family (Hγ μ t))
    e (he.comp (f := fun x : I × I × I ↦ ((x.1, x.2.1), x.2.2)) (by fun_prop)) (fun _ ↦ d₃)
    ((Path.continuous_uncurry_iff.2 d₃.continuous).comp continuous_snd)

/-- **The class of a map of the sphere plumbed at the input `1` is constant along a continuous
family of maps** with fixed asymptotic loops. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the plumbed
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, `ψ` plumbing the output of an inserted pair of pants
into the input `1` of a receiving one, continuous jointly in `μ` and the point, whose loops along
the input `0` of the receiving pair of pants converge to `γ₁`, whose loops `u μ ∘ ψ` along the
inputs `0` and `1` of the inserted pair of pants converge to `γ₂` and `γ₃`, and whose loops along
the output converge to `γ`, jointly with the angular coordinate and locally uniformly in `μ`. Then
gluing cap classes of `γ₁`, `γ₂`, `γ₃` along the seamed four-holed spheres of `u 0` and of `u 1`
gives the same cap class of `γ`, so `u 0` and `u 1` have the same class relative to any cap classes
of their four loops. The continuity and convergence of `u 0` and `u 1`, which follow from the joint
hypotheses, are arguments because the statement involves them. -/
theorem glue₃_plumbedSphereHomRight_eq_of_continuous {u : I → ℝ × ℝ → X}
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ {z : ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1}))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ₂ : ∀ μ (t : I), Tendsto
      (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (one.plumbingMap L) (endChart zero z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₂ t)))
    (Hγ₃ : ∀ μ (t : I), Tendsto
      (fun z : I × ℝ × ℝ ↦ u z.1 (realChart (one.plumbingMap L) (endChart one z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₃ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart inf z.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ₂ : ∀ t : I, Tendsto (u 0 ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₀γ₃ : ∀ t : I, Tendsto (u 0 ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₀γ : ∀ t : I, Tendsto (u 0 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ₂ : ∀ t : I, Tendsto (u 1 ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (h₁γ₃ : ∀ t : I, Tendsto (u 1 ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (h₁γ : ∀ t : I, Tendsto (u 1 ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomRight hL hu₀ h₀γ₁ h₀γ₂ h₀γ₃ h₀γ)
        (transport (plumbedReceivingSeam hu₀ (by decide) hL (by decide) (by decide) h₀γ₁ h₀γ)
          q₁)
        (transport ((plumbedInsertedSeam hu₀ (by decide) hL (by decide) h₀γ₂).trans
          (plumbedNeckSeam hu₀ (by decide) hL h₀γ)) q₂)
        (transport ((plumbedInsertedSeam hu₀ (by decide) hL (by decide) h₀γ₃).trans
          (plumbedNeckSeam hu₀ (by decide) hL h₀γ)) q₃) =
      glue₃ (plumbedSphereHomRight hL hu₁ h₁γ₁ h₁γ₂ h₁γ₃ h₁γ)
        (transport (plumbedReceivingSeam hu₁ (by decide) hL (by decide) (by decide) h₁γ₁ h₁γ)
          q₁)
        (transport ((plumbedInsertedSeam hu₁ (by decide) hL (by decide) h₁γ₂).trans
          (plumbedNeckSeam hu₁ (by decide) hL h₁γ)) q₂)
        (transport ((plumbedInsertedSeam hu₁ (by decide) hL (by decide) h₁γ₃).trans
          (plumbedNeckSeam hu₁ (by decide) hL h₁γ)) q₃) := by
  have hL₀ : (0 : ℝ) < L := by linarith
  have hL₂ : (2 : ℝ) < L := by linarith
  have hq : one ≠ inf := by decide
  -- Every member is continuous on the plumbed sphere and converges along its four ends.
  have hu (μ : I) : ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1} :=
    hU.uncurry_left μ (mem_univ _)
  have hγ₁ (μ : I) (t : I) : Tendsto (u μ ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (Hγ₁ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₂ (μ : I) (t : I) : Tendsto (u μ ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)) :=
    (Hγ₂ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ₃ (μ : I) (t : I) : Tendsto (u μ ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)) :=
    (Hγ₃ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  have hγ (μ : I) (t : I) : Tendsto (u μ ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (Hγ μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [glue₃_plumbedSphereHomRight, glue₃_plumbedSphereHomRight, pantsGlue_plumbedInsertedHom,
    pantsGlue_plumbedInsertedHom, pantsGlue_plumbedReceivingHomRight,
    pantsGlue_plumbedReceivingHomRight]
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with | h D₃ =>
  simp only [transportAlong_mk, pantsGlue_mk]
  congr 1
  induction D₁ using Path.Homotopic.Quotient.ind with | mk d₁ =>
  induction D₂ using Path.Homotopic.Quotient.ind with | mk d₂ =>
  induction D₃ using Path.Homotopic.Quotient.ind with | mk d₃ =>
  -- The caps glued along the inserted halves form a continuous family of paths of loops.
  obtain ⟨e, he, hE⟩ :=
    exists_continuous_transportAlong_pantsGlue_plumbedInsertedMap_family hU hu hq hL hγ₂ Hγ₂
      hγ₃ Hγ₃ d₂ d₃
  rw [hE 0, hE 1]
  -- Glued with the cap of the remaining input along the receiving halves, they give one cap.
  exact RawCap.transportAlong_pantsGlue_eq_of_continuous
    (u := fun μ ↦ plumbedReceivingMap one L (u μ))
    (continuousOn_plumbedReceivingMap_family hU hq hL₂)
    (fun μ ↦ continuousOn_plumbedReceivingMap (hu μ) hq hL₂)
    (γ₁.continuous.comp continuous_snd) (continuous_plumbedNeckLoop_family hU hu hq hL₀)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne hq hL₂ (by decide) (by decide)
      (hγ₁ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_of_ne_family hq hL₂ (by decide) (by decide)
      (Hγ₁ μ t))
    (fun μ ↦ tendsto_plumbedReceivingMap_endChart_self (hu μ) hq hL₀)
    (tendsto_plumbedReceivingMap_endChart_self_family hU hu hq hL₀)
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ μ t))
    (fun μ t ↦ tendsto_plumbedReceivingMap_endChart_inf_family (Hγ μ t))
    (fun _ ↦ d₁) ((Path.continuous_uncurry_iff.2 d₁.continuous).comp continuous_snd)
    e (he.comp (f := fun x : I × I × I ↦ ((x.1, x.2.1), x.2.2)) (by fun_prop))

end Family

end SphericalCapClass

end TauCeti.Floer
