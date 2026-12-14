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

For a continuous family of maps `u μ` of `Σ_{L μ}`, with neck lengths `L μ` depending continuously
on `μ`, the receiving halves form a continuous family of maps of the pair of pants
(`TauCeti.Floer.continuousOn_plumbedReceivingMap_family`), and along their ends other than `q` they
converge to the limits of the loops of `u μ`, locally uniformly in `μ`
(`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_of_ne_family`,
`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_inf_family`). The neck loops form a continuous
family of loops (`TauCeti.Floer.continuous_plumbedNeckLoop_family`), to which the receiving halves
converge along the end `q`, locally uniformly in `μ`
(`TauCeti.Floer.tendsto_plumbedReceivingMap_endChart_self_family`). These are the hypotheses under
which the classes of the members of such a family are constant.

The area of the glued cap classes, which relates the class of `u` to its energy, is not treated
here.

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
* `TauCeti.Floer.plumbedReceivingMap_eq_of_le`, `TauCeti.Floer.plumbedInsertedMap_eq_of_le`,
  `TauCeti.Floer.plumbedReceivingMap_endChart_of_le`,
  `TauCeti.Floer.plumbedInsertedMap_endChart_of_le`: the two halves are `u` and `u ∘ ψ` off the
  clamp annuli, and beyond the middle circle they take the values of `u` on it. In particular the
  receiving half is `u` at the points of the pair of pants of height at most `0` on the end `q`
  (`TauCeti.Floer.plumbedReceivingMap_eq_of_fst_positiveEndCoord_nonpos`).
* `SphericalCapClass.vsub_glue₃_plumbedSphereHomLeft_eq_productClass_add_productClass`,
  `SphericalCapClass.vsub_glue₃_plumbedSphereHomRight_eq_productClass_add_productClass`:
  the class of the map is the sum of the classes of its two halves.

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
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart
  contDiffAt_realChart_of_real)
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
  rw [plumbedReceivingMap_apply, endChart_mk, endChart_mk, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, radialClamp_cylindricalEndLift]
  · simp
  · refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((q.endRadius_le_endRadius_iff).2 ?_))
      (sub_nonneg.2 ((q.endRadius_le_endRadius_iff).2 (by linarith)))
    simpa using hs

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
/-- **The inserted half beyond the middle circle**: at the height `s ≤ -L/2` of the output end of
the inserted pair of pants it takes the value of `u` at the height `L/2` of the end `q`, at the
same angle, since the plumbing map carries the circle `s_∞ = s` onto the circle `s_q = s + L`. -/
theorem plumbedInsertedMap_endChart_of_le {s : ℝ} (hs : s ≤ -(L / 2)) (t : ℝ) :
    plumbedInsertedMap q L u (endChart inf (s, t)) = u (endChart q (L / 2, t)) := by
  simp only [plumbedInsertedMap_apply, endChart_mk, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply, ← cylindricalEndLift_add_ofReal]
  rw [radialClamp_cylindricalEndLift]
  · simp
  · refine div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ((q.endRadius_le_endRadius_iff).2 ?_))
      (sub_nonpos.2 ((q.endRadius_le_endRadius_iff).2 (by linarith)))
    simpa using (by linarith : s + L ≤ L / 2)

/-- The radial clamps of the receiving halves, for neck lengths `L μ` depending continuously on
the member, are continuous jointly in the member and the point of the pair of pants. -/
private theorem continuousOn_realChart_radialClamp_receiving_family (q : Puncture) {Λ : Type*}
    [TopologicalSpace Λ] {L : Λ → ℝ} (hLc : Continuous L) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ realChart (radialClamp q.endCenter
      (q.endRadius (L z.1 / 2)) (q.endRadius (L z.1 / 2 - 1))) z.2)
      (univ ×ˢ thricePuncturedSphereReal) := by
  refine fun z hz ↦ ContinuousAt.continuousWithinAt ?_
  simp only [realChart_apply]
  have hab := (q.endRadius_lt_endRadius_iff (x := L z.1 / 2) (y := L z.1 / 2 - 1)).2 (by linarith)
  have hp : Continuous fun z : Λ × ℝ × ℝ ↦ (q.endRadius (L z.1 / 2),
      q.endRadius (L z.1 / 2 - 1), Complex.equivRealProdCLM.symm z.2) := by
    fun_prop
  -- Off the center `c_q`, which is not a point of the pair of pants, the clamp is jointly
  -- continuous in its radii and the point.
  exact Complex.equivRealProdCLM.continuous.continuousAt.comp
    ((continuousAt_radialClamp_of_ne hab.ne
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.2) q)).comp_of_eq
        hp.continuousAt rfl)

/-- The radial clamp of the receiving half is continuous on the pair of pants. -/
private theorem continuousOn_realChart_radialClamp_receiving (q : Puncture) (L : ℝ) :
    ContinuousOn (realChart (radialClamp q.endCenter (q.endRadius (L / 2))
      (q.endRadius (L / 2 - 1)))) thricePuncturedSphereReal :=
  (continuousOn_realChart_radialClamp_receiving_family q (L := fun _ : Unit ↦ L)
    continuous_const).comp (continuous_const.prodMk continuous_id :
      Continuous fun z : ℝ × ℝ ↦ ((), z)).continuousOn fun _ hz ↦ ⟨mem_univ _, hz⟩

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

/-- The point of the end `q` at height `L/2` and angle `t` lies in the plumbed sphere. -/
private theorem endChart_mem_plumbedSphere (hq : q ≠ inf) (hL : 0 < L) (t : ℝ) :
    (Complex.equivRealProdCLM.symm (endChart q (L / 2, t)) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (endChart q (L / 2, t)) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (endChart q (L / 2, t)) ≠ q.plumbingMap L 1 :=
  mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq hL
    (mem_thricePuncturedSphereReal_iff.1 (endChart_mem_thricePuncturedSphereReal
      (by rw [endSign_eq_one hq, one_mul]; linarith)))
    (by rw [re_endCoord_endChart, endSign_eq_one hq, one_mul])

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
    (endChart_mem_plumbedSphere hq hL)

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
    ContinuousOn (plumbedInsertedMap q L u) thricePuncturedSphereReal := by
  refine hu.comp (fun z hz ↦ ?_) fun z hz ↦ ?_
  · exact (contDiffAt_realChart_of_real (n := 0) ((contDiffAt_radialClamp _ _ _
      (q.plumbingMap_ne_endCenter L (mem_thricePuncturedSphereReal_iff.1 hz).1)).comp _
      ((q.contDiff_plumbingMap L).restrict_scalars ℝ).contDiffAt)).continuousAt.continuousWithinAt
  · rw [Set.mem_ofPred_eq, equivRealProdCLM_symm_realChart, Function.comp_apply]
    exact radialClamp_plumbingMap_mem_plumbedSphere hq
      ((q.endRadius_le_endRadius_iff).2 (by linarith))
      ((q.endRadius_lt_endRadius_iff).2 (by linarith)) (endRadius_lt_half hq (by linarith))
      (mem_thricePuncturedSphereReal_iff.1 hz)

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
of that end it is `u ∘ ψ`, since the plumbing map carries it inside the circle `s_q = L/2 + 1`. -/
theorem tendsto_plumbedInsertedMap_endChart (hq : q ≠ inf) (hL : 2 < L) {p : Puncture}
    (hp : p ≠ inf) {y : X} {γ : Path y y} {t : I}
    (hγ : Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    Tendsto (plumbedInsertedMap q L u ∘ endChart p) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) := by
  refine hγ.congr' ?_
  filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    plumbedInsertedMap_eq_of_le (u := u)]
  set w := p.cylindricalEndLift (Complex.equivRealProdCLM.symm z)
  have hw : ‖w‖ ≤ 2 := by
    simpa using norm_cylindricalEndLift_sub_le hp (c := 0) le_rfl zero_le_one
      (z := Complex.equivRealProdCLM.symm z) (by simpa using hz)
  rw [equivRealProdCLM_symm_endChart, plumbingMap_apply, add_sub_cancel_left, norm_mul,
    norm_plumbingFactor_of_ne_inf hq, endRadius_of_ne_inf hq]
  have : Real.exp (-(2 * π * L)) ≤ Real.exp (-(2 * π * (L / 2 + 1))) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  nlinarith [Real.exp_pos (-(2 * π * L)), norm_nonneg w]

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

/-! ### Continuous families of maps of the plumbed sphere

Along a path in a moduli space of plumbed or capped maps the maps `u μ` vary continuously, and so do
their halves and their neck loops; the neck loop, the input loop of the receiving half at the
plumbed end, moves with the member. These are the inputs from which the classes of the members are
shown to be constant along such a path. -/

section Family

variable {X : Type*} [TopologicalSpace X] {q : Puncture} {L : ℝ} {Λ : Type*} [TopologicalSpace Λ]
  {u : Λ → ℝ × ℝ → X}

/-- **The receiving halves of a continuous family of maps** `u μ` of the plumbed spheres `Σ_{L μ}`,
for neck lengths `L μ > 2` depending continuously on the member, form a continuous family of maps
of the pair of pants. -/
theorem continuousOn_plumbedReceivingMap_family {L : Λ → ℝ}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z.2 ≠ 0 ∧ Complex.equivRealProdCLM.symm z.2 ≠ 1) ∧
        Complex.equivRealProdCLM.symm z.2 ≠ q.plumbingMap (L z.1) 1})
    (hLc : Continuous L) (hq : q ≠ inf) (hL : ∀ μ, 2 < L μ) :
    ContinuousOn (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) z.2)
      (univ ×ˢ thricePuncturedSphereReal) :=
  (hU.comp (continuousOn_fst.prodMk (continuousOn_realChart_radialClamp_receiving_family q hLc))
    fun z hz ↦ mapsTo_realChart_radialClamp_receiving hq (hL z.1) hz.2).congr
      fun _ _ ↦ plumbedReceivingMap_apply _ _ _ _

/-- **The loops of a continuous family of maps along the middle circles of the necks**,
`(μ, t) ↦ u μ (φ_q(L μ / 2, t))`, for neck lengths `L μ > 0` depending continuously on the member,
are continuous jointly in the member and the angle. -/
theorem continuous_apply_endChart_half_family {L : Λ → ℝ}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z.2 ≠ 0 ∧ Complex.equivRealProdCLM.symm z.2 ≠ 1) ∧
        Complex.equivRealProdCLM.symm z.2 ≠ q.plumbingMap (L z.1) 1})
    (hLc : Continuous L) (hq : q ≠ inf) (hL : ∀ μ, 0 < L μ) :
    Continuous fun w : Λ × ℝ ↦ u w.1 (endChart q (L w.1 / 2, w.2)) :=
  hU.comp_continuous (continuous_fst.prodMk ((contDiff_endChart q 0).continuous.comp
    (((hLc.comp continuous_fst).div_const 2).prodMk continuous_snd)))
    fun w ↦ endChart_mem_plumbedSphere hq (hL w.1) w.2

/-- **The neck loops of a continuous family of maps** of the plumbed spheres `Σ_{L μ}`, for neck
lengths `L μ > 0` depending continuously on the member, form a continuous family of loops. -/
theorem continuous_plumbedNeckLoop_family {L : Λ → ℝ}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z.2 ≠ 0 ∧ Complex.equivRealProdCLM.symm z.2 ≠ 1) ∧
        Complex.equivRealProdCLM.symm z.2 ≠ q.plumbingMap (L z.1) 1})
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L μ) 1})
    (hLc : Continuous L) (hq : q ≠ inf) (hL : ∀ μ, 0 < L μ) :
    Continuous fun w : Λ × I ↦ plumbedNeckLoop (hu w.1) hq (hL w.1) w.2 :=
  (continuous_apply_endChart_half_family hU hLc hq hL).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- Near a member `μ` the neck lengths stay below `L μ + 1`, so eventually along
`𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)` the height `s` of a point exceeds `L μ' / 2 + a` for its member `μ'`:
the points lie beyond the middle circles of the necks of all nearby members. -/
theorem eventually_half_add_le {L : Λ → ℝ} {μ : Λ} (hLc : ContinuousAt L μ) (a : ℝ) {t : ℝ} :
    ∀ᶠ z : Λ × ℝ × ℝ in 𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t), L z.1 / 2 + a ≤ z.2.1 := by
  filter_upwards [((eventually_ge_atTop ((L μ + 1) / 2 + a)).prod_inl (𝓝 t)).prod_inr (𝓝 μ),
    (hLc.eventually (gt_mem_nhds (lt_add_one (L μ)))).prod_inl
      (atTop ×ˢ 𝓝 t)] with z hz hzμ
  linarith

/-- **The receiving halves of a continuous family along the end `q`** converge to the neck loops,
locally uniformly in the member, for neck lengths `L μ > 0` depending continuously on the member:
beyond the middle circles their loops are the neck loops. -/
theorem tendsto_plumbedReceivingMap_endChart_self_family {L : Λ → ℝ}
    (hU : ContinuousOn (fun z : Λ × ℝ × ℝ ↦ u z.1 z.2) {z : Λ × ℝ × ℝ |
      (Complex.equivRealProdCLM.symm z.2 ≠ 0 ∧ Complex.equivRealProdCLM.symm z.2 ≠ 1) ∧
        Complex.equivRealProdCLM.symm z.2 ≠ q.plumbingMap (L z.1) 1})
    (hu : ∀ μ, ContinuousOn (u μ) {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap (L μ) 1})
    (hLc : Continuous L) (hq : q ≠ inf) (hL : ∀ μ, 0 < L μ) (μ : Λ) (t : I) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart q z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (plumbedNeckLoop (hu μ) hq (hL μ) t)) := by
  refine (((continuous_apply_endChart_half_family hU hLc hq hL).tendsto (μ, (t : ℝ))).comp
    (tendsto_fst.prodMk_nhds (tendsto_snd.comp tendsto_snd))).congr' ?_
  filter_upwards [eventually_half_add_le hLc.continuousAt 0] with z hz
  exact (plumbedReceivingMap_endChart_of_le (u := u z.1) (by linarith) z.2.2).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along another input end**, for neck lengths `L μ > 2`: if
the loops of the maps `u μ` along the input end `r ≠ q` converge to `a` along a filter `l` of
members, so do those of their receiving halves. -/
theorem tendsto_plumbedReceivingMap_endChart_of_ne_family {L : Λ → ℝ} (hq : q ≠ inf)
    (hL : ∀ μ, 2 < L μ) {r : Puncture} (hr : r ≠ inf) (hrq : r ≠ q) {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart r z.2)) (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart r z.2))
      (l ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 t)).prod_inr l] with z hz
  exact (plumbedReceivingMap_endChart_of_ne hq (hL z.1) hr hrq hz).symm

omit [TopologicalSpace Λ] in
/-- **The receiving halves of a family along the output end**, for neck lengths `L μ ≥ c` bounded
below: if the loops of the maps `u μ` along the output end converge to `a` along a filter `l` of
members, so do those of their receiving halves. -/
theorem tendsto_plumbedReceivingMap_endChart_inf_family {L : Λ → ℝ} {c : ℝ} (hL : ∀ μ, c ≤ L μ)
    {l : Filter Λ} {t : ℝ} {a : X}
    (h : Tendsto (fun z : Λ × ℝ × ℝ ↦ u z.1 (endChart inf z.2)) (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a)) :
    Tendsto (fun z : Λ × ℝ × ℝ ↦ plumbedReceivingMap q (L z.1) (u z.1) (endChart inf z.2))
      (l ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 a) := by
  refine h.congr' ?_
  filter_upwards [((eventually_le_atBot (min 0 (c / 2 - 1))).prod_inl (𝓝 t)).prod_inr l]
    with z hz
  exact (plumbedReceivingMap_endChart_inf
    (hz.trans (min_le_min_left _ (by linarith [hL z.1])))).symm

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

end SphericalCapClass

end TauCeti.Floer
