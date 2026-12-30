/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The cap class of a PSS plane

The Piunikhin–Salamon–Schwarz (PSS) maps count maps `u` of the complex plane, with an end at `∞`
read through the end lift `φ(z) = exp (2π ε z)` of the plane (`TauCeti.Floer.PSSPlane`), whose end
loops `ℓ_s(t) = u(φ(ε s + i t))` converge to a one-periodic orbit `x` as `s → +∞`. Such a plane is
a disc bounding `x`, so it determines a cap of `x`. The counts of the unit of the pair-of-pants
product and of the PSS maps are indexed by the class of the plane relative to a reference cap of
its orbit, which is the difference of this cap class and the reference cap class in the period
group `Γ` (as in `TauCeti.Geometry.Symplectic.Floer.Cap.Unit`). This file constructs the cap.

The end loops of a plane form a cylinder in the coordinates `(s, t)`
(`TauCeti.Floer.PSSPlane.endLoopMap`). As `s → -∞` the circles `φ(ε s + i t)` shrink to the pole
`0`, so for a map `u` continuous at the pole the end loops converge to the constant loop at
`u(0)`, jointly in `t` (`TauCeti.Floer.PSSPlane.tendsto_endLoopMap_atBot`); as `s → +∞` they
converge to the loop `γ` of the orbit by hypothesis. The cylinder therefore traces a free
homotopy of loops from the constant loop at `u(0)` to `γ`
(`TauCeti.Floer.PSSPlane.endLoopHomotopy`, an instance of `TauCeti.asymptoticLoopHomotopy`).
The constant loop has the trivial cap, the identity morphism of the fundamental groupoid of the
loop space, and transporting it along this homotopy
(`TauCeti.Floer.RawCap.transportAlong`) gives the **raw cap of the plane**
(`TauCeti.Floer.PSSPlane.rawCap`), with its class modulo spheres of zero area and zero first Chern
number (`TauCeti.Floer.PSSPlane.capClass`) and, for an orbit, its cap class with the orientation
of discs (`TauCeti.Floer.PSSPlane.orbitCapClass`), the generators of the capped Floer complex
(`TauCeti.Floer.CappedOrbit`).

The construction does not see the orientation of the plane: the end loops of the positive plane
run counterclockwise and those of the negative plane clockwise around the pole
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_eq_circleMap`), and in both cases the cap is the disc
swept by the loops converging to `x`. A constant plane at a point, with the constant loop at that
point, has the trivial cap (`TauCeti.Floer.PSSPlane.rawCap_const`).

The cap does not change along a continuous family of planes `u μ`, `μ ∈ [0, 1]`, whose end loops
converge to the same loop `γ` locally uniformly in `μ`, as along a path in a moduli space of
planes with fixed asymptotics (`TauCeti.Floer.PSSPlane.rawCap_eq_of_continuous`,
`TauCeti.Floer.PSSPlane.capClass_eq_of_continuous`,
`TauCeti.Floer.PSSPlane.orbitCapClass_eq_of_continuous`): the free homotopies of loops traced by
the planes form a continuous family (`TauCeti.continuous_asymptoticLoopHomotopy_family`), whose
starts are the constant loops at the images of the pole, and transport of the trivial cap along
such a family is constant (`TauCeti.Floer.RawCap.transportAlong_id_eq_of_continuous`). A sphere
bubbling off at the end of the planes would change the cap; the locally uniform convergence at the
end excludes it.

A plane asymptotic to an input of a seamed pair of pants glues into that input, as in the unit of
the pair-of-pants product, and leaves a seamed cylinder from the other input to the output: the
pair of pants capped by the disc of the plane
(`TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_left`,
`TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_right`). Its class is the class of the pair of
pants relative to a reference cap class `r` of that input plus the class `r -ᵥ u` in which the
plane is counted
(`TauCeti.Floer.PSSPlane.cylinderClass_cylinderGlue_pantsCapLeft_rawCap`,
`TauCeti.Floer.PSSPlane.cylinderClass_cylinderGlue_pantsCapRight_rawCap`).

## Main definitions

* `TauCeti.Floer.PSSPlane.heightChart`: the parametrisation `(s, t) ↦ φ(ε s + i t)` of the end by
  the height `s` and the angle `t`.
* `TauCeti.Floer.PSSPlane.endLoopMap`: the end loops of a map of the plane, as a map of the
  cylinder.
* `TauCeti.Floer.PSSPlane.endLoopHomotopy`: the free homotopy of loops traced by the end loops of
  a plane, from the constant loop at the image of the pole to the asymptotic loop.
* `TauCeti.Floer.PSSPlane.rawCap`, `TauCeti.Floer.PSSPlane.capClass`,
  `TauCeti.Floer.PSSPlane.orbitCapClass`: the raw cap of a plane, its cap class, and its cap class
  as a cap of a contractible orbit.

## Main results

* `TauCeti.Floer.PSSPlane.endLoopHomotopy_apply_of_apply`: the free homotopy of loops traced by the
  end loops of the image of a plane under a map.
* `TauCeti.Floer.PSSPlane.continuous_endLoopHomotopy_family`: the end loops of a continuous family
  of planes trace a continuous family of free homotopies of loops, whose asymptotic loops may move.
* `TauCeti.Floer.PSSPlane.exists_continuous_rawCap_family`: the caps of a continuous family of
  planes are the classes of a continuous family of paths of loops.
* `TauCeti.Floer.PSSPlane.rawCap_eq_of_continuous`,
  `TauCeti.Floer.PSSPlane.capClass_eq_of_continuous`,
  `TauCeti.Floer.PSSPlane.orbitCapClass_eq_of_continuous`: the cap of a plane is constant along a
  continuous family of planes with a fixed asymptotic loop.
* `TauCeti.Floer.PSSPlane.exists_isSmoothBasedCap`: the asymptotic loop of a plane has a smooth
  based cap, if the end loops converge to a smooth loop through a chart.
* `TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_left`,
  `TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_right`: a plane glued into an input of a seamed
  pair of pants gives a seamed cylinder.
* `TauCeti.Floer.PSSPlane.cylinderClass_cylinderGlue_pantsCapLeft_rawCap`,
  `TauCeti.Floer.PSSPlane.cylinderClass_cylinderGlue_pantsCapRight_rawCap`: the classes of the
  pair of pants and of the plane add.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  planes of the PSS maps and their classes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 12.1,
  on the PSS isomorphism and capped orbits.
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology TauCeti.Complex
open scoped Topology.Homotopy

namespace TauCeti.Floer.PSSPlane

/-! ### The end of a plane by height and angle -/

/-- The **height chart** of the end of a PSS plane: the parametrisation `(r, t) ↦ φ(ε r + i t)` of
the end by the height `r` and the angle `t`, in real coordinates, for the end lift `φ` and the sign
`ε` of the plane. For both planes `r → ∞` along the end. -/
def heightChart (p : PSSPlane) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2)

theorem heightChart_apply (p : PSSPlane) (ζ : ℝ × ℝ) :
    p.heightChart ζ = realChart p.cylindricalEndLift (p.endSign * ζ.1, ζ.2) :=
  (rfl)

/-- The height chart at the height `ε s` is the end lift at the longitudinal coordinate `s`. -/
@[simp]
theorem heightChart_endSign_mul (p : PSSPlane) (s t : ℝ) :
    p.heightChart (p.endSign * s, t) = realChart p.cylindricalEndLift (s, t) := by
  rw [heightChart_apply, ← mul_assoc, endSign_mul_endSign, one_mul]

/-- The height chart is smooth. -/
theorem contDiff_heightChart (p : PSSPlane) {n : WithTop ℕ∞} : ContDiff ℝ n p.heightChart :=
  (contDiff_realChart p.contDiff_cylindricalEndLift).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

/-- The point at height `r` has the norm `exp (2π r)`. -/
theorem norm_symm_heightChart (p : PSSPlane) (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (p.heightChart ζ)‖ = Real.exp (2 * Real.pi * ζ.1) := by
  rw [heightChart_apply, norm_symm_realChart_cylindricalEndLift, ← mul_assoc p.endSign,
    endSign_mul_endSign, one_mul]

section Raw

variable {X : Type*} [TopologicalSpace X] {y : X} {u : ℝ × ℝ → X} {γ : Path y y}

omit [TopologicalSpace X] in
/-- The **end loops of a map of the plane**: the map `(s, t) ↦ u(φ(ε s + i t))` of the cylinder
read through the end lift `φ` of the plane, in the real coordinates `ℝ × ℝ` of `ℂ`. Its loop at
height `s` is the loop `t ↦ u(φ(ε s + i t))` along the circle of radius `exp (2π s)`. This is
the composite of `u` with the height chart `TauCeti.Floer.PSSPlane.heightChart` of the plane. -/
def endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) : ℝ × ℝ → X :=
  u ∘ p.heightChart

omit [TopologicalSpace X] in
/-- The end loops of a map of the plane are its composite with the height chart. -/
theorem endLoopMap_eq_comp_heightChart (p : PSSPlane) (u : ℝ × ℝ → X) :
    p.endLoopMap u = u ∘ p.heightChart :=
  (rfl)

omit [TopologicalSpace X] in
@[simp]
theorem endLoopMap_apply (p : PSSPlane) (u : ℝ × ℝ → X) (z : ℝ × ℝ) :
    p.endLoopMap u z =
      u (Complex.equivRealProdCLM (p.cylindricalEndLift (↑(p.endSign * z.1) + ↑z.2 * Complex.I))) :=
  congrArg u (realChart_mk _ _ _)

omit [TopologicalSpace X] in
/-- The end loops of a constant map of the plane are constant. -/
@[simp]
theorem endLoopMap_const (p : PSSPlane) (y : X) : p.endLoopMap (fun _ ↦ y) = fun _ ↦ y :=
  (rfl)

/-- The end loops of a continuous family of maps of the plane are continuous jointly in the
member, the height and the angle. -/
theorem continuous_endLoopMap_family (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} (hu : Continuous fun q : Λ × ℝ × ℝ ↦ u q.1 q.2) :
    Continuous fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2 :=
  hu.comp (continuous_fst.prodMk
    ((p.contDiff_heightChart (n := 0)).continuous.comp continuous_snd))

/-- The end loops of a continuous map of the plane are continuous jointly in the height and the
angle. -/
theorem continuous_endLoopMap (p : PSSPlane) (hu : Continuous u) :
    Continuous (p.endLoopMap u) :=
  (p.continuous_endLoopMap_family (u := fun _ : Unit ↦ u) (hu.comp continuous_snd)).comp
    (Continuous.prodMk_right ())

omit [TopologicalSpace X] in
/-- The end loops of a map of the plane have period one in the angle, so they are loops on
`[0, 1]`. -/
theorem periodic_endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) (s : ℝ) :
    Function.Periodic (fun t ↦ p.endLoopMap u (s, t)) 1 :=
  p.periodic_comp_realChart_cylindricalEndLift u (p.endSign * s)

/-- As the height `s` tends to `-∞`, the points `φ(ε s + i t)` of the end lift shrink to the pole
`0`, jointly with the angular coordinate. -/
private theorem tendsto_heightChart_atBot (p : PSSPlane) (l : Filter ℝ) :
    Tendsto p.heightChart (atBot ×ˢ l) (𝓝 0) := by
  -- The norm of the point of the end lift is `exp (2π s)`, which tends to `0`.
  have hnorm : Tendsto (fun z ↦ Complex.equivRealProdCLM.symm (p.heightChart z))
      (atBot ×ˢ l) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_symm_heightChart]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atBot (by positivity)).comp tendsto_fst)
  have h := (Complex.equivRealProdCLM.continuous.tendsto 0).comp hnorm
  rw [map_zero] at h
  exact h.congr fun z ↦ Complex.equivRealProdCLM.apply_symm_apply _

/-- **The end loops of a plane shrink to the image of the pole.** As the height `s` tends to
`-∞`, the circles `φ(ε s + i t)` of the end lift shrink to `0`, so for a map `u` continuous at
`0` the end loops converge to `u(0)`, jointly with the angular coordinate. -/
theorem tendsto_endLoopMap_atBot (p : PSSPlane) (hu : ContinuousAt u 0) (l : Filter ℝ) :
    Tendsto (p.endLoopMap u) (atBot ×ˢ l) (𝓝 (u 0)) :=
  hu.tendsto.comp (p.tendsto_heightChart_atBot l)

/-- **The free homotopy of loops traced by the end loops of a plane.** Let `u` be a continuous map
of the plane, in the real coordinates `ℝ × ℝ` of `ℂ`, whose end loops `t ↦ u(φ(ε s + i t))`
converge to the loop `γ` as `s → +∞`, jointly with the angular coordinate. Then the end loops,
reparametrized as in `TauCeti.asymptoticLoopHomotopy`, form a homotopy of loops from the constant
loop at `u(0)`, the image of the pole, to `γ`. -/
def endLoopHomotopy (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    ContinuousMap.HomotopyWith (Path.refl (u 0)).toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1 :=
  asymptoticLoopHomotopy (p.continuous_endLoopMap hu)
    (fun s ↦ by simpa using (p.periodic_endLoopMap u s 0).symm)
    (fun t ↦ (Path.refl_apply (u 0) t).symm ▸ p.tendsto_endLoopMap_atBot hu.continuousAt _) hγ

/-- At a time `r ∈ (0, 1)`, the loop of `TauCeti.Floer.PSSPlane.endLoopHomotopy` is the end loop
of the plane at the height `log (r / (1 - r))`. -/
theorem endLoopHomotopy_apply_of_mem_Ioo (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1)
    (t : unitInterval) :
    p.endLoopHomotopy hu hγ (r, t) = u (Complex.equivRealProdCLM (p.cylindricalEndLift
      (↑(p.endSign * Real.log (r / (1 - r))) + ↑(t : ℝ) * Complex.I))) :=
  (asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t).trans (p.endLoopMap_apply u _)

/-- **The free homotopy traced by an image.** Let the map `u` of the plane be `v ∘ u'` for a map
`u'` of the plane into `Z`, and let the loop `γ` be the image under `v` of the loop `γ'` to which
the end loops of `u'` converge. Then the free homotopy of loops traced by the end loops of `u` is
the image under `v` of the one traced by the end loops of `u'`. -/
theorem endLoopHomotopy_apply_of_apply (p : PSSPlane) {Z : Type*} [TopologicalSpace Z] (v : Z → X)
    {u' : ℝ × ℝ → Z} {y' : Z} {γ' : Path y' y'} (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu' : Continuous u')
    (hγ' : ∀ t : unitInterval, Tendsto (p.endLoopMap u') (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (h : ∀ z, u z = v (u' z)) (hγγ' : ∀ t, γ t = v (γ' t)) (q : unitInterval × unitInterval) :
    p.endLoopHomotopy hu hγ q = v (p.endLoopHomotopy hu' hγ' q) :=
  asymptoticLoopHomotopy_apply_of_apply v _ _ _ _ _ _ _ _ (fun _ ↦ h _) (fun _ ↦ h 0) hγγ' q

/-- **The raw cap of a plane.** For a continuous map `u` of the plane whose end loops converge to
the loop `γ`, the cap of `γ` swept by the end loops: the trivial cap of the constant loop at the
image `u(0)` of the pole, transported along the free homotopy of loops
`TauCeti.Floer.PSSPlane.endLoopHomotopy` from that constant loop to `γ`. -/
def rawCap (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) : RawCap γ :=
  RawCap.transportAlong (p.endLoopHomotopy hu hγ) (𝟙 _)

theorem rawCap_def (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    p.rawCap hu hγ = RawCap.transportAlong (p.endLoopHomotopy hu hγ) (𝟙 _) :=
  (rfl)

/-- **A constant plane has the trivial cap.** The constant map of the plane at `y`, whose end
loops are the constant loop at `y`, has the trivial raw cap of the constant loop. -/
theorem rawCap_const (p : PSSPlane) :
    p.rawCap (u := fun _ ↦ y) (γ := Path.refl y) continuous_const
      (fun _ ↦ by simpa using tendsto_const_nhds) = 𝟙 _ := by
  rw [rawCap_def, endLoopHomotopy, asymptoticLoopHomotopy_eq_refl _ _ _ _ fun _ _ ↦ by simp]
  exact RawCap.transportAlong_refl _

/-- **The end loops of a continuous family of planes shrink to the images of the pole**, locally
uniformly in the member: for maps `u μ` of the plane, continuous jointly in the member and the
point at `(μ, 0)`, the end loops of `u ν` converge to `u μ (0)` as `ν → μ` and the height tends to
`-∞`. -/
theorem tendsto_endLoopMap_atBot_of_continuous (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} {μ : Λ} (hu : ContinuousAt (fun q : Λ × ℝ × ℝ ↦ u q.1 q.2) (μ, 0))
    (l : Filter ℝ) :
    Tendsto (fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2) (𝓝 μ ×ˢ (atBot ×ˢ l))
      (𝓝 (u μ 0)) :=
  hu.tendsto.comp (tendsto_fst.prodMk_nhds ((p.tendsto_heightChart_atBot l).comp tendsto_snd))

/-- **The end loops of a continuous family of planes trace a continuous family of free homotopies
of loops.** For maps `u μ` of the plane, continuous jointly in the member and the point, whose end
loops converge to loops `γ μ`, a continuous family, locally uniformly in the member, the free
homotopies of loops `TauCeti.Floer.PSSPlane.endLoopHomotopy` from the constant loops at the images
of the pole to the loops `γ μ` are continuous jointly in the member and their two variables. The
asymptotic loops may move with the member, as for the inserted planes of a family of maps of the
pair of pants capped by a plane, which are asymptotic to the moving neck loop. -/
theorem continuous_endLoopHomotopy_family (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} (hU : Continuous fun q : Λ × ℝ × ℝ ↦ u q.1 q.2)
    (hu : ∀ μ, Continuous (u μ)) {y : Λ → X} {γ : ∀ μ, Path (y μ) (y μ)}
    (hγc : Continuous fun w : Λ × unitInterval ↦ γ w.1 w.2)
    (hγ : ∀ μ (t : unitInterval), Tendsto (p.endLoopMap (u μ)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ μ t)))
    (Hγ : ∀ μ (t : unitInterval), Tendsto (fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ μ t))) :
    Continuous fun q : Λ × unitInterval × unitInterval ↦
      p.endLoopHomotopy (hu q.1) (hγ q.1) q.2 := by
  simp only [endLoopHomotopy]
  exact continuous_asymptoticLoopHomotopy_family (γ₀ := fun μ ↦ Path.refl (u μ 0)) (γ₁ := γ)
    (fun μ ↦ p.continuous_endLoopMap (hu μ))
    (fun μ s ↦ by simpa using (p.periodic_endLoopMap (u μ) s 0).symm)
    (fun μ t ↦ by simpa using p.tendsto_endLoopMap_atBot (hu μ).continuousAt _) hγ
    (p.continuous_endLoopMap_family hU)
    ((hU.comp (continuous_fst.prodMk (continuous_const : Continuous fun _ ↦ (0 : ℝ × ℝ)))).congr
      fun q ↦ (Path.refl_apply _ q.2).symm) hγc
    (fun μ t ↦ by simpa using p.tendsto_endLoopMap_atBot_of_continuous hU.continuousAt _) Hγ

/-- **The caps of a continuous family of planes are the classes of a continuous family of paths of
loops.** For maps `u μ` of the plane as in
`TauCeti.Floer.PSSPlane.continuous_endLoopHomotopy_family`, whose end loops converge to the loops
`γ μ`, there are paths `e μ` from `γ μ` to the constant loops, continuous jointly in the member and
their two variables, whose classes are the raw caps of the `u μ`. -/
theorem exists_continuous_rawCap_family (p : PSSPlane) {Λ : Type*} [TopologicalSpace Λ]
    {u : Λ → ℝ × ℝ → X} (hU : Continuous fun q : Λ × ℝ × ℝ ↦ u q.1 q.2)
    (hu : ∀ μ, Continuous (u μ)) {y : Λ → X} {γ : ∀ μ, Path (y μ) (y μ)}
    (hγc : Continuous fun w : Λ × unitInterval ↦ γ w.1 w.2)
    (hγ : ∀ μ (t : unitInterval), Tendsto (p.endLoopMap (u μ)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ μ t)))
    (Hγ : ∀ μ (t : unitInterval), Tendsto (fun q : Λ × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ μ t))) :
    ∃ e : ∀ μ, Path (γ μ) (Path.refl (y μ)),
      (Continuous fun x : Λ × unitInterval × unitInterval ↦ e x.1 x.2.1 x.2.2) ∧
      ∀ μ, p.rawCap (hu μ) (hγ μ) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (e μ)) := by
  -- Each cap is the trivial cap at the image of the pole transported along the end loops.
  obtain ⟨e, he, hE⟩ := RawCap.exists_continuous_transportAlong_fromPath_mk
    (fun μ ↦ Path.refl (Path.refl (u μ 0)))
    ((hU.comp (continuous_fst.prodMk (continuous_const : Continuous fun _ ↦ (0 : ℝ × ℝ)))).congr
      fun _ ↦ by simp)
    (fun μ ↦ p.endLoopHomotopy (hu μ) (hγ μ)) (p.continuous_endLoopHomotopy_family hU hu hγc hγ Hγ)
  refine ⟨e, he.comp (f := fun x : Λ × unitInterval × unitInterval ↦ ((x.1, x.2.1), x.2.2))
    (by fun_prop), fun μ ↦ ?_⟩
  rw [rawCap_def]
  exact hE μ

/-- **The cap of a plane is constant along a continuous family of planes** with a fixed
asymptotic loop. Let `u μ`, for `μ ∈ [0, 1]`, be maps of the plane, continuous jointly in `μ` and
the point, whose end loops converge to the loop `γ`, jointly with the angular coordinate and
locally uniformly in `μ`. Then `u 0` and `u 1` have the same raw cap. This is the invariance of
the cap of a plane along a path in a moduli space of planes with fixed asymptotics, whose planes
are counted by their cap. -/
theorem rawCap_eq_of_continuous (p : PSSPlane) {u : unitInterval → ℝ × ℝ → X}
    (hu : Continuous fun q : unitInterval × ℝ × ℝ ↦ u q.1 q.2)
    (hγu : ∀ μ (t : unitInterval), Tendsto (fun q : unitInterval × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : Continuous (u 0)) (hγ₀ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (u 0)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : Continuous (u 1)) (hγ₁ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (u 1)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    p.rawCap hu₀ hγ₀ = p.rawCap hu₁ hγ₁ := by
  have hum (μ : unitInterval) : Continuous (u μ) :=
    hu.comp ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ μ).prodMk continuous_id)
  have hγm (μ : unitInterval) (t : unitInterval) :
      Tendsto (p.endLoopMap (u μ)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)) :=
    (hγu μ t).comp (tendsto_const_nhds.prodMk tendsto_id)
  rw [rawCap_def, rawCap_def]
  exact RawCap.transportAlong_id_eq_of_continuous (c := fun μ ↦ u μ 0)
    (fun μ ↦ p.endLoopHomotopy (hum μ) (hγm μ))
    (p.continuous_endLoopHomotopy_family hu hum (γ := fun _ ↦ γ)
      (γ.continuous.comp continuous_snd) hγm hγu)

end Raw

section Smooth

open scoped _root_.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {u : ℝ × ℝ → M}

/-- The end loops of a `C^n` map of the plane into a manifold are `C^n` jointly in the height and
the angle. -/
theorem contMDiff_endLoopMap (p : PSSPlane) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (p.endLoopMap u) :=
  hu.comp ((contDiff_realChart p.contDiff_cylindricalEndLift).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).contMDiff

/-- **A plane converging along its end caps its asymptotic loop smoothly.** If the end loops of a
continuous plane `u` converge to `γ`, and converge pointwise through a chart `Φ` to a smooth
periodic `ξ`, then `γ = Φ⁻¹ ∘ ξ` is smooth, and it is null-homotopic since `u` caps it, so `γ` has a
smooth based cap. -/
theorem exists_isSmoothBasedCap [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {y : M} {γ : Path y y}
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V} (p : PSSPlane)
    (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Function.Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ t, ∀ᶠ s in atTop, p.endLoopMap u (s, t) ∈ Φ.source)
    (hconv : ∀ t, Tendsto (fun s ↦ Φ (p.endLoopMap u (s, t))) atTop (𝓝 (ξ t))) :
    ∃ w, IsSmoothBasedCap I γ w := by
  refine exists_isSmoothBasedCap_iff.2 ⟨RawCap.nonempty_iff.1 ⟨p.rawCap hu hγ⟩,
    fun t ↦ Φ.symm (ξ t), Φ.symm.contMDiffOn.comp_contMDiff hξ.contMDiff hξΦ,
    fun t ↦ by simp only [hξp t], fun t ↦ ?_⟩
  -- Along the end, `u` is `Φ⁻¹` of `Φ ∘ u`, which tends to `ξ`.
  refine tendsto_nhds_unique (((Φ.symm.contMDiffOn.continuousOn.continuousAt
    (Φ.open_target.mem_nhds (hξΦ t))).tendsto.comp (hconv t)).congr' ?_)
    ((hγ t).comp (tendsto_id.prodMk tendsto_const_nhds))
  filter_upwards [hsrc t] with s hs
  exact Φ.left_inv hs

end Smooth

section Spherical

variable {X : Type} [TopologicalSpace X] {y : X} {u : ℝ × ℝ → X} {γ : Path y y}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

/-- **The cap class of a plane**: the class of its raw cap `TauCeti.Floer.PSSPlane.rawCap` modulo
spheres of zero area `ω` and zero first Chern number `c`. -/
def capClass (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) : SphericalCapClass ω c γ :=
  SphericalCapClass.mk ω c (p.rawCap hu hγ)

theorem capClass_def (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    p.capClass ω c hu hγ = SphericalCapClass.mk ω c (p.rawCap hu hγ) :=
  (rfl)

/-- The cap class of a plane is the class of the trivial cap of the constant loop at the image of
the pole, transported along the end loops of the plane. -/
theorem capClass_eq_transportAlong (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    p.capClass ω c hu hγ =
      SphericalCapClass.transportAlong (p.endLoopHomotopy hu hγ)
        (SphericalCapClass.mk ω c (𝟙 _)) := by
  rw [SphericalCapClass.transportAlong_mk, capClass_def, rawCap_def]

/-- **The cap class of a plane is constant along a continuous family of planes** with a fixed
asymptotic loop, as in `TauCeti.Floer.PSSPlane.rawCap_eq_of_continuous`. -/
theorem capClass_eq_of_continuous (p : PSSPlane) {u : unitInterval → ℝ × ℝ → X}
    (hu : Continuous fun q : unitInterval × ℝ × ℝ ↦ u q.1 q.2)
    (hγu : ∀ μ (t : unitInterval), Tendsto (fun q : unitInterval × ℝ × ℝ ↦ p.endLoopMap (u q.1) q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : Continuous (u 0)) (hγ₀ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (u 0)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu₁ : Continuous (u 1)) (hγ₁ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (u 1)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    p.capClass ω c hu₀ hγ₀ = p.capClass ω c hu₁ hγ₁ := by
  rw [capClass_def, capClass_def, p.rawCap_eq_of_continuous hu hγu hu₀ hγ₀ hu₁ hγ₁]

end Spherical

section Orbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {V : ℝ → (x : M) → TangentSpace I x} {x : contractiblePeriodicSolutions V 1} {v : ℝ × ℝ → M}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

/-- **The cap class of a plane asymptotic to an orbit.** For a continuous map `v` of the plane
into a manifold whose end loops `t ↦ v(φ(ε s + i t))` converge to a contractible one-periodic
orbit `x` as `s → +∞`, jointly with the angular coordinate, the cap class of the plane
(`TauCeti.Floer.PSSPlane.capClass`) as a cap class of the orbit, with the orientation of discs of
`TauCeti.Floer.OrbitCapClass`. -/
def orbitCapClass (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.val t))) : OrbitCapClass ω c x :=
  OrbitCapClass.toSphericalCapClass.symm
    (p.capClass ω c hv (γ := orbitLoop x) fun t ↦ by simpa using hx t)

@[simp]
theorem toSphericalCapClass_orbitCapClass (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.val t))) :
    OrbitCapClass.toSphericalCapClass (p.orbitCapClass ω c hv hx) =
      p.capClass ω c hv (γ := orbitLoop x) (fun t ↦ by simpa using hx t) :=
  Equiv.apply_symm_apply _ _

/-- **The cap class of a plane asymptotic to an orbit is constant along a continuous family of
planes** asymptotic to that orbit, as in `TauCeti.Floer.PSSPlane.rawCap_eq_of_continuous`. -/
theorem orbitCapClass_eq_of_continuous (p : PSSPlane) {v : unitInterval → ℝ × ℝ → M}
    (hv : Continuous fun q : unitInterval × ℝ × ℝ ↦ v q.1 q.2)
    (hxv : ∀ μ (t : unitInterval), Tendsto (fun q : unitInterval × ℝ × ℝ ↦ p.endLoopMap (v q.1) q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (x.val t)))
    (hv₀ : Continuous (v 0)) (hx₀ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (v 0)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t)))
    (hv₁ : Continuous (v 1)) (hx₁ : ∀ t : unitInterval,
      Tendsto (p.endLoopMap (v 1)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.val t))) :
    p.orbitCapClass ω c hv₀ hx₀ = p.orbitCapClass ω c hv₁ hx₁ := by
  rw [← OrbitCapClass.toSphericalCapClass.injective.eq_iff, toSphericalCapClass_orbitCapClass,
    toSphericalCapClass_orbitCapClass]
  exact p.capClass_eq_of_continuous ω c hv (fun μ t ↦ by simpa using hxv μ t) _ _ _ _

end Orbit

/-! ### Planes glued into an input of a pair of pants -/

section PantsGlue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X₀ X₁ X₂ : ℝ → (x : M) → TangentSpace I x} {x₀ : contractiblePeriodicSolutions X₀ 1}
  {x₁ : contractiblePeriodicSolutions X₁ 1} {x₂ : contractiblePeriodicSolutions X₂ 1}
  {v : ℝ × ℝ → M}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)
  (p₁ : Path (x₁.val 0) (x₀.val 0)) (p₂ : Path (x₂.val 0) (x₀.val 0))
  (P : (⟨orbitLoop x₀⟩ : FundamentalGroupoid (Ω M (x₀.val 0))) ⟶
    ⟨(p₁.conjLoop (orbitLoop x₁)).trans (p₂.conjLoop (orbitLoop x₂))⟩)

/-- **A plane glued into the first input of a seamed pair of pants** gives a seamed cylinder from
the second input to the output: gluing the cap class of a plane `v` asymptotic to `x₁` and a cap
class of `x₂` along `P` is gluing the cap class of `x₂` along the cylinder with seam `p₂` left by
capping the first input of `P` with the disc of the plane, its raw cap transported along `p₁`. -/
theorem pantsGlue_orbitCapClass_left (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x₁.val t))) :
    OrbitCapClass.pantsGlue p₁ p₂ P (p.orbitCapClass ω c hv hx) =
      OrbitCapClass.cylinderGlue p₂ (RawCap.pantsCapLeft P
        (RawCap.transport p₁ (p.rawCap hv (γ := orbitLoop x₁) fun t ↦ by simpa using hx t))) :=
  OrbitCapClass.pantsGlue_eq_cylinderGlue_left p₁ p₂ P
    (by rw [toSphericalCapClass_orbitCapClass, capClass_def])

/-- **A plane glued into the second input of a seamed pair of pants** gives a seamed cylinder from
the first input to the output: gluing a cap class of `x₁` and the cap class of a plane `v`
asymptotic to `x₂` along `P` is gluing the cap class of `x₁` along the cylinder with seam `p₁` left
by capping the second input of `P` with the disc of the plane, its raw cap transported along
`p₂`. -/
theorem pantsGlue_orbitCapClass_right (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x₂.val t))) :
    (OrbitCapClass.pantsGlue p₁ p₂ P · (p.orbitCapClass ω c hv hx)) =
      OrbitCapClass.cylinderGlue p₁ (RawCap.pantsCapRight P
        (RawCap.transport p₂ (p.rawCap hv (γ := orbitLoop x₂) fun t ↦ by simpa using hx t))) :=
  OrbitCapClass.pantsGlue_eq_cylinderGlue_right p₁ p₂ P
    (by rw [toSphericalCapClass_orbitCapClass, capClass_def])

variable [PathConnectedSpace M]

/-- **Classes add when a plane is glued into the first input.** A plane `v` asymptotic to `x₁` is
counted in the class `r₁ -ᵥ u` relative to a reference cap class `r₁`, where `u` is its cap
class. The class of the seamed cylinder of `TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_left`,
relative to caps `q₂` of `x₂` and `q₀` of `x₀`, is the class of `P` relative to `r₁`, `q₂`, `q₀`
plus the class of the plane. -/
theorem cylinderClass_cylinderGlue_pantsCapLeft_rawCap (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x₁.val t)))
    (r₁ : OrbitCapClass ω c x₁) (q₂ : OrbitCapClass ω c x₂) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.cylinderGlue p₂ (RawCap.pantsCapLeft P
        (RawCap.transport p₁ (p.rawCap hv (γ := orbitLoop x₁) fun t ↦ by simpa using hx t))))
        q₂ q₀ =
      productClass (OrbitCapClass.pantsGlue p₁ p₂ P) r₁ q₂ q₀ + (r₁ -ᵥ p.orbitCapClass ω c hv hx) :=
  OrbitCapClass.cylinderClass_cylinderGlue_pantsCapLeft p₁ p₂ P
    (by rw [toSphericalCapClass_orbitCapClass, capClass_def]) r₁ q₂ q₀

/-- **Classes add when a plane is glued into the second input.** A plane `v` asymptotic to `x₂` is
counted in the class `r₂ -ᵥ u` relative to a reference cap class `r₂`, where `u` is its cap
class. The class of the seamed cylinder of `TauCeti.Floer.PSSPlane.pantsGlue_orbitCapClass_right`,
relative to caps `q₁` of `x₁` and `q₀` of `x₀`, is the class of `P` relative to `q₁`, `r₂`, `q₀`
plus the class of the plane. -/
theorem cylinderClass_cylinderGlue_pantsCapRight_rawCap (p : PSSPlane) (hv : Continuous v)
    (hx : ∀ t : unitInterval, Tendsto (p.endLoopMap v) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x₂.val t)))
    (r₂ : OrbitCapClass ω c x₂) (q₁ : OrbitCapClass ω c x₁) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.cylinderGlue p₁ (RawCap.pantsCapRight P
        (RawCap.transport p₂ (p.rawCap hv (γ := orbitLoop x₂) fun t ↦ by simpa using hx t))))
        q₁ q₀ =
      productClass (OrbitCapClass.pantsGlue p₁ p₂ P) q₁ r₂ q₀ + (r₂ -ᵥ p.orbitCapClass ω c hv hx) :=
  OrbitCapClass.cylinderClass_cylinderGlue_pantsCapRight p₁ p₂ P
    (by rw [toSphericalCapClass_orbitCapClass, capClass_def]) r₂ q₁ q₀

end PantsGlue

end TauCeti.Floer.PSSPlane
