/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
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

## Main definitions

* `TauCeti.Floer.PSSPlane.endLoopMap`: the end loops of a map of the plane, as a map of the
  cylinder.
* `TauCeti.Floer.PSSPlane.endLoopHomotopy`: the free homotopy of loops traced by the end loops of
  a plane, from the constant loop at the image of the pole to the asymptotic loop.
* `TauCeti.Floer.PSSPlane.rawCap`, `TauCeti.Floer.PSSPlane.capClass`,
  `TauCeti.Floer.PSSPlane.orbitCapClass`: the raw cap of a plane, its cap class, and its cap class
  as a cap of a contractible orbit.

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

section Raw

variable {X : Type*} [TopologicalSpace X] {y : X} {u : ℝ × ℝ → X} {γ : Path y y}

omit [TopologicalSpace X] in
/-- The **end loops of a map of the plane**: the map `(s, t) ↦ u(φ(ε s + i t))` of the cylinder
read through the end lift `φ` of the plane, in the real coordinates `ℝ × ℝ` of `ℂ`. Its loop at
height `s` is the loop `t ↦ u(φ(ε s + i t))` along the circle of radius `exp (2π s)`. These are
the end coordinates `u ∘ realChart φ` of the plane, with the height scaled by the sign `ε`. -/
def endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  (u ∘ realChart p.cylindricalEndLift) (p.endSign * z.1, z.2)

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

/-- The end loops of a continuous map of the plane are continuous jointly in the height and the
angle. -/
theorem continuous_endLoopMap (p : PSSPlane) (hu : Continuous u) :
    Continuous (p.endLoopMap u) :=
  hu.comp ((contDiff_realChart (p.contDiff_cylindricalEndLift (n := 0))).continuous.comp
    (by fun_prop))

omit [TopologicalSpace X] in
/-- The end loops of a map of the plane have period one in the angle, so they are loops on
`[0, 1]`. -/
theorem periodic_endLoopMap (p : PSSPlane) (u : ℝ × ℝ → X) (s : ℝ) :
    Function.Periodic (fun t ↦ p.endLoopMap u (s, t)) 1 :=
  p.periodic_comp_realChart_cylindricalEndLift u (p.endSign * s)

/-- **The end loops of a plane shrink to the image of the pole.** As the height `s` tends to
`-∞`, the circles `φ(ε s + i t)` of the end lift shrink to `0`, so for a map `u` continuous at
`0` the end loops converge to `u(0)`, jointly with the angular coordinate. -/
theorem tendsto_endLoopMap_atBot (p : PSSPlane) (hu : ContinuousAt u 0) (l : Filter ℝ) :
    Tendsto (p.endLoopMap u) (atBot ×ˢ l) (𝓝 (u 0)) := by
  -- The norm of the point of the end lift is `exp (2π s)`, which tends to `0`.
  have hnorm : Tendsto (fun z : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm
      (realChart p.cylindricalEndLift (p.endSign * z.1, z.2))) (atBot ×ˢ l) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hexp : Tendsto (fun z : ℝ × ℝ ↦ Real.exp (2 * Real.pi * z.1)) (atBot ×ˢ l) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atBot (by positivity)).comp tendsto_fst)
    refine hexp.congr fun z ↦ ?_
    rw [norm_symm_realChart_cylindricalEndLift, ← mul_assoc p.endSign, endSign_mul_endSign,
      one_mul]
  have h0 : Complex.equivRealProdCLM (0 : ℂ) = 0 := map_zero _
  exact hu.tendsto.comp (((h0 ▸ Complex.equivRealProdCLM.continuous.tendsto 0).comp hnorm).congr
    fun z ↦ Complex.equivRealProdCLM.apply_symm_apply _)

/-- **The free homotopy of loops traced by the end loops of a plane.** Let `u` be a continuous map
of the plane, in the real coordinates `ℝ × ℝ` of `ℂ`, whose end loops `t ↦ u(φ(ε s + i t))`
converge to the loop `γ` as `s → +∞`, jointly with the angular coordinate. Then the end loops,
reparametrized as in `TauCeti.asymptoticLoopHomotopy`, form a homotopy of loops from the constant
loop at `u(0)`, the image of the pole, to `γ`. -/
def endLoopHomotopy (p : PSSPlane) (hu : Continuous u)
    (hγ : ∀ t : unitInterval, Tendsto (p.endLoopMap u) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t))) :
    ContinuousMap.HomotopyWith ((Path.refl (u 0) : Path (u 0) (u 0)) : C(unitInterval, X)) γ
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

end Raw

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

end Orbit

end TauCeti.Floer.PSSPlane
