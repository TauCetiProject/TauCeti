/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Topology.Homotopy.CylinderLoops

/-!
# Cap classes of planes and cylinders with convergent ends

The counts of capped Hamiltonian Floer theory are indexed by classes: a PSS plane asymptotic to an
orbit `x` is counted in the class `r - u` relative to a reference cap `r` of `x`, where `u` is the
cap class of the plane itself (`TauCeti.Geometry.Symplectic.Floer.Cap.Unit`), and a cylinder from
an input orbit `x₁` to an output orbit `x₀` in the class `q₀ - u q₁` of the cap of `x₀` glued from
a cap `q₁` of `x₁` along it (`TauCeti.Floer.cylinderClass`). The cap-class API takes the plane or
the cylinder as a free homotopy of loops (`TauCeti.Floer.SphericalCapClass.transportAlong`). This
file produces that free homotopy, and so the cap class or the class, from an actual map whose
loops converge at its ends, which is the form in which Floer solutions are given: as maps of the
plane or of `ℝ × ℝ`, `1`-periodic in the angular coordinate, whose loops converge to periodic
orbits.

* **Discs.** A free homotopy of loops `F` from the constant loop at a point `y` to a loop `γ`
  sweeps out a disc bounding `γ` with centre `y`. Its cap class
  `TauCeti.Floer.SphericalCapClass.ofDisc F` is the trivial cap class of the constant loop lifted
  along `F`. When the base point of every loop of `F` is the base point `x` of `γ`, so that `F` is
  a path of based loops, it is the class of the raw cap given by that path
  (`TauCeti.Floer.SphericalCapClass.ofDisc_of_forall_eq`).
* **PSS planes.** Let `v` be a continuous map of the plane `ℝ × ℝ ≅ ℂ`, read on the cylindrical
  end of a PSS plane `p` through the end lift `TauCeti.Floer.PSSPlane.cylindricalEndLift`: its loop
  at height `s` is `t ↦ v(φ(εs + it))`, `t ∈ [0, 1]`, with `ε` the sign of the end
  (`TauCeti.Floer.PSSPlane.endLoops`). As `s → -∞` these loops shrink to the constant loop at the
  pole `v 0` (`TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`). If they converge to a loop `γ` as
  `s → ∞`, as the loops of a finite-energy PSS plane converge to its asymptotic orbit, they sweep
  out a disc bounding `γ`, whose cap class is the cap class of the plane
  (`TauCeti.Floer.PSSPlane.capClass`, and `TauCeti.Floer.PSSPlane.orbitCapClass` for an orbit).
  A constant plane has the trivial cap class (`TauCeti.Floer.PSSPlane.capClass_const`).
* **Cylinders.** The loops `t ↦ u(s, t)` of a continuous map `u` of `ℝ × ℝ` with
  `u(s, 0) = u(s, 1)` which converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞` sweep out a free
  homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), from the positive end, the
  input of a Floer cylinder, to the negative end, its output. Lifting cap classes along it
  (`TauCeti.Floer.OrbitCapClass.transportAlong`) gives the class of a cylinder between two orbits.
  A stationary cylinder `u(s, t) = x(t)` lifts every cap class to itself, so its class relative to
  matched caps is `0` (`TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_eq_zero`).

The convergence of the loops is taken in the compact-open topology of `C(I, M)`. On a compact `M`,
uniform convergence after an injective continuous map `e : M → F` into a Hausdorff uniform space,
such as the Whitney embedding of a closed manifold, implies it
(`TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`, and
`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly` for cylinders). The end theorems of Floer
theory proved so far give this uniform convergence only along a sequence of heights `R n → ∞`;
convergence along the whole end, which these lemmas take as a hypothesis, is not proved here.

The areas of these cap classes, and so the capped actions of the asymptotic orbits, are not
computed here.

## Main definitions

* `TauCeti.Floer.SphericalCapClass.ofDisc`: the cap class of a disc swept out by a free homotopy of
  loops from a constant loop.
* `TauCeti.Floer.PSSPlane.endLoops`, `TauCeti.Floer.PSSPlane.capClass`,
  `TauCeti.Floer.PSSPlane.orbitCapClass`: the loops of a map of the plane along the end of a PSS
  plane, and the cap class of the plane at its asymptotic loop or orbit.

## Main results

* `TauCeti.Floer.SphericalCapClass.ofDisc_of_forall_eq`: the cap class of a based disc.
* `TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`: the loops of a plane shrink to its pole.
* `TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`: on a compact space, uniform
  convergence of the loops after an injective continuous map is convergence in `C(I, M)`.
* `TauCeti.Floer.OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self`,
  `TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_eq_zero`: a stationary
  cylinder has class `0` relative to matched caps.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on PSS
  planes as caps of their asymptotic orbits.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the classes of Floer
  cylinders.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContinuousMap Filter Set Topology

namespace TauCeti.Floer

open TauCeti

/-! ### The loops of a plane along the end of a PSS plane -/

namespace PSSPlane

variable {M : Type*} [TopologicalSpace M]

/-- The **loops of a map of the plane along the end of a PSS plane** `p`: for a continuous
`v : ℝ × ℝ → M`, its loop at height `s` is `t ↦ v(φ(εs + it))`, `t ∈ [0, 1]`, for the end lift `φ`
of `p` (`TauCeti.Floer.PSSPlane.cylindricalEndLift`) and the sign `ε` of its end, read on the plane
through `Complex.equivRealProdCLM`. It runs along the circle of radius `exp (2πs)` about the
pole. -/
def endLoops (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) : C(ℝ, C(unitInterval, M)) :=
  ContinuousMap.curry ⟨fun q : ℝ × unitInterval => v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * q.1) + ↑(q.2 : ℝ) * Complex.I))),
    hv.comp (Complex.equivRealProdCLM.continuous.comp
      ((p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)))⟩

@[simp]
theorem endLoops_apply (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) (s : ℝ)
    (t : unitInterval) :
    p.endLoops v hv s t = v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I))) :=
  (rfl)

/-- Every loop of a map of the plane along the end of a PSS plane is closed. -/
theorem endLoops_apply_zero_eq_apply_one (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (s : ℝ) :
    p.endLoops v hv s 0 = p.endLoops v hv s 1 := by
  simpa using congrArg (fun z => v (Complex.equivRealProdCLM z))
    (p.periodic_cylindricalEndLift (p.endSign * s) 0).symm

/-- **The loops of a plane shrink to its pole.** As `s → -∞`, the loops of a continuous map `v` of
the plane along the end of a PSS plane converge in `C(I, M)` to the constant loop at `v 0`. -/
theorem tendsto_endLoops_atBot (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) :
    Tendsto (p.endLoops v hv) atBot
      (𝓝 ((Path.refl (v 0) : Path (v 0) (v 0)) : C(unitInterval, M))) := by
  -- The circles of radius `exp (2πs)` converge uniformly to the pole as `s → -∞`.
  let L : ℝ → C(unitInterval, ℂ) := fun s =>
    ⟨fun t => p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I),
      (p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)⟩
  have hL : Tendsto L atBot (𝓝 (ContinuousMap.const unitInterval 0)) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    have hexp : Tendsto (fun s : ℝ => Real.exp (2 * Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
    filter_upwards [(tendsto_order.1 hexp).2 ε hε] with s hs t
    simpa [L, dist_zero_left, norm_cylindricalEndLift, ← mul_assoc] using hs
  let w : C(ℂ, M) := ⟨fun z => v (Complex.equivRealProdCLM z),
    hv.comp Complex.equivRealProdCLM.continuous⟩
  have hw : p.endLoops v hv = fun s => w.comp (L s) := rfl
  have h0 : w.comp (ContinuousMap.const unitInterval 0) =
      ((Path.refl (v 0) : Path (v 0) (v 0)) : C(unitInterval, M)) := by
    ext t
    simp [w, Prod.mk_zero_zero]
  rw [hw, ← h0]
  exact ((ContinuousMap.continuous_postcomp w).tendsto _).comp hL

/-- **Convergence of the loops of a plane on a compact space.** On a compact space `M`, if the
loops of `v` along the end of the PSS plane `p` converge as `s → ∞` to a curve `x` uniformly after
an injective continuous map `e` into a Hausdorff uniform space, then they converge in `C(I, M)` to
every loop `γ` that agrees with `x` on the unit interval. The end theorems of Floer theory proved so
far give this uniform convergence only along a sequence of heights `R n → ∞`, not along the whole
end. -/
theorem tendsto_endLoops_atTop_of_tendstoUniformly [CompactSpace M] {F : Type*} [UniformSpace F]
    [T2Space F] {e : M → F} (he : Continuous e) (he_inj : Function.Injective e) (p : PSSPlane)
    (v : ℝ × ℝ → M) (hv : Continuous v) {x : ℝ → M} {γ : C(unitInterval, M)}
    (hγ : ∀ t : unitInterval, γ t = x t)
    (hconv : TendstoUniformly (fun s (t : ℝ) => e (v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))))) (e ∘ x) atTop) :
    Tendsto (p.endLoops v hv) atTop (𝓝 γ) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly_comp he he_inj]
  have hγe : e ∘ γ = (e ∘ x) ∘ fun t : unitInterval => (t : ℝ) :=
    funext fun t => by simp [hγ]
  rw [hγe]
  exact hconv.comp fun t : unitInterval => (t : ℝ)

end PSSPlane

/-! ### Cap classes of discs and of PSS planes -/

variable {M : Type} [TopologicalSpace M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

namespace SphericalCapClass

variable (ω c) in
/-- **The cap class of a disc.** A free homotopy of loops `F` from the constant loop at `y` to a
loop `γ` sweeps out a disc bounding `γ`, with centre `y`. Its cap class is the trivial cap class of
the constant loop, the class of the identity raw cap, lifted along `F`. -/
def ofDisc {x y : M} {γ : Path x x}
    (F : HomotopyWith ((Path.refl y : Path y y) : C(unitInterval, M)) γ fun g => g 0 = g 1) :
    SphericalCapClass ω c γ :=
  transportAlong F (mk ω c (𝟙 _))

theorem ofDisc_def {x y : M} {γ : Path x x}
    (F : HomotopyWith ((Path.refl y : Path y y) : C(unitInterval, M)) γ fun g => g 0 = g 1) :
    ofDisc ω c F = transportAlong F (mk ω c (𝟙 _)) :=
  (rfl)

/-- **The cap class of a based disc.** If the base point of every loop of `F` is the base point `x`
of `γ`, then `F` is a path of loops at `x` from the constant loop to `γ`, and the cap class of the
disc it sweeps out is the class of the raw cap given by this path, run from `γ` to the constant
loop. -/
theorem ofDisc_of_forall_eq {x : M} {γ : Path x x}
    (F : HomotopyWith ((Path.refl x : Path x x) : C(unitInterval, M)) γ fun g => g 0 = g 1)
    (h : ∀ s, F (s, 0) = x) :
    ofDisc ω c F =
      mk ω c (inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h)))) := by
  rw [ofDisc, transportAlong_of_forall_eq F h, glue_mk, Category.comp_id]

end SphericalCapClass

namespace PSSPlane

variable (ω c) in
/-- **The cap class of a PSS plane.** Let `v` be a continuous map of the plane whose loops along the
end of the PSS plane `p` converge in `C(I, M)` to a loop `γ` as `s → ∞`, such as a finite-energy
PSS plane and its asymptotic orbit. Its loops form a free homotopy from the constant loop at the
pole to `γ` (`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop`), the disc swept out by the plane,
and its cap class is the cap class of that disc (`TauCeti.Floer.SphericalCapClass.ofDisc`). -/
def capClass (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) {x : M} (γ : Path x x)
    (hγ : Tendsto (p.endLoops v hv) atTop (𝓝 (γ : C(unitInterval, M)))) :
    SphericalCapClass ω c γ :=
  SphericalCapClass.ofDisc ω c (HomotopyWith.ofTendstoAtBotAtTop (p.endLoops v hv).continuous
    (p.tendsto_endLoops_atBot v hv) hγ (p.endLoops_apply_zero_eq_apply_one v hv) (by simp)
    (by simp))

theorem capClass_def (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) {x : M} (γ : Path x x)
    (hγ : Tendsto (p.endLoops v hv) atTop (𝓝 (γ : C(unitInterval, M)))) :
    p.capClass ω c v hv γ hγ =
      SphericalCapClass.ofDisc ω c (HomotopyWith.ofTendstoAtBotAtTop (p.endLoops v hv).continuous
        (p.tendsto_endLoops_atBot v hv) hγ (p.endLoops_apply_zero_eq_apply_one v hv) (by simp)
        (by simp)) :=
  (rfl)

/-- **A constant plane has the trivial cap class**: the class of the identity raw cap of the
constant loop. -/
@[simp]
theorem capClass_const (p : PSSPlane) (y : M)
    (hγ : Tendsto (p.endLoops (fun _ => y) continuous_const) atTop
      (𝓝 ((Path.refl y : Path y y) : C(unitInterval, M)))) :
    p.capClass ω c (fun _ => y) continuous_const (Path.refl y) hγ =
      SphericalCapClass.mk ω c (𝟙 _) := by
  rw [capClass, SphericalCapClass.ofDisc]
  -- The loops of a constant plane are all the constant loop, so it sweeps out the constant disc.
  convert SphericalCapClass.transportAlong_refl (SphericalCapClass.mk ω c (𝟙 _)) using 2
  exact HomotopyWith.ofTendstoAtBotAtTop_eq_refl _ _ _ _ _ _ fun s => ContinuousMap.ext fun t => rfl

end PSSPlane

/-! ### Planes and cylinders at periodic orbits -/

section Orbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}

namespace PSSPlane

variable (ω c) in
/-- **The cap class of a PSS plane at its asymptotic orbit.** If the loops of a continuous map `v`
of the plane along the end of the PSS plane `p` converge in `C(I, M)` to the loop of a contractible
periodic orbit `x`, the cap class of the plane (`TauCeti.Floer.PSSPlane.capClass`) is a cap class of
`x`, with the orientation of discs. A plane counted at `x` relative to a reference cap class `r` is
counted in the class `r -ᵥ p.orbitCapClass ω c v hv x hx`. -/
def orbitCapClass (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (x : contractiblePeriodicSolutions X 1)
    (hx : Tendsto (p.endLoops v hv) atTop (𝓝 (orbitLoop x : C(unitInterval, M)))) :
    OrbitCapClass ω c x :=
  OrbitCapClass.toSphericalCapClass.symm (p.capClass ω c v hv (orbitLoop x) hx)

@[simp]
theorem toSphericalCapClass_orbitCapClass (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (x : contractiblePeriodicSolutions X 1)
    (hx : Tendsto (p.endLoops v hv) atTop (𝓝 (orbitLoop x : C(unitInterval, M)))) :
    OrbitCapClass.toSphericalCapClass (p.orbitCapClass ω c v hv x hx) =
      p.capClass ω c v hv (orbitLoop x) hx :=
  Equiv.apply_symm_apply _ _

end PSSPlane

variable {u : ℝ × ℝ → M} {x : contractiblePeriodicSolutions X 1}

/-- **A stationary cylinder lifts every cap class to itself.** If every loop of `u` is the loop of
the orbit `x`, as for the stationary Floer cylinder `u(s, t) = x(t)`, lifting cap classes of `x`
along the free homotopy of loops swept out by `u` is the identity. -/
@[simp]
theorem OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x : C(unitInterval, M))))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x : C(unitInterval, M))))
    (hu_eq : ∀ s (t : unitInterval), u (s, t) = x.val t) (q : OrbitCapClass ω c x) :
    OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q = q := by
  refine OrbitCapClass.toSphericalCapClass.injective ?_
  rw [OrbitCapClass.toSphericalCapClass_transportAlong,
    cylinderLoopHomotopy_eq_refl hu hper h₀ h₁ fun s t =>
      (hu_eq s t).trans (orbitLoop_apply x t).symm,
    SphericalCapClass.transportAlong_refl]

/-- **A stationary cylinder has class `0` relative to matched caps.** The class of the cylinder
`u(s, t) = x(t)` relative to the same cap class `q` of `x` at both ends is `0`. -/
theorem cylinderClass_transportAlong_cylinderLoopHomotopy_eq_zero [PathConnectedSpace M]
    (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x : C(unitInterval, M))))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x : C(unitInterval, M))))
    (hu_eq : ∀ s (t : unitInterval), u (s, t) = x.val t) (q : OrbitCapClass ω c x) :
    cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q q = 0 := by
  rw [cylinderClass_def, OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self hu hper h₀ h₁
    hu_eq, vsub_self]

end Orbit

end TauCeti.Floer
