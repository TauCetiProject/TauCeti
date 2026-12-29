/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.PantsGlue
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Loops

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
  sweeps out a disc bounding `γ` with centre `y`, whose cap class is
  `TauCeti.Floer.SphericalCapClass.ofDisc F`
  (in `TauCeti.Geometry.Symplectic.Floer.Cap.Transport`).
* **PSS planes.** Let `v` be a continuous map of the plane `ℝ × ℝ ≅ ℂ`, read on the cylindrical
  end of a PSS plane `p` through the end lift `TauCeti.Floer.PSSPlane.cylindricalEndLift`: its loop
  at height `s` is `t ↦ v(φ(εs + it))`, `t ∈ [0, 1]`, with `ε` the sign of the end
  (`TauCeti.Floer.PSSPlane.endLoops`, in `TauCeti.Geometry.Symplectic.Floer.Plane.End.Loops`). As
  `s → -∞` these loops shrink to the constant loop at the pole `v 0`
  (`TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`). If they converge to a loop `γ` as
  `s → ∞`, as the loops of a finite-energy PSS plane converge to its asymptotic orbit, they sweep
  out a disc bounding `γ`, whose cap class is the cap class of the plane
  (`TauCeti.Floer.PSSPlane.capClassOfTendsto`, and `TauCeti.Floer.PSSPlane.orbitCapClassOfTendsto`
  for an orbit). These take the convergence of the loops in `C(I, M)`; the same cap classes under
  joint convergence of the end loops are `TauCeti.Floer.PSSPlane.capClass` and
  `TauCeti.Floer.PSSPlane.orbitCapClass` (in `TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic`).
  A constant plane has the trivial cap class (`TauCeti.Floer.PSSPlane.capClassOfTendsto_const`).
* **Cylinders.** The loops `t ↦ u(s, t)` of a continuous map `u` of `ℝ × ℝ` with
  `u(s, 0) = u(s, 1)` which converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞` sweep out a free
  homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), from the positive end, the
  input of a Floer cylinder, to the negative end, its output. Lifting cap classes along it
  (`TauCeti.Floer.OrbitCapClass.transportAlong`) gives the class of a cylinder between two orbits.
  A stationary cylinder `u(s, t) = x(t)` lifts every cap class to itself, so its class relative to
  matched caps is `0` (`TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_eq_zero`).

Following the loops from an end also shows that they are contractible exactly when their limit is: a
smooth loop at the end of a smooth cylinder has a cap (`TauCeti.IsCap`) exactly when the loop of the
cylinder at any height has one (`TauCeti.exists_isCap_iff_of_tendsto_atTop`).

The convergence of the loops is taken in the compact-open topology of `C(I, M)`. Uniform
convergence after an inducing map `e : M → F` into a uniform space, such as the Whitney embedding
of a manifold, implies it
(`TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`, and
`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly` for cylinders). These lemmas take uniform
convergence along the whole end as a hypothesis.

The areas of these cap classes, and so the capped actions of the asymptotic orbits, are not
computed here.

## Main definitions

* `TauCeti.Floer.PSSPlane.capClassOfTendsto`, `TauCeti.Floer.PSSPlane.orbitCapClassOfTendsto`: the
  cap class of a plane at its asymptotic loop or orbit.

## Main results

* `TauCeti.exists_isCap_iff_of_tendsto_atTop`: the loops of a cylinder are contractible exactly when
  its limit loop is.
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

namespace TauCeti

/-! ### Contractible ends of cylinders -/

section ContractibleEnd

open Function
open scoped _root_.Manifold

/-- If the loops of a cylinder `u` converge to a loop `γ` as `s → ∞`, the loop of `u` at any height
is null-homotopic exactly when `γ` is: the part of `u` above this height is a free homotopy between
them. -/
private theorem homotopic_refl_iff_of_tendsto_cylinderLoops {X : Type*} [TopologicalSpace X]
    {u : ℝ × ℝ → X} (hu : Continuous u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) {b : X}
    {γ : Path b b} (h : Tendsto (cylinderLoops u hu) atTop (𝓝 γ.toContinuousMap)) (L : ℝ) {z : X}
    {η : Path z z} (hη : ∀ t : unitInterval, η t = u (L, t)) :
    γ.Homotopic (Path.refl b) ↔ η.Homotopic (Path.refl z) := by
  have hu' : Continuous fun w : ℝ × ℝ ↦ u (max w.1 L, w.2) := by fun_prop
  let F := cylinderLoopHomotopy hu'
    (fun s ↦ apply_mk_zero_eq_apply_mk_one (fun z ↦ hper z.1 z.2) (max s L))
    (tendsto_cylinderLoops_comp_of_eventually_eq hu'
      ((eventually_le_atBot L).mono fun _ ↦ max_eq_right) hη)
    (tendsto_cylinderLoops_comp hu hu' (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id) h)
  rw [← Floer.RawCap.nonempty_iff, ← Floer.RawCap.nonempty_iff]
  exact ⟨fun ⟨D⟩ ↦ ⟨Floer.RawCap.transportAlong F D⟩,
    fun ⟨D⟩ ↦ ⟨Floer.RawCap.transportAlong F.symm D⟩⟩

/-- **The loops of a cylinder are contractible exactly when its limit loop is.** Let `u` be a smooth
map of period one in `t` whose loops converge to a smooth loop `x` as `s → ∞`, locally uniformly in
`t`. Then `x` has a cap exactly when the loop of `u` at a given height has one. -/
theorem exists_isCap_iff_of_tendsto_atTop {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [BoundarylessManifold I M] [T2Space M] {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) {x : ℝ → M}
    (hx : ContMDiff 𝓘(ℝ, ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) x) (hxp : Periodic x 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) (s : ℝ) :
    (∃ w, IsCap I w x) ↔ ∃ w, IsCap I w fun t ↦ u (s, t) := by
  have hus : ContMDiff 𝓘(ℝ, ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ u (s, t) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have husp : Periodic (fun t ↦ u (s, t)) 1 := hper s
  have hγ (t : unitInterval) : hxp.loop hx.continuous 0 t = x t := by simp
  have hη (t : unitInterval) : husp.loop hus.continuous 0 t = u (s, t) := by simp
  rw [exists_isCap_iff_homotopic_refl hx hxp hγ, exists_isCap_iff_homotopic_refl hus husp hη]
  refine homotopic_refl_iff_of_tendsto_cylinderLoops hu.continuous hper
    (tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ ?_) s hη
  rw [Path.coe_toContinuousMap, hγ]
  exact (hlim t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))

end ContractibleEnd

end TauCeti

namespace TauCeti.Floer

open TauCeti

/-! ### Cap classes of PSS planes -/

variable {M : Type} [TopologicalSpace M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

namespace PSSPlane

variable (ω c) in
/-- **The cap class of a PSS plane.** Let `v` be a continuous map of the plane whose loops along the
end of the PSS plane `p` converge in `C(I, M)` to a loop `γ` as `s → ∞`, such as a finite-energy
PSS plane and its asymptotic orbit. Its loops form a free homotopy from the constant loop at the
pole to `γ` (`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop`), the disc swept out by the plane,
and its cap class is the cap class of that disc (`TauCeti.Floer.SphericalCapClass.ofDisc`). -/
def capClassOfTendsto (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) {x : M} (γ : Path x x)
    (hγ : Tendsto (p.endLoops v hv) atTop (𝓝 γ.toContinuousMap)) :
    SphericalCapClass ω c γ :=
  SphericalCapClass.ofDisc ω c (HomotopyWith.ofTendstoAtBotAtTop (p.endLoops v hv).continuous
    (p.tendsto_endLoops_atBot v hv) hγ (p.endLoops_apply_zero_eq_apply_one v hv) (by simp)
    (by simp))

theorem capClassOfTendsto_def (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) {x : M}
    (γ : Path x x)
    (hγ : Tendsto (p.endLoops v hv) atTop (𝓝 γ.toContinuousMap)) :
    p.capClassOfTendsto ω c v hv γ hγ =
      SphericalCapClass.ofDisc ω c (HomotopyWith.ofTendstoAtBotAtTop (p.endLoops v hv).continuous
        (p.tendsto_endLoops_atBot v hv) hγ (p.endLoops_apply_zero_eq_apply_one v hv) (by simp)
        (by simp)) :=
  (rfl)

/-- **A constant plane has the trivial cap class**: the class of the identity raw cap of the
constant loop. -/
@[simp]
theorem capClassOfTendsto_const (p : PSSPlane) (y : M)
    (hγ : Tendsto (p.endLoops (fun _ => y) continuous_const) atTop
      (𝓝 (Path.refl y).toContinuousMap)) :
    p.capClassOfTendsto ω c (fun _ => y) continuous_const (Path.refl y) hγ =
      SphericalCapClass.mk ω c (𝟙 _) := by
  rw [capClassOfTendsto, SphericalCapClass.ofDisc_def]
  -- The loops of a constant plane are all the constant loop, so it sweeps out the constant disc.
  convert SphericalCapClass.transportAlong_refl (SphericalCapClass.mk ω c (𝟙 _)) using 2
  exact HomotopyWith.ofTendstoAtBotAtTop_eq_refl _ _ _ _ _ _ fun s =>
    ContinuousMap.ext fun t => by simp

end PSSPlane

/-! ### Planes and cylinders at periodic orbits -/

section Orbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}

namespace PSSPlane

variable (ω c) in
/-- **The cap class of a PSS plane at its asymptotic orbit.** If the loops of a continuous map `v`
of the plane along the end of the PSS plane `p` converge in `C(I, M)` to the loop of a contractible
periodic orbit `x`, the cap class of the plane (`TauCeti.Floer.PSSPlane.capClassOfTendsto`) is a
cap class of `x`, with the orientation of discs. A plane counted at `x` relative to a reference cap
class `r` is counted in the class `r -ᵥ p.orbitCapClassOfTendsto ω c v hv x hx`. -/
def orbitCapClassOfTendsto (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (x : contractiblePeriodicSolutions X 1)
    (hx : Tendsto (p.endLoops v hv) atTop (𝓝 (orbitLoop x).toContinuousMap)) :
    OrbitCapClass ω c x :=
  OrbitCapClass.toSphericalCapClass.symm (p.capClassOfTendsto ω c v hv (orbitLoop x) hx)

@[simp]
theorem toSphericalCapClass_orbitCapClassOfTendsto (p : PSSPlane) (v : ℝ × ℝ → M)
    (hv : Continuous v)
    (x : contractiblePeriodicSolutions X 1)
    (hx : Tendsto (p.endLoops v hv) atTop (𝓝 (orbitLoop x).toContinuousMap)) :
    OrbitCapClass.toSphericalCapClass (p.orbitCapClassOfTendsto ω c v hv x hx) =
      p.capClassOfTendsto ω c v hv (orbitLoop x) hx :=
  Equiv.apply_symm_apply _ _

end PSSPlane

variable {u : ℝ × ℝ → M} {x : contractiblePeriodicSolutions X 1}

/-- **A stationary cylinder lifts every cap class to itself.** If every loop of `u` is the loop of
the orbit `x`, as for the stationary Floer cylinder `u(s, t) = x(t)`, lifting cap classes of `x`
along the free homotopy of loops swept out by `u` is the identity. -/
@[simp]
theorem OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x).toContinuousMap))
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
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x).toContinuousMap))
    (hu_eq : ∀ s (t : unitInterval), u (s, t) = x.val t) (q : OrbitCapClass ω c x) :
    cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q q = 0 := by
  rw [cylinderClass_def, OrbitCapClass.transportAlong_cylinderLoopHomotopy_eq_self hu hper h₀ h₁
    hu_eq, vsub_self]

end Orbit

end TauCeti.Floer
