/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.RecordEmbedding
public import TauCeti.Dynamics.Flow.OrbitCylinder
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification
import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.Basic
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient

/-!
# The compactified Floer moduli spaces of a small autonomous Hamiltonian

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function such that every Floer trajectory `u(s, t)` of the
autonomous Hamiltonian `H` for `J₀` is independent of `t`
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`). This holds for the small positive
multiples of a fixed smooth function
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul`).

The contractible one-periodic orbits of `H` are then the constant loops at its critical points
(`orbitEquivCriticalPoints`), with action `-H`, and the Floer trajectories are the maps
`(s, t) ↦ γ(s)` for the connecting orbits `γ` of `J₀ X_H`. So let `X` be a pseudo-gradient adapted
to the function `-H`, with `J₀ X_H = ε X` for a constant `ε > 0`. This file shows that the
compactified moduli space of Floer trajectories of `H` between two orbits is homeomorphic to the
space of broken trajectories of `X` between the corresponding critical points, both recorded on the
same levels (`brokenTrajectorySpaceHomeomorph`): a family `w` of points on the levels corresponds to
the family of the cylinders `(s, t) ↦ φ (ε s) (w i)`, for the flow `φ` of `X`. The homeomorphisms
match the boundaries, and the composition maps
(`brokenTrajectorySpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff`,
`brokenTrajectorySpaceHomeomorph_morseBrokenTrajectorySpaceComp`). These declarations are in the
namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`.

For the spaces of unbroken trajectories, see
`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.TrajectorySpace`. The passage to
broken trajectories uses only that points and orbits embed in loops and cylinders
(`isRecordEmbedding_orbitCylinder`), and is an instance of `Flow.IsRecordEmbedding`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`: all Floer trajectories of an
  autonomous Hamiltonian are time-independent.
* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.orbitEquivCriticalPoints`: the
  bijection of the contractible one-periodic orbits with the critical points.
* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenTrajectorySpaceHomeomorph`: the
  homeomorphism from the Morse to the Floer trajectory spaces.
* `TauCeti.SmoothTwoForm.Tames.autonomousBrokenTrajectorySpaceComp`: the composition maps of the
  compactified moduli spaces for an autonomous Hamiltonian and a fixed almost complex structure.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces and their composition maps.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

section Flow

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- All Floer trajectories of the autonomous Hamiltonian `H` for the almost complex structure `J₀`
are **time-independent**: `u(s, t)` does not depend on `t`. -/
def HasTimeIndependentFloerTrajectories (ω : SmoothTwoForm I M) (H : M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
    IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
      ∀ s t, u (s, t) = u (s, 0)

variable {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

/-- The Floer trajectories of `H` are time-independent when `u(s, t) = u(s, 0)` for all of them. -/
theorem hasTimeIndependentFloerTrajectories_iff :
    ω.HasTimeIndependentFloerTrajectories H J₀ ↔ ∀ ⦃x₀ x₁ : ℝ → M⦄ ⦃u : ℝ × ℝ → M⦄,
      IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u →
        ∀ s t, u (s, t) = u (s, 0) :=
  Iff.rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Small autonomous Hamiltonians have time-independent Floer trajectories**, on a closed weakly
exact symplectic manifold. -/
theorem Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul [CompactSpace M]
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ω.HasTimeIndependentFloerTrajectories (ε • H) J₀ := by
  obtain ⟨ε₀, hε₀, h⟩ := hJ.exists_pos_forall_apply_eq_of_isFloerTrajectory_smul hωe hH
  exact ⟨ε₀, hε₀, fun ε hε hεle _ _ _ hu ↦ (h ε hε hεle hu).2.2⟩

namespace HasTimeIndependentFloerTrajectories

variable (hti : ω.HasTimeIndependentFloerTrajectories H J₀)
include hti

/-- If the Floer trajectories of `H` are time-independent, the contractible one-periodic orbits of
`H` are the constant loops at its critical points: the stationary cylinder over an orbit is a Floer
trajectory. -/
theorem contractiblePeriodicSolutions_eq_image (hω : ω.IsNondegenerate)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 =
      (fun p _ ↦ p) '' criticalPoints I H := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · have hper := contractiblePeriodicSolutions_subset hx
    have hx₀ : x = fun _ ↦ x 0 := funext fun t ↦ hti (isFloerTrajectory_comp_snd hω
      (H := fun _ ↦ H) (J := fun _ ↦ J₀.almostComplexStructureAt)
      ((hH.comp contMDiff_snd).of_le (by simp)) hper
      ((mem_contractiblePeriodicSolutions_iff_exists_isCap
        ((hω.contMDiff_hamiltonianVectorField (by simp) (by simpa using hH)).comp contMDiff_snd)
          hper).1 hx)) 0 t
    rw [hx₀] at hper ⊢
    refine ⟨x 0, (hω.isMIntegralCurve_const_hamiltonianVectorField_smul_iff one_ne_zero).1 ?_, rfl⟩
    rw [one_smul]
    exact (mem_periodicSolutions_const_iff.1 hper).1
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [one_smul] using
      hω.const_mem_contractiblePeriodicSolutions_hamiltonianVectorField_smul one_ne_zero hp

/-- **The contractible orbits are the critical points.** If the Floer trajectories of `H` are
time-independent, a contractible one-periodic orbit of `H` is constant at a critical point, which is
also a critical point of `-H`, the function whose Morse trajectories are the Floer trajectories of
`H`. The bijection sends an orbit to its value. -/
def orbitEquivCriticalPoints (hω : ω.IsNondegenerate) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H) :
    contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1 ≃
      criticalPoints I (-H) where
  toFun x := ⟨x.val 0, by
    obtain ⟨p, hp, hx⟩ := (hti.contractiblePeriodicSolutions_eq_image hω hH).subset x.property
    rw [← hx, criticalPoints_neg]
    exact hp⟩
  invFun p := ⟨fun _ ↦ p, (hti.contractiblePeriodicSolutions_eq_image hω hH).superset
    ⟨p, criticalPoints_neg.subset p.property, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨p, -, hx⟩ := (hti.contractiblePeriodicSolutions_eq_image hω hH).subset x.property
    exact funext fun t ↦ (congrFun hx 0).symm.trans (congrFun hx t)
  right_inv _ := rfl

variable (hω : ω.IsNondegenerate) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)

/-- The critical point of an orbit is its value at time `0`. -/
@[simp]
theorem coe_orbitEquivCriticalPoints_apply
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    (hti.orbitEquivCriticalPoints hω hH x : M) = x.val 0 :=
  (rfl)

/-- The orbit of a critical point is the constant loop. -/
@[simp]
theorem coe_orbitEquivCriticalPoints_symm_apply (p : criticalPoints I (-H)) :
    ((hti.orbitEquivCriticalPoints hω hH).symm p).val = fun _ ↦ (p : M) :=
  (rfl)

/-- An orbit is the constant loop at its critical point. -/
theorem const_orbitEquivCriticalPoints
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    (fun _ ↦ (hti.orbitEquivCriticalPoints hω hH x : M)) = x.val :=
  congrArg Subtype.val ((hti.orbitEquivCriticalPoints hω hH).symm_apply_apply x)

/-- The action of an orbit is the value of `-H` at its critical point. -/
theorem contractibleLoopAction_eq (hωe : IsWeaklyExact ω.val)
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    contractibleLoopAction ω.val (fun _ ↦ H) x =
      (-H) (hti.orbitEquivCriticalPoints hω hH x) := by
  rw [← hti.const_orbitEquivCriticalPoints hω hH x, hωe.contractibleLoopAction_const_autonomous,
    Pi.neg_apply]

include hω hH in
/-- Levels that avoid the critical values of `-H` avoid the actions of the orbits. -/
theorem ne_contractibleLoopAction (hωe : IsWeaklyExact ω.val) {ι : Type*} {c : ι → ℝ}
    (hc : ∀ i (p : criticalPoints I (-H)), c i ≠ (-H) p) :
    ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x := fun x hx i ↦ by
  rw [hti.contractibleLoopAction_eq hω hH hωe ⟨x, hx⟩]
  exact hc i _

include hω hH in
/-- Levels that are dense between the critical values of `-H` are dense between the actions of the
orbits. -/
theorem Ioo_contractibleLoopAction_subset (hωe : IsWeaklyExact ω.val) {s : Set ℝ}
    (hs : ∀ p q : criticalPoints I (-H), Ioo ((-H) q) ((-H) p) ⊆ s)
    (x y : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    Ioo (contractibleLoopAction ω.val (fun _ ↦ H) y)
      (contractibleLoopAction ω.val (fun _ ↦ H) x) ⊆ s := by
  rw [hti.contractibleLoopAction_eq hω hH hωe, hti.contractibleLoopAction_eq hω hH hωe]
  exact hs _ _

end HasTimeIndependentFloerTrajectories

variable {X : (x : M) → TangentSpace I x} {ε : ℝ} {φ : _root_.Flow ℝ M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The cylinder over an orbit of `X`, run at speed `ε`, is made of integral curves of
`J₀ X_H = ε X`. -/
private theorem isMIntegralCurve_mul
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) (y : M) :
    IsMIntegralCurve (fun s ↦ φ (ε * s) y) fun x ↦ J₀ x (ω.hamiltonianVectorField H x) := by
  have h := (hφ y).comp_mul ε
  simp only [Function.comp_def, mul_comm _ ε] at h
  rwa [funext hXH]

/-- **Time-independent Floer trajectories are cylinders over orbits.** Let `J₀ X_H = ε X`, and let
`φ` be the flow of `X`. A time-independent Floer trajectory of `H` for `J₀` is the cylinder over an
orbit of `φ`, run at speed `ε`. -/
theorem IsFloerTrajectory.eq_orbitCylinder (hω : ω.IsNondegenerate) (hH : ContMDiff I 𝓘(ℝ) 2 H)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) {x₀ x₁ : ℝ → M} {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁ u)
    (h : ∀ s t, u (s, t) = u (s, 0)) : u = φ.orbitCylinder ε (u (0, 0)) := by
  ext z
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hω.contMDiff_apply_hamiltonianVectorField J₀ (n := 1) (by simp)
      (by rwa [one_add_one_eq_two]))
    (hu.isMIntegralCurve_of_forall_apply_eq h) (isMIntegralCurve_mul hXH hφ (u (0, 0))) (by simp)
  rw [Flow.orbitCylinder_apply, ← Prod.mk.eta (p := z), h]
  exact congrFun heq z.1

/-- **Orbits of `J₀ X_H` are Floer trajectories of `H`.** Let `ω` be weakly exact and tame `J₀`, let
all Floer trajectories of the autonomous Hamiltonian `H` for `J₀` be time-independent, and let `φ`
be the flow of a field `X` with `J₀ X_H = ε X`, for a constant `ε > 0`. Sending a point to the
constant loop, and to the cylinder over its orbit run at speed `ε`, embeds `φ`, with its orbits
between points and the function `-H`, in the translation flow on cylinders, with the Floer
trajectories between loops and the action functional. -/
theorem HasTimeIndependentFloerTrajectories.isRecordEmbedding_orbitCylinder
    (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) 2 H) (hε : 0 < ε)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) :
    Flow.IsRecordEmbedding φ (-H) (-H) (fun p q y ↦ y ∈ φ.unstableSet p ∩ φ.stableSet q)
      (translationFlow ((1, 0) : ℝ × ℝ))
      (fun u ↦ contractibleLoopAction ω.val (fun _ ↦ H) fun t ↦ u (0, t))
      (contractibleLoopAction ω.val fun _ ↦ H)
      (fun x₀ x₁ u ↦ u ∈ floerTrajectorySpace ω (fun _ ↦ H)
        (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁)
      (fun p _ ↦ p) (φ.orbitCylinder ε) where
  isEmbedding := φ.isEmbedding_orbitCylinder ε
  injective _ _ h := congrFun h 0
  exists_flow_eq_iff {x x'} := by
    simp only [Flow.translationFlow_orbitCylinder]
    exact (mul_left_surjective₀ hε.ne').exists (p := fun t ↦ φ.orbitCylinder ε (φ t x) = x')
      |>.symm
  apply_eq x := by
    simp only [Flow.orbitCylinder_apply, mul_zero, Flow.map_zero_apply]
    exact hωe.contractibleLoopAction_const_autonomous x
  end_eq := hωe.contractibleLoopAction_const_autonomous
  rel {p q y} hy := mem_floerTrajectorySpace.2 <| φ.coe_orbitCylinder ε y ▸
    hJ.isFloerTrajectory_comp_fst (hH.of_le (by norm_num)) (isMIntegralCurve_mul hXH hφ y)
      ((Flow.mem_unstableSet.1 hy.1).comp (tendsto_id.const_mul_atBot hε))
      ((Flow.mem_stableSet.1 hy.2).comp (tendsto_id.const_mul_atTop hε))
  exists_of_rel {x₀ x₁ u} hu := by
    have hu := mem_floerTrajectorySpace.1 hu
    have h := hti hu
    have hcyl := hu.eq_orbitCylinder hJ.isNondegenerate hH hXH hφ h
    have hflow (s : ℝ) : u (ε⁻¹ * s, 0) = φ s (u (0, 0)) := by
      refine (DFunLike.congr_fun hcyl _).trans ?_
      rw [Flow.orbitCylinder_apply, mul_inv_cancel_left₀ hε.ne']
    -- The ends are constant loops, since the loops `u(s, ·)` converging to them are.
    have h₀ (t : ℝ) : x₀ t = x₀ 0 := tendsto_nhds_unique (hu.tendsto_apply_atBot t)
      ((hu.tendsto_apply_atBot 0).congr fun s ↦ (h s t).symm)
    have h₁ (t : ℝ) : x₁ t = x₁ 0 := tendsto_nhds_unique (hu.tendsto_apply_atTop t)
      ((hu.tendsto_apply_atTop 0).congr fun s ↦ (h s t).symm)
    exact ⟨x₀ 0, x₁ 0, u (0, 0),
      ⟨Flow.mem_unstableSet.2 (((hu.tendsto_apply_atBot 0).comp
          (tendsto_id.const_mul_atBot (inv_pos.2 hε))).congr hflow),
        Flow.mem_stableSet.2 (((hu.tendsto_apply_atTop 0).comp
          (tendsto_id.const_mul_atTop (inv_pos.2 hε))).congr hflow)⟩,
      funext fun t ↦ (h₀ t).symm, funext fun t ↦ (h₁ t).symm, hcyl.symm⟩

end Flow

/-! ### The composition maps of an autonomous Hamiltonian -/

section Autonomous

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {ι : Type*} {c : ι → ℝ}

/-- **The composition maps for an autonomous Hamiltonian** `H` and a fixed almost complex structure
`J₀` tamed by `ω`: `TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceOrbitComp` for the constant
families, whose hypotheses on the families reduce to those on `H` and `J₀`. -/
noncomputable abbrev Tames.autonomousBrokenTrajectorySpaceComp (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    (x y z : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    C(floerBrokenTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c x y ×
        floerBrokenTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c y z,
      floerBrokenTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c x z) :=
  floerBrokenTrajectorySpaceOrbitComp (H := fun _ ↦ H) (J := fun _ ↦ J₀.almostComplexStructureAt)
    hJ.isNondegenerate hωe (hH.comp contMDiff_snd)
    (fun _ ↦ rfl) (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ ↦ rfl)
    (fun _ ↦ (hJ.isNondegenerate.tames_iff).1 hJ)
    (fun _ ↦ ⟨J₀, J₀.almostComplexStructureAt_apply⟩) hc x y z

end Autonomous

/-! ### The trajectory spaces -/

section Morse

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {ι : Type*} {c : ι → ℝ}

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The levels between the actions of two constant loops are those between the values of `-H`. -/
theorem floerLevels_eq_of_const_eq (hωe : IsWeaklyExact ω.val)
    {p q : M} {x₀ x₁ : ℝ → M} (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁) :
    floerLevels ω (fun _ ↦ H) c x₀ x₁ = c ⁻¹' Ioo ((-H) q) ((-H) p) := by
  rw [← hp, ← hq, floerLevels, hωe.contractibleLoopAction_const_autonomous,
    hωe.contractibleLoopAction_const_autonomous, Pi.neg_apply, Pi.neg_apply]

namespace HasTimeIndependentFloerTrajectories

variable (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) H)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hX : IsAdaptedPseudoGradient (-H) X)
  {p q : M} {x₀ x₁ : ℝ → M}

variable (c) in
/-- **The compactified Floer moduli spaces are the spaces of broken Morse trajectories.** Let all
Floer trajectories of the autonomous Hamiltonian `H` for `J₀` be time-independent, and let `X` be a
pseudo-gradient adapted to `-H` with `J₀ X_H = ε X`, `ε > 0`. The space of broken trajectories of
`X` from `p` to `q` is homeomorphic to the compactified moduli space of Floer trajectories of `H`
from the constant loop at `p` to the constant loop at `q`. The record `w` of a broken trajectory
corresponds to the family of the cylinders over the orbits of the points `w i`, run at speed
`ε`. -/
noncomputable def brokenTrajectorySpaceHomeomorph (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) :
    hX.morseBrokenTrajectorySpace c p q ≃ₜ floerBrokenTrajectorySpace ω (fun _ ↦ H)
      (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁ :=
  (Homeomorph.setCongr ((hX.morseBrokenTrajectorySpace_eq_brokenOrbitSpace c p q).trans
    (Set.ext fun _ ↦ Flow.mem_brokenOrbitSpace.trans Flow.mem_brokenRecords.symm))).trans <|
  ((hti.isRecordEmbedding_orbitCylinder hJ hωe (hH.of_le (by simp))
    hε hXH hX.isMIntegralCurve_flow).brokenRecordsHomeomorph c hp hq).trans
  (Homeomorph.setCongr (Set.ext fun _ ↦ Flow.mem_brokenRecords.trans
    mem_floerBrokenTrajectorySpace.symm))

/-- The record of the image of a broken trajectory is the image of its record. -/
private theorem coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : hX.morseBrokenTrajectorySpace c p q) :
    (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w).val =
      (hti.isRecordEmbedding_orbitCylinder hJ hωe (hH.of_le (by simp))
        hε hXH hX.isMIntegralCurve_flow).mapRecord hp hq w.val :=
  (hti.isRecordEmbedding_orbitCylinder hJ hωe (hH.of_le (by simp))
    hε hXH hX.isMIntegralCurve_flow).coe_brokenRecordsHomeomorph_apply hp hq _

/-- On the level `i`, the Floer trajectory of the record `w` is the cylinder over the orbit of
`w i`. -/
theorem brokenTrajectorySpaceHomeomorph_apply (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : hX.morseBrokenTrajectorySpace c p q)
    (i : floerLevels ω (fun _ ↦ H) c x₀ x₁) (z : ℝ × ℝ) :
    (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w).val i z =
      hX.flow (ε * z.1) (w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).subset i.property⟩) := by
  rw [coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord, Flow.IsRecordEmbedding.mapRecord_apply,
    Flow.orbitCylinder_apply]

/-- On the level `i`, the broken trajectory of a record `w` of Floer trajectories is the value of
`w i` at the origin. -/
theorem brokenTrajectorySpaceHomeomorph_symm_apply (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : floerBrokenTrajectorySpace ω (fun _ ↦ H)
      (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁) (i : c ⁻¹' Ioo ((-H) q) ((-H) p)) :
    ((hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq).symm w).val i =
      w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).superset i.property⟩ (0, 0) := by
  obtain ⟨w, rfl⟩ := (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq).surjective w
  rw [Homeomorph.symm_apply_apply, brokenTrajectorySpaceHomeomorph_apply, mul_zero,
    Flow.map_zero_apply]

/-- **The homeomorphism matches the boundaries**: a Floer trajectory is unbroken exactly when the
corresponding broken trajectory of `X` is. -/
theorem brokenTrajectorySpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff
    (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁) {w : hX.morseBrokenTrajectorySpace c p q} :
    hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w ∈
        floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c
          x₀ x₁ ↔
      w ∈ hX.morseBrokenTrajectorySpaceBoundary c p q := by
  have h := hti.isRecordEmbedding_orbitCylinder hJ hωe (hH.of_le (by simp)) hε hXH
    hX.isMIntegralCurve_flow
  rw [mem_floerBrokenTrajectorySpaceBoundary,
    IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpaceBoundary, not_iff_not,
    coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord]
  have hpq := (IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpace.1 w.property).1
  refine (mem_floerTrajectoryRecords.trans ?_).trans
    ((h.mapRecord_mem_unbrokenRecords_iff hp hq (w := w.val)).trans ?_)
  · rw [Flow.mem_unbrokenRecords]
  · refine .trans ?_ (IsAdaptedPseudoGradient.mem_orbitRecords_flow_iff.trans (and_iff_right hpq))
    exact Flow.mem_unbrokenRecords.trans Flow.mem_orbitRecords.symm

/-- **The homeomorphisms commute with the composition maps**: the Floer trajectory of a composite at
a critical point `q` is the composite, at the constant loop at `q`, of the Floer trajectories of its
factors. -/
theorem brokenTrajectorySpaceHomeomorph_morseBrokenTrajectorySpaceComp
    (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
    (hc' : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    {p q r : criticalPoints 𝓘(ℝ, E) (-H)}
    {x y z : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1}
    (hp : (fun _ ↦ (p : M)) = x.val) (hq : (fun _ ↦ (q : M)) = y.val)
    (hr : (fun _ ↦ (r : M)) = z.val) (u : hX.morseBrokenTrajectorySpace c p q)
    (v : hX.morseBrokenTrajectorySpace c q r) :
    hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hr
        (hX.morseBrokenTrajectorySpaceComp hc p q r (u, v)) =
      hJ.autonomousBrokenTrajectorySpaceComp hωe hH hc' x y z
        (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq u,
          hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hq hr v) :=
  Subtype.ext <| by
    rw [coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord,
      IsAdaptedPseudoGradient.coe_morseBrokenTrajectorySpaceComp_apply]
    refine .trans ?_ (coe_floerBrokenTrajectorySpaceOrbitComp_apply ..).symm
    rw [coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord,
      coe_brokenTrajectorySpaceHomeomorph_eq_mapRecord]
    exact Flow.IsRecordEmbedding.mapRecord_concatLevelRecords _ hp hr hq _ _ _ _

end HasTimeIndependentFloerTrajectories

end Morse

end TauCeti.SmoothTwoForm
