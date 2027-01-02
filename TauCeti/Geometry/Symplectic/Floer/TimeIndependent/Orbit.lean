/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory
import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit

/-!
# The orbits of an autonomous Hamiltonian with time-independent Floer trajectories

Let `ω` be a nondegenerate two-form on a manifold `M`, `J₀` a smooth almost complex structure, and
`H : M → ℝ` a smooth function all of whose Floer trajectories for `J₀` are time-independent
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`). Since the stationary cylinder over a
contractible one-periodic orbit of `H` is a Floer trajectory, these orbits are the constant loops at
the critical points of `H`. They are matched here with the critical points of `-H`, since `-H` is
the function that gives the action: when `ω` is weakly exact, the action of an orbit is the value of
`-H`. It is also the function used in the comparison with Morse theory, which needs further
hypotheses and is made in
`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.BrokenTrajectorySpace`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.orbitEquivCriticalPoints`: the
  bijection of the contractible one-periodic orbits with the critical points.

## Main results

In the namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`:

* `contractiblePeriodicSolutions_eq_image`: the contractible one-periodic orbits are the constant
  loops at the critical points.
* `orbitCircleLoop_eq_const`: the free loop of an orbit is constant at its critical point.
* `contractibleLoopAction_eq`: the action of an orbit is the value of `-H` at its critical point.

## References

* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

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
    have hx₀ : x = fun _ ↦ x 0 := funext fun t ↦ hasTimeIndependentFloerTrajectories_iff.1 hti
      (isFloerTrajectory_comp_snd hω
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
time-independent, a contractible one-periodic orbit of `H` is constant at a critical point of `H`.
The bijection sends an orbit to its value, as a critical point of `-H`, the function whose values
are the actions of the constant loops when `ω` is weakly exact. -/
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

/-- The free loop of an orbit is the constant loop at its critical point. -/
theorem orbitCircleLoop_eq_const
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    orbitCircleLoop x = ContinuousMap.const' (hti.orbitEquivCriticalPoints hω hH x : M) :=
  AddCircle.continuousMap_ext_coe fun t ↦ (orbitCircleLoop_coe x t).trans
    (congrFun (hti.const_orbitEquivCriticalPoints hω hH x) t).symm

include hω hH in
/-- If `θ` sends the constant loops at the critical points to `y₀`, it sends the loops of all
orbits to `y₀`. -/
theorem apply_orbitCircleLoop_eq {Y : Type*} {θ : C(AddCircle (1 : ℝ), M) → Y} {y₀ : Y}
    (hθ : ∀ p : criticalPoints I (-H), θ (ContinuousMap.const' (p : M)) = y₀)
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    θ (orbitCircleLoop x) = y₀ := by
  rw [hti.orbitCircleLoop_eq_const hω hH]
  exact hθ _

include hω hH in
/-- If `θ` is `ψ ∘ θ₀` on the constant loops, `θ₀` sends the critical points of `-H` to `z₀` and
`ψ z₀ = y₀`, then `θ` sends the loops of all contractible orbits to `y₀`. -/
theorem apply_orbitCircleLoop_eq_of_comp_const' {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y} {θ₀ : C(M, Z)} {z₀ : Z}
    {ψ : C(Z, Y)} (hθ₀ : ∀ p : criticalPoints I (-H), θ₀ p = z₀) (hψ : ψ z₀ = y₀)
    (hcomp : θ.comp ContinuousMap.const' = ψ.comp θ₀)
    (x : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1) :
    θ (orbitCircleLoop x) = y₀ :=
  hti.apply_orbitCircleLoop_eq hω hH (θ := θ)
    (fun p ↦ (DFunLike.congr_fun hcomp (p : M)).trans ((congrArg ψ (hθ₀ p)).trans hψ)) x

end HasTimeIndependentFloerTrajectories

end TauCeti.SmoothTwoForm
