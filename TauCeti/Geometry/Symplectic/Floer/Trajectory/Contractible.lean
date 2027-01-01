/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic

/-!
# Contractible ends of Floer trajectories

The loops of a map of the cylinder which converges at an end to a loop `γ` are freely homotopic to
`γ`, so they are contractible exactly when `γ` is (`TauCeti.exists_isCap_iff_of_tendsto_atTop`). For
a Floer trajectory in a closed manifold it follows that both ends are contractible orbits, whether
or not the manifold is weakly exact, and that contractibility passes along a chain of trajectories.
The levels into which Floer solutions break are found as solutions between orbits, of which only the
last is known to be contractible; this is what makes them Floer trajectories, which have
contractible loops by definition.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.left_mem_contractiblePeriodicSolutions`,
  `TauCeti.SmoothTwoForm.IsFloerTrajectory.right_mem_contractiblePeriodicSolutions`: the ends of a
  Floer trajectory are contractible orbits.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.of_right_mem_contractiblePeriodicSolutions`: a
  finite-energy solution whose right end is a contractible orbit is a Floer trajectory.
* `TauCeti.SmoothTwoForm.isFloerTrajectory_iff_isFiniteEnergyContinuationCylinder`: for data
  independent of `s`, the continuation cylinders ending at a contractible orbit are the Floer
  trajectories.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.forall_of_chain`: a chain of finite-energy solutions
  whose last end is a contractible orbit consists of Floer trajectories between contractible orbits.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerTrajectory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}
  (hω : ω.IsNondegenerate)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
include hω hH hHper hJ hJper hJt

/-- **A Floer trajectory ends at a contractible orbit**, in every closed manifold. -/
theorem right_mem_contractiblePeriodicSolutions (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (mem_contractiblePeriodicSolutions_iff_exists_isCap
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (hu.right_mem_periodicSolutions hω hH hHper hJ hJper hJt)).2
      (hu.exists_isCap_right hω hH hHper hJ hJper hJt)

/-- **A Floer trajectory starts at a contractible orbit**, in every closed manifold. -/
theorem left_mem_contractiblePeriodicSolutions (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₀ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  (mem_contractiblePeriodicSolutions_iff_exists_isCap
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (hu.left_mem_periodicSolutions hω hH hHper hJ hJper hJt)).2
      (hu.exists_isCap_left hω hH hHper hJ hJper hJt)

omit [CompactSpace M] hHper hJper hJt in
/-- **A finite-energy solution ending at a contractible orbit is a Floer trajectory.** Its loops are
freely homotopic to the orbit, so they are contractible, as the definition of a Floer trajectory
requires. This is how contractibility passes back along the levels of a broken limit. -/
theorem of_right_mem_contractiblePeriodicSolutions (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (univ ×ˢ Ico 0 1)) (hbot : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (htop : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t)))
    (hx₁ : x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    IsFloerTrajectory ω H J x₀ x₁ u := by
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH
  have hx := contractiblePeriodicSolutions_subset hx₁
  exact ⟨⟨⟨hu, hper, hfl⟩, hbot, htop⟩, hint, ⟨0, (exists_isCap_iff_of_tendsto_atTop
    (hω.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (n := ⊤) hH hJ hu hfl) hper
    (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hx).1)
    (periodic_of_mem_periodicSolutions hx) htop 0).1
      ((mem_contractiblePeriodicSolutions_iff_exists_isCap hX hx).1 hx₁)⟩⟩

omit [CompactSpace M] hHper hJper hJt in
/-- **Continuation cylinders of data independent of `s` are Floer trajectories.** Let `H_t` and
`J_t` be smooth. The continuation cylinders of the constant data from `x₀` to `x₁`, where `x₁` is a
contractible one-periodic orbit of `H`, are the Floer trajectories from `x₀` to `x₁`. The
contractibility is needed, since the loops of a Floer trajectory are contractible by definition. -/
theorem _root_.TauCeti.SmoothTwoForm.isFloerTrajectory_iff_isFiniteEnergyContinuationCylinder
    (hx₁ : x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    IsFloerTrajectory ω H J x₀ x₁ u ↔
      IsFiniteEnergyContinuationCylinder ω (fun z ↦ H z.2) (fun z ↦ J z.2) x₀ x₁ u :=
  ⟨toIsFiniteEnergyContinuationCylinder, fun hu ↦
    of_right_mem_contractiblePeriodicSolutions hω hH hJ hu.contMDiff_one hu.apply_add_one
      hu.isComplexLinearMap hu.integrableOn hu.tendsto_atBot hu.tendsto_atTop hx₁⟩

/-- **A chain of finite-energy solutions ending at a contractible orbit consists of Floer
trajectories.** Contractibility passes back along the chain, so all the loops `γ j` between which
the solutions `w i` run are contractible orbits, and every `w i` is a Floer trajectory. -/
theorem forall_of_chain {m : ℕ} {γ : Fin (m + 1) → ℝ → M} {w : Fin m → ℝ × ℝ → M}
    (hw : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (w i)) (hper : ∀ i s t, w i (s, t + 1) = w i (s, t))
    (hfl : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (w i z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z).toLinearMap)
    (hint : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i))
      (univ ×ˢ Ico 0 1))
    (hbot : ∀ i t, Tendsto (w i) (atBot ×ˢ 𝓝 t) (𝓝 (γ i.castSucc t)))
    (htop : ∀ i t, Tendsto (w i) (atTop ×ˢ 𝓝 t) (𝓝 (γ i.succ t)))
    (hγ : γ (Fin.last m) ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (∀ j, γ j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      ∀ i, IsFloerTrajectory ω H J (γ i.castSucc) (γ i.succ) (w i) := by
  have hw' (i : Fin m) := of_right_mem_contractiblePeriodicSolutions hω hH hJ
    (hw i) (hper i) (hfl i) (hint i) (hbot i) (htop i)
  have h (j : Fin (m + 1)) :
      γ j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
    induction j using Fin.reverseInduction with
    | last => exact hγ
    | cast i hi => exact (hw' i hi).left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt
  exact ⟨h, fun i ↦ hw' i (h _)⟩

end TauCeti.SmoothTwoForm.IsFloerTrajectory
