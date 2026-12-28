/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Smooth
import TauCeti.Topology.Homotopy.CylinderLoops

/-!
# Contractible ends of Floer cylinders

The loops of a map of the cylinder which converges at an end to a loop `γ` are freely homotopic to
`γ`, so they are contractible exactly when `γ` is. For a Floer trajectory in a closed manifold it
follows that both ends are contractible orbits, whether or not the manifold is weakly exact, and
that contractibility passes along a chain of trajectories. The levels into which Floer solutions
break are found as solutions between orbits, of which only the last is known to be contractible;
this is what makes them Floer trajectories, which have contractible loops by definition.

## Main results

* `TauCeti.mem_contractiblePeriodicSolutions_iff_exists_isCap`: a one-periodic orbit is contractible
  exactly when it bounds a disc (`TauCeti.IsCap`).
* `TauCeti.exists_isCap_iff_of_tendsto_atTop`: the loops of a cylinder are contractible exactly when
  its limit loop is.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.left_mem_contractiblePeriodicSolutions`,
  `TauCeti.SmoothTwoForm.IsFloerTrajectory.right_mem_contractiblePeriodicSolutions`: the ends of a
  Floer trajectory are contractible orbits.
* `TauCeti.SmoothTwoForm.IsFloerTrajectory.of_right_mem_contractiblePeriodicSolutions`: a
  finite-energy solution whose right end is a contractible orbit is a Floer trajectory.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti

section Loops

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

/-- If the loops of a cylinder `u` converge to a loop `γ` as `s → ∞`, the loop of `u` at any height
is null-homotopic exactly when `γ` is: the part of `u` above this height is a free homotopy between
them. -/
private theorem homotopic_refl_iff_of_tendsto_cylinderLoops (hu : Continuous u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) {b : X} {γ : Path b b}
    (h : Tendsto (cylinderLoops u hu) atTop (𝓝 γ.toContinuousMap)) (L : ℝ) {z : X} {η : Path z z}
    (hη : ∀ t : unitInterval, η t = u (L, t)) :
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

end Loops

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

/-- **Contractible orbits bound discs.** A one-periodic orbit of a smooth time-dependent vector
field is contractible exactly when it has a cap. -/
theorem mem_contractiblePeriodicSolutions_iff_exists_isCap {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions X 1) :
    x ∈ contractiblePeriodicSolutions X 1 ↔ ∃ w, IsCap I w x := by
  have hxp := periodic_of_mem_periodicSolutions hx
  constructor
  · intro h
    have hxs := contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
      (mem_periodicSolutions.1 hx).1
    obtain ⟨w, -, hw⟩ := exists_isCap_of_homotopic_const (n := ⊤) hxs hxp
      (orbitLoop_apply ⟨x, h⟩) (by simp) (orbitLoop_homotopic_refl ⟨x, h⟩)
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    exact mem_contractiblePeriodicSolutions.2 ⟨hx, (hxp.exists_nullhomotopic_iff_loop_homotopic_refl
      (continuous_of_mem_periodicSolutions hx) 0).2 (hw.homotopic_refl fun t ↦ by simp)⟩

/-- **The loops of a cylinder are contractible exactly when its limit loop is.** Let `u` be a smooth
map of period one in `t` whose loops converge to a smooth loop `x` as `s → ∞`, locally uniformly in
`t`. Then `x` has a cap exactly when the loop of `u` at a given height has one. -/
theorem exists_isCap_iff_of_tendsto_atTop {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) x) (hxp : Periodic x 1)
    (hlim : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) (s : ℝ) :
    (∃ w, IsCap I w x) ↔ ∃ w, IsCap I w fun t ↦ u (s, t) := by
  have hus : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) fun t ↦ u (s, t) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have key {y : ℝ → M} (hy : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) y) (hyp : Periodic y 1) :
      (∃ w, IsCap I w y) ↔ (hyp.loop hy.continuous 0).Homotopic (Path.refl (y 0)) := by
    have hloop (t : unitInterval) : hyp.loop hy.continuous 0 t = y t := by simp
    refine ⟨fun ⟨w, hw⟩ ↦ hw.homotopic_refl hloop, fun h ↦ ?_⟩
    obtain ⟨w, -, hw⟩ := exists_isCap_of_homotopic_const hy hyp hloop (by simp) h
    exact ⟨w, hw⟩
  rw [key hx hxp, key hus (hper s)]
  refine homotopic_refl_iff_of_tendsto_cylinderLoops hu.continuous hper
    (tendsto_cylinderLoops_of_forall_tendsto _ fun t ↦ ?_) s
    fun t ↦ (Periodic.loop_apply _ _ _ _).trans (by simp)
  have h := (hlim t).comp (tendsto_id.prodMap (continuous_subtypeVal.tendsto t))
  rw [show (hxp.loop hx.continuous 0).toContinuousMap t = x t by simp]
  exact h

end TauCeti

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
    x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH
  have hx := hu.right_mem_periodicSolutions hω hH hHper hJ hJper hJt
  have hxs := contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
    (mem_periodicSolutions.1 hx).1
  exact (mem_contractiblePeriodicSolutions_iff_exists_isCap hX hx).2 <|
    (exists_isCap_iff_of_tendsto_atTop (hu.contMDiff hω hH hJ) hu.apply_add_one hxs
      (periodic_of_mem_periodicSolutions hx) hu.tendsto_atTop 0).2
        (hu.exists_isCap_apply hω hH hJ 0)

/-- **A Floer trajectory starts at a contractible orbit**, in every closed manifold. -/
theorem left_mem_contractiblePeriodicSolutions (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    x₀ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH
  have hx := hu.left_mem_periodicSolutions hω hH hHper hJ hJper hJt
  have hxs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) x₀ :=
    contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hx).1
  -- Run backwards, the trajectory ends at the reversed orbit.
  have hu' := hu.comp_neg hHper
  obtain ⟨w, hw⟩ := hu.exists_isCap_apply hω hH hJ 0
  obtain ⟨w', hw'⟩ := (exists_isCap_iff_of_tendsto_atTop
    ((hu.contMDiff hω hH hJ).comp contDiff_neg.contMDiff) hu'.apply_add_one
    (hxs.comp contDiff_neg.contMDiff) (periodic_of_mem_periodicSolutions hx).comp_neg
    hu'.tendsto_atTop 0).2 ⟨_, by simpa using hw.comp_prodMap_id_one_sub⟩
  exact (mem_contractiblePeriodicSolutions_iff_exists_isCap hX hx).2
    ⟨_, by simpa using hw'.comp_prodMap_id_one_sub⟩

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
  exact ⟨hu, hper, hfl, hint, ⟨0, (exists_isCap_iff_of_tendsto_atTop
    (hω.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (n := ⊤) hH hJ hu hfl) hper
    (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hx).1)
    (periodic_of_mem_periodicSolutions hx) htop 0).1
      ((mem_contractiblePeriodicSolutions_iff_exists_isCap hX hx).1 hx₁)⟩, hbot, htop⟩

end TauCeti.SmoothTwoForm.IsFloerTrajectory
