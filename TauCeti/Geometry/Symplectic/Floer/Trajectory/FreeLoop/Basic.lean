/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.Topology.Compactness.EventuallyMapsTo
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Floer trajectories between free loops

Let `ω` be a two-form on a manifold `M`, `H` a time-dependent Hamiltonian and `J_t` a family of
almost complex structures. A **Floer cylinder** is a `C¹` map `u : ℝ × ℝ → M` of period one in `t`
that solves the Floer equation

`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`.

A **Floer trajectory** from a loop `x₀` to a loop `x₁` is a Floer cylinder whose loops `u(s, ·)`
converge to `x₀` as `s → -∞` and to `x₁` as `s → ∞`. The loops may lie in any component of the free
loop space of `M`, and nothing is assumed about the energy of `u`: this is the notion used for the
Floer homology of exact manifolds, such as the symplectic homology of a Liouville domain, where the
energy is controlled by an action defined on all loops. The trajectories with contractible loops and
finite energy, used in closed manifolds, are `TauCeti.SmoothTwoForm.IsFloerTrajectory`.

The equation does not depend on `s`, so the translations `u ↦ u(· + c, ·)` act on the trajectories
from `x₀` to `x₁`. The quotient, with the topology induced from the compact-open topology on
`C(ℝ × ℝ, M)`, is the moduli space of trajectories. This file defines these spaces and proves what
needs at most smoothness of `H` and `J` and nondegeneracy of `ω`: no exactness, tameness or
compactness is assumed.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerCylinder ω H J u`: `u` is a Floer cylinder.
* `floerCylinderSpace ω H J Q`: the Floer cylinders with values in `Q`, in `C(ℝ × ℝ, M)`.
* `floerCylinderLoop ω H J Q`: the loop `u(0, ·)` of a Floer cylinder `u`, as a continuous map to
  the free loop space.
* `IsFreeLoopFloerTrajectory ω H J x₀ x₁ u`: `u` is a Floer trajectory from `x₀` to `x₁`.
* `freeLoopFloerTrajectorySpace ω H J x₀ x₁`: the Floer trajectories from `x₀` to `x₁`, in
  `C(ℝ × ℝ, M)`.
* `FreeLoopFloerModuliSpace ω H J x₀ x₁`: the quotient of this space by the translations.

## Main results

* `IsFloerCylinder.contMDiff`: Floer cylinders are smooth, for smooth data and nondegenerate `ω`.
* `isFreeLoopFloerTrajectory_comp_snd`: for nondegenerate `ω`, the stationary cylinder over a
  one-periodic orbit is a Floer trajectory.
* `IsFreeLoopFloerTrajectory.exists_isCompact_forall_mem`: a trajectory has values in a compact
  set.
* `IsFreeLoopFloerTrajectory.tendstoUniformly_atBot`,
  `IsFreeLoopFloerTrajectory.tendstoUniformly_atTop`: the loops of a trajectory converge uniformly
  to its ends.
* `IsFreeLoopFloerTrajectory.eq_of_forall_apply_eq`: a trajectory that does not depend on `s` is the
  stationary cylinder over its ends, which agree.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the spaces of connecting trajectories.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3, on Floer trajectories between all one-periodic orbits in the completion of a Liouville
  domain.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapters 6 and 9, on the space of solutions of the Floer equation and its quotient by the
  translations.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-! ### Floer cylinders -/

/-- **Floer cylinders.** The map `u : ℝ × ℝ → M` is a Floer cylinder for the Hamiltonian `H` and the
almost complex structures `J_t`: it is `C¹`, of period one in `t`, and solves
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`. For smooth data and nondegenerate `ω` such a map is smooth
(`TauCeti.SmoothTwoForm.IsFloerCylinder.contMDiff`). -/
structure IsFloerCylinder (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹`. -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u
  /-- The map has period one in `t`. -/
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  /-- The map solves the Floer equation, `(du - X_H dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {x₀ x₁ : ℝ → M}
  {u : ℝ × ℝ → M}

/-- The translates `(s, t) ↦ u (s + c, t)` of a Floer cylinder are Floer cylinders, since the data
do not depend on `s`. -/
theorem IsFloerCylinder.comp_add (hu : IsFloerCylinder ω H J u) (c : ℝ) :
    IsFloerCylinder ω H J fun z ↦ u (z + (c, 0)) where
  contMDiff_one := hu.contMDiff_one.comp
    ((contDiff_id.add contDiff_const).contMDiff.of_le le_top)
  apply_add_one s t := by simpa using hu.apply_add_one (s + c) t
  isComplexLinearMap z := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) <| by
    have h := hu.isComplexLinearMap (z + (c, 0))
    rwa [Prod.snd_add, add_zero] at h

/-- **Floer cylinders are smooth**, for smooth `H` and `J` and nondegenerate `ω`, by elliptic
regularity. -/
theorem IsFloerCylinder.contMDiff [FiniteDimensional ℝ E] [I.Boundaryless] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hu : IsFloerCylinder ω H J u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u :=
  hω.contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical (n := ⊤) hH hJ
    hu.contMDiff_one hu.isComplexLinearMap

/-- The **space of Floer cylinders** with values in `Q`, a subset of the space `C(ℝ × ℝ, M)` of
continuous maps with the compact-open topology. -/
def floerCylinderSpace (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    Set C(ℝ × ℝ, M) :=
  {u | IsFloerCylinder ω H J u ∧ ∀ z, u z ∈ Q}

@[simp]
theorem mem_floerCylinderSpace {u : C(ℝ × ℝ, M)} :
    u ∈ floerCylinderSpace ω H J Q ↔ IsFloerCylinder ω H J u ∧ ∀ z, u z ∈ Q :=
  Iff.rfl

/-- The translations along `s` preserve the space of Floer cylinders with values in `Q`. -/
theorem isInvariant_translationFlow_floerCylinderSpace :
    IsInvariant (translationFlow ((1, 0) : ℝ × ℝ)) (floerCylinderSpace ω H J Q) := by
  intro c u hu
  rw [mem_floerCylinderSpace, ContinuousMap.coe_translationFlow_one_zero]
  exact ⟨hu.1.comp_add c, fun z ↦ hu.2 _⟩

/-! ### The loop of a Floer cylinder -/

/-- **The loop `u(0, ·)` of a Floer cylinder `u`**, as a continuous map to the free loop space. -/
noncomputable def floerCylinderLoop (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M) :
    C(floerCylinderSpace ω H J Q, C(AddCircle (1 : ℝ), M)) :=
  AddCircle.liftCurry (fun z ↦ z.1.val (0, z.2))
    (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)))
    fun u ↦ (mem_floerCylinderSpace.1 u.property).1.apply_add_one 0

/-- The loop of the cylinder `u` is `t ↦ u(0, t)`. -/
@[simp]
theorem floerCylinderLoop_apply_coe (u : floerCylinderSpace ω H J Q) (t : ℝ) :
    floerCylinderLoop ω H J Q u t = u.val (0, t) :=
  AddCircle.liftCurry_apply_coe ..

/-! ### Floer trajectories between free loops -/

/-- **Floer trajectories between free loops.** The map `u : ℝ × ℝ → M` is a Floer trajectory from
the loop `x₀` to the loop `x₁`: it is a Floer cylinder whose loops `u(s, ·)` converge to `x₀` as
`s → -∞` and to `x₁` as `s → ∞`, locally uniformly. The loops need not be contractible, and no
condition is put on the energy of `u`. -/
structure IsFreeLoopFloerTrajectory (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M)
    (u : ℝ × ℝ → M) : Prop extends IsFloerCylinder ω H J u where
  /-- The loops converge to `x₀` as `s → -∞`, locally uniformly in `t`. -/
  tendsto_atBot : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t))
  /-- The loops converge to `x₁` as `s → ∞`, locally uniformly in `t`. -/
  tendsto_atTop : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))

namespace IsFreeLoopFloerTrajectory

/-- The loops of a Floer trajectory converge pointwise to `x₀` as `s → -∞`. -/
theorem tendsto_apply_atBot (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x₀ t)) :=
  (hu.tendsto_atBot t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The loops of a Floer trajectory converge pointwise to `x₁` as `s → ∞`. -/
theorem tendsto_apply_atTop (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x₁ t)) :=
  (hu.tendsto_atTop t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- A Floer trajectory determines the loop from which it starts. -/
theorem left_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    (hu' : IsFreeLoopFloerTrajectory ω H J y₀ y₁ u) : x₀ = y₀ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atBot t) (hu'.tendsto_apply_atBot t)

/-- A Floer trajectory determines the loop at which it ends. -/
theorem right_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    (hu' : IsFreeLoopFloerTrajectory ω H J y₀ y₁ u) : x₁ = y₁ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atTop t) (hu'.tendsto_apply_atTop t)

/-- The loops of a Floer trajectory converge to `x₀` uniformly as `s → -∞`, after any continuous
map `e` to a uniform space. -/
theorem tendstoUniformly_atBot (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    {F : Type*} [UniformSpace F] {e : M → F} (he : Continuous e) :
    TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x₀) atBot :=
  tendstoUniformly_of_forall_tendsto_prod (u := e ∘ u) one_pos
    (fun s t ↦ congrArg e (hu.apply_add_one s t))
    fun t ↦ (he.tendsto _).comp (hu.tendsto_atBot t)

/-- The loops of a Floer trajectory converge to `x₁` uniformly as `s → ∞`, after any continuous
map `e` to a uniform space. -/
theorem tendstoUniformly_atTop (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    {F : Type*} [UniformSpace F] {e : M → F} (he : Continuous e) :
    TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x₁) atTop :=
  tendstoUniformly_of_forall_tendsto_prod (u := e ∘ u) one_pos
    (fun s t ↦ congrArg e (hu.apply_add_one s t))
    fun t ↦ (he.tendsto _).comp (hu.tendsto_atTop t)

/-- The translates `(s, t) ↦ u (s + c, t)` of a Floer trajectory are Floer trajectories between the
same loops, since the data do not depend on `s`. -/
theorem comp_add (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) (c : ℝ) :
    IsFreeLoopFloerTrajectory ω H J x₀ x₁ fun z ↦ u (z + (c, 0)) where
  toIsFloerCylinder := hu.toIsFloerCylinder.comp_add c
  tendsto_atBot t := (hu.tendsto_atBot t).comp <|
    ((tendsto_atBot_add_const_right atBot c tendsto_id).prodMap tendsto_id).congr fun z ↦
      Prod.ext (by simp) (by simp)
  tendsto_atTop t := (hu.tendsto_atTop t).comp <|
    ((tendsto_atTop_add_const_right atTop c tendsto_id).prodMap tendsto_id).congr fun z ↦
      Prod.ext (by simp) (by simp)

/-- A Floer trajectory which does not depend on `s` starts and ends at the same loop, and is the
stationary cylinder over it. -/
theorem eq_of_forall_apply_eq [T2Space M] (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    (hst : ∀ s t, u (s, t) = u (0, t)) :
    x₀ = x₁ ∧ u = fun z ↦ x₀ z.2 := by
  have h₀ (t : ℝ) : x₀ t = u (0, t) := tendsto_nhds_unique (hu.tendsto_apply_atBot t)
    (tendsto_const_nhds.congr fun s ↦ (hst s t).symm)
  have h₁ (t : ℝ) : x₁ t = u (0, t) := tendsto_nhds_unique (hu.tendsto_apply_atTop t)
    (tendsto_const_nhds.congr fun s ↦ (hst s t).symm)
  exact ⟨funext fun t ↦ (h₀ t).trans (h₁ t).symm, funext fun z ↦ (hst z.1 z.2).trans (h₀ z.2).symm⟩

/-- **A Floer trajectory has values in a compact set**, since it is periodic in `t` and its loops
converge locally uniformly at both ends. -/
theorem exists_isCompact_forall_mem [WeaklyLocallyCompactSpace M]
    (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) : ∃ K, IsCompact K ∧ ∀ z, u z ∈ K := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨K₀, hK₀, h₀⟩ := hI.exists_isCompact_eventually_mapsTo (g := fun s t ↦ u (s, t))
    fun t _ ↦ hu.tendsto_atBot t
  obtain ⟨K₁, hK₁, h₁⟩ := hI.exists_isCompact_eventually_mapsTo (g := fun s t ↦ u (s, t))
    fun t _ ↦ hu.tendsto_atTop t
  obtain ⟨a, ha⟩ := eventually_atBot.1 h₀
  obtain ⟨b, hb⟩ := eventually_atTop.1 h₁
  refine ⟨K₀ ∪ K₁ ∪ u '' Icc a b ×ˢ Icc 0 1, (hK₀.union hK₁).union
    ((isCompact_Icc.prod isCompact_Icc).image hu.contMDiff_one.continuous), fun ⟨s, t⟩ ↦ ?_⟩
  -- By periodicity in `t`, it is enough to consider `t ∈ [0, 1)`.
  obtain ⟨t', ht', heq⟩ := Periodic.exists_mem_Ico₀ (f := fun t ↦ u (s, t))
    (fun t ↦ hu.apply_add_one s t) one_pos t
  rw [heq]
  rcases le_or_gt s a with hsa | has
  · exact .inl (.inl (ha s hsa (Ico_subset_Icc_self ht')))
  rcases le_or_gt b s with hbs | hsb
  · exact .inl (.inr (hb s hbs (Ico_subset_Icc_self ht')))
  · exact .inr ⟨(s, t'), ⟨⟨has.le, hsb.le⟩, Ico_subset_Icc_self ht'⟩, rfl⟩

/-- A Floer trajectory between different loops depends on `s`. -/
theorem exists_apply_ne [T2Space M] (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u)
    (hne : x₀ ≠ x₁) : ∃ s t, u (s, t) ≠ u (0, t) := by
  by_contra! hst
  exact hne (hu.eq_of_forall_apply_eq hst).1

end IsFreeLoopFloerTrajectory

/-- **The stationary trajectory.** For nondegenerate `ω`, the stationary cylinder `(s, t) ↦ x t`
over a one-periodic orbit `x` of `H` is a Floer trajectory from `x` to itself. -/
theorem isFreeLoopFloerTrajectory_comp_snd [FiniteDimensional ℝ E] [I.Boundaryless]
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {x : ℝ → M}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    IsFreeLoopFloerTrajectory ω H J x x fun z ↦ x z.2 where
  contMDiff_one := (hω.contMDiff_of_forall_hasMFDerivAt_hamiltonianVectorField 0
    (by simpa using hH) (mem_periodicSolutions.1 hx).1).comp contDiff_snd.contMDiff
  apply_add_one _ t := periodic_of_mem_periodicSolutions hx t
  isComplexLinearMap z :=
    isComplexLinearMap_perturbedMFDeriv_comp_snd_of_mem_periodicSolutions hx z _
  tendsto_atBot t := ((continuous_of_mem_periodicSolutions hx).tendsto t).comp tendsto_snd
  tendsto_atTop t := ((continuous_of_mem_periodicSolutions hx).tendsto t).comp tendsto_snd

/-! ### The moduli space -/

/-- The **space of Floer trajectories** from `x₀` to `x₁`, two loops which need not be contractible:
a subset of the space `C(ℝ × ℝ, M)` of continuous maps with the compact-open topology. -/
def freeLoopFloerTrajectorySpace (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M) :
    Set C(ℝ × ℝ, M) :=
  {u | IsFreeLoopFloerTrajectory ω H J x₀ x₁ u}

@[simp]
theorem mem_freeLoopFloerTrajectorySpace {u : C(ℝ × ℝ, M)} :
    u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁ ↔ IsFreeLoopFloerTrajectory ω H J x₀ x₁ u :=
  Iff.rfl

/-- A Floer trajectory with values in `Q` is a point of the space of Floer cylinders with values in
`Q`. -/
theorem IsFreeLoopFloerTrajectory.mem_floerCylinderSpace {u : C(ℝ × ℝ, M)}
    (hu : IsFreeLoopFloerTrajectory ω H J x₀ x₁ u) (huQ : ∀ z, u z ∈ Q) :
    u ∈ floerCylinderSpace ω H J Q :=
  ⟨hu.toIsFloerCylinder, huQ⟩

/-- If all Floer trajectories from `x₀` to `x₁` have values in `Q`, then their space is contained
in the space of Floer cylinders with values in `Q`. -/
theorem freeLoopFloerTrajectorySpace_subset_floerCylinderSpace
    (huQ : ∀ u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁, ∀ z, u z ∈ Q) :
    freeLoopFloerTrajectorySpace ω H J x₀ x₁ ⊆ floerCylinderSpace ω H J Q :=
  fun u hu ↦ IsFreeLoopFloerTrajectory.mem_floerCylinderSpace hu (huQ u hu)

/-- The translations along `s` preserve the space of Floer trajectories. -/
theorem isInvariant_translationFlow_freeLoopFloerTrajectorySpace :
    IsInvariant (translationFlow ((1, 0) : ℝ × ℝ))
      (freeLoopFloerTrajectorySpace ω H J x₀ x₁) := by
  intro c u hu
  rw [mem_freeLoopFloerTrajectorySpace, ContinuousMap.coe_translationFlow_one_zero]
  exact hu.comp_add c

/-- The **moduli space of Floer trajectories** from `x₀` to `x₁`, two loops which need not be
contractible: the quotient of the space of Floer trajectories by the translations `u ↦ u(· + c, ·)`,
with the quotient topology. -/
abbrev FreeLoopFloerModuliSpace (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M) : Type _ :=
  Quotient (Flow.orbitRelOn (translationFlow ((1, 0) : ℝ × ℝ))
    (freeLoopFloerTrajectorySpace ω H J x₀ x₁))

/-- Two Floer trajectories have the same class in the moduli space exactly when one is a translate
of the other. -/
theorem FreeLoopFloerModuliSpace.mk_eq_mk_iff {u v : freeLoopFloerTrajectorySpace ω H J x₀ x₁} :
    (Quotient.mk _ u : FreeLoopFloerModuliSpace ω H J x₀ x₁) = Quotient.mk _ v ↔
      ∃ s : ℝ, translationFlow ((1, 0) : ℝ × ℝ) s v.val = u.val :=
  Quotient.eq.trans (Flow.orbitRelOn_apply _ _)

end TauCeti.SmoothTwoForm
