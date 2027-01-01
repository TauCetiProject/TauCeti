/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Chain
public import TauCeti.Dynamics.Flow.BrokenOrbit.Space
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Exact
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.CylinderSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Interval.Set.Infinite

/-!
# Compactified moduli spaces of Floer trajectories in an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, `H` a
smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex structures tamed by
`ω`. Suppose that all Floer trajectories have values in one compact set `Q ⊆ M`, as the maximum
principle provides in the completion of a Liouville domain, and that the one-periodic orbits of `H`
are isolated, as they are when they are nondegenerate. The orbits need not be contractible. A
sequence of Floer trajectories from `x₀` to `x₁`, taken modulo translation, may break into finitely
many trajectories through intermediate orbits. This file constructs the compact space obtained by
adding all these broken trajectories, in every index difference, and describes its boundary.

A *broken trajectory* from `x₀` to `x₁` is a chain of loops `x₀ = x 0, x 1, …, x k = x₁`,
consecutive ones distinct, with a Floer trajectory from `x j` to `x (j + 1)` for each `j`
(`TauCeti.SmoothTwoForm.IsBrokenFreeLoopFloerTrajectory`). The action
`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` (`TauCeti.exactLoopAction`) drops strictly along each
component. As in the closed case (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification`),
representatives modulo translation are chosen by a family of *levels* `c i ∈ ℝ`, none of them the
action of a one-periodic orbit: a broken trajectory is recorded by the family of the translates
`w i` of its components whose loop at `s = 0` has action `c i`, for the levels strictly between the
actions of `x₁` and `x₀`. The compactified moduli space
(`TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpace`) is the set of these records, a subspace
of a product of spaces `C(ℝ × ℝ, M)` with the compact-open topology. Nothing is lost in passing to
records if the levels separate the actions of the orbits, and finitely many such levels exist
(`TauCeti.SmoothTwoForm.exists_finite_separating_exactLoopAction`).

The hypothesis that all trajectories lie in `Q` includes the stationary ones, so that all
one-periodic orbits lie in `Q`. As they are isolated, there are finitely many of them
(`TauCeti.SmoothTwoForm.finite_periodicSolutions_of_forall_isFreeLoopFloerTrajectory_mem`).

The Floer trajectories with values in a given set `Q`, up to translation, are also the orbits of the
translation flow on the space of Floer cylinders with values in `Q`
(`TauCeti.SmoothTwoForm.floerCylinderFlow`). The action of the loop at `s = 0` decreases strictly
along the orbits that are not rest points. So the broken Floer trajectories with values in `Q` are
the broken orbits of this flow, recorded on levels of the action (`Flow.brokenOrbitSpace`). This
space is defined without assuming that all Floer trajectories have values in `Q`.

No transversality is assumed. Accordingly nothing is said here about manifold charts of the
compactified space, or about which broken trajectories are limits of unbroken ones.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBrokenFreeLoopFloerTrajectory`: broken Floer trajectories between free loops.
* `freeLoopFloerTrajectoryRecords`, `freeLoopFloerBrokenTrajectorySpace`: the records of unbroken
  trajectories, and the compactified moduli space.
* `freeLoopFloerBrokenTrajectorySpaceBoundary`: its boundary, the broken trajectories that are not
  unbroken.
* `freeLoopFloerBrokenTrajectorySpaceComp`: the composition maps, which put broken trajectories end
  to end.
* `freeLoopFloerBrokenTrajectorySpaceOrbitComp`: the composition maps, for all triples of orbits.
* `freeLoopFloerModuliSpaceRecord`: the map from `FreeLoopFloerModuliSpace ω H J x₀ x₁` to its
  compactification.
* `floerBrokenCylinderSpace`: the space of broken Floer trajectories with values in `Q`, as broken
  orbits of the translation flow, recorded on levels of the action.
* `IsNondegenerate.IsSeparatedFloerData`: exact Floer data on a compact set `Q` with finitely many
  orbits, and levels that avoid and separate their actions.
* `IsNondegenerate.IsSeparatedFloerData.brokenCylinderComp`: the composition maps of the spaces of
  broken Floer trajectories with values in `Q`, between the rest points of the translation flow.

## Main results

* `isCompact_freeLoopFloerBrokenTrajectorySpace`: the compactified moduli space is compact.
* `isClosedEmbedding_freeLoopFloerBrokenTrajectorySpaceComp`,
  `freeLoopFloerBrokenTrajectorySpaceComp_assoc`: the composition maps are closed embeddings, and
  associative.
* `freeLoopFloerBrokenTrajectorySpaceBoundary_eq_iUnion`: the boundary is the union of the images of
  the composition maps.
* `mem_freeLoopFloerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem`: a broken trajectory
  splits at its first breaking point.
* `isOpenEmbedding_freeLoopFloerModuliSpaceRecord`, `range_freeLoopFloerModuliSpaceRecord`: the
  moduli space is an open subspace of its compactification, the complement of the boundary.
* `IsNondegenerate.exactLoopAction_floerCylinderFlow_lt`: the action decreases strictly along the
  translation flow on Floer cylinders, away from its rest points. For compact `Q` it is also
  continuous, by `IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`.
* `IsNondegenerate.exists_finite_isSeparatedFloerData`: finitely many separating levels exist.
* `IsNondegenerate.IsSeparatedFloerData.brokenCylinderComp_assoc`: the composition maps of the
  spaces of broken Floer trajectories with values in `Q` are associative.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the translations of the space of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9, on the compactness of spaces of Floer trajectories.
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces of every dimension and their
  product faces.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer trajectories in the completion of a Liouville domain).
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-! ### Broken trajectories and their records -/

/-- **Broken Floer trajectories between free loops.** The maps `z j` form a broken Floer trajectory
through the loops `x 0, x 1, …, x k`, which need not be contractible: consecutive loops are
distinct, and `z j` is a Floer trajectory from `x j` to `x (j + 1)`. The case `k = 0` is allowed: it
is a single arbitrary loop `x 0`. -/
abbrev IsBrokenFreeLoopFloerTrajectory (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) {k : ℕ}
    (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)) : Prop :=
  Flow.IsOrbitChain (fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b) x z

/-- The levels of the family `c` strictly between the actions of the loops `x₁` and `x₀`, for the
primitive `α`. -/
noncomputable abbrev freeLoopFloerLevels {ι : Type*} (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (c : ι → ℝ) (x₀ x₁ : ℝ → M) : Set ι :=
  c ⁻¹' Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)

/-- **The records of unbroken trajectories** from `x₀` to `x₁ ≠ x₀`: the families `w` of maps,
indexed by the levels of `c` between the actions of `x₁` and `x₀`, for which there is one Floer
trajectory from `x₀` to `x₁` such that each `w i` is its translate whose loop at `s = 0` has action
`c i`. -/
noncomputable def freeLoopFloerTrajectoryRecords {ι : Type*} (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  Flow.unbrokenRecords (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) (exactLoopAction α.val H)
    (fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b) c x₀ x₁

/-- **The compactified moduli space of Floer trajectories** from `x₀` to `x₁ ≠ x₀`, two loops which
need not be contractible: the records of the broken trajectories. A broken trajectory from `x₀` to
`x₁` is recorded, on the levels of `c` between the actions of `x₁` and `x₀`, by the family of the
translates `w i` of its components whose loop at `s = 0` has action `c i`. It is empty if
`x₀ = x₁`. -/
noncomputable def freeLoopFloerBrokenTrajectorySpace {ι : Type*} (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  Flow.brokenRecords (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) (exactLoopAction α.val H)
    (fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b) c x₀ x₁

/-- **The boundary of the compactified moduli space**: its broken trajectories that are not
unbroken. -/
noncomputable def freeLoopFloerBrokenTrajectorySpaceBoundary {ι : Type*} (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :=
  Flow.brokenRecordsBoundary (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) (exactLoopAction α.val H)
    (fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b) c x₀ x₁

variable {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {x₀ x₁ q : ℝ → M}
  {ι : Type*} {c : ι → ℝ}

/-- Membership in the records of unbroken trajectories. -/
theorem mem_freeLoopFloerTrajectoryRecords
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ u ∈ freeLoopFloerTrajectorySpace ω H J x₀ x₁, ∀ i,
        exactLoopAction α.val H (fun t ↦ w i (0, t)) = c i ∧
          ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w i :=
  Flow.mem_unbrokenRecords

/-- Membership in the compactified moduli space. -/
theorem mem_freeLoopFloerBrokenTrajectorySpace
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ (k : ℕ) (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)),
        IsBrokenFreeLoopFloerTrajectory ω H J x z ∧ x 0 = x₀ ∧ x (Fin.last k) = x₁ ∧ ∀ i,
          exactLoopAction α.val H (fun t ↦ w i (0, t)) = c i ∧
            ∃ j s, translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i :=
  Flow.mem_brokenRecords

/-- Membership in the boundary of the compactified moduli space. -/
@[simp]
theorem mem_freeLoopFloerBrokenTrajectorySpaceBoundary
    {w : freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁} :
    w ∈ freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x₀ x₁ ↔
      w.val ∉ freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁ :=
  Flow.mem_brokenRecordsBoundary

/-- The compactified moduli space from a loop to itself is empty. -/
@[simp]
theorem freeLoopFloerBrokenTrajectorySpace_self (x : ℝ → M) :
    freeLoopFloerBrokenTrajectorySpace ω α H J c x x = ∅ :=
  Flow.brokenRecords_self x

/-- **Unbroken trajectories are broken trajectories** with one component. -/
theorem freeLoopFloerTrajectoryRecords_subset_freeLoopFloerBrokenTrajectorySpace :
    freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁ ⊆
      freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁ :=
  Flow.unbrokenRecords_subset_brokenRecords

/-! ### Composition maps -/

section Comp

/-- **Putting two records together.** If the action of `q` lies strictly between those of `x₁` and
`x₀` and is not a level, a point of the compactified moduli space from `x₀` to `q` and one from `q`
to `x₁` give a point of the compactified moduli space from `x₀` to `x₁`. -/
theorem concatLevelRecords_mem_freeLoopFloerBrokenTrajectorySpace
    (hq : ∀ i, c i ≠ exactLoopAction α.val H q)
    (h : exactLoopAction α.val H q ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀))
    {w₁ : freeLoopFloerLevels α H c x₀ q → C(ℝ × ℝ, M)}
    {w₂ : freeLoopFloerLevels α H c q x₁ → C(ℝ × ℝ, M)}
    (h₁ : w₁ ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q)
    (h₂ : w₂ ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁) :
    concatLevelRecords c hq w₁ w₂ ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁ :=
  Flow.concatLevelRecords_mem_brokenRecords hq h h₁ h₂

/-- **The composition maps of the compactified moduli spaces.** If the action of `q` lies strictly
between those of `x₁` and `x₀` and is not a level, a broken trajectory from `x₀` to `q` followed by
one from `q` to `x₁` is a broken trajectory from `x₀` to `x₁`. -/
noncomputable def freeLoopFloerBrokenTrajectorySpaceComp (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hq : ∀ i, c i ≠ exactLoopAction α.val H q)
    (h : exactLoopAction α.val H q ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)) :
    C(freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q ×
        freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁,
      freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :=
  Flow.brokenRecordsComp _ _ _ hq h

variable (hq : ∀ i, c i ≠ exactLoopAction α.val H q)
  (h : exactLoopAction α.val H q ∈ Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_freeLoopFloerBrokenTrajectorySpaceComp_apply
    (p : freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q ×
      freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁) :
    (freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq h p).val =
      concatLevelRecords c hq p.1.val p.2.val :=
  Flow.coe_brokenRecordsComp_apply hq h p

/-- The composition maps are injective. -/
theorem injective_freeLoopFloerBrokenTrajectorySpaceComp :
    Injective (freeLoopFloerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω α H J hq h) :=
  (Flow.isEmbedding_brokenRecordsComp hq h).injective

/-- **The composition maps are associative.** -/
theorem freeLoopFloerBrokenTrajectorySpaceComp_assoc {q' : ℝ → M}
    (hq' : ∀ i, c i ≠ exactLoopAction α.val H q')
    (h' : exactLoopAction α.val H q' ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H q))
    (u : freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q)
    (v : freeLoopFloerBrokenTrajectorySpace ω α H J c q q')
    (w : freeLoopFloerBrokenTrajectorySpace ω α H J c q' x₁) :
    freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq' ⟨h'.1, h'.2.trans h.2⟩
        (freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq ⟨h'.2, h.2⟩ (u, v), w) =
      freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq h
        (u, freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq' h' (v, w)) :=
  Flow.brokenRecordsComp_assoc hq h hq' h' u v w

end Comp

/-- **Separating levels exist.** If `H` has finitely many one-periodic orbits, there is a finite set
of levels that contains no action of one of them and contains a level between any two different
ones. -/
theorem exists_finite_separating_exactLoopAction
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite)
    (α : SmoothForm I M ℝ 1) :
    ∃ C : Set ℝ, C.Finite ∧
      (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        exactLoopAction α.val H x ∉ C) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          exactLoopAction α.val H x < exactLoopAction α.val H y →
            (C ∩ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y)).Nonempty := by
  obtain ⟨C, hC, hdisj, hsep⟩ :=
    (hfin.image (exactLoopAction α.val H)).exists_finite_disjoint_inter_Ioo_nonempty
  exact ⟨C, hC, fun x hx ↦ disjoint_right.1 hdisj (mem_image_of_mem _ hx),
    fun x hx y hy ↦ hsep _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)⟩

/-! ### Broken trajectories as broken orbits of the translation flow -/

/-- **The space of broken Floer trajectories** with values in `Q` between two Floer cylinders `p`
and `q`, which are stationary if the space is not empty: the space of broken orbits of the
translation flow, recorded on the levels `c` of the action. -/
noncomputable abbrev floerBrokenCylinderSpace {ι : Type*} (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (c : ι → ℝ) (p q : floerCylinderSpace ω H J Q) :=
  Flow.brokenOrbitSpace (floerCylinderFlow ω H J Q)
    (fun u ↦ exactLoopAction α.val H fun t ↦ u.val (0, t)) c p q

/-- **The action decreases strictly along the translation flow on Floer cylinders**, away from its
rest points. -/
theorem IsNondegenerate.exactLoopAction_floerCylinderFlow_lt [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M] (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : floerCylinderSpace ω H J Q)
    (c : ℝ) (hc : 0 < c) (hu : floerCylinderFlow ω H J Q c u ≠ u) :
    exactLoopAction α.val H (fun t ↦ (floerCylinderFlow ω H J Q c u).val (0, t)) <
      exactLoopAction α.val H fun t ↦ u.val (0, t) := by
  have hns : ∃ s t, u.val (s, t) ≠ u.val (0, t) := by
    by_contra! hst
    exact hu (forall_floerCylinderFlow_eq_iff.2 hst c)
  simpa using (mem_floerCylinderSpace.1 u.property).1.strictAnti_exactLoopAction hω hα hH hJ hJt
    hns hc

/-! ### Exact Floer data with separating levels -/

section SeparatedFloerData

variable [FiniteDimensional ℝ E]

/-- **Exact Floer data with separating levels.** The form `ω = dα` is exact, the set `Q` is compact
and contains finitely many one-periodic orbits of the smooth Hamiltonian `H`, the almost complex
structures `J` are smooth and tamed by `ω`, and the levels `c` avoid and separate the actions of the
orbits in `Q`. -/
structure IsNondegenerate.IsSeparatedFloerData (hω : ω.IsNondegenerate) (α : SmoothForm I M ℝ 1)
    (H : ℝ → M → ℝ) (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (c : ι → ℝ) : Prop where
  /-- The form is exact, with primitive `α`. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- The set `Q` is compact. -/
  isCompact : IsCompact Q
  /-- The Hamiltonians are smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)
  /-- The almost complex structures are smooth in the charts of `M`. -/
  contDiffOn : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)
  /-- There are finitely many one-periodic orbits in `Q`. -/
  finite : {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q}.Finite
  /-- No level is the action of an orbit in `Q`. -/
  level_ne : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    (∀ t, x t ∈ Q) → ∀ i, c i ≠ exactLoopAction α.val H x
  /-- There is a level between any two different actions of orbits in `Q`. -/
  exists_level_mem_Ioo : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    (∀ t, x t ∈ Q) → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      (∀ t, y t ∈ Q) → exactLoopAction α.val H x < exactLoopAction α.val H y →
        ∃ i, c i ∈ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y)

/-- **Separating levels exist**, and finitely many are enough. -/
theorem IsNondegenerate.exists_finite_isSeparatedFloerData (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hfin :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    ∃ C : Set ℝ, C.Finite ∧ hω.IsSeparatedFloerData α H J Q ((↑) : C → ℝ) := by
  obtain ⟨C, hC, hdisj, hsep⟩ :=
    (hfin.image (exactLoopAction α.val H)).exists_finite_disjoint_inter_Ioo_nonempty
  refine ⟨C, hC, hα, hQ, hH, hJ, hJt, hfin, fun x hx hxQ i hi ↦
    disjoint_right.1 hdisj (mem_image_of_mem _ ⟨hx, hxQ⟩) (hi ▸ i.property),
    fun x hx hxQ y hy hyQ hxy ↦ ?_⟩
  obtain ⟨a, haC, ha⟩ := hsep _ (mem_image_of_mem _ ⟨hx, hxQ⟩) _ (mem_image_of_mem _ ⟨hy, hyQ⟩) hxy
  exact ⟨⟨a, haC⟩, ha⟩

namespace IsNondegenerate.IsSeparatedFloerData

variable {hω : ω.IsNondegenerate} (h : hω.IsSeparatedFloerData α H J Q c)

include h

/-- No level is the action of a rest point of the translation flow. -/
theorem level_ne_of_forall_eq {u : floerCylinderSpace ω H J Q}
    (hu : ∀ s, floerCylinderFlow ω H J Q s u = u) (i : ι) :
    c i ≠ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  h.level_ne _ (mem_periodicSolutions_of_floerCylinderFlow_eq hu)
    (fun _ ↦ (mem_floerCylinderSpace.1 u.property).2 _) i

/-- There is a level between any two different actions of rest points of the translation flow. -/
theorem exists_level_mem_Ioo_of_forall_eq (u v : floerCylinderSpace ω H J Q)
    (hu : ∀ s, floerCylinderFlow ω H J Q s u = u) (hv : ∀ s, floerCylinderFlow ω H J Q s v = v)
    (huv : (exactLoopAction α.val H fun t ↦ u.val (0, t)) <
      exactLoopAction α.val H fun t ↦ v.val (0, t)) :
    ∃ i, c i ∈ Ioo (exactLoopAction α.val H fun t ↦ u.val (0, t))
      (exactLoopAction α.val H fun t ↦ v.val (0, t)) :=
  h.exists_level_mem_Ioo _ (mem_periodicSolutions_of_floerCylinderFlow_eq hu)
    (fun _ ↦ (mem_floerCylinderSpace.1 u.property).2 _) _
    (mem_periodicSolutions_of_floerCylinderFlow_eq hv)
    (fun _ ↦ (mem_floerCylinderSpace.1 v.property).2 _) huv

variable [I.Boundaryless]

/-- The translation flow has finitely many rest points. -/
theorem finite_setOf_forall_floerCylinderFlow_eq :
    {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}.Finite :=
  have := h.finite.to_subtype
  (hω.stationaryCylinderEquiv (h.contMDiff.of_le (by simp)) J Q).finite_iff.2 ‹_›

variable [T2Space M]

/-- The action decreases strictly along the translation flow, away from its rest points. -/
theorem exactLoopAction_floerCylinderFlow_lt (u : floerCylinderSpace ω H J Q) (s : ℝ) (hs : 0 < s)
    (hu : floerCylinderFlow ω H J Q s u ≠ u) :
    exactLoopAction α.val H (fun t ↦ (floerCylinderFlow ω H J Q s u).val (0, t)) <
      exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  hω.exactLoopAction_floerCylinderFlow_lt h.mextDeriv_eq h.contMDiff h.contDiffOn h.tames u s hs hu

/-- The action of the loop at `s = 0` is continuous on the space of Floer cylinders. -/
theorem continuous_exactLoopAction :
    Continuous fun u : floerCylinderSpace ω H J Q ↦ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  hω.continuous_exactLoopAction_floerCylinderSpace h.mextDeriv_eq h.isCompact h.contMDiff
    h.contDiffOn h.tames

/-- The space of Floer cylinders with values in `Q` is compact. -/
theorem compactSpace_floerCylinderSpace : CompactSpace (floerCylinderSpace ω H J Q) :=
  isCompact_iff_compactSpace.1 <| hω.isCompact_floerCylinderSpace_of_mextDeriv_eq h.mextDeriv_eq
    h.isCompact h.contMDiff h.contDiffOn h.tames

/-! ### Composition maps of the broken orbits of the translation flow -/

/-- **The composition maps of the compactified moduli spaces** between the rest points of the
translation flow: a broken trajectory from `x` to `y` followed by one from `y` to `z`. -/
noncomputable def brokenCylinderComp
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    C(floerBrokenCylinderSpace ω α H J Q c x.val y.val ×
        floerBrokenCylinderSpace ω α H J Q c y.val z.val,
      floerBrokenCylinderSpace ω α H J Q c x.val z.val) :=
  Flow.brokenOrbitSpaceConcat h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
    (h.level_ne_of_forall_eq y.property)

/-- The composition maps are the concatenation maps of broken orbits. -/
theorem brokenCylinderComp_eq_brokenOrbitSpaceConcat
    (x y z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u}) :
    h.brokenCylinderComp x y z = Flow.brokenOrbitSpaceConcat
      h.exactLoopAction_floerCylinderFlow_lt h.continuous_exactLoopAction
      (h.level_ne_of_forall_eq y.property) :=
  (rfl)

/-- **The composition maps are associative.** -/
theorem brokenCylinderComp_assoc
    (x y y' z : {u : floerCylinderSpace ω H J Q | ∀ s, floerCylinderFlow ω H J Q s u = u})
    (u : floerBrokenCylinderSpace ω α H J Q c x.val y.val)
    (v : floerBrokenCylinderSpace ω α H J Q c y.val y'.val)
    (w : floerBrokenCylinderSpace ω α H J Q c y'.val z.val) :
    h.brokenCylinderComp x y' z (h.brokenCylinderComp x y y' (u, v), w) =
      h.brokenCylinderComp x y z (u, h.brokenCylinderComp y y' z (v, w)) :=
  Flow.brokenOrbitSpaceConcat_assoc _ _ _ _ u v w

end IsNondegenerate.IsSeparatedFloerData

end SeparatedFloerData

/-! ### The action along broken trajectories -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

section Action

include hω hα hH hJ hJt

/-- The Floer trajectories between the one-periodic orbits of an exact manifold form a connecting
relation for the translation flow, with the actions of the loops at `s = 0` and at the ends. -/
theorem isConnectingRelation_freeLoopFloerTrajectorySpace :
    Flow.IsConnectingRelation (translationFlow ((1, 0) : ℝ × ℝ))
      (fun u ↦ exactLoopAction α.val H fun t ↦ u (0, t)) (exactLoopAction α.val H)
      (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b where
  flow h t := isInvariant_translationFlow_freeLoopFloerTrajectorySpace t h
  apply_mem_Ioo hne h := (mem_freeLoopFloerTrajectorySpace.1 h).range_exactLoopAction hω hα hH hJ
    hJt hne ▸ mem_range_self 0
  left_mem h := (mem_freeLoopFloerTrajectorySpace.1 h).left_mem_periodicSolutions hω hα hH hJ hJt
  right_mem h := (mem_freeLoopFloerTrajectorySpace.1 h).right_mem_periodicSolutions hω hα hH hJ hJt
  left_unique h h' := (mem_freeLoopFloerTrajectorySpace.1 h).left_unique
    (mem_freeLoopFloerTrajectorySpace.1 h')
  right_unique h h' := (mem_freeLoopFloerTrajectorySpace.1 h).right_unique
    (mem_freeLoopFloerTrajectorySpace.1 h')

/-- The loops through which a broken trajectory with at least one component passes are one-periodic
orbits. -/
theorem IsBrokenFreeLoopFloerTrajectory.mem_periodicSolutions {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFreeLoopFloerTrajectory ω H J x z) (hk : k ≠ 0) (j : Fin (k + 1)) :
    x j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  h.mem (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).mem hk j

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₀` is a one-periodic orbit. -/
theorem left_mem_periodicSolutions_of_mem_freeLoopFloerBrokenTrajectorySpace
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  Flow.left_mem_of_mem_brokenRecords
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).mem hw

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₁` is a one-periodic orbit. -/
theorem right_mem_periodicSolutions_of_mem_freeLoopFloerBrokenTrajectorySpace
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :
    x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  Flow.right_mem_of_mem_brokenRecords
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).mem hw

/-- **The action drops along a broken trajectory.** -/
theorem IsBrokenFreeLoopFloerTrajectory.strictAnti_exactLoopAction {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFreeLoopFloerTrajectory ω H J x z) :
    StrictAnti fun j ↦ exactLoopAction α.val H (x j) :=
  Flow.strictAnti_of_isOrbitChain h
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo

/-- The action drops from `x₀` to `x₁` if the compactified moduli space from `x₀` to `x₁` has a
point. -/
theorem exactLoopAction_lt_of_mem_freeLoopFloerBrokenTrajectorySpace
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :
    exactLoopAction α.val H x₁ < exactLoopAction α.val H x₀ :=
  Flow.lt_of_mem_brokenRecords hw
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo

/-- If broken trajectories from `x₀` to `q` and from `q` to `x₁` exist, the action of `q` lies
strictly between those of `x₁` and `x₀`, as the composition maps at `q` require. -/
theorem exactLoopAction_mem_Ioo_of_mem_freeLoopFloerBrokenTrajectorySpace
    {u : freeLoopFloerLevels α H c x₀ q → C(ℝ × ℝ, M)}
    {v : freeLoopFloerLevels α H c q x₁ → C(ℝ × ℝ, M)}
    (hu : u ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q)
    (hv : v ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁) :
    exactLoopAction α.val H q ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀) :=
  ⟨exactLoopAction_lt_of_mem_freeLoopFloerBrokenTrajectorySpace hω hα hH hJ hJt hv,
    exactLoopAction_lt_of_mem_freeLoopFloerBrokenTrajectorySpace hω hα hH hJ hJt hu⟩

/-- The compactified moduli space from `x₀` to `x₁` is empty if the action of `x₀` is at most that
of `x₁`. -/
theorem freeLoopFloerBrokenTrajectorySpace_eq_empty_of_le
    (h : exactLoopAction α.val H x₀ ≤ exactLoopAction α.val H x₁) :
    freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁ = ∅ :=
  Flow.brokenRecords_eq_empty_of_le
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo h

/-- **Composites are broken.** If some level lies between the actions of `q` and `x₀`, no composite
at `q` is unbroken. -/
theorem freeLoopFloerBrokenTrajectorySpaceComp_mem_freeLoopFloerBrokenTrajectorySpaceBoundary
    (hq : ∀ i, c i ≠ exactLoopAction α.val H q)
    (h : exactLoopAction α.val H q ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀))
    (hne : (freeLoopFloerLevels α H c x₀ q).Nonempty)
    (p : freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ q ×
      freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁) :
    freeLoopFloerBrokenTrajectorySpaceComp ω α H J hq h p ∈
      freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x₀ x₁ :=
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ
    hJt).brokenRecordsComp_mem_brokenRecordsBoundary hq h hne p

/-- **The boundary is the union of the product faces.** Let the levels avoid the actions of the
one-periodic orbits and separate them. The boundary of the compactified moduli space from `x₀` to
`x₁` is the union, over the orbits `q` whose action lies strictly between those of `x₁` and `x₀`, of
the images of the composition maps at `q`. -/
theorem freeLoopFloerBrokenTrajectorySpaceBoundary_eq_iUnion
    (hc : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ exactLoopAction α.val H x)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        exactLoopAction α.val H x < exactLoopAction α.val H y →
          ∃ i, c i ∈ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y)) :
    freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x₀ x₁ =
      ⋃ (q : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (h : exactLoopAction α.val H q ∈
          Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)),
        range (freeLoopFloerBrokenTrajectorySpaceComp ω α H J (hc q q.property) h) :=
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ
    hJt).brokenRecordsBoundary_eq_iUnion hc hsep

section Levels

variable (hc : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ i, c i ≠ exactLoopAction α.val H x)

/-- **Splitting a broken trajectory at its first breaking point.** Let no level be the action of a
one-periodic orbit. A broken trajectory from `x₀` to `x₁` is unbroken, or it consists of an unbroken
trajectory from `x₀` to an orbit `q` followed by a broken trajectory from `q` to `x₁`. -/
theorem mem_freeLoopFloerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem
    {w : freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :
    w ∈ freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁ ∨
      ∃ (q : ℝ → M) (hq : q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (h : exactLoopAction α.val H q ∈
          Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)),
        (levelSplitHomeomorph h.1.le h.2.le (hc q hq) w).1 ∈
            freeLoopFloerTrajectoryRecords ω α H J c x₀ q ∧
          (levelSplitHomeomorph h.1.le h.2.le (hc q hq) w).2 ∈
            freeLoopFloerBrokenTrajectorySpace ω α H J c q x₁ :=
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ
    hJt).mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc hw

/-! ### Composition maps indexed by the orbits -/

/-- **The composition maps of the compactified moduli spaces, for all triples of orbits.** Let no
level be the action of a one-periodic orbit. For any three such orbits `x`, `y`, `z`, a broken
trajectory from `x` to `y` followed by one from `y` to `z` is a broken trajectory from `x` to `z`.
If the actions of `x`, `y`, `z` do not decrease strictly, there are no such pairs, and otherwise
this is `TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpaceComp`. -/
noncomputable def freeLoopFloerBrokenTrajectorySpaceOrbitComp
    (x y z : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    C(freeLoopFloerBrokenTrajectorySpace ω α H J c x y ×
        freeLoopFloerBrokenTrajectorySpace ω α H J c y z,
      freeLoopFloerBrokenTrajectorySpace ω α H J c x z) :=
  Flow.brokenRecordsConcat _ _ _
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo
    (hc y y.property)

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_freeLoopFloerBrokenTrajectorySpaceOrbitComp_apply
    (x y z : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (p : freeLoopFloerBrokenTrajectorySpace ω α H J c x y ×
      freeLoopFloerBrokenTrajectorySpace ω α H J c y z) :
    (freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y z p).val =
      concatLevelRecords c (hc y y.property) p.1.val p.2.val :=
  Flow.coe_brokenRecordsConcat_apply (R := fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b)
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo _ p

/-- If the action of `y` lies strictly between those of `z` and `x`, the composition map at `y` is
`TauCeti.SmoothTwoForm.freeLoopFloerBrokenTrajectorySpaceComp`. -/
theorem freeLoopFloerBrokenTrajectorySpaceOrbitComp_eq
    (x y z : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (h : exactLoopAction α.val H y ∈ Ioo (exactLoopAction α.val H z) (exactLoopAction α.val H x)) :
    freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y z =
      freeLoopFloerBrokenTrajectorySpaceComp ω α H J (hc y y.property) h :=
  Flow.brokenRecordsConcat_eq_comp (R := fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b)
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo _ h

/-- **The composition maps indexed by the orbits are associative.** -/
theorem freeLoopFloerBrokenTrajectorySpaceOrbitComp_assoc
    (x y y' z : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (u : freeLoopFloerBrokenTrajectorySpace ω α H J c x y)
    (v : freeLoopFloerBrokenTrajectorySpace ω α H J c y y')
    (w : freeLoopFloerBrokenTrajectorySpace ω α H J c y' z) :
    freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y' z
        (freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y y' (u, v), w) =
      freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y z
        (u, freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc y y' z (v, w)) :=
  Flow.brokenRecordsConcat_assoc (R := fun a b u ↦ u ∈ freeLoopFloerTrajectorySpace ω H J a b)
    (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).apply_mem_Ioo _ _ u v w

/-- **Composites are broken**, for the composition maps indexed by the orbits: if some level lies
between the actions of `y` and `x`, every composite at `y` lies in the boundary. -/
theorem freeLoopFloerBrokenTrajectorySpaceOrbitComp_mem_freeLoopFloerBrokenTrajectorySpaceBoundary
    {x y z : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hne : (freeLoopFloerLevels α H c x y).Nonempty)
    (p : freeLoopFloerBrokenTrajectorySpace ω α H J c x y ×
      freeLoopFloerBrokenTrajectorySpace ω α H J c y z) :
    freeLoopFloerBrokenTrajectorySpaceOrbitComp hω hα hH hJ hJt hc x y z p ∈
      freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x z :=
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ
    hJt).brokenRecordsConcat_mem_brokenRecordsBoundary _ hne p

end Levels

end Action

/-! ### Finitely many orbits

From here on all Floer trajectories have values in the compact set `Q`. -/

variable (hQ : IsCompact Q)
  (huQ : ∀ x₀ x₁ u, IsFreeLoopFloerTrajectory ω H J x₀ x₁ u → ∀ z, u z ∈ Q)

section Isolated

variable (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    x' 0 = p → x' = x)

include hω hH hQ huQ hiso

/-- **There are finitely many one-periodic orbits**, if they are isolated and all Floer trajectories
have values in one compact set: this set contains the orbits, over which there are stationary
trajectories. -/
theorem finite_periodicSolutions_of_forall_isFreeLoopFloerTrajectory_mem :
    (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite := by
  refine (finite_setOf_mem_periodicSolutions_of_isCompact
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by norm_num))) hQ 0
    fun x hx _ ↦ (hiso x hx).mono fun _ hp x' hx' _ ↦ hp x' hx').subset fun x hx ↦ ⟨hx, fun t ↦ ?_⟩
  exact huQ x x _ (isFreeLoopFloerTrajectory_comp_snd hω (hH.of_le (by norm_num)) hx) (0, t)

/-! ### Compactness -/

variable (hc : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ i, c i ≠ exactLoopAction α.val H x)

include hα hJ hJt hc

/-- **Records of trajectories converge to records of broken trajectories.** Let the one-periodic
orbits of `H` be isolated, and let no level be the action of one of them. Every sequence of records
of Floer trajectories from `x₀` to `x₁` has a subsequence converging to a point of the compactified
moduli space. -/
theorem exists_subseq_tendsto_mem_freeLoopFloerBrokenTrajectorySpace
    {w : ℕ → freeLoopFloerLevels α H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : ∀ k, w k ∈ freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w₀ ∈ freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁,
      Tendsto (w ∘ φ) atTop (𝓝 w₀) := by
  have hne := (mem_freeLoopFloerTrajectoryRecords.1 (hw 0)).1
  choose u hu hrec using fun k ↦ (mem_freeLoopFloerTrajectoryRecords.1 (hw k)).2
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow_freeLoop hω hα hQ hH hJ hJt
      (fun x hx _ ↦ (hiso x hx).mono fun _ hp x' hx' _ ↦ hp x' hx') hne hu
      fun k ↦ huQ _ _ _ (mem_freeLoopFloerTrajectorySpace.1 (hu k))
  have hb : IsBrokenFreeLoopFloerTrajectory ω H J y g :=
    ⟨fun j e ↦ (hanti j.castSucc_lt_succ).ne' (congrArg _ e), fun j ↦ (hg j).1⟩
  have hτ (j : Fin (ℓ + 1)) (n : ℕ) := isInvariant_translationFlow_freeLoopFloerTrajectorySpace
    (τ j n) (hu (φ n))
  exact ⟨φ, hφ, hb.exists_tendsto_mem_brokenRecords hne hy0 hyl (fun j ↦ hc _ (hy j).1)
    (fun j i hi v hv ↦ exists_tendsto_translationFlow_of_exactLoopAction_eq hω hα hQ hH hJ hJt
      i.property hi (hτ j) (fun n ↦ huQ _ _ _ (mem_freeLoopFloerTrajectorySpace.1 (hτ j n)))
      (hg j).1 (hg j).2 (hconv j) hv) fun n ↦ hrec (φ n)⟩

variable [Countable ι]

/-- **The compactified moduli space is compact**, in every index difference, if the one-periodic
orbits of `H` are isolated, all Floer trajectories have values in the compact set `Q`, and none of
the countably many levels is the action of an orbit. -/
theorem isCompact_freeLoopFloerBrokenTrajectorySpace :
    IsCompact (freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :=
  have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ hJt).isCompact_brokenRecords hc
    (finite_periodicSolutions_of_forall_isFreeLoopFloerTrajectory_mem hω hH hQ huQ hiso)
    (fun _ _ _ hw ↦ exists_subseq_tendsto_mem_freeLoopFloerBrokenTrajectorySpace hω hα hH hJ hJt hQ
      huQ hiso hc hw)
    (hω.isCompact_floerCylinderSpace_of_mextDeriv_eq hα hQ hH hJ hJt) fun a b _ hu ↦
      have hu := mem_freeLoopFloerTrajectorySpace.1 hu
      hu.mem_floerCylinderSpace (huQ a b _ hu)

/-- **Limits of trajectories are broken trajectories.** The closure of the records of the unbroken
trajectories consists of records of broken trajectories. -/
theorem closure_freeLoopFloerTrajectoryRecords_subset :
    closure (freeLoopFloerTrajectoryRecords ω α H J c x₀ x₁) ⊆
      freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁ :=
  closure_minimal freeLoopFloerTrajectoryRecords_subset_freeLoopFloerBrokenTrajectorySpace
    (isCompact_freeLoopFloerBrokenTrajectorySpace hω hα hH hJ hJt hQ huQ hiso hc).isClosed

/-- **The composition maps are closed embeddings.** -/
theorem isClosedEmbedding_freeLoopFloerBrokenTrajectorySpaceComp
    (hq : ∀ i, c i ≠ exactLoopAction α.val H q)
    (h : exactLoopAction α.val H q ∈
      Ioo (exactLoopAction α.val H x₁) (exactLoopAction α.val H x₀)) :
    IsClosedEmbedding
      (freeLoopFloerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω α H J hq h) := by
  have hK (x y : ℝ → M) := isCompact_iff_compactSpace.1
    (isCompact_freeLoopFloerBrokenTrajectorySpace (x₀ := x) (x₁ := y) hω hα hH hJ hJt hQ huQ hiso
      hc)
  have := hK x₀ q
  have := hK q x₁
  exact (map_continuous _).isClosedEmbedding
    (injective_freeLoopFloerBrokenTrajectorySpaceComp hq h)

/-! ### The boundary and the interior -/

variable (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    exactLoopAction α.val H x < exactLoopAction α.val H y →
      ∃ i, c i ∈ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y))

include hsep

/-- **The boundary is closed** in the compactified moduli space: the unbroken trajectories form an
open subset. -/
theorem isClosed_freeLoopFloerBrokenTrajectorySpaceBoundary :
    IsClosed (freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x₀ x₁) :=
  (isConnectingRelation_freeLoopFloerTrajectorySpace hω hα hH hJ
    hJt).isClosed_brokenRecordsBoundary hc hsep
    (finite_periodicSolutions_of_forall_isFreeLoopFloerTrajectory_mem hω hH hQ huQ hiso) fun _ _ ↦
      isCompact_freeLoopFloerBrokenTrajectorySpace hω hα hH hJ hJt hQ huQ hiso hc

end Isolated

/-- **The moduli space inside its compactification.** The class of a Floer trajectory from `x₀` to
`x₁ ≠ x₀` is sent to its record, the family of its translates on the levels between the actions of
`x₁` and `x₀`. -/
noncomputable def freeLoopFloerModuliSpaceRecord (c : ι → ℝ) (hne : x₀ ≠ x₁) :
    C(FreeLoopFloerModuliSpace ω H J x₀ x₁, freeLoopFloerBrokenTrajectorySpace ω α H J c x₀ x₁) :=
  Flow.quotientRecord (fun _ hu ↦ hu) hne
    (fun _ hb ↦ freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt (huQ x₀ x₁) hb)
    (fun _ hb ↦ freeLoopFloerModuliSpaceHomeomorph_symm_apply hω hα hQ hH hJ hJt (huQ x₀ x₁) hb) c

/-- The record of a class of trajectories on the level `c i` is its representative whose loop at
`s = 0` has action `c i`. -/
@[simp]
theorem coe_freeLoopFloerModuliSpaceRecord_apply (hne : x₀ ≠ x₁)
    (m : FreeLoopFloerModuliSpace ω H J x₀ x₁) (i : freeLoopFloerLevels α H c x₀ x₁) :
    (freeLoopFloerModuliSpaceRecord hω hα hH hJ hJt hQ huQ c hne m).val i =
      freeLoopFloerModuliSpaceHomeomorph hω hα hQ hH hJ hJt (huQ x₀ x₁) i.property m :=
  Flow.coe_quotientRecord_apply _ hne _ _ m i

/-- The image of the moduli space in its compactification is the complement of the boundary: the
unbroken trajectories. -/
theorem range_freeLoopFloerModuliSpaceRecord (hne : x₀ ≠ x₁) :
    range (freeLoopFloerModuliSpaceRecord hω hα hH hJ hJt hQ huQ c hne) =
      (freeLoopFloerBrokenTrajectorySpaceBoundary ω α H J c x₀ x₁)ᶜ :=
  Flow.range_quotientRecord _ hne _ _ (fun _ hu ↦ hu)
    isInvariant_translationFlow_freeLoopFloerTrajectorySpace

/-- The moduli space embeds in its compactification, as soon as there is a level between the actions
of `x₁` and `x₀`. -/
theorem isEmbedding_freeLoopFloerModuliSpaceRecord (hne : x₀ ≠ x₁)
    (hlev : (freeLoopFloerLevels α H c x₀ x₁).Nonempty) :
    IsEmbedding (freeLoopFloerModuliSpaceRecord hω hα hH hJ hJt hQ huQ c hne) :=
  Flow.isEmbedding_quotientRecord _ hne _ _ hlev

/-- **The moduli space is an open subspace of its compactification.** Let the one-periodic orbits of
`H` be isolated, let all Floer trajectories have values in the compact set `Q`, and let the
countably many levels avoid the actions of the orbits and separate them. Then the space of Floer
trajectories from `x₀` to `x₁` modulo translation is an open subspace of the compact space of broken
trajectories. -/
theorem isOpenEmbedding_freeLoopFloerModuliSpaceRecord [Countable ι] (hne : x₀ ≠ x₁)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = p → x' = x)
    (hc : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ exactLoopAction α.val H x)
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        exactLoopAction α.val H x < exactLoopAction α.val H y →
          ∃ i, c i ∈ Ioo (exactLoopAction α.val H x) (exactLoopAction α.val H y)) :
    IsOpenEmbedding (freeLoopFloerModuliSpaceRecord hω hα hH hJ hJt hQ huQ c hne) := by
  refine Flow.isOpenEmbedding_quotientRecord _ hne _ _ (fun _ hu ↦ hu)
    isInvariant_translationFlow_freeLoopFloerTrajectorySpace (fun ⟨u, hu⟩ ↦ ?_)
    (isClosed_freeLoopFloerBrokenTrajectorySpaceBoundary hω hα hH hJ hJt hQ huQ hiso hc hsep)
  have hu := mem_freeLoopFloerTrajectorySpace.1 hu
  exact hsep _ (hu.right_mem_periodicSolutions hω hα hH hJ hJt) _
    (hu.left_mem_periodicSolutions hω hα hH hJ hJt) (hu.exactLoopAction_lt hω hα hH hJ hJt hne)

end TauCeti.SmoothTwoForm
