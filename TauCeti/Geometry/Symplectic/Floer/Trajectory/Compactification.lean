/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Chain
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Interval.Set.Infinite

/-!
# Compactified moduli spaces of Floer trajectories

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian all of
whose one-periodic orbits are nondegenerate, and `J` a one-periodic family of `ω`-tame almost
complex structures. A sequence of Floer trajectories from `x₀` to `x₁`, taken modulo translation,
need not converge to a trajectory: it may break into finitely many trajectories through
intermediate orbits. This file constructs the compact space obtained by adding all these broken
trajectories, whatever the number of components and the index difference of `x₀` and `x₁`, and
describes its boundary.

A *broken trajectory* from `x₀` to `x₁` is a chain of loops `x₀ = x 0, x 1, …, x k = x₁`,
consecutive ones distinct, with a Floer trajectory `z j` from `x j` to `x (j + 1)` for each `j`
(`TauCeti.SmoothTwoForm.IsBrokenFloerTrajectory`). The action drops strictly along each component.
To choose representatives of the components modulo translation, fix a family of *levels* `c i ∈ ℝ`,
for `i` in a type `ι`, none of them the action of a contractible one-periodic orbit. Each level
strictly between the actions of `x₁` and `x₀` that a broken trajectory crosses is crossed by exactly
one component, at one time, so the broken trajectory is recorded by the family of the translates
`w i` of its components whose loop at `s = 0` has action `c i`. The compactified moduli space
(`TauCeti.SmoothTwoForm.floerBrokenTrajectorySpace`) is the space of these records, a subspace of
the product of the spaces `C(ℝ × ℝ, M)` with the compact-open topology.

If the levels separate the actions of the orbits, every component between orbits crosses a level, so
that nothing is lost in passing to records. Finitely many such levels exist
(`TauCeti.SmoothTwoForm.exists_finite_separating_contractibleLoopAction`).

For an orbit `q` whose action lies strictly between those of `x₁` and `x₀`, putting broken
trajectories from `x₀` to `q` and from `q` to `x₁` end to end is a map of compactified moduli spaces
(`TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceComp`). These maps are defined on the whole
product and are strictly associative.

No transversality is assumed. Accordingly nothing is said here about manifold charts of the
compactified space, or about which broken trajectories are limits of unbroken ones.

The Floer trajectories are the orbits of the translation flow between loops, and the arguments about
their records that use only the drop of the action are those of
`TauCeti.Dynamics.Flow.BrokenOrbit.Chain`, for the relation given by the spaces
`TauCeti.SmoothTwoForm.floerTrajectorySpace`
(`TauCeti.SmoothTwoForm.isConnectingRelation_floerTrajectorySpace`).

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBrokenFloerTrajectory`: broken Floer trajectories.
* `floerTrajectoryRecords`, `floerBrokenTrajectorySpace`: the records of unbroken trajectories, and
  the compactified moduli space.
* `floerBrokenTrajectorySpaceBoundary`: its boundary, the broken trajectories that are not unbroken.
* `floerBrokenTrajectorySpaceComp`: the composition maps.
* `floerBrokenTrajectorySpaceOrbitComp`: the composition maps for all triples of contractible
  one-periodic orbits, as required of the spaces of a twisting chain system.
* `Tames.autonomousBrokenTrajectorySpaceComp`: these composition maps for an autonomous Hamiltonian
  and a fixed almost complex structure.
* `floerModuliSpaceRecord`: the map from `FloerModuliSpace ω H J x₀ x₁` to its compactification.

## Main results

* `isCompact_floerBrokenTrajectorySpace`: the compactified moduli space is compact.
* `isClosedEmbedding_floerBrokenTrajectorySpaceComp`, `floerBrokenTrajectorySpaceComp_assoc`: the
  composition maps are closed embeddings, and associative.
* `floerBrokenTrajectorySpaceBoundary_eq_iUnion`: the boundary is the union of the images of the
  composition maps.
* `isOpenEmbedding_floerModuliSpaceRecord`, `range_floerModuliSpaceRecord`: the moduli space is an
  open subspace of its compactification, the complement of the boundary.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9, on the compactness of spaces of Floer trajectories.
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces of every dimension and their
  product faces.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-! ### Broken trajectories and their records -/

/-- **Broken Floer trajectories.** The maps `z j` form a broken Floer trajectory through the loops
`x 0, x 1, …, x k`: consecutive loops are distinct, and `z j` is a Floer trajectory from `x j` to
`x (j + 1)`. The case `k = 0` is allowed: it is a single arbitrary loop `x 0`. -/
abbrev IsBrokenFloerTrajectory (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) {k : ℕ}
    (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)) : Prop :=
  Flow.IsOrbitChain (fun a b u ↦ u ∈ floerTrajectorySpace ω H J a b) x z

/-- The levels of the family `c` strictly between the actions of the loops `x₁` and `x₀`. -/
noncomputable abbrev floerLevels {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (c : ι → ℝ)
    (x₀ x₁ : ℝ → M) : Set ι :=
  c ⁻¹' Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)

/-- For an autonomous Hamiltonian `H` and a weakly exact form, the levels between the actions of two
constant loops are those between the values of `-H`. -/
theorem floerLevels_eq_of_const_eq {ι : Type*} {ω : SmoothTwoForm I M} {H : M → ℝ} {c : ι → ℝ}
    (hωe : IsWeaklyExact ω.val) {p q : M} {x₀ x₁ : ℝ → M} (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) :
    floerLevels ω (fun _ ↦ H) c x₀ x₁ = c ⁻¹' Ioo ((-H) q) ((-H) p) :=
  congrArg (c ⁻¹' ·) (hωe.Ioo_contractibleLoopAction_eq_of_const_eq hp hq)

/-- **The records of unbroken trajectories** from `x₀` to `x₁ ≠ x₀`: the families `w` of maps,
indexed by the levels of `c` between the actions of `x₁` and `x₀`, for which there is one Floer
trajectory from `x₀` to `x₁` such that each `w i` is its translate whose loop at `s = 0` has action
`c i`. -/
noncomputable def floerTrajectoryRecords {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  Flow.unbrokenRecords (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) (contractibleLoopAction ω.val H)
    (fun a b u ↦ u ∈ floerTrajectorySpace ω H J a b) c x₀ x₁

/-- **The compactified moduli space of Floer trajectories** from `x₀` to `x₁ ≠ x₀`: the records of
the broken trajectories. A broken trajectory from `x₀` to `x₁` is recorded, on the levels of `c`
between the actions of `x₁` and `x₀`, by the family of the translates `w i` of its components whose
loop at `s = 0` has action `c i`. It is empty if `x₀ = x₁`. -/
noncomputable def floerBrokenTrajectorySpace {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  Flow.brokenRecords (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) (contractibleLoopAction ω.val H)
    (fun a b u ↦ u ∈ floerTrajectorySpace ω H J a b) c x₀ x₁

/-- **The boundary of the compactified moduli space**: its broken trajectories that are not
unbroken. -/
noncomputable def floerBrokenTrajectorySpaceBoundary {ι : Type*} (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ)
    (x₀ x₁ : ℝ → M) : Set (floerBrokenTrajectorySpace ω H J c x₀ x₁) :=
  Flow.brokenRecordsBoundary (translationFlow ((1, 0) : ℝ × ℝ))
    (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) (contractibleLoopAction ω.val H)
    (fun a b u ↦ u ∈ floerTrajectorySpace ω H J a b) c x₀ x₁

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ q : ℝ → M}
  {ι : Type*} {c : ι → ℝ}

/-- Membership in the records of unbroken trajectories. -/
theorem mem_floerTrajectoryRecords {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ floerTrajectoryRecords ω H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ u ∈ floerTrajectorySpace ω H J x₀ x₁, ∀ i,
        contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
          ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w i :=
  Flow.mem_unbrokenRecords

/-- Membership in the compactified moduli space. -/
theorem mem_floerBrokenTrajectorySpace {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ (k : ℕ) (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)),
        IsBrokenFloerTrajectory ω H J x z ∧ x 0 = x₀ ∧ x (Fin.last k) = x₁ ∧ ∀ i,
          contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
            ∃ j s, translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i :=
  Flow.mem_brokenRecords

/-- Membership in the boundary of the compactified moduli space. -/
@[simp]
theorem mem_floerBrokenTrajectorySpaceBoundary {w : floerBrokenTrajectorySpace ω H J c x₀ x₁} :
    w ∈ floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁ ↔
      w.val ∉ floerTrajectoryRecords ω H J c x₀ x₁ :=
  Flow.mem_brokenRecordsBoundary

/-- The compactified moduli space from a loop to itself is empty. -/
@[simp]
theorem floerBrokenTrajectorySpace_self (x : ℝ → M) :
    floerBrokenTrajectorySpace ω H J c x x = ∅ :=
  Flow.brokenRecords_self x

/-- **Unbroken trajectories are broken trajectories** with one component. -/
theorem floerTrajectoryRecords_subset_floerBrokenTrajectorySpace :
    floerTrajectoryRecords ω H J c x₀ x₁ ⊆ floerBrokenTrajectorySpace ω H J c x₀ x₁ :=
  Flow.unbrokenRecords_subset_brokenRecords

/-! ### Composition maps -/

section Comp

/-- **Putting two records together.** If the action of `q` lies strictly between those of `x₁` and
`x₀` and is not a level, a point of the compactified moduli space from `x₀` to `q` and one from `q`
to `x₁` give a point of the compactified moduli space from `x₀` to `x₁`. -/
theorem concatLevelRecords_mem_floerBrokenTrajectorySpace
    (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))
    {w₁ : floerLevels ω H c x₀ q → C(ℝ × ℝ, M)} {w₂ : floerLevels ω H c q x₁ → C(ℝ × ℝ, M)}
    (h₁ : w₁ ∈ floerBrokenTrajectorySpace ω H J c x₀ q)
    (h₂ : w₂ ∈ floerBrokenTrajectorySpace ω H J c q x₁) :
    concatLevelRecords c hq w₁ w₂ ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁ :=
  Flow.concatLevelRecords_mem_brokenRecords hq h h₁ h₂

/-- **The composition maps of the compactified moduli spaces.** If the action of `q` lies strictly
between those of `x₁` and `x₀` and is not a level, a broken trajectory from `x₀` to `q` followed by
one from `q` to `x₁` is a broken trajectory from `x₀` to `x₁`. -/
noncomputable def floerBrokenTrajectorySpaceComp (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    C(floerBrokenTrajectorySpace ω H J c x₀ q × floerBrokenTrajectorySpace ω H J c q x₁,
      floerBrokenTrajectorySpace ω H J c x₀ x₁) :=
  Flow.brokenRecordsComp _ _ _ hq h

variable (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
  (h : contractibleLoopAction ω.val H q ∈
    Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_floerBrokenTrajectorySpaceComp_apply
    (p : floerBrokenTrajectorySpace ω H J c x₀ q × floerBrokenTrajectorySpace ω H J c q x₁) :
    (floerBrokenTrajectorySpaceComp ω H J hq h p).val =
      concatLevelRecords c hq p.1.val p.2.val :=
  Flow.coe_brokenRecordsComp_apply hq h p

/-- The composition maps are injective. -/
theorem injective_floerBrokenTrajectorySpaceComp :
    Injective (floerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω H J hq h) :=
  (Flow.isEmbedding_brokenRecordsComp hq h).injective

/-- **The composition maps are associative.** -/
theorem floerBrokenTrajectorySpaceComp_assoc {q' : ℝ → M}
    (hq' : ∀ i, c i ≠ contractibleLoopAction ω.val H q')
    (h' : contractibleLoopAction ω.val H q' ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H q))
    (u : floerBrokenTrajectorySpace ω H J c x₀ q) (v : floerBrokenTrajectorySpace ω H J c q q')
    (w : floerBrokenTrajectorySpace ω H J c q' x₁) :
    floerBrokenTrajectorySpaceComp ω H J hq' ⟨h'.1, h'.2.trans h.2⟩
        (floerBrokenTrajectorySpaceComp ω H J hq ⟨h'.2, h.2⟩ (u, v), w) =
      floerBrokenTrajectorySpaceComp ω H J hq h
        (u, floerBrokenTrajectorySpaceComp ω H J hq' h' (v, w)) :=
  Flow.brokenRecordsComp_assoc hq h hq' h' u v w

end Comp

/-! ### The ends of broken trajectories -/

section Ends

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

section Orbits

include hω hH hHper hJ hJper hJt

/-- The ends of a Floer trajectory are contractible one-periodic orbits. -/
private theorem mem_contractiblePeriodicSolutions_and_mem {a b : ℝ → M} {u : C(ℝ × ℝ, M)}
    (h : u ∈ floerTrajectorySpace ω H J a b) :
    a ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      b ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  ⟨(mem_floerTrajectorySpace.1 h).left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt,
    (mem_floerTrajectorySpace.1 h).right_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper
      hJt⟩

/-- The loops through which a broken trajectory passes are contractible one-periodic orbits. -/
theorem IsBrokenFloerTrajectory.mem_contractiblePeriodicSolutions {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFloerTrajectory ω H J x z) (hk : k ≠ 0) (j : Fin (k + 1)) :
    x j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  h.mem (mem_contractiblePeriodicSolutions_and_mem hω hH hHper hJ hJper hJt) hk j

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₀` is a contractible
one-periodic orbit. -/
theorem left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    x₀ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  Flow.left_mem_of_mem_brokenRecords
    (mem_contractiblePeriodicSolutions_and_mem hω hH hHper hJ hJper hJt) hw

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₁` is a contractible
one-periodic orbit. -/
theorem right_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 :=
  Flow.right_mem_of_mem_brokenRecords
    (mem_contractiblePeriodicSolutions_and_mem hω hH hHper hJ hJper hJt) hw

end Orbits

variable
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

include hω hωe hH hHper hJ hJper hJt hJ₀

/-- The Floer trajectories between the contractible one-periodic orbits form a connecting relation
for the translation flow, with the actions of the loops at `s = 0` and at the ends. -/
theorem isConnectingRelation_floerTrajectorySpace :
    Flow.IsConnectingRelation (translationFlow ((1, 0) : ℝ × ℝ))
      (fun u ↦ contractibleLoopAction ω.val H fun t ↦ u (0, t)) (contractibleLoopAction ω.val H)
      (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      fun a b u ↦ u ∈ floerTrajectorySpace ω H J a b where
  flow h t := isInvariant_translationFlow_floerTrajectorySpace t h
  apply_mem_Ioo hne h := (mem_floerTrajectorySpace.1 h).mem_Ioo_of_translationFlow_eq hω hωe hH
    hHper hJ hJper hJt hJ₀ hne (Flow.map_zero_apply _ _) rfl
  left_mem h := (mem_contractiblePeriodicSolutions_and_mem hω hH hHper hJ hJper hJt h).1
  right_mem h := (mem_contractiblePeriodicSolutions_and_mem hω hH hHper hJ hJper hJt h).2
  left_unique h h' := (mem_floerTrajectorySpace.1 h).left_unique
    (mem_floerTrajectorySpace.1 h').toIsFreeLoopFloerTrajectory
  right_unique h h' := (mem_floerTrajectorySpace.1 h).right_unique
    (mem_floerTrajectorySpace.1 h').toIsFreeLoopFloerTrajectory

/-- **The action drops along a broken trajectory.** -/
theorem IsBrokenFloerTrajectory.strictAnti_contractibleLoopAction {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFloerTrajectory ω H J x z) :
    StrictAnti fun j ↦ contractibleLoopAction ω.val H (x j) :=
  Flow.strictAnti_of_isOrbitChain h
    (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀).apply_mem_Ioo

/-- The action drops from `x₀` to `x₁` if the compactified moduli space from `x₀` to `x₁` has a
point. -/
theorem contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    contractibleLoopAction ω.val H x₁ < contractibleLoopAction ω.val H x₀ :=
  Flow.lt_of_mem_brokenRecords hw
    (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀).apply_mem_Ioo

/-- If broken trajectories from `x₀` to `q` and from `q` to `x₁` exist, the action of `q` lies
strictly between those of `x₁` and `x₀`. -/
theorem contractibleLoopAction_mem_Ioo_of_mem_floerBrokenTrajectorySpace
    {u : floerLevels ω H c x₀ q → C(ℝ × ℝ, M)} {v : floerLevels ω H c q x₁ → C(ℝ × ℝ, M)}
    (hu : u ∈ floerBrokenTrajectorySpace ω H J c x₀ q)
    (hv : v ∈ floerBrokenTrajectorySpace ω H J c q x₁) :
    contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) :=
  ⟨contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hv,
    contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hu⟩

/-- The compactified moduli space from `x₀` to `x₁` is empty if the action of `x₀` is at most that
of `x₁`. -/
theorem floerBrokenTrajectorySpace_eq_empty_of_le
    (h : contractibleLoopAction ω.val H x₀ ≤ contractibleLoopAction ω.val H x₁) :
    floerBrokenTrajectorySpace ω H J c x₀ x₁ = ∅ :=
  Flow.brokenRecords_eq_empty_of_le
    (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀).apply_mem_Ioo h

section Levels

variable (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ i, c i ≠ contractibleLoopAction ω.val H x)

/-- **Splitting a broken trajectory at its first breaking point.** Let no level be the action of an
orbit. A broken trajectory from `x₀` to `x₁` is unbroken, or it consists of an unbroken trajectory
from `x₀` to an orbit `q` followed by a broken trajectory from `q` to `x₁`. -/
theorem mem_floerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    w ∈ floerTrajectoryRecords ω H J c x₀ x₁ ∨
      ∃ (q : ℝ → M)
        (hq : q ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (h : contractibleLoopAction ω.val H q ∈
          Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)),
        (levelSplitHomeomorph h.1.le h.2.le (hc q hq) w).1 ∈ floerTrajectoryRecords ω H J c x₀ q ∧
          (levelSplitHomeomorph h.1.le h.2.le (hc q hq) w).2 ∈
            floerBrokenTrajectorySpace ω H J c q x₁ :=
  (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).mem_unbrokenRecords_or_exists_levelSplitHomeomorph_mem hc hw

/-! ### Composition maps indexed by the orbits -/

/-- **The composition maps of the compactified moduli spaces, for all triples of orbits.** Let no
level be the action of a contractible one-periodic orbit. For any three such orbits `x`, `y`, `z`, a
broken trajectory from `x` to `y` followed by one from `y` to `z` is a broken trajectory from `x` to
`z`. If the actions of `x`, `y`, `z` do not decrease strictly, there are no such pairs, and
otherwise this is `TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceComp`. -/
noncomputable def floerBrokenTrajectorySpaceOrbitComp
    (x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    C(floerBrokenTrajectorySpace ω H J c x y × floerBrokenTrajectorySpace ω H J c y z,
      floerBrokenTrajectorySpace ω H J c x z) where
  toFun p := ⟨concatLevelRecords c (hc y y.property) p.1.val p.2.val,
    concatLevelRecords_mem_floerBrokenTrajectorySpace (hc y y.property)
      (contractibleLoopAction_mem_Ioo_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt
        hJ₀ p.1.property p.2.property) p.1.property p.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords (hc y y.property)).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_floerBrokenTrajectorySpaceOrbitComp_apply
    (x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (p : floerBrokenTrajectorySpace ω H J c x y × floerBrokenTrajectorySpace ω H J c y z) :
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z p).val =
      concatLevelRecords c (hc y y.property) p.1.val p.2.val :=
  (rfl)

/-- If the action of `y` lies strictly between those of `z` and `x`, the composition map at `y` is
`TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceComp`. -/
theorem floerBrokenTrajectorySpaceOrbitComp_eq
    (x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (h : contractibleLoopAction ω.val H y ∈
      Ioo (contractibleLoopAction ω.val H z) (contractibleLoopAction ω.val H x)) :
    floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z =
      floerBrokenTrajectorySpaceComp ω H J (hc y y.property) h :=
  ContinuousMap.ext fun p ↦ Subtype.ext <| by simp

/-- **The composition maps indexed by the orbits are associative.** -/
theorem floerBrokenTrajectorySpaceOrbitComp_assoc
    (x y y' z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (u : floerBrokenTrajectorySpace ω H J c x y) (v : floerBrokenTrajectorySpace ω H J c y y')
    (w : floerBrokenTrajectorySpace ω H J c y' z) :
    floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y' z
        (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y y' (u, v), w) =
      floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z
        (u, floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc y y' z
          (v, w)) :=
  Subtype.ext <| by
    simpa using concatLevelRecords_assoc (hc y y.property) (hc y' y'.property)
      (contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀
        v.property).le u.val v.val w.val

/-- **Composites are broken.** If some level lies between the actions of `q` and `x₀`, no composite
at `q` is unbroken. -/
theorem floerBrokenTrajectorySpaceComp_mem_floerBrokenTrajectorySpaceBoundary
    (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))
    (hne : (floerLevels ω H c x₀ q).Nonempty)
    (p : floerBrokenTrajectorySpace ω H J c x₀ q × floerBrokenTrajectorySpace ω H J c q x₁) :
    floerBrokenTrajectorySpaceComp ω H J hq h p ∈
      floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁ :=
  (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).brokenRecordsComp_mem_brokenRecordsBoundary hq h hne p

/-- **Composites are broken**, for the composition maps indexed by the orbits: if some level lies
between the actions of `y` and `x`, every composite at `y` lies in the boundary. -/
theorem floerBrokenTrajectorySpaceOrbitComp_mem_floerBrokenTrajectorySpaceBoundary
    {x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
    (hne : (floerLevels ω H c x y).Nonempty)
    (p : floerBrokenTrajectorySpace ω H J c x y × floerBrokenTrajectorySpace ω H J c y z) :
    floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z p ∈
      floerBrokenTrajectorySpaceBoundary ω H J c x z := by
  rw [floerBrokenTrajectorySpaceOrbitComp_eq hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z
    (contractibleLoopAction_mem_Ioo_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt
      hJ₀ p.1.property p.2.property)]
  exact floerBrokenTrajectorySpaceComp_mem_floerBrokenTrajectorySpaceBoundary hω hωe hH hHper hJ
    hJper hJt hJ₀ _ _ hne p

/-! ### Compactness -/

section Nondegenerate

variable (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

include hc hnd

/-- **Records of trajectories converge to records of broken trajectories.** Let all one-periodic
orbits of `H` be nondegenerate, and let no level be the action of a contractible one. Every sequence
of records of Floer trajectories from `x₀` to `x₁` has a subsequence converging to a point of the
compactified moduli space. -/
theorem exists_subseq_tendsto_mem_floerBrokenTrajectorySpace
    {w : ℕ → floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : ∀ k, w k ∈ floerTrajectoryRecords ω H J c x₀ x₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w₀ ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁,
      Tendsto (w ∘ φ) atTop (𝓝 w₀) := by
  have hne := (mem_floerTrajectoryRecords.1 (hw 0)).1
  choose u hu hrec using fun k ↦ (mem_floerTrajectoryRecords.1 (hw k)).2
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hnd hne hu
  have hb : IsBrokenFloerTrajectory ω H J y g :=
    ⟨fun j e ↦ (hanti j.castSucc_lt_succ).ne' (congrArg _ e), hg⟩
  exact ⟨φ, hφ, hb.exists_tendsto_mem_brokenRecords hne hy0 hyl
    (fun j ↦ hc _ (IsBrokenFloerTrajectory.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper
      hJt hb (by simp) j))
    (fun j i hi v hv ↦ exists_tendsto_translationFlow_of_contractibleLoopAction_eq hω hωe hH hHper
      hJ hJper hJt hJ₀ i.property hi (fun n ↦ isInvariant_translationFlow_floerTrajectorySpace
        (τ j n) (hu (φ n))) (hg j) (hconv j) hv) fun n ↦ hrec (φ n)⟩

/-- **The compactified moduli space is sequentially compact.** -/
theorem isSeqCompact_floerBrokenTrajectorySpace :
    IsSeqCompact (floerBrokenTrajectorySpace ω H J c x₀ x₁) :=
  (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).isSeqCompact_brokenRecords hc
    (hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField (hH.of_le (by norm_num))
      fun x hx ↦ hnd x (contractiblePeriodicSolutions_subset hx)) fun _ _ _ hw ↦
        exists_subseq_tendsto_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
          hw

variable [Countable ι]

/-- **The compactified moduli space is compact**, in every index difference. -/
theorem isCompact_floerBrokenTrajectorySpace :
    IsCompact (floerBrokenTrajectorySpace ω H J c x₀ x₁) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  let := metrizableSpaceMetric C(ℝ × ℝ, M)
  exact (isSeqCompact_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hc
    hnd).isCompact

/-- **Limits of trajectories are broken trajectories.** The closure of the records of the unbroken
trajectories consists of records of broken trajectories. -/
theorem closure_floerTrajectoryRecords_subset :
    closure (floerTrajectoryRecords ω H J c x₀ x₁) ⊆ floerBrokenTrajectorySpace ω H J c x₀ x₁ :=
  closure_minimal floerTrajectoryRecords_subset_floerBrokenTrajectorySpace
    (isCompact_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd).isClosed

/-- **The composition maps are closed embeddings.** -/
theorem isClosedEmbedding_floerBrokenTrajectorySpaceComp
    (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    IsClosedEmbedding (floerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω H J hq h) := by
  have hK {x y : ℝ → M} : CompactSpace (floerBrokenTrajectorySpace ω H J c x y) :=
    isCompact_iff_compactSpace.1
      (isCompact_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd)
  have := hK (x := x₀) (y := q)
  have := hK (x := q) (y := x₁)
  exact (map_continuous _).isClosedEmbedding (injective_floerBrokenTrajectorySpaceComp hq h)

/-! ### The boundary and the interior -/

variable (hsep : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y →
      ∃ i, c i ∈ Ioo (contractibleLoopAction ω.val H x) (contractibleLoopAction ω.val H y))

include hsep

omit hnd [Countable ι] in
/-- **The boundary is the union of the product faces.** Let the levels separate the actions of the
contractible one-periodic orbits. The boundary of the compactified moduli space from `x₀` to `x₁` is
the union, over the orbits `q` whose action lies strictly between those of `x₁` and `x₀`, of the
images of the composition maps at `q`. -/
theorem floerBrokenTrajectorySpaceBoundary_eq_iUnion :
    floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁ =
      ⋃ (q : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (h : contractibleLoopAction ω.val H q ∈
          Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)),
        range (floerBrokenTrajectorySpaceComp ω H J (hc q q.property) h) :=
  (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).brokenRecordsBoundary_eq_iUnion hc hsep

/-- **The boundary is closed** in the compactified moduli space: the unbroken trajectories form an
open subset. -/
theorem isClosed_floerBrokenTrajectorySpaceBoundary :
    IsClosed (floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁) :=
  (isConnectingRelation_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).isClosed_brokenRecordsBoundary hc hsep
    (hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField (hH.of_le (by norm_num))
      fun x hx ↦ hnd x (contractiblePeriodicSolutions_subset hx)) fun _ _ ↦
        isCompact_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd

end Nondegenerate

end Levels

/-- **The moduli space inside its compactification.** The class of a Floer trajectory from `x₀` to
`x₁ ≠ x₀` is sent to its record, the family of its translates on the levels between the actions of
`x₁` and `x₀`. -/
noncomputable def floerModuliSpaceRecord (c : ι → ℝ) (hne : x₀ ≠ x₁) :
    C(FloerModuliSpace ω H J x₀ x₁, floerBrokenTrajectorySpace ω H J c x₀ x₁) :=
  Flow.quotientRecord (fun _ hu ↦ hu) hne
    (fun _ hb ↦ floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ hb)
    (fun _ hb ↦ floerModuliSpaceHomeomorph_symm_apply hω hωe hH hHper hJ hJper hJt hJ₀ hb) c

/-- The record of a class of trajectories on the level `c i` is its representative whose loop at
`s = 0` has action `c i`. -/
@[simp]
theorem coe_floerModuliSpaceRecord_apply (hne : x₀ ≠ x₁) (m : FloerModuliSpace ω H J x₀ x₁)
    (i : floerLevels ω H c x₀ x₁) :
    (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne m).val i =
      floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ i.property m :=
  Flow.coe_quotientRecord_apply _ hne _ _ m i

/-- The image of the moduli space in its compactification is the complement of the boundary: the
unbroken trajectories. -/
theorem range_floerModuliSpaceRecord (hne : x₀ ≠ x₁) :
    range (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) =
      (floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁)ᶜ :=
  Flow.range_quotientRecord _ hne _ _ (fun _ hu ↦ hu)
    isInvariant_translationFlow_floerTrajectorySpace

/-- The moduli space embeds in its compactification, as soon as there is a level between the actions
of `x₁` and `x₀`. -/
theorem isEmbedding_floerModuliSpaceRecord (hne : x₀ ≠ x₁)
    (hlev : (floerLevels ω H c x₀ x₁).Nonempty) :
    IsEmbedding (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) :=
  Flow.isEmbedding_quotientRecord _ hne _ _ hlev

/-- **The moduli space is an open subspace of its compactification.** Let all one-periodic orbits of
`H` be nondegenerate, and let the countably many levels avoid the actions of the contractible ones
and separate them. Then the space of Floer trajectories from `x₀` to `x₁` modulo translation is an
open subspace of the compact space of broken trajectories. -/
theorem isOpenEmbedding_floerModuliSpaceRecord [Countable ι] (hne : x₀ ≠ x₁)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val H x)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hsep : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y →
          ∃ i, c i ∈ Ioo (contractibleLoopAction ω.val H x) (contractibleLoopAction ω.val H y)) :
    IsOpenEmbedding (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) := by
  refine Flow.isOpenEmbedding_quotientRecord _ hne _ _ (fun _ hu ↦ hu)
    isInvariant_translationFlow_floerTrajectorySpace (fun ⟨u, hu⟩ ↦ ?_)
    (isClosed_floerBrokenTrajectorySpaceBoundary hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hsep)
  have hu := mem_floerTrajectorySpace.1 hu
  exact hsep _ (hu.right_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt) _
    (hu.left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt)
    (hu.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne)

omit hωe hHper hJ hJper hJt hJ₀ in
/-- **Separating levels exist.** If all contractible one-periodic orbits of `H` are nondegenerate,
there is a finite set of levels that contains no action of a contractible one-periodic orbit and
contains a level between any two different ones. -/
theorem exists_finite_separating_contractibleLoopAction
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) :
    ∃ C : Set ℝ, C.Finite ∧
      (∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        contractibleLoopAction ω.val H x ∉ C) ∧
      ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          contractibleLoopAction ω.val H x < contractibleLoopAction ω.val H y →
            (C ∩ Ioo (contractibleLoopAction ω.val H x)
              (contractibleLoopAction ω.val H y)).Nonempty := by
  obtain ⟨C, hC, hdisj, hsep⟩ := ((hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField
    (hH.of_le (by norm_num)) hnd).image
      (contractibleLoopAction ω.val H)).exists_finite_disjoint_inter_Ioo_nonempty
  exact ⟨C, hC, fun x hx ↦ disjoint_right.1 hdisj (mem_image_of_mem _ hx),
    fun x hx y hy ↦ hsep _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)⟩

end Ends

/-! ### The composition maps of an autonomous Hamiltonian -/

section Autonomous

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **The composition maps for an autonomous Hamiltonian** `H` and a fixed almost complex structure
`J₀` tamed by `ω`: `TauCeti.SmoothTwoForm.floerBrokenTrajectorySpaceOrbitComp` for the constant
families, whose hypotheses on the families reduce to those on `H` and `J₀`. -/
noncomputable abbrev Tames.autonomousBrokenTrajectorySpaceComp {H : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J₀)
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

end TauCeti.SmoothTwoForm
