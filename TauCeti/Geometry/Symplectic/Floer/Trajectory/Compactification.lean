/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Order.LevelSplit
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Data.Fin.Basic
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

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBrokenFloerTrajectory`: broken Floer trajectories.
* `floerTrajectoryRecords`, `floerBrokenTrajectorySpace`: the records of unbroken trajectories, and
  the compactified moduli space.
* `floerBrokenTrajectorySpaceBoundary`: its boundary, the broken trajectories that are not unbroken.
* `floerBrokenTrajectorySpaceComp`: the composition maps.
* `floerBrokenTrajectorySpaceOrbitComp`: the composition maps for all triples of contractible
  one-periodic orbits, as required of the spaces of a twisting chain system.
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
`x (j + 1)`. -/
structure IsBrokenFloerTrajectory (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) {k : ℕ}
    (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)) : Prop where
  /-- Consecutive loops are distinct. -/
  ne : ∀ j : Fin k, x j.castSucc ≠ x j.succ
  /-- Each component is a Floer trajectory between consecutive loops. -/
  isFloerTrajectory : ∀ j : Fin k, IsFloerTrajectory ω H J (x j.castSucc) (x j.succ) (z j)

/-- The levels of the family `c` strictly between the actions of the loops `x₁` and `x₀`. -/
noncomputable abbrev floerLevels {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (c : ι → ℝ)
    (x₀ x₁ : ℝ → M) : Set ι :=
  c ⁻¹' Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)

/-- **The records of unbroken trajectories** from `x₀` to `x₁ ≠ x₀`: the families `w` of maps,
indexed by the levels of `c` between the actions of `x₁` and `x₀`, for which there is one Floer
trajectory from `x₀` to `x₁` such that each `w i` is its translate whose loop at `s = 0` has action
`c i`. -/
def floerTrajectoryRecords {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  {w | x₀ ≠ x₁ ∧ ∃ u ∈ floerTrajectorySpace ω H J x₀ x₁, ∀ i,
    contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
      ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w i}

/-- **The compactified moduli space of Floer trajectories** from `x₀` to `x₁ ≠ x₀`: the records of
the broken trajectories. A broken trajectory from `x₀` to `x₁` is recorded, on the levels of `c`
between the actions of `x₁` and `x₀`, by the family of the translates `w i` of its components whose
loop at `s = 0` has action `c i`. It is empty if `x₀ = x₁`. -/
def floerBrokenTrajectorySpace {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)) :=
  {w | x₀ ≠ x₁ ∧ ∃ (k : ℕ) (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)),
    IsBrokenFloerTrajectory ω H J x z ∧ x 0 = x₀ ∧ x (Fin.last k) = x₁ ∧ ∀ i,
      contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
        ∃ j s, translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i}

/-- **The boundary of the compactified moduli space**: its broken trajectories that are not
unbroken. -/
def floerBrokenTrajectorySpaceBoundary {ι : Type*} (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (c : ι → ℝ) (x₀ x₁ : ℝ → M) :
    Set (floerBrokenTrajectorySpace ω H J c x₀ x₁) :=
  {w | w.val ∉ floerTrajectoryRecords ω H J c x₀ x₁}

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ q : ℝ → M}
  {ι : Type*} {c : ι → ℝ}

/-- Membership in the records of unbroken trajectories. -/
theorem mem_floerTrajectoryRecords {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ floerTrajectoryRecords ω H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ u ∈ floerTrajectorySpace ω H J x₀ x₁, ∀ i,
        contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
          ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w i :=
  Iff.rfl

/-- Membership in the compactified moduli space. -/
theorem mem_floerBrokenTrajectorySpace {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)} :
    w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁ ↔
      x₀ ≠ x₁ ∧ ∃ (k : ℕ) (x : Fin (k + 1) → ℝ → M) (z : Fin k → C(ℝ × ℝ, M)),
        IsBrokenFloerTrajectory ω H J x z ∧ x 0 = x₀ ∧ x (Fin.last k) = x₁ ∧ ∀ i,
          contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
            ∃ j s, translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i :=
  Iff.rfl

/-- Membership in the boundary of the compactified moduli space. -/
@[simp]
theorem mem_floerBrokenTrajectorySpaceBoundary {w : floerBrokenTrajectorySpace ω H J c x₀ x₁} :
    w ∈ floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁ ↔
      w.val ∉ floerTrajectoryRecords ω H J c x₀ x₁ :=
  Iff.rfl

/-- The compactified moduli space from a loop to itself is empty. -/
@[simp]
theorem floerBrokenTrajectorySpace_self (x : ℝ → M) :
    floerBrokenTrajectorySpace ω H J c x x = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ hw.1 rfl

/-- A Floer trajectory between different loops is a broken trajectory with one component. -/
theorem isBrokenFloerTrajectory_one (hne : x₀ ≠ x₁) {u : C(ℝ × ℝ, M)}
    (hu : u ∈ floerTrajectorySpace ω H J x₀ x₁) :
    IsBrokenFloerTrajectory ω H J ![x₀, x₁] ![u] where
  ne j := by fin_cases j; exact hne
  isFloerTrajectory j := by fin_cases j; exact mem_floerTrajectorySpace.1 hu

/-- **Unbroken trajectories are broken trajectories** with one component. -/
theorem floerTrajectoryRecords_subset_floerBrokenTrajectorySpace :
    floerTrajectoryRecords ω H J c x₀ x₁ ⊆ floerBrokenTrajectorySpace ω H J c x₀ x₁ := by
  rintro w ⟨hne, u, hu, hw⟩
  exact ⟨hne, 1, _, _, isBrokenFloerTrajectory_one hne hu, rfl, rfl,
    fun i ↦ ⟨(hw i).1, 0, (hw i).2⟩⟩

namespace IsBrokenFloerTrajectory

variable {k k₁ k₂ : ℕ}

/-- **Broken trajectories can be put end to end.** -/
theorem append {x₁ : Fin (k₁ + 1) → ℝ → M} {z₁ : Fin k₁ → C(ℝ × ℝ, M)}
    {x₂ : Fin (k₂ + 1) → ℝ → M} {z₂ : Fin k₂ → C(ℝ × ℝ, M)}
    (h₁ : IsBrokenFloerTrajectory ω H J x₁ z₁) (h₂ : IsBrokenFloerTrajectory ω H J x₂ z₂)
    (h : x₁ (Fin.last k₁) = x₂ 0) :
    IsBrokenFloerTrajectory (k := k₁ + k₂) ω H J (Fin.append (Fin.init x₁) x₂ :)
      (Fin.append z₁ z₂) where
  ne := Fin.forall_append_init_castSucc_succ (z₁ := z₁) (z₂ := z₂) (P := fun a b _ ↦ a ≠ b) h
    h₁.ne h₂.ne
  isFloerTrajectory := Fin.forall_append_init_castSucc_succ
    (P := fun a b (u : C(ℝ × ℝ, M)) ↦ IsFloerTrajectory ω H J a b u) h h₁.isFloerTrajectory
    h₂.isFloerTrajectory

/-- A broken trajectory without its first component is a broken trajectory. -/
theorem tail {x : Fin (k + 1 + 1) → ℝ → M} {z : Fin (k + 1) → C(ℝ × ℝ, M)}
    (h : IsBrokenFloerTrajectory ω H J x z) :
    IsBrokenFloerTrajectory ω H J (Fin.tail x) (Fin.tail z) where
  ne j := by simpa only [Fin.tail, Fin.succ_castSucc] using h.ne j.succ
  isFloerTrajectory j := by
    simpa only [Fin.tail, Fin.succ_castSucc] using h.isFloerTrajectory j.succ

end IsBrokenFloerTrajectory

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
    concatLevelRecords c hq w₁ w₂ ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁ := by
  obtain ⟨-, k₁, y₁, z₁, hb₁, rfl, hl₁, hw₁⟩ := h₁
  obtain ⟨-, k₂, y₂, z₂, hb₂, h0₂, rfl, hw₂⟩ := h₂
  have h₁₂ := hl₁.trans h0₂.symm
  refine ⟨fun e ↦ (h.1.trans h.2).ne' (congrArg _ e), k₁ + k₂, _, _, hb₁.append hb₂ h₁₂,
    Fin.append_init_zero h₁₂, Fin.append_init_last, fun i ↦ ?_⟩
  rcases lt_or_gt_of_ne (hq i) with hi | hi
  · rw [concatLevelRecords_of_gt _ _ _ hi]
    obtain ⟨ha, j, s, hs⟩ := hw₂ ⟨i, i.property.1, hi⟩
    exact ⟨ha, Fin.natAdd k₁ j, s, by rwa [Fin.append_right]⟩
  · rw [concatLevelRecords_of_lt _ _ _ hi]
    obtain ⟨ha, j, s, hs⟩ := hw₁ ⟨i, hi, i.property.2⟩
    exact ⟨ha, Fin.castAdd k₂ j, s, by rwa [Fin.append_left]⟩

/-- **The composition maps of the compactified moduli spaces.** If the action of `q` lies strictly
between those of `x₁` and `x₀` and is not a level, a broken trajectory from `x₀` to `q` followed by
one from `q` to `x₁` is a broken trajectory from `x₀` to `x₁`. -/
noncomputable def floerBrokenTrajectorySpaceComp (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀)) :
    C(floerBrokenTrajectorySpace ω H J c x₀ q × floerBrokenTrajectorySpace ω H J c q x₁,
      floerBrokenTrajectorySpace ω H J c x₀ x₁) where
  toFun p := ⟨concatLevelRecords c hq p.1.val p.2.val,
    concatLevelRecords_mem_floerBrokenTrajectorySpace hq h p.1.property p.2.property⟩
  continuous_toFun := ((continuous_concatLevelRecords hq).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

variable (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
  (h : contractibleLoopAction ω.val H q ∈
    Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))

/-- The record of a composite is the concatenation of the records of its two factors. -/
@[simp]
theorem coe_floerBrokenTrajectorySpaceComp_apply
    (p : floerBrokenTrajectorySpace ω H J c x₀ q × floerBrokenTrajectorySpace ω H J c q x₁) :
    (floerBrokenTrajectorySpaceComp ω H J hq h p).val =
      concatLevelRecords c hq p.1.val p.2.val :=
  (rfl)

/-- The composition maps are injective. -/
theorem injective_floerBrokenTrajectorySpaceComp :
    Injective (floerBrokenTrajectorySpaceComp (x₀ := x₀) (x₁ := x₁) ω H J hq h) := by
  intro p p' hp
  have := congrArg (levelSplitHomeomorph h.1.le h.2.le hq) (congrArg Subtype.val hp)
  simp only [coe_floerBrokenTrajectorySpaceComp_apply, levelSplitHomeomorph_concatLevelRecords,
    Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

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
  Subtype.ext (concatLevelRecords_assoc hq hq' h'.2.le _ _ _)

end Comp

/-! ### The ends of broken trajectories -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

section Orbits

include hω hH hHper hJ hJper hJt

/-- The loops through which a broken trajectory passes are contractible one-periodic orbits. -/
theorem IsBrokenFloerTrajectory.mem_contractiblePeriodicSolutions {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFloerTrajectory ω H J x z) (hk : k ≠ 0) (j : Fin (k + 1)) :
    x j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction j using Fin.cases with
  | zero =>
    exact (h.isFloerTrajectory 0).left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt
  | succ j =>
    exact (h.isFloerTrajectory j).right_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₀` is a contractible
one-periodic orbit. -/
theorem left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    x₀ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨hne, k, x, z, h, rfl, rfl, -⟩ := hw
  exact h.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt
    (by rintro rfl; exact hne rfl) _

/-- If the compactified moduli space from `x₀` to `x₁` has a point, `x₁` is a contractible
one-periodic orbit. -/
theorem right_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    x₁ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨hne, k, x, z, h, rfl, rfl, -⟩ := hw
  exact h.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt
    (by rintro rfl; exact hne rfl) _

end Orbits

variable
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

include hω hωe hH hHper hJ hJper hJt hJ₀

/-- **The action drops along a broken trajectory.** -/
theorem IsBrokenFloerTrajectory.strictAnti_contractibleLoopAction {k : ℕ}
    {x : Fin (k + 1) → ℝ → M} {z : Fin k → C(ℝ × ℝ, M)}
    (h : IsBrokenFloerTrajectory ω H J x z) :
    StrictAnti fun j ↦ contractibleLoopAction ω.val H (x j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    (h.isFloerTrajectory j).contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ (h.ne j)

/-- The action drops from `x₀` to `x₁` if the compactified moduli space from `x₀` to `x₁` has a
point. -/
theorem contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace
    {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    contractibleLoopAction ω.val H x₁ < contractibleLoopAction ω.val H x₀ := by
  obtain ⟨hne, k, x, z, h, rfl, rfl, -⟩ := hw
  exact h.strictAnti_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀
    (Fin.pos_iff_ne_zero.2 fun hk ↦ hne (congrArg x hk).symm)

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
  eq_empty_of_forall_notMem fun _ hw ↦
    (contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀
      hw).not_ge h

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
            floerBrokenTrajectorySpace ω H J c q x₁ := by
  obtain ⟨hne, k, x, z, hb, rfl, rfl, hw⟩ := hw
  obtain _ | _ | k := k
  · exact absurd rfl hne
  · refine .inl ⟨hne, z 0, mem_floerTrajectorySpace.2 (hb.isFloerTrajectory 0), fun i ↦
      ⟨(hw i).1, ?_⟩⟩
    obtain ⟨-, j, s, hs⟩ := hw i
    exact ⟨s, by rwa [Fin.fin_one_eq_zero j] at hs⟩
  · have hanti := hb.strictAnti_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀
    have hlt : contractibleLoopAction ω.val H (x 1) ∈
        Ioo (contractibleLoopAction ω.val H (x (Fin.last (k + 2))))
          (contractibleLoopAction ω.val H (x 0)) :=
      ⟨hanti (by simp [Fin.lt_def]), hanti Fin.zero_lt_one⟩
    -- The component through a level is the first one exactly above the action of `x 1`.
    have hcomp (i) {j : Fin (k + 2)} {s : ℝ}
        (hs : translationFlow ((1, 0) : ℝ × ℝ) s (z j) = w i) :=
      (hb.isFloerTrajectory j).mem_Ioo_of_translationFlow_eq hω hωe hH hHper hJ hJper hJt hJ₀
        (hb.ne j) hs (hw i).1
    refine .inr ⟨x 1, hb.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt (by simp) _,
      hlt, ⟨hb.ne 0, z 0, mem_floerTrajectorySpace.2 (hb.isFloerTrajectory 0), fun i ↦ ?_⟩,
      ⟨fun e ↦ hlt.1.ne' (congrArg _ e), k + 1, _, _, hb.tail, rfl, rfl, fun i ↦ ?_⟩⟩
    · obtain ⟨ha, j, s, hs⟩ := hw ⟨i, hlt.1.trans i.property.1, i.property.2⟩
      rw [levelSplitHomeomorph_apply_fst]
      refine ⟨ha, s, ?_⟩
      induction j using Fin.cases with
      | zero => exact hs
      | succ j =>
        exact absurd (((hcomp _ hs).2.trans_le (hanti.antitone (by simp [Fin.le_def]))).trans
          i.property.1) (lt_irrefl _)
    · obtain ⟨ha, j, s, hs⟩ := hw ⟨i, i.property.1, i.property.2.trans hlt.2⟩
      rw [levelSplitHomeomorph_apply_snd]
      induction j using Fin.cases with
      | zero => exact absurd ((hcomp _ hs).1.trans i.property.2) (lt_irrefl _)
      | succ j => exact ⟨ha, j, s, hs⟩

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
      floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁ := by
  rintro ⟨-, u, hu, hw⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨-, k, x, z, hb, -, rfl, hp⟩ := p.1.property
  obtain ⟨-, s, hs⟩ := hw ⟨i, h.1.trans hi.1, hi.2⟩
  obtain ⟨-, j, s', hs'⟩ := hp ⟨i, hi⟩
  rw [coe_floerBrokenTrajectorySpaceComp_apply,
    concatLevelRecords_of_lt _ _ _ hi.1] at hs
  -- On the level `c i` the composite is a translate of a component of its first factor, which ends
  -- at an orbit of action at least that of `q`.
  have h₁ := mem_floerTrajectorySpace.1
    (isInvariant_translationFlow_floerTrajectorySpace s hu)
  have h₂ := mem_floerTrajectorySpace.1 (isInvariant_translationFlow_floerTrajectorySpace s'
    (mem_floerTrajectorySpace.2 (hb.isFloerTrajectory j)))
  rw [hs.trans hs'.symm] at h₁
  have hle := (hb.strictAnti_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀).antitone
    (Fin.le_last j.succ)
  exact (h.1.trans_le hle).ne (congrArg _ (h₁.right_unique h₂))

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
  have hne := (hw 0).1
  choose u hu hrec using fun k ↦ (hw k).2
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hanti, hg, hconv, -⟩ :=
    exists_subseq_forall_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hnd hne hu
  have hb : IsBrokenFloerTrajectory ω H J y g :=
    ⟨fun j e ↦ (hanti j.castSucc_lt_succ).ne' (congrArg _ e),
      fun j ↦ mem_floerTrajectorySpace.1 (hg j)⟩
  -- The translates on the level `c i` converge to a translate of the component crossing it.
  have key (i : floerLevels ω H c x₀ x₁) : ∃ j s, contractibleLoopAction ω.val H
        (fun t ↦ translationFlow ((1, 0) : ℝ × ℝ) s (g j) (0, t)) = c i ∧
      Tendsto (fun n ↦ w (φ n) i) atTop (𝓝 (translationFlow ((1, 0) : ℝ × ℝ) s (g j))) := by
    obtain ⟨j, hj⟩ := Fin.exists_succ_lt_lt_castSucc
      (g := fun j ↦ contractibleLoopAction ω.val H (y j)) (c := c i)
      (fun j ↦ (hc _ (hb.mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt (by simp) j)
        i).symm) (by simpa only [hy0] using i.property.2) (by simpa only [hyl] using i.property.1)
    refine ⟨j, exists_tendsto_translationFlow_of_contractibleLoopAction_eq hω hωe hH hHper hJ hJper
      hJt hJ₀ i.property hj (fun n ↦ isInvariant_translationFlow_floerTrajectorySpace (τ j n)
        (hu (φ n))) (hg j) (hconv j) fun n ↦ ⟨(hrec (φ n) i).1, ?_⟩⟩
    obtain ⟨s, hs⟩ := (hrec (φ n) i).2
    exact ⟨s - τ j n, by rw [← Flow.map_add, sub_add_cancel, hs]⟩
  choose j s hs hlim using key
  exact ⟨φ, hφ, fun i ↦ translationFlow ((1, 0) : ℝ × ℝ) (s i) (g (j i)),
    ⟨hne, ℓ + 1, y, g, hb, hy0, hyl, fun i ↦ ⟨hs i, j i, s i, rfl⟩⟩, tendsto_pi_nhds.2 hlim⟩

/-- **The compactified moduli space is sequentially compact.** -/
theorem isSeqCompact_floerBrokenTrajectorySpace :
    IsSeqCompact (floerBrokenTrajectorySpace ω H J c x₀ x₁) := by
  set P := contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1
  have hnd' x (hx : x ∈ P) := hnd x (contractiblePeriodicSolutions_subset hx)
  have hP : P.Finite := hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField
    (hH.of_le (by norm_num)) hnd'
  -- Induct on the action of `x₀` over the finitely many orbits.
  suffices key : ∀ x ∈ P, IsSeqCompact (floerBrokenTrajectorySpace ω H J c x x₁) by
    intro w hw
    exact key x₀ (left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace hω hH
      hHper hJ hJper hJt (hw 0)) hw
  refine hω.contractiblePeriodicSolutions_induction (hH.of_le (by norm_num)) hnd'
    (contractibleLoopAction ω.val H) (P := fun x ↦ IsSeqCompact (floerBrokenTrajectorySpace ω H J c
      x x₁)) fun x _ ih w hw ↦ ?_
  by_cases hU : ∃ᶠ n in atTop, w n ∈ floerTrajectoryRecords ω H J c x x₁
  · obtain ⟨φ, hφ, hwφ⟩ := extraction_of_frequently_atTop hU
    obtain ⟨ψ, hψ, w₀, hw₀, hlim⟩ := exists_subseq_tendsto_mem_floerBrokenTrajectorySpace hω hωe hH
      hHper hJ hJper hJt hJ₀ hc hnd hwφ
    exact ⟨w₀, hw₀, φ ∘ ψ, hφ.comp hψ, hlim⟩
  -- Infinitely many terms break first at the same orbit `q`.
  have : Finite P := hP
  obtain ⟨⟨q, hq⟩, hfr⟩ : ∃ q : P, ∃ᶠ n in atTop, ∃ h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x),
      (levelSplitHomeomorph h.1.le h.2.le (hc q q.property) (w n)).1 ∈
        floerTrajectoryRecords ω H J c x q ∧
      (levelSplitHomeomorph h.1.le h.2.le (hc q q.property) (w n)).2 ∈
        floerBrokenTrajectorySpace ω H J c q x₁ := by
    by_contra hcon
    obtain ⟨n, hn, hn'⟩ := ((not_frequently.1 hU).and
      (eventually_all.2 fun q ↦ not_frequently.1 (not_exists.1 hcon q))).exists
    obtain ⟨q, hq, h⟩ := (mem_floerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem hω hωe hH
      hHper hJ hJper hJt hJ₀ hc (hw n)).resolve_left hn
    exact hn' ⟨q, hq⟩ h
  obtain ⟨φ, hφ, hwφ⟩ := extraction_of_frequently_atTop hfr
  have h := (hwφ 0).choose
  have hw₁ n := (hwφ n).choose_spec.1
  have hw₂ n := (hwφ n).choose_spec.2
  obtain ⟨ψ, hψ, a, ha, hlima⟩ := exists_subseq_tendsto_mem_floerBrokenTrajectorySpace hω hωe hH
    hHper hJ hJper hJt hJ₀ hc hnd hw₁
  obtain ⟨b, hb, θ, hθ, hlimb⟩ := ih q hq h.2 fun n ↦ hw₂ (ψ n)
  refine ⟨_, concatLevelRecords_mem_floerBrokenTrajectorySpace (hc q hq) h ha hb,
    φ ∘ ψ ∘ θ, hφ.comp (hψ.comp hθ), ?_⟩
  exact (((continuous_concatLevelRecords (hc q hq)).tendsto (a, b)).comp
    ((hlima.comp hθ.tendsto_atTop).prodMk_nhds hlimb)).congr fun n ↦
      concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc q hq) _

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
        range (floerBrokenTrajectorySpaceComp ω H J (hc q q.property) h) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (iUnion₂_subset fun q h ↦ range_subset_iff.2 fun p ↦ ?_)
  · obtain ⟨q, hq, h, h₁, h₂⟩ := (mem_floerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem hω
      hωe hH hHper hJ hJper hJt hJ₀ hc w.property).resolve_left hw
    exact mem_iUnion₂.2 ⟨⟨q, hq⟩, h,
      ⟨⟨_, floerTrajectoryRecords_subset_floerBrokenTrajectorySpace h₁⟩, ⟨_, h₂⟩⟩,
      Subtype.ext (concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc q hq) w.val)⟩
  · exact floerBrokenTrajectorySpaceComp_mem_floerBrokenTrajectorySpaceBoundary hω hωe hH hHper hJ
      hJper hJt hJ₀ _ h (hsep q q.property x₀
        (left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace hω hH hHper hJ
          hJper hJt p.1.property) h.2) p

/-- **The boundary is closed** in the compactified moduli space: the unbroken trajectories form an
open subset. -/
theorem isClosed_floerBrokenTrajectorySpaceBoundary :
    IsClosed (floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁) := by
  have : Finite (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :=
    hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField (hH.of_le (by norm_num))
      fun x hx ↦ hnd x (contractiblePeriodicSolutions_subset hx)
  rw [floerBrokenTrajectorySpaceBoundary_eq_iUnion hω hωe hH hHper hJ hJper hJt hJ₀ hc hsep]
  exact isClosed_iUnion_of_finite fun q ↦ isClosed_iUnion_of_finite fun h ↦
    (isClosedEmbedding_floerBrokenTrajectorySpaceComp hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd _
      h).isClosed_range

end Nondegenerate

end Levels

/-- The representatives of a class of trajectories on the levels between the actions of its ends
form the record of an unbroken trajectory. -/
theorem floerModuliSpaceHomeomorph_mem_floerTrajectoryRecords (hne : x₀ ≠ x₁)
    (m : FloerModuliSpace ω H J x₀ x₁) :
    (fun i : floerLevels ω H c x₀ x₁ ↦
      (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ i.property m : C(ℝ × ℝ, M))) ∈
      floerTrajectoryRecords ω H J c x₀ x₁ := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep m
  exact ⟨hne, u.val, u.property, fun i ↦ ⟨(floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt
    hJ₀ i.property _).property.2, _, (coe_floerModuliSpaceHomeomorph_mk hω hωe hH hHper hJ hJper hJt
      hJ₀ i.property u).symm⟩⟩

/-- **The moduli space inside its compactification.** The class of a Floer trajectory from `x₀` to
`x₁ ≠ x₀` is sent to its record, the family of its translates on the levels between the actions of
`x₁` and `x₀`. -/
noncomputable def floerModuliSpaceRecord (c : ι → ℝ) (hne : x₀ ≠ x₁) :
    C(FloerModuliSpace ω H J x₀ x₁, floerBrokenTrajectorySpace ω H J c x₀ x₁) where
  toFun m := ⟨fun i ↦ floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ i.property m,
    floerTrajectoryRecords_subset_floerBrokenTrajectorySpace
      (floerModuliSpaceHomeomorph_mem_floerTrajectoryRecords hω hωe hH hHper hJ hJper hJt hJ₀ hne
        m)⟩
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal.comp
    (Homeomorph.continuous _)).subtype_mk _

/-- The record of a class of trajectories on the level `c i` is its representative whose loop at
`s = 0` has action `c i`. -/
@[simp]
theorem coe_floerModuliSpaceRecord_apply (hne : x₀ ≠ x₁) (m : FloerModuliSpace ω H J x₀ x₁)
    (i : floerLevels ω H c x₀ x₁) :
    (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne m).val i =
      floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀ i.property m :=
  (rfl)

/-- The image of the moduli space in its compactification is the complement of the boundary: the
unbroken trajectories. -/
theorem range_floerModuliSpaceRecord (hne : x₀ ≠ x₁) :
    range (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) =
      (floerBrokenTrajectorySpaceBoundary ω H J c x₀ x₁)ᶜ := by
  ext w
  rw [mem_compl_iff, mem_floerBrokenTrajectorySpaceBoundary, not_not]
  constructor
  · rintro ⟨m, rfl⟩
    exact floerModuliSpaceHomeomorph_mem_floerTrajectoryRecords hω hωe hH hHper hJ hJper hJt hJ₀ hne
      m
  · rintro ⟨-, u, hu, hw⟩
    refine ⟨Quotient.mk _ ⟨u, hu⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    obtain ⟨ha, s, hs⟩ := hw i
    have hwi : w.val i ∈ floerTrajectorySpace ω H J x₀ x₁ :=
      hs ▸ isInvariant_translationFlow_floerTrajectorySpace s hu
    have hs' : translationFlow ((1, 0) : ℝ × ℝ) (-s) (w.val i) = u := by
      rw [← hs, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    exact congrArg Subtype.val ((floerModuliSpaceHomeomorph_mk_eq_iff hω hωe hH hHper hJ hJper hJt
      hJ₀ i.property ⟨u, hu⟩ ⟨w.val i, hwi, ha⟩).2 ⟨-s, hs'⟩)

/-- The moduli space embeds in its compactification, as soon as there is a level between the actions
of `x₁` and `x₀`. -/
theorem isEmbedding_floerModuliSpaceRecord (hne : x₀ ≠ x₁)
    (hlev : (floerLevels ω H c x₀ x₁).Nonempty) :
    IsEmbedding (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c hne) := by
  obtain ⟨i, hi⟩ := hlev
  -- Reading a record on one level is an embedding of the moduli space.
  refine .of_comp (map_continuous _)
    ((continuous_apply (⟨i, hi⟩ : floerLevels ω H c x₀ x₁)).comp continuous_subtypeVal) ?_
  exact IsEmbedding.subtypeVal.comp (floerModuliSpaceHomeomorph hω hωe hH hHper hJ hJper hJt hJ₀
    hi).isEmbedding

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
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty (FloerModuliSpace ω H J x₀ x₁) with hE | ⟨⟨m⟩⟩
    · exact .of_subsingleton _
    · obtain ⟨u, -⟩ := Quotient.exists_rep m
      have hu := mem_floerTrajectorySpace.1 u.property
      exact isEmbedding_floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ hne
        (hsep _ (hu.right_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt) _
          (hu.left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt)
          (hu.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne))
  · rw [range_floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ hne]
    exact (isClosed_floerBrokenTrajectorySpaceBoundary hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
      hsep).isOpen_compl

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

end TauCeti.SmoothTwoForm
