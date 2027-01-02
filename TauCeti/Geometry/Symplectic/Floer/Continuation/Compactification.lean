/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Embedding
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.ConnectingOrbit
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.End
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact

/-!
# Compactified moduli spaces of continuation cylinders

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `Q ⊆ M` be compact, and let
`(G, J)` be a homotopy of Floer data, constant for `s ≤ -r` and for `s ≥ r`, from `(H₀, J₀)` to
`(H₁, J₁)`. Continuation cylinders from a one-periodic orbit of `H₀` to one of `H₁` degenerate by
breaking at both ends: Floer trajectories of `(H₀, J₀)` split off at `s → -∞`, and Floer
trajectories of `(H₁, J₁)` at `s → +∞`. This file constructs the compactification of the moduli
spaces of continuation cylinders with values in `Q` by these broken cylinders, in every dimension,
together with its composition maps, and describes its boundary.

## The construction

A continuation cylinder `u` is the same as an orbit of the translation flow on the compact space of
shifted cylinders, the pairs `(σ, u)` of a shift `σ ∈ [-∞, ∞]` and a solution of the Floer equation
of the data shifted by `σ` (`TauCeti.SmoothTwoForm.shiftedCylinderSpace`). For large `m` the tilted
action `A(σ, u) - m tanh σ` is a strict Lyapunov function of this flow. The compactification is the
space of broken orbits of this flow (`Flow.brokenOrbitSpace`) from a rest point over `-∞` to one
over `+∞`: a broken cylinder is recorded by its points on given levels of the tilted action.

Over `-∞` the tilted action is the action of `H₀` plus `m`, and over `+∞` it is the action of `H₁`
minus `m`. Given levels `c₀` for the first action and `c₁` for the second, we use the levels
`c₀ + m`, `0` and `c₁ - m` (`TauCeti.Floer.tiltedLevels`). If `m` is larger than the absolute values
of all levels and actions, the tilted action is positive over `-∞` and negative over `+∞`, and the
orbits over the two ends are recorded on the levels `c₀` and `c₁` respectively. So the first factor
of a composite breaking over `-∞` is a point of the space of broken Floer trajectories of
`(H₀, J₀)` on the levels `c₀` (`TauCeti.SmoothTwoForm.floerBrokenCylinderSpace`), which does not
depend on the homotopy nor on `m`, and likewise at the other end. This is needed to compare the
continuation maps of different homotopies, whose sources and targets have to be the same.

The rest points of the translation flows of the two ends are the one-periodic orbits in `Q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.stationaryCylinderEquiv`). If these are finitely many,
finite sets of levels that avoid and separate their actions exist by
`Set.Finite.exists_finite_disjoint_inter_Ioo_nonempty`.

The results assume conditions on the orbits and on the levels, as in
`TauCeti.Dynamics.Flow.BrokenOrbit.Space`. Admissible tilts exist for bounded levels that avoid the
actions of the orbits in `Q`. Compactness, and the composition maps being closed embeddings, assume
that both ends have finitely many one-periodic orbits in `Q` and that there are countably many
levels. The description of the boundary assumes that the levels of each end separate the actions of
its orbits in `Q`. The open subspace of unbroken cylinders assumes all of these.

No transversality is assumed. Accordingly nothing is said about manifold charts of the compactified
space, or about which broken cylinders are limits of unbroken ones.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `IsTiltedFloerHomotopy`: the data of a homotopy, the levels at its ends, and a large tilt `m`.
* `IsTiltedFloerHomotopy.brokenContinuationSpace`: the compactified moduli space, and
  `IsTiltedFloerHomotopy.brokenContinuationSpaceBoundary`: its boundary.
* `IsTiltedFloerHomotopy.brokenContinuationSpaceSourceComp`,
  `IsTiltedFloerHomotopy.brokenContinuationSpaceTargetComp`: the composition maps, breaking over
  `-∞` and over `+∞`. These are the maps `κ` and `κ'` of a continuation chain system
  (`TauCeti.ContinuationChainSystem`).
* `IsTiltedFloerHomotopy.continuationCylinderRecord`: the map from the space of continuation
  cylinders to its compactification.

## Main results

In the same namespace:

* `IsFloerHomotopy.exists_forall_isTiltedFloerHomotopy`: every large tilt is admissible, for
  bounded levels that avoid the actions of the orbits in `Q`.
* `IsFloerHomotopy.shiftedAction_endCylinder`, `IsFloerHomotopy.tiltedAction_endCylinder`: over an
  end `σ` the action is the action of the end, and the tilted action is this minus `m tanh σ`.
* `IsTiltedFloerHomotopy.exists_tiltedLevels_mem_Ioo`: the levels separate the tilted actions of
  the rest points, if the levels of each end separate the actions of its orbits in `Q`.
* `IsTiltedFloerHomotopy.isCompact_brokenContinuationSpace`: the compactified space is compact, if
  both ends have finitely many one-periodic orbits in `Q` and there are countably many levels.
* `IsTiltedFloerHomotopy.brokenContinuationSpaceSourceComp_assoc`,
  `IsTiltedFloerHomotopy.brokenContinuationSpaceTargetComp_sourceComp`,
  `IsTiltedFloerHomotopy.brokenContinuationSpaceTargetComp_assoc`: the composition maps are
  associative.
* `IsTiltedFloerHomotopy.brokenContinuationSpaceBoundary_eq_iUnion_range`: the boundary is the
  union of the images of the two kinds of composition maps, if the levels of each end separate the
  actions of its orbits in `Q`.
* `IsTiltedFloerHomotopy.isClosedEmbedding_brokenContinuationSpaceSourceComp`,
  `IsTiltedFloerHomotopy.isClosedEmbedding_brokenContinuationSpaceTargetComp`: the composition maps
  are closed embeddings, if both ends have finitely many one-periodic orbits in `Q` and there are
  countably many levels.
* `IsTiltedFloerHomotopy.isOpenEmbedding_continuationCylinderRecord`: the space of continuation
  cylinders is an open subspace, the complement of the boundary, under all of these conditions.
* `IsFloerHomotopy.finite_setOf_mem_periodicSolutions_of_isFloerEnd`: an end has finitely many
  one-periodic orbits in `Q` if these are nondegenerate.
  In the results of `IsTiltedFloerHomotopy` with the suffix `_of_isNondegenerateFixedPt`,
  nondegeneracy of the orbits in `Q` at both ends therefore replaces the finiteness hypothesis:
  * `isCompact_brokenContinuationSpace_of_isNondegenerateFixedPt`,
    `isClosedEmbedding_brokenContinuationSpaceSourceComp_of_isNondegenerateFixedPt`,
    `isClosedEmbedding_brokenContinuationSpaceTargetComp_of_isNondegenerateFixedPt`: compactness
    and the closed embeddings, if there are countably many levels.
  * `isClosed_brokenContinuationSpaceBoundary_of_isNondegenerateFixedPt`: the boundary is closed,
    if there are countably many levels and the levels of each end separate the actions of its
    orbits in `Q`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the moduli spaces of
  continuation cylinders and their boundary.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on the compactness of the spaces of continuation cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
-/

public section

open Filter Function Set Topology
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

/-- **The levels of the tilted action**: the levels `c₀` of the action over `-∞`, raised by `m`, the
level `0`, and the levels `c₁` of the action over `+∞`, lowered by `m`. -/
def tiltedLevels {ι₀ ι₁ : Type*} (c₀ : ι₀ → ℝ) (c₁ : ι₁ → ℝ) (m : ℝ) : ι₀ ⊕ Unit ⊕ ι₁ → ℝ :=
  Sum.elim (fun i ↦ c₀ i + m) (Sum.elim (fun _ ↦ 0) fun i ↦ c₁ i - m)

section

variable {ι₀ ι₁ : Type*} (c₀ : ι₀ → ℝ) (c₁ : ι₁ → ℝ) (m : ℝ)

@[simp]
theorem tiltedLevels_inl (i : ι₀) : tiltedLevels c₀ c₁ m (.inl i) = c₀ i + m :=
  (rfl)

@[simp]
theorem tiltedLevels_inr_inl (i : Unit) : tiltedLevels c₀ c₁ m (.inr (.inl i)) = 0 :=
  (rfl)

@[simp]
theorem tiltedLevels_inr_inr (i : ι₁) : tiltedLevels c₀ c₁ m (.inr (.inr i)) = c₁ i - m :=
  (rfl)

end

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {r : ℝ≥0} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}
  {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {ι₀ ι₁ : Type*} {c₀ : ι₀ → ℝ} {c₁ : ι₁ → ℝ} {m : ℝ}

/-- **A homotopy of Floer data with a tilt.** The homotopy `(G, J)` runs from `(H₀, J₀)` to
`(H₁, J₁)`, the form `ω = dα` is exact, and the cylinders have values in the compact set `Q`. No
level of `c₀` or `c₁` is the action of a one-periodic orbit in `Q` of `H₀` or `H₁` respectively. The
tilt `m` is so large that the tilted action decreases strictly along the shifted cylinders that are
not rest points, and that it exceeds the absolute values of all levels and of the actions of all
shifted cylinders. So the tilted action is positive over `-∞` and negative over `+∞`. -/
structure IsNondegenerate.IsTiltedFloerHomotopy [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (H₀ : ℝ → M → ℝ) (J₀ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (H₁ : ℝ → M → ℝ) (J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (c₀ : ι₀ → ℝ) (c₁ : ι₁ → ℝ) (m : ℝ) : Prop extends hω.IsFloerHomotopy r G J where
  /-- The data over `-∞` are `(H₀, J₀)`. -/
  left : IsFloerEnd r G J ⊥ H₀ J₀
  /-- The data over `+∞` are `(H₁, J₁)`. -/
  right : IsFloerEnd r G J ⊤ H₁ J₁
  /-- The form is exact, with primitive `α`. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- The set `Q` is compact. -/
  isCompact : IsCompact Q
  /-- No level of `c₀` is the action of an orbit of `H₀`. -/
  left_level_ne : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
    (∀ t, x t ∈ Q) → ∀ i, c₀ i ≠ exactLoopAction α.val H₀ x
  /-- No level of `c₁` is the action of an orbit of `H₁`. -/
  right_level_ne : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
    (∀ t, x t ∈ Q) → ∀ i, c₁ i ≠ exactLoopAction α.val H₁ x
  /-- The tilted action decreases strictly along the orbits that are not rest points. -/
  tiltedAction_lt : ∀ (x : shiftedCylinderSpace ω r G J Q) (c : ℝ), 0 < c →
    shiftedCylinderFlow ω r G J Q c x ≠ x →
      tiltedAction α r G m (shiftedCylinderFlow ω r G J Q c x).val < tiltedAction α r G m x.val
  /-- The tilt exceeds the actions of the shifted cylinders. -/
  abs_shiftedAction_lt : ∀ x : shiftedCylinderSpace ω r G J Q, |shiftedAction α r G x.val| < m
  /-- The tilt exceeds the levels over `-∞`. -/
  abs_left_level_lt : ∀ i, |c₀ i| < m
  /-- The tilt exceeds the levels over `+∞`. -/
  abs_right_level_lt : ∀ i, |c₁ i| < m

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}

/-- **Every large tilt is admissible.** Let `(G, J)` be a homotopy of Floer data from `(H₀, J₀)` to
`(H₁, J₁)` for the exact form `ω = dα`, let `Q` be compact, and let `c₀` and `c₁` be bounded
families of levels that contain no action of a one-periodic orbit in `Q` of the respective end. Then
the conditions of `TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy` hold for all large
`m`. -/
theorem IsNondegenerate.IsFloerHomotopy.exists_forall_isTiltedFloerHomotopy [T2Space M]
    (h : hω.IsFloerHomotopy r G J) (h₀ : IsFloerEnd r G J ⊥ H₀ J₀) (h₁ : IsFloerEnd r G J ⊤ H₁ J₁)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hc₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, x t ∈ Q) → ∀ i, c₀ i ≠ exactLoopAction α.val H₀ x)
    (hc₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, x t ∈ Q) → ∀ i, c₁ i ≠ exactLoopAction α.val H₁ x)
    (hb₀ : Bornology.IsBounded (range c₀)) (hb₁ : Bornology.IsBounded (range c₁)) :
    ∃ m₀, ∀ m > m₀, hω.IsTiltedFloerHomotopy α r G J Q H₀ J₀ H₁ J₁ c₀ c₁ m := by
  have := h.compactSpace_shiftedCylinderSpace hα hQ
  obtain ⟨m₀, hm₀⟩ := h.exists_forall_tiltedAction_lt hα hQ
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h.continuous_shiftedAction (Q := Q) hα hQ).continuousOn
  obtain ⟨B₀, hB₀⟩ := hb₀.exists_norm_le
  obtain ⟨B₁, hB₁⟩ := hb₁.exists_norm_le
  refine ⟨max m₀ (max A (max B₀ B₁)), fun m hm ↦ ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hm
  exact ⟨h, h₀, h₁, hα, hQ, hc₀, hc₁, hm₀ m hm.1, fun x ↦ (hA x (mem_univ x)).trans_lt hm.2.1,
    fun i ↦ (hB₀ _ (mem_range_self i)).trans_lt hm.2.2.1,
    fun i ↦ (hB₁ _ (mem_range_self i)).trans_lt hm.2.2.2⟩

/-- **The action over an end** is the action of the loop at `s = 0` for the Hamiltonians of the
end. -/
theorem IsNondegenerate.IsFloerHomotopy.shiftedAction_endCylinder (h : hω.IsFloerHomotopy r G J)
    {σ : EReal} {H' : ℝ → M → ℝ} {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd r G J σ H' J') (u : floerCylinderSpace ω H' J' Q) :
    shiftedAction α r G (h.endCylinder hE u).val =
      exactLoopAction α.val H' fun t ↦ u.val (0, t) := by
  rw [h.coe_endCylinder, shiftedAction_def, exactLoopAction_def]
  simp only [hE.hamiltonian_eq]

/-- **The tilted action over an end** `σ` is the action of the end, minus `m tanh σ`. -/
theorem IsNondegenerate.IsFloerHomotopy.tiltedAction_endCylinder (h : hω.IsFloerHomotopy r G J)
    {σ : EReal} {H' : ℝ → M → ℝ} {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd r G J σ H' J') (u : floerCylinderSpace ω H' J' Q) :
    tiltedAction α r G m (h.endCylinder hE u).val =
      exactLoopAction α.val H' (fun t ↦ u.val (0, t)) - m * EReal.tanh σ := by
  rw [tiltedAction_def, h.shiftedAction_endCylinder hE, h.coe_endCylinder]

/-- **An end has finitely many one-periodic orbits in a compact set** `Q` if these are
nondegenerate. -/
theorem IsNondegenerate.IsFloerHomotopy.finite_setOf_mem_periodicSolutions_of_isFloerEnd
    [T2Space M] (h : hω.IsFloerHomotopy r G J) {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd r G J σ H' J') (hQ : IsCompact Q)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1, (∀ t, x t ∈ Q) →
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1 | ∀ t, x t ∈ Q}.Finite :=
  hω.finite_setOf_mem_periodicSolutions_hamiltonianVectorField_of_isCompact
    ((h.contMDiff_of_isFloerEnd hE).of_le (by simp)) hQ hnd

namespace IsNondegenerate.IsTiltedFloerHomotopy

variable (h : hω.IsTiltedFloerHomotopy α r G J Q H₀ J₀ H₁ J₁ c₀ c₁ m)

/-! ### The two ends inside the space of shifted cylinders -/

include h in
/-- The tilt exceeds the actions of the Floer cylinders of an end. -/
private theorem abs_exactLoopAction_lt {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd r G J σ H' J') (u : floerCylinderSpace ω H' J' Q) :
    |exactLoopAction α.val H' fun t ↦ u.val (0, t)| < m :=
  h.shiftedAction_endCylinder hE u ▸ h.abs_shiftedAction_lt (h.endCylinder hE u)

/-- The tilted action is positive over `-∞`. -/
private theorem tiltedAction_endCylinder_left_pos (u : floerCylinderSpace ω H₀ J₀ Q) :
    0 < tiltedAction α r G m (h.endCylinder h.left u).val := by
  have := (abs_lt.1 (h.abs_exactLoopAction_lt h.left u)).1
  rw [h.tiltedAction_endCylinder, EReal.tanh_bot]
  linarith

/-- The tilted action is negative over `+∞`. -/
private theorem tiltedAction_endCylinder_right_neg (u : floerCylinderSpace ω H₁ J₁ Q) :
    tiltedAction α r G m (h.endCylinder h.right u).val < 0 := by
  have := (abs_lt.1 (h.abs_exactLoopAction_lt h.right u)).2
  rw [h.tiltedAction_endCylinder, EReal.tanh_top]
  linarith

omit [I.Boundaryless] in
include h in
/-- The levels of the end `-∞` are positive. -/
private theorem tiltedLevels_inl_pos (i : ι₀) : 0 < tiltedLevels c₀ c₁ m (.inl i) := by
  have := (abs_lt.1 (h.abs_left_level_lt i)).1
  rw [tiltedLevels_inl]
  linarith

omit [I.Boundaryless] in
include h in
/-- The levels of the end `+∞` are negative. -/
private theorem tiltedLevels_inr_inr_neg (i : ι₁) : tiltedLevels c₀ c₁ m (.inr (.inr i)) < 0 := by
  have := (abs_lt.1 (h.abs_right_level_lt i)).2
  rw [tiltedLevels_inr_inr]
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A broken orbit whose two ends lie over the same shift stays over this shift. -/
private theorem forall_fst_eq {k : ℕ} {y : Fin (k + 1) → shiftedCylinderSpace ω r G J Q}
    {z : Fin k → shiftedCylinderSpace ω r G J Q}
    (hb : Flow.IsBrokenOrbit (shiftedCylinderFlow ω r G J Q) y z)
    (he : (y 0).val.1 = (y (Fin.last k)).val.1) :
    (∀ j, (y j).val.1 = (y 0).val.1) ∧ ∀ j, (z j).val.1 = (y 0).val.1 := by
  refine hb.forall_apply_eq_of_apply_eq (h := fun x ↦ x.val.1) (fun {a b x} hx ↦ ?_) he
  rcases fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hx with h | h | h <;>
    simp [h]

/-- **The Floer cylinders of the end `-∞` inside the space of shifted cylinders.** Broken Floer
trajectories of `(H₀, J₀)` are broken orbits of shifted cylinders over `-∞`. -/
theorem isBrokenOrbitEmbedding_left : Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H₀ J₀ Q)
    (fun u ↦ exactLoopAction α.val H₀ fun t ↦ u.val (0, t)) c₀ (shiftedCylinderFlow ω r G J Q)
    (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.left)
    Sum.inl m where
  isEmbedding := h.isEmbedding_endCylinder h.left
  map_flow := h.endCylinder_floerCylinderFlow h.left
  apply_eq u := (h.tiltedAction_endCylinder h.left u).trans (by rw [EReal.tanh_bot]; ring)
  injective_levelIndex := Sum.inl_injective
  level_eq _ := by simp
  mem_range_of_level_mem_Ioo {i p q} hi := by
    -- The other levels are not positive, unlike the tilted action over `-∞`.
    have hq := (h.tiltedAction_endCylinder_left_pos q).trans hi.1
    rcases i with i | i | i
    · exact mem_range_self i
    · exact (lt_irrefl (0 : ℝ) hq).elim
    · exact (lt_asymm hq (h.tiltedLevels_inr_inr_neg i)).elim
  mem_range_of_isBrokenOrbit hb h0 hl := by
    simp only [h.mem_range_endCylinder_iff] at h0 hl ⊢
    simpa only [h0] using forall_fst_eq hb (h0.trans hl.symm)

/-- **The Floer cylinders of the end `+∞` inside the space of shifted cylinders.** Broken Floer
trajectories of `(H₁, J₁)` are broken orbits of shifted cylinders over `+∞`. -/
theorem isBrokenOrbitEmbedding_right : Flow.IsBrokenOrbitEmbedding (floerCylinderFlow ω H₁ J₁ Q)
    (fun u ↦ exactLoopAction α.val H₁ fun t ↦ u.val (0, t)) c₁ (shiftedCylinderFlow ω r G J Q)
    (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.right)
    (Sum.inr ∘ Sum.inr) (-m) where
  isEmbedding := h.isEmbedding_endCylinder h.right
  map_flow := h.endCylinder_floerCylinderFlow h.right
  apply_eq u := (h.tiltedAction_endCylinder h.right u).trans (by rw [EReal.tanh_top]; ring)
  injective_levelIndex := Sum.inr_injective.comp Sum.inr_injective
  level_eq _ := by simp [sub_eq_add_neg]
  mem_range_of_level_mem_Ioo {i p q} hi := by
    -- The other levels are not negative, unlike the tilted action over `+∞`.
    have hp := hi.2.trans (h.tiltedAction_endCylinder_right_neg p)
    rcases i with i | i | i
    · exact (lt_asymm hp (h.tiltedLevels_inl_pos i)).elim
    · exact (lt_irrefl (0 : ℝ) hp).elim
    · exact mem_range_self i
  mem_range_of_isBrokenOrbit hb h0 hl := by
    simp only [h.mem_range_endCylinder_iff] at h0 hl ⊢
    simpa only [h0] using forall_fst_eq hb (h0.trans hl.symm)

/-- No level is the tilted action of a rest point over `-∞`. -/
private theorem left_ne (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) (i : ι₀ ⊕ Unit ⊕ ι₁) :
    tiltedLevels c₀ c₁ m i ≠ tiltedAction α r G m (h.endCylinder h.left z.val).val := by
  rcases i with i | _ | i
  · have := h.left_level_ne _ (mem_periodicSolutions_of_floerCylinderFlow_eq z.property)
      (fun t ↦ (mem_floerCylinderSpace.1 z.val.property).2 _) i
    rw [tiltedLevels_inl, h.tiltedAction_endCylinder, EReal.tanh_bot]
    exact fun he ↦ this (by linarith)
  · exact (h.tiltedAction_endCylinder_left_pos z.val).ne
  · exact ((h.tiltedLevels_inr_inr_neg i).trans (h.tiltedAction_endCylinder_left_pos z.val)).ne

/-- No level is the tilted action of a rest point over `+∞`. -/
private theorem right_ne (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (i : ι₀ ⊕ Unit ⊕ ι₁) :
    tiltedLevels c₀ c₁ m i ≠ tiltedAction α r G m (h.endCylinder h.right z.val).val := by
  rcases i with i | _ | i
  · exact ((h.tiltedAction_endCylinder_right_neg z.val).trans (h.tiltedLevels_inl_pos i)).ne'
  · exact (h.tiltedAction_endCylinder_right_neg z.val).ne'
  · have := h.right_level_ne _ (mem_periodicSolutions_of_floerCylinderFlow_eq z.property)
      (fun t ↦ (mem_floerCylinderSpace.1 z.val.property).2 _) i
    rw [tiltedLevels_inr_inr, h.tiltedAction_endCylinder, EReal.tanh_top]
    exact fun he ↦ this (by linarith)

include h in
/-- No level is the tilted action of a rest point. -/
theorem tiltedLevels_ne (x : shiftedCylinderSpace ω r G J Q)
    (hx : ∀ c, shiftedCylinderFlow ω r G J Q c x = x) (i : ι₀ ⊕ Unit ⊕ ι₁) :
    tiltedLevels c₀ c₁ m i ≠ tiltedAction α r G m x.val := by
  rcases h.exists_endCylinder_eq_of_forall_eq h.left h.right hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact h.left_ne z i
  · exact h.right_ne z i

/-! ### The compactified space and its composition maps -/

/-- **The compactified moduli space of continuation cylinders** with values in `Q` from a Floer
cylinder `p` over `-∞` to a Floer cylinder `q` over `+∞`, which are stationary if the space is not
empty. It is the space of broken orbits of the flow of shifted cylinders, recorded on the levels
`TauCeti.Floer.tiltedLevels` of the tilted action: a broken orbit consists of Floer trajectories of
`(H₀, J₀)`, one continuation cylinder, and Floer trajectories of `(H₁, J₁)`. -/
noncomputable def brokenContinuationSpace (p : floerCylinderSpace ω H₀ J₀ Q)
    (q : floerCylinderSpace ω H₁ J₁ Q) :
    Set (tiltedLevels c₀ c₁ m ⁻¹' Ioo (tiltedAction α r G m (h.endCylinder h.right q).val)
      (tiltedAction α r G m (h.endCylinder h.left p).val) → shiftedCylinderSpace ω r G J Q) :=
  Flow.brokenOrbitSpace (shiftedCylinderFlow ω r G J Q) (fun x ↦ tiltedAction α r G m x.val)
    (tiltedLevels c₀ c₁ m) (h.endCylinder h.left p) (h.endCylinder h.right q)

/-- **The boundary of the compactified space**: its broken cylinders that are not unbroken. -/
noncomputable def brokenContinuationSpaceBoundary (p : floerCylinderSpace ω H₀ J₀ Q)
    (q : floerCylinderSpace ω H₁ J₁ Q) : Set (h.brokenContinuationSpace p q) :=
  Flow.brokenOrbitSpaceBoundary (shiftedCylinderFlow ω r G J Q)
    (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.left p)
    (h.endCylinder h.right q)

variable {p : floerCylinderSpace ω H₀ J₀ Q} {q : floerCylinderSpace ω H₁ J₁ Q}

/-- The compactified space is the space of broken orbits of the flow of shifted cylinders. -/
theorem brokenContinuationSpace_eq_brokenOrbitSpace :
    h.brokenContinuationSpace p q = Flow.brokenOrbitSpace (shiftedCylinderFlow ω r G J Q)
      (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.left p)
      (h.endCylinder h.right q) :=
  (rfl)

/-- A point of the compactified space lies in the boundary exactly when it is not the record of one
orbit of the flow of shifted cylinders. -/
@[simp]
theorem mem_brokenContinuationSpaceBoundary {w : h.brokenContinuationSpace p q} :
    w ∈ h.brokenContinuationSpaceBoundary p q ↔
      w.val ∉ Flow.orbitRecords (shiftedCylinderFlow ω r G J Q)
        (fun x ↦ tiltedAction α r G m x.val) (tiltedLevels c₀ c₁ m) (h.endCylinder h.left p)
        (h.endCylinder h.right q) :=
  Flow.mem_brokenOrbitSpaceBoundary

variable [T2Space M]

/-- The tilted action is continuous on the space of shifted cylinders. -/
private theorem continuous_tilted (h : hω.IsTiltedFloerHomotopy α r G J Q H₀ J₀ H₁ J₁ c₀ c₁ m) :
    Continuous fun x : shiftedCylinderSpace ω r G J Q ↦ tiltedAction α r G m x.val :=
  h.continuous_tiltedAction h.mextDeriv_eq h.isCompact m

/-- **The composition maps breaking over `-∞`**: a broken Floer trajectory of `(H₀, J₀)` from `p` to
a rest point `z`, followed by a broken continuation cylinder from `z` to `q`. -/
noncomputable def brokenContinuationSpaceSourceComp (p : floerCylinderSpace ω H₀ J₀ Q)
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) (q : floerCylinderSpace ω H₁ J₁ Q) :
    C(floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ p z.val × h.brokenContinuationSpace z.val q,
      h.brokenContinuationSpace p q) :=
  h.isBrokenOrbitEmbedding_left.concatLeft h.tiltedAction_lt h.continuous_tilted (h.left_ne z) p _

/-- **The composition maps breaking over `+∞`**: a broken continuation cylinder from `p` to a rest
point `z`, followed by a broken Floer trajectory of `(H₁, J₁)` from `z` to `q`. -/
noncomputable def brokenContinuationSpaceTargetComp (p : floerCylinderSpace ω H₀ J₀ Q)
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) (q : floerCylinderSpace ω H₁ J₁ Q) :
    C(h.brokenContinuationSpace p z.val × floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val q,
      h.brokenContinuationSpace p q) :=
  h.isBrokenOrbitEmbedding_right.concatRight h.tiltedAction_lt h.continuous_tilted (h.right_ne z)
    _ q

/-- The record of a composite breaking over `-∞` is the concatenation of the two records, the first
one viewed as a record of shifted cylinders over `-∞`. -/
@[simp]
theorem coe_brokenContinuationSpaceSourceComp_apply
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (w : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ p z.val × h.brokenContinuationSpace z.val q) :
    (h.brokenContinuationSpaceSourceComp p z q w).val =
      concatLevelRecords (tiltedLevels c₀ c₁ m) (h.tiltedLevels_ne _
        (h.isBrokenOrbitEmbedding_left.forall_flow_apply_eq_iff.2 z.property))
        (h.isBrokenOrbitEmbedding_left.brokenOrbitSpaceHomeomorph p z.val w.1).val w.2.val :=
  (congrArg Subtype.val (Flow.IsBrokenOrbitEmbedding.concatLeft_apply _ _ _ _ w)).trans
    (Flow.coe_brokenOrbitSpaceConcat_apply _ _ _ _)

/-- The record of a composite breaking over `+∞` is the concatenation of the two records, the second
one viewed as a record of shifted cylinders over `+∞`. -/
@[simp]
theorem coe_brokenContinuationSpaceTargetComp_apply
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (w : h.brokenContinuationSpace p z.val × floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val q) :
    (h.brokenContinuationSpaceTargetComp p z q w).val =
      concatLevelRecords (tiltedLevels c₀ c₁ m) (h.tiltedLevels_ne _
        (h.isBrokenOrbitEmbedding_right.forall_flow_apply_eq_iff.2 z.property)) w.1.val
        (h.isBrokenOrbitEmbedding_right.brokenOrbitSpaceHomeomorph z.val q w.2).val :=
  (congrArg Subtype.val (Flow.IsBrokenOrbitEmbedding.concatRight_apply _ _ _ _ w)).trans
    (Flow.coe_brokenOrbitSpaceConcat_apply _ _ _ _)

/-- **The composition maps breaking over `-∞` are associative** with the concatenation of broken
Floer trajectories of `(H₀, J₀)`, in the form of the hypothesis `hκ` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. That concatenation is defined from the data
`(H₀, J₀)` only, for which `hlt` and `hcont` hold by
`TauCeti.SmoothTwoForm.IsNondegenerate.exactLoopAction_floerCylinderFlow_lt` and
`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`. -/
theorem brokenContinuationSpaceSourceComp_assoc
    (hlt : ∀ (u : floerCylinderSpace ω H₀ J₀ Q) (c : ℝ), 0 < c →
      floerCylinderFlow ω H₀ J₀ Q c u ≠ u →
        exactLoopAction α.val H₀ (fun t ↦ (floerCylinderFlow ω H₀ J₀ Q c u).val (0, t)) <
          exactLoopAction α.val H₀ fun t ↦ u.val (0, t))
    (hcont : Continuous fun u : floerCylinderSpace ω H₀ J₀ Q ↦
      exactLoopAction α.val H₀ fun t ↦ u.val (0, t))
    (z z' : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (hz : ∀ i, c₀ i ≠ exactLoopAction α.val H₀ fun t ↦ z.val.val (0, t))
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ p z.val)
    (b : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ z.val z'.val)
    (d : h.brokenContinuationSpace z'.val q) :
    h.brokenContinuationSpaceSourceComp p z' q
        (Flow.brokenOrbitSpaceConcat hlt hcont hz (a, b), d) =
      h.brokenContinuationSpaceSourceComp p z q
        (a, h.brokenContinuationSpaceSourceComp z.val z' q (b, d)) :=
  h.isBrokenOrbitEmbedding_left.concatLeft_concat h.tiltedAction_lt h.continuous_tilted
    (h.left_ne z) (h.left_ne z') a b d

/-- **The two kinds of composition maps commute**, in the form of the hypothesis `hκκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. -/
theorem brokenContinuationSpaceTargetComp_sourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
    (z' : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (a : floerBrokenCylinderSpace ω α H₀ J₀ Q c₀ p z.val)
    (b : h.brokenContinuationSpace z.val z'.val)
    (d : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z'.val q) :
    h.brokenContinuationSpaceTargetComp p z' q
        (h.brokenContinuationSpaceSourceComp p z z'.val (a, b), d) =
      h.brokenContinuationSpaceSourceComp p z q
        (a, h.brokenContinuationSpaceTargetComp z.val z' q (b, d)) :=
  h.isBrokenOrbitEmbedding_left.concatRight_concatLeft h.tiltedAction_lt h.continuous_tilted
    h.isBrokenOrbitEmbedding_right (h.left_ne z) (h.right_ne z') a b d

/-- **The composition maps breaking over `+∞` are associative** with the concatenation of broken
Floer trajectories of `(H₁, J₁)`, in the form of the hypothesis `hκ'` of
`TauCeti.cubicalChainDifferential_continuationChainSum`. That concatenation is defined from the data
`(H₁, J₁)` only, for which `hlt` and `hcont` hold by
`TauCeti.SmoothTwoForm.IsNondegenerate.exactLoopAction_floerCylinderFlow_lt` and
`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`. -/
theorem brokenContinuationSpaceTargetComp_assoc
    (hlt : ∀ (u : floerCylinderSpace ω H₁ J₁ Q) (c : ℝ), 0 < c →
      floerCylinderFlow ω H₁ J₁ Q c u ≠ u →
        exactLoopAction α.val H₁ (fun t ↦ (floerCylinderFlow ω H₁ J₁ Q c u).val (0, t)) <
          exactLoopAction α.val H₁ fun t ↦ u.val (0, t))
    (hcont : Continuous fun u : floerCylinderSpace ω H₁ J₁ Q ↦
      exactLoopAction α.val H₁ fun t ↦ u.val (0, t))
    (z z' : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})
    (hz' : ∀ i, c₁ i ≠ exactLoopAction α.val H₁ fun t ↦ z'.val.val (0, t))
    (a : h.brokenContinuationSpace p z.val)
    (b : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z.val z'.val)
    (d : floerBrokenCylinderSpace ω α H₁ J₁ Q c₁ z'.val q) :
    h.brokenContinuationSpaceTargetComp p z' q
        (h.brokenContinuationSpaceTargetComp p z z'.val (a, b), d) =
      h.brokenContinuationSpaceTargetComp p z q
        (a, Flow.brokenOrbitSpaceConcat hlt hcont hz' (b, d)) :=
  h.isBrokenOrbitEmbedding_right.concatRight_concatRight h.tiltedAction_lt h.continuous_tilted
    (h.right_ne z) (h.right_ne z') a b d

variable
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, x t ∈ Q) →
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, x t ∈ Q) →
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

/-! ### Compactness -/

section Compact

variable [Countable ι₀] [Countable ι₁]
  (hfin₀ :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
  (hfin₁ :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite)

include h hfin₀ hfin₁

/-- **The compactified moduli space of continuation cylinders is compact**, if there are finitely
many one-periodic orbits in `Q` at both ends and there are countably many levels. No transversality
is assumed. -/
theorem isCompact_brokenContinuationSpace : IsCompact (h.brokenContinuationSpace p q) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) h.isCompact
  exact Flow.isCompact_brokenOrbitSpace h.tiltedAction_lt h.continuous_tilted h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right hfin₀ hfin₁)

/-- **The composition maps breaking over `-∞` are closed embeddings.** -/
theorem isClosedEmbedding_brokenContinuationSpaceSourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceSourceComp p z q) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) h.isCompact
  exact h.isBrokenOrbitEmbedding_left.isClosedEmbedding_concatLeft h.tiltedAction_lt
    h.continuous_tilted h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right hfin₀ hfin₁)
    (h.left_ne z) p _

/-- **The composition maps breaking over `+∞` are closed embeddings.** -/
theorem isClosedEmbedding_brokenContinuationSpaceTargetComp
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceTargetComp p z q) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) h.isCompact
  exact h.isBrokenOrbitEmbedding_right.isClosedEmbedding_concatRight h.tiltedAction_lt
    h.continuous_tilted h.tiltedLevels_ne
    (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right hfin₀ hfin₁)
    (h.right_ne z) _ q

end Compact

/-! ### Nondegenerate orbits -/

section Nondegenerate

variable [Countable ι₀] [Countable ι₁]

include h hnd₀ hnd₁

/-- **The compactified moduli space of continuation cylinders is compact**, if the one-periodic
orbits in `Q` are nondegenerate at both ends and there are countably many levels. -/
theorem isCompact_brokenContinuationSpace_of_isNondegenerateFixedPt :
    IsCompact (h.brokenContinuationSpace p q) :=
  h.isCompact_brokenContinuationSpace
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.left h.isCompact hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.right h.isCompact hnd₁)

/-- **The composition maps breaking over `-∞` are closed embeddings**, if the one-periodic orbits in
`Q` are nondegenerate at both ends and there are countably many levels. -/
theorem isClosedEmbedding_brokenContinuationSpaceSourceComp_of_isNondegenerateFixedPt
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceSourceComp p z q) :=
  h.isClosedEmbedding_brokenContinuationSpaceSourceComp
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.left h.isCompact hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.right h.isCompact hnd₁) z

/-- **The composition maps breaking over `+∞` are closed embeddings**, if the one-periodic orbits in
`Q` are nondegenerate at both ends and there are countably many levels. -/
theorem isClosedEmbedding_brokenContinuationSpaceTargetComp_of_isNondegenerateFixedPt
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}) :
    IsClosedEmbedding (h.brokenContinuationSpaceTargetComp p z q) :=
  h.isClosedEmbedding_brokenContinuationSpaceTargetComp
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.left h.isCompact hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.right h.isCompact hnd₁) z

end Nondegenerate

/-! ### The boundary -/

section Boundary

variable
  (hsep₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, x t ∈ Q) →
    ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, y t ∈ Q) →
      exactLoopAction α.val H₀ x < exactLoopAction α.val H₀ y →
        ∃ i, c₀ i ∈ Ioo (exactLoopAction α.val H₀ x) (exactLoopAction α.val H₀ y))
  (hsep₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, x t ∈ Q) →
    ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, y t ∈ Q) →
      exactLoopAction α.val H₁ x < exactLoopAction α.val H₁ y →
        ∃ i, c₁ i ∈ Ioo (exactLoopAction α.val H₁ x) (exactLoopAction α.val H₁ y))

omit [T2Space M] in
/-- **The level `0` lies between the tilted actions over the two ends**, so it indexes a point of
every record in the compactified space. -/
theorem zero_mem_Ioo_tiltedAction_endCylinder (p : floerCylinderSpace ω H₀ J₀ Q)
    (q : floerCylinderSpace ω H₁ J₁ Q) :
    (0 : ℝ) ∈ Ioo (tiltedAction α r G m (h.endCylinder h.right q).val)
      (tiltedAction α r G m (h.endCylinder h.left p).val) :=
  ⟨h.tiltedAction_endCylinder_right_neg q, h.tiltedAction_endCylinder_left_pos p⟩

omit [T2Space M] in
/-- Two rest points over the same end `σ` are separated by a level of this end, shifted by
`m tanh σ`, if the levels of this end separate the actions of the orbits. -/
private theorem exists_level_sub_mem_Ioo {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (hE : IsFloerEnd r G J σ H' J')
    {ι : Type*} {c : ι → ℝ}
    (hsep : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1, (∀ t, x t ∈ Q) →
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1, (∀ t, y t ∈ Q) →
        exactLoopAction α.val H' x < exactLoopAction α.val H' y →
          ∃ i, c i ∈ Ioo (exactLoopAction α.val H' x) (exactLoopAction α.val H' y))
    (x y : {z | ∀ c, floerCylinderFlow ω H' J' Q c z = z})
    (hxy : tiltedAction α r G m (h.endCylinder hE x.val).val <
      tiltedAction α r G m (h.endCylinder hE y.val).val) :
    ∃ i, c i - m * EReal.tanh σ ∈ Ioo (tiltedAction α r G m (h.endCylinder hE x.val).val)
      (tiltedAction α r G m (h.endCylinder hE y.val).val) := by
  rw [h.tiltedAction_endCylinder, h.tiltedAction_endCylinder, sub_lt_sub_iff_right] at hxy
  obtain ⟨i, hi⟩ := hsep _ (mem_periodicSolutions_of_floerCylinderFlow_eq x.property)
    (fun t ↦ (mem_floerCylinderSpace.1 x.val.property).2 _) _
    (mem_periodicSolutions_of_floerCylinderFlow_eq y.property)
    (fun t ↦ (mem_floerCylinderSpace.1 y.val.property).2 _) hxy
  rw [h.tiltedAction_endCylinder, h.tiltedAction_endCylinder]
  exact ⟨i, sub_lt_sub_right hi.1 _, sub_lt_sub_right hi.2 _⟩

include h hsep₀ hsep₁

omit [T2Space M] in
/-- **The levels separate the tilted actions of the rest points** if the levels of both ends
separate the actions of the one-periodic orbits in `Q`. -/
theorem exists_tiltedLevels_mem_Ioo (x y : shiftedCylinderSpace ω r G J Q)
    (hx : ∀ c, shiftedCylinderFlow ω r G J Q c x = x)
    (hy : ∀ c, shiftedCylinderFlow ω r G J Q c y = y)
    (hxy : tiltedAction α r G m x.val < tiltedAction α r G m y.val) :
    ∃ i, tiltedLevels c₀ c₁ m i ∈
      Ioo (tiltedAction α r G m x.val) (tiltedAction α r G m y.val) := by
  rcases h.exists_endCylinder_eq_of_forall_eq h.left h.right hx with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases h.exists_endCylinder_eq_of_forall_eq h.left h.right hy with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨i, hi⟩ := h.exists_level_sub_mem_Ioo h.left hsep₀ x y hxy
    rw [EReal.tanh_bot, mul_neg_one, sub_neg_eq_add] at hi
    exact ⟨.inl i, hi⟩
  · have h0 := h.zero_mem_Ioo_tiltedAction_endCylinder x.val y.val
    exact absurd hxy (h0.1.trans h0.2).not_gt
  · exact ⟨.inr (.inl ()), h.zero_mem_Ioo_tiltedAction_endCylinder y.val x.val⟩
  · obtain ⟨i, hi⟩ := h.exists_level_sub_mem_Ioo h.right hsep₁ x y hxy
    rw [EReal.tanh_top, mul_one] at hi
    exact ⟨.inr (.inr i), hi⟩

/-- **The boundary of the compactified space is the union of its product faces.** Let the levels
separate the actions of the one-periodic orbits in `Q` at both ends. A broken continuation cylinder
from `p` to `q` is not unbroken exactly when it is a broken Floer trajectory of `(H₀, J₀)` from `p`
to a rest point followed by a broken continuation cylinder, or a broken continuation cylinder to a
rest point followed by a broken Floer trajectory of `(H₁, J₁)` to `q`. -/
theorem brokenContinuationSpaceBoundary_eq_iUnion_range :
    h.brokenContinuationSpaceBoundary p q =
      (⋃ z, range (h.brokenContinuationSpaceSourceComp p z q)) ∪
        ⋃ z, range (h.brokenContinuationSpaceTargetComp p z q) := by
  have hl z : range (h.brokenContinuationSpaceSourceComp p z q) = _ :=
    h.isBrokenOrbitEmbedding_left.range_concatLeft h.tiltedAction_lt h.continuous_tilted
      (h.left_ne z) p _
  have hr z : range (h.brokenContinuationSpaceTargetComp p z q) = _ :=
    h.isBrokenOrbitEmbedding_right.range_concatRight h.tiltedAction_lt h.continuous_tilted
      (h.right_ne z) _ q
  refine (Flow.brokenOrbitSpaceBoundary_eq_iUnion_range_concat h.tiltedAction_lt
    h.continuous_tilted h.tiltedLevels_ne
    (h.exists_tiltedLevels_mem_Ioo hsep₀ hsep₁)).trans (subset_antisymm ?_ ?_)
  · refine iUnion_subset fun ⟨x, hx⟩ ↦ ?_
    rcases h.exists_endCylinder_eq_of_forall_eq h.left h.right hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact (hl z).ge.trans (subset_union_of_subset_left
        (subset_iUnion (fun z ↦ range (h.brokenContinuationSpaceSourceComp p z q)) z) _)
    · exact (hr z).ge.trans (subset_union_of_subset_right
        (subset_iUnion (fun z ↦ range (h.brokenContinuationSpaceTargetComp p z q)) z) _)
  · refine union_subset (iUnion_subset fun z ↦ ?_) (iUnion_subset fun z ↦ ?_)
    · exact (hl z).le.trans (subset_iUnion_of_subset
        ⟨_, h.isBrokenOrbitEmbedding_left.forall_flow_apply_eq_iff.2 z.property⟩ subset_rfl)
    · exact (hr z).le.trans (subset_iUnion_of_subset
        ⟨_, h.isBrokenOrbitEmbedding_right.forall_flow_apply_eq_iff.2 z.property⟩ subset_rfl)

/-- **The boundary is closed** in the compactified space, if there are countably many levels and
finitely many one-periodic orbits in `Q` at both ends, and the levels of each end separate the
actions of its orbits in `Q`. -/
theorem isClosed_brokenContinuationSpaceBoundary [Countable ι₀] [Countable ι₁]
    (hfin₀ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hfin₁ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    IsClosed (h.brokenContinuationSpaceBoundary p q) := by
  have := h.compactSpace_shiftedCylinderSpace h.mextDeriv_eq h.isCompact
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) h.isCompact
  exact Flow.isClosed_brokenOrbitSpaceBoundary h.tiltedAction_lt h.continuous_tilted
    h.tiltedLevels_ne (h.exists_tiltedLevels_mem_Ioo hsep₀ hsep₁)
    (h.finite_setOf_forall_shiftedCylinderFlow_eq h.left h.right hfin₀ hfin₁)

include hnd₀ hnd₁ in
/-- **The boundary is closed** in the compactified space, if there are countably many levels, the
one-periodic orbits in `Q` are nondegenerate at both ends, and the levels of each end separate the
actions of its orbits in `Q`. -/
theorem isClosed_brokenContinuationSpaceBoundary_of_isNondegenerateFixedPt [Countable ι₀]
    [Countable ι₁] : IsClosed (h.brokenContinuationSpaceBoundary p q) :=
  h.isClosed_brokenContinuationSpaceBoundary hsep₀ hsep₁
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.left h.isCompact hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd h.right h.isCompact hnd₁)

end Boundary

/-! ### Unbroken continuation cylinders -/

section Record

variable (p : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z})
  (q : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z})

omit [T2Space M] in
/-- Rest points over different ends are different. -/
private theorem endCylinder_ne (p : floerCylinderSpace ω H₀ J₀ Q)
    (q : floerCylinderSpace ω H₁ J₁ Q) : h.endCylinder h.left p ≠ h.endCylinder h.right q :=
  fun he ↦ by simpa using congrArg (fun x ↦ x.val.1) he

omit [T2Space M] in
/-- The connecting orbits between two rest points over `-∞` and `+∞`, up to translation, are the
continuation cylinders between their loops. -/
private noncomputable def orbitHomeomorph :
    Quotient (Flow.connectingOrbitSetoid (shiftedCylinderFlow ω r G J Q)
      (h.endCylinder h.left p.val) (h.endCylinder h.right q.val)) ≃ₜ
      continuationCylinderSpace ω G J Q (fun t ↦ p.val.val (0, t)) fun t ↦ q.val.val (0, t) :=
  h.connectingOrbitQuotientHomeomorph (by simp)
    (fun z ↦ by simpa using forall_floerCylinderFlow_eq_iff.1 p.property z.1 z.2) (by simp)
    fun z ↦ by simpa using forall_floerCylinderFlow_eq_iff.1 q.property z.1 z.2

omit [T2Space M] in
/-- The class of a continuation cylinder `u` is the class of the point `(0, u)`. -/
private theorem orbitHomeomorph_symm_apply
    (u : continuationCylinderSpace ω G J Q (fun t ↦ p.val.val (0, t)) fun t ↦ q.val.val (0, t)) :
    (h.orbitHomeomorph p q).symm u =
      Quotient.mk _ ((h.connectingOrbitHomeomorph (by simp)
        (fun z ↦ by simpa using forall_floerCylinderFlow_eq_iff.1 p.property z.1 z.2) (by simp)
        fun z ↦ by simpa using forall_floerCylinderFlow_eq_iff.1 q.property z.1 z.2).symm (0, u)) :=
  h.connectingOrbitQuotientHomeomorph_symm_apply _ _ _ _ u

/-- **The moduli space of continuation cylinders inside its compactification.** Let `p` and `q` be
rest points over `-∞` and `+∞`. A continuation cylinder `u` from the loop of `p` to the loop of `q`,
with values in `Q`, is sent to the record of the orbit of `(0, u)`, the family of the translates of
`u` whose tilted actions are the levels. -/
noncomputable def continuationCylinderRecord :
    C(continuationCylinderSpace ω G J Q (fun t ↦ p.val.val (0, t)) fun t ↦ q.val.val (0, t),
      h.brokenContinuationSpace p.val q.val) :=
  (Flow.orbitRecord h.tiltedAction_lt h.continuous_tilted (tiltedLevels c₀ c₁ m)
    (h.endCylinder_ne p.val q.val)).comp ⟨_, (h.orbitHomeomorph p q).symm.continuous⟩

/-- The map to the compactification sends a continuation cylinder to the record of its class. -/
private theorem continuationCylinderRecord_apply
    (u : continuationCylinderSpace ω G J Q (fun t ↦ p.val.val (0, t)) fun t ↦ q.val.val (0, t)) :
    h.continuationCylinderRecord p q u = Flow.orbitRecord h.tiltedAction_lt h.continuous_tilted
      (tiltedLevels c₀ c₁ m) (h.endCylinder_ne p.val q.val) ((h.orbitHomeomorph p q).symm u) :=
  (rfl)

/-- **The record of a continuation cylinder `u` consists of translates of `u`**: on every level it
is the pair of a finite shift `s` and the translate `u(· + s, ·)`, whose tilted action is the
level. -/
theorem exists_coe_continuationCylinderRecord_apply_eq
    (u : continuationCylinderSpace ω G J Q (fun t ↦ p.val.val (0, t)) fun t ↦ q.val.val (0, t))
    (i : tiltedLevels c₀ c₁ m ⁻¹' Ioo (tiltedAction α r G m (h.endCylinder h.right q.val).val)
      (tiltedAction α r G m (h.endCylinder h.left p.val).val)) :
    ∃ s : ℝ, ((h.continuationCylinderRecord p q u).val i).val =
        ((s : EReal), translationFlow ((1, 0) : ℝ × ℝ) s u.val) ∧
      tiltedAction α r G m ((s : EReal), translationFlow ((1, 0) : ℝ × ℝ) s u.val) =
        tiltedLevels c₀ c₁ m i := by
  suffices hs : ∃ s : ℝ, ((h.continuationCylinderRecord p q u).val i).val =
      ((s : EReal), translationFlow ((1, 0) : ℝ × ℝ) s u.val) by
    obtain ⟨s, hs⟩ := hs
    obtain ⟨-, _, _, _, -, -, -, hrec⟩ :=
      Flow.mem_brokenOrbitSpace.1 (h.continuationCylinderRecord p q u).property
    exact ⟨s, hs, hs ▸ (hrec i).1⟩
  -- The record consists of the points at which the orbit of `(0, u)` crosses the levels.
  obtain ⟨s, hs⟩ : ∃ s, (h.continuationCylinderRecord p q u).val i =
      shiftedCylinderFlow ω r G J Q s _ := by
    rw [h.continuationCylinderRecord_apply, h.orbitHomeomorph_symm_apply]
    exact ⟨_, Flow.coe_orbitRecord_mk_apply h.tiltedAction_lt h.continuous_tilted
      (h.endCylinder_ne p.val q.val) _ i⟩
  exact ⟨s, (congrArg Subtype.val hs).trans <|
    Prod.ext (by simp) (by simp [snd_shiftedCylinderFlow])⟩

/-- The image of the moduli space of continuation cylinders in its compactification is the
complement of the boundary. -/
theorem range_continuationCylinderRecord :
    range (h.continuationCylinderRecord p q) =
      (h.brokenContinuationSpaceBoundary p.val q.val)ᶜ :=
  ((h.orbitHomeomorph p q).symm.surjective.range_comp _).trans
    (Flow.range_orbitRecord h.tiltedAction_lt h.continuous_tilted _)

/-- **The moduli space of continuation cylinders is embedded in its compactification.** -/
theorem isEmbedding_continuationCylinderRecord : IsEmbedding (h.continuationCylinderRecord p q) :=
  (Flow.isEmbedding_orbitRecord h.tiltedAction_lt h.continuous_tilted _
    ⟨.inr (.inl ()), h.zero_mem_Ioo_tiltedAction_endCylinder p.val q.val⟩).comp
    (h.orbitHomeomorph p q).symm.isEmbedding

/-- **The moduli space of continuation cylinders is an open subspace of its compactification**, if
there are finitely many one-periodic orbits in `Q` at both ends and the countably many levels
separate their actions. -/
theorem isOpenEmbedding_continuationCylinderRecord [Countable ι₀] [Countable ι₁]
    (hfin₀ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hfin₁ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hsep₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, x t ∈ Q) →
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1, (∀ t, y t ∈ Q) →
        exactLoopAction α.val H₀ x < exactLoopAction α.val H₀ y →
          ∃ i, c₀ i ∈ Ioo (exactLoopAction α.val H₀ x) (exactLoopAction α.val H₀ y))
    (hsep₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, x t ∈ Q) →
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1, (∀ t, y t ∈ Q) →
        exactLoopAction α.val H₁ x < exactLoopAction α.val H₁ y →
          ∃ i, c₁ i ∈ Ioo (exactLoopAction α.val H₁ x) (exactLoopAction α.val H₁ y)) :
    IsOpenEmbedding (h.continuationCylinderRecord p q) := by
  refine ⟨h.isEmbedding_continuationCylinderRecord p q, ?_⟩
  rw [h.range_continuationCylinderRecord, isOpen_compl_iff]
  exact h.isClosed_brokenContinuationSpaceBoundary hsep₀ hsep₁ hfin₀ hfin₁

end Record

end IsNondegenerate.IsTiltedFloerHomotopy

end SmoothTwoForm

end TauCeti
