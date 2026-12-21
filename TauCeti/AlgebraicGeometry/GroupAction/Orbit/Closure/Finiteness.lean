/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Closure.Bounds
public import Mathlib.Topology.KrullDimension

/-!
# Finiteness from a dimension gap and finitely many orbits

Consider a map Φ to a subspace of a scheme with a monoid action. Assume
that closed sets of smaller dimension than the image closure have finite
preimage. If the acting monoid has dimension below this threshold, only
finitely many parameters can land in a finite union of orbits.

The version with twists allows finitely many ways to transport an object
in a given isomorphism class.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §3.5, proof of
  Proposition 3.4, and §6, proof of Lemma 6.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Topology
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}
  [MonObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  {H T : Type*} [TopologicalSpace H] {j : H → X.left} (hj : IsInducing j) (Φ : T → H)
  (hΦ : ∀ Z : Set H, IsClosed Z →
    topologicalKrullDim Z < topologicalKrullDim (closure (Set.range Φ)) → (Φ ⁻¹' Z).Finite)
  (hd : topologicalKrullDim G.left < topologicalKrullDim (closure (Set.range Φ)))

include hj hΦ hd

/-- Only finitely many parameters meet the closure of a finite union of
orbits. The subspace need not itself be invariant under the action. -/
theorem finite_preimage_closure_iUnion_orbit {J : Type*} [Finite J]
    (x : J → (𝟙_ (Over (Spec (.of k))) ⟶ X)) :
    ((j ∘ Φ) ⁻¹' closure (⋃ i, orbit G (x i))).Finite := by
  let Z := closure (⋃ i, orbit G (x i))
  apply hΦ (j ⁻¹' Z) (isClosed_closure.preimage hj.continuous)
  exact lt_of_le_of_lt ((hj.restrictPreimage Z).topologicalKrullDim_le.trans
    (topologicalKrullDim_closure_iUnion_orbit_le G x)) hd

/-- Suppose a label determines a point up to finitely many twists followed
by translation. Finitely many labels then occur at only finitely many
parameters. Only the labels on the subset being tested matter. -/
theorem finite_of_finite_labels_of_translates {I J : Type*} [Finite J]
    {S : Set T} (label : T → I) (hS : (label '' S).Finite)
    (x : T → J → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (htr : ∀ s ∈ S, ∀ t ∈ S, label s = label t →
      ∃ (i : J) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G),
        (g • x s i).left (IsLocalRing.closedPoint k) = j (Φ t)) :
    S.Finite := by
  have hrep (a : label '' S) : ∃ t ∈ S, label t = a.val := a.property
  choose r hr he using hrep
  let := hS.fintype
  let y := fun q : (label '' S) × J ↦ x (r q.1) q.2
  refine (finite_preimage_closure_iUnion_orbit G hj Φ hΦ hd y).subset fun t ht ↦ ?_
  let a : label '' S := ⟨label t, t, ht, rfl⟩
  obtain ⟨i, g, hg⟩ := htr (r a) (hr a) t ht (he a)
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨(a, i), ?_⟩
  rw [Function.comp_apply, ← hg]
  exact smul_left_apply_mem_orbit G _ _ _

end TauCeti.SchemeAction
