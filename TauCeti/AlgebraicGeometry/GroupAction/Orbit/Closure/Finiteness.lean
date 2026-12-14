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
in a given isomorphism class. This is the orbit argument in the residue
disc criterion of the Mordell–Lawrence–Venkatesh roadmap, §4.4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Topology
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

/-- The precise degree condition under the centralizer bound of §4.4.
For positive half-rank, degree eight works uniformly. -/
theorem periodDimension_gap_iff {d : ℕ} (hd : 0 < d) (m : ℕ) :
    4 * d ^ 2 < m * d * (d + 1) / 2 ↔ 8 * d < m * (d + 1) := by
  have he : 2 ∣ m * d * (d + 1) := by
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.even_mul_succ_self d).two_dvd m
  rw [← Nat.mul_lt_mul_left (show 0 < 2 by decide), Nat.mul_div_cancel' he,
    show 2 * (4 * d ^ 2) = d * (8 * d) by ring,
    show m * d * (d + 1) = d * (m * (d + 1)) by ring, Nat.mul_lt_mul_left hd]

/-- At residue degree at least eight, an acting group of dimension at
most 4d² has smaller dimension than a closure of dimension at least
md(d+1)/2. -/
theorem periodDimension_gap_of_eight_le {d m : ℕ} (hd : 0 < d) (hm : 8 ≤ m) :
    4 * d ^ 2 < m * d * (d + 1) / 2 := by
  rw [periodDimension_gap_iff hd]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) (by decide : 0 < 8))
    (Nat.mul_le_mul_right _ hm)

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
  have hi : IsInducing (fun p : j ⁻¹' Z ↦ (⟨j p, p.property⟩ : Z)) := by
    apply IsEmbedding.subtypeVal.isInducing.of_comp_iff.mp
    exact hj.comp IsEmbedding.subtypeVal.isInducing
  apply hΦ (j ⁻¹' Z) (isClosed_closure.preimage hj.continuous)
  exact lt_of_le_of_lt (hi.topologicalKrullDim_le.trans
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
  change j (Φ t) ∈ orbit G (x (r a) i)
  rw [← hg]
  exact smul_left_apply_mem_orbit G _ _ _

omit hd in
/-- Residue disc criterion with field twists. For a finite extension L/E
there are only finitely many automorphisms along which the data can be
transported. The dimension hypotheses suffice as soon as 8d < m(d+1),
in particular for m at least eight and positive d. -/
theorem finite_of_field_twists_of_periodDimension {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {d m : ℕ} (hd₀ : 0 < d) (hm : 8 * d < m * (d + 1))
    (hG : topologicalKrullDim G.left ≤ (((4 * d ^ 2 : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hZ : (((m * d * (d + 1) / 2 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range Φ)))
    {I : Type*} {S : Set T} (label : T → I) (hS : (label '' S).Finite)
    (x : T → (L ≃ₐ[E] L) → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (htr : ∀ s ∈ S, ∀ t ∈ S, label s = label t →
      ∃ (i : L ≃ₐ[E] L) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G),
        (g • x s i).left (IsLocalRing.closedPoint k) = j (Φ t)) :
    S.Finite := by
  refine finite_of_finite_labels_of_translates G hj Φ hΦ ?_ label hS x htr
  apply lt_of_le_of_lt hG
  apply lt_of_lt_of_le _ hZ
  rw [WithBot.coe_lt_coe, Nat.cast_lt]
  exact (periodDimension_gap_iff hd₀ m).mpr hm

end TauCeti.SchemeAction
