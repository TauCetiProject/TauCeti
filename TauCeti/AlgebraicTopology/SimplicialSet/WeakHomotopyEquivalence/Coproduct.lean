/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Coproducts of weak homotopy equivalences

Tensoring with the simplicial interval preserves coproducts. Thus homotopies
out of a coproduct can be assembled from homotopies on its summands. Testing
against Kan complexes then proves that coproducts preserve weak homotopy
equivalences of simplicial sets.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

namespace SSet

variable {ι : Type v} {X Y : ι → SSet.{u}} [HasCoproduct X] [HasCoproduct Y]

/-- Two maps out of a coproduct are homotopic exactly when their restrictions
to each summand are homotopic. -/
lemma nonempty_homotopy_sigma_iff {Z : SSet.{u}} (g g' : ∐ X ⟶ Z) :
    Nonempty (Homotopy g g') ↔
      ∀ i, Nonempty (Homotopy (Sigma.ι X i ≫ g) (Sigma.ι X i ≫ g')) := by
  refine ⟨fun ⟨H⟩ i ↦ ⟨H.precomp (Sigma.ι X i)⟩, fun h ↦ ?_⟩
  let H := fun i ↦ (h i).some
  let c := isColimitOfHasCoproductOfPreservesColimit (tensorRight Δ[1]) X
  let k : (∐ X) ⊗ Δ[1] ⟶ Z := Cofan.IsColimit.desc c fun i ↦ (H i).h
  have hk (i : ι) : Sigma.ι X i ▷ Δ[1] ≫ k = (H i).h :=
    Cofan.IsColimit.fac c (fun j ↦ (H j).h) i
  refine ⟨.mk' k (Sigma.hom_ext _ _ fun i ↦ ?_) (Sigma.hom_ext _ _ fun i ↦ ?_)⟩
  · rw [← ι₀_comp_assoc, hk, (H i).h₀]
  · rw [← ι₁_comp_assoc, hk, (H i).h₁]

/-- A coproduct of weak homotopy equivalences of simplicial sets is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_sigma_map (f : ∀ i, X i ⟶ Y i)
    (h : ∀ i, IsWeakHomotopyEquivalence (f i)) :
    IsWeakHomotopyEquivalence (Limits.Sigma.map f) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro Z _
  have hf (i : ι) := (isWeakHomotopyEquivalence_iff_homotopy _).mp (h i) Z
  constructor
  · intro g
    choose k hk using fun i ↦ (hf i).1 (Sigma.ι X i ≫ g)
    refine ⟨Sigma.desc k, (nonempty_homotopy_sigma_iff _ _).mpr fun i ↦ ?_⟩
    rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact hk i
  · intro g g' H
    refine (nonempty_homotopy_sigma_iff _ _).mpr fun i ↦ (hf i).2 _ _ ?_
    rw [← Sigma.ι_map_assoc, ← Sigma.ι_map_assoc]
    exact (nonempty_homotopy_sigma_iff _ _).mp H i

end SSet
