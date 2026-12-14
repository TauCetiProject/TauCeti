/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Packing in an affine translate

A separated set of bounded diameter is finite when its differences lie in a finite-dimensional
subspace. The cardinality bound uses the dimension of that subspace, even if the ambient space
is infinite-dimensional. This is useful for counting bounded families with some coordinates
fixed by linear constraints.
-/

public section

namespace Submodule

open Metric Set

/-- A set of diameter at most `R` whose distinct points are at distance at least `δ > 0` is
finite if all differences lie in `V`. The exponent in the packing bound is `dim V`. -/
theorem finite_and_ncard_le_of_dist_bounds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    {S : Set E} {R : NNReal} {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V)
    (hR : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ V := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨finite_empty, by simp only [ncard_empty, Nat.cast_zero]; positivity⟩
  -- Translate by a point of the set, so that the volume comparison takes place in `V`.
  let f (x : S) : V := ⟨x - a, hV x x.property a ha⟩
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  have hd (x y : S) : dist (f x) (f y) = dist (x : E) (y : E) :=
    dist_sub_right _ _ _
  have hcard (s : Finset S) :
      (s.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ V := by
    rw [← Finset.card_map (f := ⟨f, hf⟩)]
    refine TauCeti.card_le_of_le_dist_of_subset_closedBall (x := f ⟨a, ha⟩)
      R.coe_nonneg hδ ?_ ?_
    · rintro _ hu _ hv huv
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hv
      have h := hsep u u.property v v.property (fun h ↦ huv (congrArg f (Subtype.ext h)))
      exact (hd u v).symm ▸ h
    · intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
      exact mem_closedBall.mpr ((hd x ⟨a, ha⟩).symm ▸ hR x x.property a ha)
  have hS : S.Finite := by
    by_contra! hS
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / δ) ^ Module.finrank ℝ V)
    let : Infinite S := hS.to_subtype
    obtain ⟨s, -, rfl⟩ := (Set.infinite_univ : (Set.univ : Set S).Infinite).exists_subset_card_eq n
    exact hn.not_ge (hcard s)
  let : Fintype S := hS.fintype
  refine ⟨hS, ?_⟩
  simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    using hcard Finset.univ

end Submodule
