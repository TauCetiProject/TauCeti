/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double cosets of product subgroups

Let `Γ i` and `K i` be subgroups of groups `G i`, and let `∏ Γ i` and `∏ K i` be the product
subgroups `Subgroup.pi Set.univ Γ` and `Subgroup.pi Set.univ K` of `∀ i, G i`. Two tuples lie in
one double coset `(∏ Γ i) g (∏ K i)` exactly when their coordinates lie in one double coset
`Γ i g_i K i` for every `i`, so the double cosets of the product subgroups are the tuples of
double cosets of the coordinates.

## Main definitions and results

* `DoubleCoset.doubleCoset_pi`: a double coset in a product is the product of the double cosets of
  the coordinates.
* `DoubleCoset.quotientPiEquiv`: the double cosets of the product subgroups are the tuples of
  coordinate double cosets, with `DoubleCoset.quotientPiEquiv_mk` and
  `DoubleCoset.quotientPiEquiv_symm_apply_mk`.

## Provenance

These are the product steps of the denominator-free evaluation
`New.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct` in
[`New/UpperBound/Objects/LiftChains.lean` of lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC), where the sum over tuples of classes is built one stage at a
time. The formalization is adapted from TauCetiProject/TauCeti#49177 by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

namespace DoubleCoset

variable {ι : Type*}

/-- **A double coset in a product is the product of the double cosets of the coordinates**:
`(∏ S i) g (∏ T i) = ∏ S i g_i T i`. The sets `S i` and `T i` are arbitrary, so this covers the
double cosets of the product subgroups, through `Subgroup.coe_pi`. Only a multiplication is needed
on each factor. -/
@[simp]
theorem doubleCoset_pi {α : ι → Type*} [∀ i, Mul (α i)] (g : ∀ i, α i) (S T : ∀ i, Set (α i)) :
    doubleCoset g (Set.pi Set.univ S) (Set.pi Set.univ T) =
      Set.pi Set.univ fun i ↦ doubleCoset (g i) (S i) (T i) := by
  ext x
  simp only [mem_doubleCoset, Set.mem_univ_pi]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro h
    choose a ha b hb hab using h
    exact ⟨a, ha, b, hb, funext hab⟩

variable {G : ι → Type*} [∀ i, Group (G i)]

/-- Two tuples lie in one double coset of the product subgroups `∏ Γ i` and `∏ K i` exactly when,
for every `i`, their coordinates lie in one double coset of `Γ i` and `K i`. -/
theorem mk_pi_eq_mk_pi_iff (Γ K : ∀ i, Subgroup (G i)) (g g' : ∀ i, G i) :
    mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) g =
        mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) g' ↔
      ∀ i, mk (Γ i) (K i) (g i) = mk (Γ i) (K i) (g' i) := calc
  _ ↔ g' ∈ doubleCoset g (Subgroup.pi Set.univ Γ : Set (∀ i, G i)) (Subgroup.pi Set.univ K) :=
    (eq ..).trans mem_doubleCoset.symm
  _ ↔ ∀ i, g' i ∈ doubleCoset (g i) (Γ i) (K i) := by
    rw [Subgroup.coe_pi, Subgroup.coe_pi, doubleCoset_pi, Set.mem_univ_pi]
  _ ↔ _ := forall_congr' fun _ ↦ mem_doubleCoset.trans (eq ..).symm

/-- The double cosets of the product subgroups `∏ Γ i` and `∏ K i` of `∀ i, G i` are the tuples
of double cosets of `Γ i` and `K i`: the class of `g` corresponds to the classes of its
coordinates `g i`. -/
noncomputable def quotientPiEquiv (Γ K : ∀ i, Subgroup (G i)) :
    Quotient (Subgroup.pi Set.univ Γ : Set (∀ i, G i)) (Subgroup.pi Set.univ K) ≃
      (∀ i, Quotient (Γ i : Set (G i)) (K i)) :=
  (_root_.Quotient.congrRight (r' := @piSetoid _ _ fun i ↦ setoid (Γ i : Set (G i)) (K i))
    fun g g' ↦ eq''.symm.trans ((mk_pi_eq_mk_pi_iff Γ K g g').trans (forall_congr' fun _ ↦ eq''))
    ).trans (Setoid.piQuotientEquiv _).symm

/-- The product equivalence sends the class of a tuple to the classes of its coordinates. -/
@[simp]
theorem quotientPiEquiv_mk (Γ K : ∀ i, Subgroup (G i)) (g : ∀ i, G i) :
    quotientPiEquiv Γ K (mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) g) =
      fun i ↦ mk (Γ i) (K i) (g i) :=
  -- `quotientPiEquiv` applies `Quotient.liftOn'` to the class of `g`, which computes on `g`.
  (rfl)

/-- The inverse of the product equivalence sends the classes of the coordinates of a tuple to the
class of the tuple. -/
@[simp]
theorem quotientPiEquiv_symm_apply_mk (Γ K : ∀ i, Subgroup (G i)) (g : ∀ i, G i) :
    (quotientPiEquiv Γ K).symm (fun i ↦ mk (Γ i) (K i) (g i)) =
      mk (Subgroup.pi Set.univ Γ) (Subgroup.pi Set.univ K) g := by
  rw [Equiv.symm_apply_eq, quotientPiEquiv_mk]

end DoubleCoset
