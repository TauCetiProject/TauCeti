/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Classification by branch images and equivalence

This file packages two bookkeeping steps used after substantive classification arguments. A family
of reconstruction maps and retained parameter sets determines a union of image sets. Branch
coverage, exact fiber reduction, soundness, and invariance then give classification of a
predicate `P` up to a transitive relation `R`. If `R` is also symmetric and `P` is classified up
to `R` by a set `L`, a set `C` of pairwise inequivalent objects satisfying `P` that covers `L` up
to `R` upgrades this to a classification by unique representatives: an object satisfies `P`
exactly when it is related to exactly one member of `C`.

## Main results

* `TauCeti.iff_exists_mem_iUnion_image_rel`: the four branch hypotheses imply that `P a` holds
  iff `a` is related to a member of the union of the retained branch images.
* `TauCeti.iff_existsUnique_mem_rel`: if `C` covers `L` up to `R` by pairwise inequivalent
  objects satisfying `P`, then `P a` holds iff `a` is related to exactly one member of `C`.
-/

public section

namespace TauCeti

variable {I A : Type*} {X : I → Type*}

/-- Branch coverage, exact fiber reduction, retained-member soundness, and predicate invariance
assemble into classification by the union of the retained branch images. -/
theorem iff_exists_mem_iUnion_image_rel {R : A → A → Prop}
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (P : A → Prop)
    (f : ∀ i, X i → A) (Z : ∀ i, Set (X i))
    (hcoverage : ∀ a, P a → ∃ i x, R a (f i x))
    (hreduce : ∀ i x, P (f i x) → ∃ z, z ∈ Z i ∧ R (f i x) (f i z))
    (hsound : ∀ i z, z ∈ Z i → P (f i z))
    (hinvariant : ∀ {a b}, R a b → (P a ↔ P b)) :
    ∀ a, P a ↔ ∃ b ∈ ⋃ i, f i '' Z i, R a b := by
  intro a
  constructor
  · intro ha
    obtain ⟨i, x, hax⟩ := hcoverage a ha
    have hx : P (f i x) := (hinvariant hax).mp ha
    obtain ⟨z, hz, hxz⟩ := hreduce i x hx
    exact ⟨f i z, Set.mem_iUnion.2 ⟨i, ⟨z, hz, rfl⟩⟩, htrans hax hxz⟩
  · rintro ⟨b, hb, hab⟩
    obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.1 hb
    exact (hinvariant hab).mpr (hsound i z hz)

/-- Suppose `P` is classified up to `R` by the set `L`, and `C` is a set of pairwise inequivalent
objects satisfying `P` that covers `L` up to `R`. Then an object satisfies `P` if and only if it
is related to exactly one member of `C`. -/
theorem iff_existsUnique_mem_rel {R : A → A → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a)
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (P : A → Prop) (L C : Set A)
    (hclass : ∀ a, P a ↔ ∃ b ∈ L, R a b) (hCP : ∀ c ∈ C, P c)
    (hcover : ∀ b ∈ L, ∃ c ∈ C, R b c)
    (hpair : ∀ c₁ ∈ C, ∀ c₂ ∈ C, R c₁ c₂ → c₁ = c₂) :
    ∀ a, P a ↔ ∃! c, c ∈ C ∧ R a c := by
  intro a
  constructor
  · intro ha
    obtain ⟨b, hbL, hab⟩ := (hclass a).mp ha
    obtain ⟨c, hcC, hbc⟩ := hcover b hbL
    have hac : R a c := htrans hab hbc
    refine ⟨c, ⟨hcC, hac⟩, ?_⟩
    rintro d ⟨hdC, had⟩
    exact (hpair c hcC d hdC (htrans (hsymm hac) had)).symm
  · rintro ⟨c, ⟨hcC, hac⟩, -⟩
    obtain ⟨b, hbL, hcb⟩ := (hclass c).mp (hCP c hcC)
    exact (hclass a).mpr ⟨b, hbL, htrans hac hcb⟩

end TauCeti

end
