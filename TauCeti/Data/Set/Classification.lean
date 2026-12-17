/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Set.Finite.Range

/-!
# Classification by finite branches and equivalence

This file packages two bookkeeping steps used after substantive classification arguments. A family
of reconstruction maps and retained parameter sets determines its literal output list. Branch
coverage, exact fiber reduction, soundness, and invariance then give classification up to an
equivalence relation. A covered pairwise-inequivalent sublist upgrades this to a unique-orbit-
representative statement.

## Main results

* `TauCeti.branchList_finite`: finitely many finite retained branches have finite output.
* `TauCeti.classifies_branchList`: the four branch hypotheses imply the classification iff.
* `TauCeti.classifies_unique_representatives`: orbit coverage and pairwise inequivalence give a
  unique representative for every classified object.
-/

public section

namespace TauCeti

variable {I A : Type*} {X : I → Type*}

/-- The literal output set of reconstruction maps on their retained parameter sets. -/
def branchList (f : ∀ i, X i → A) (Z : ∀ i, Set (X i)) : Set A :=
  Set.range fun p : Σ i, Z i => f p.1 p.2

theorem mem_branchList_iff (f : ∀ i, X i → A) (Z : ∀ i, Set (X i)) (a : A) :
    a ∈ branchList f Z ↔ ∃ i z, z ∈ Z i ∧ f i z = a := by
  constructor
  · rintro ⟨⟨i, z, hz⟩, rfl⟩
    exact ⟨i, z, hz, rfl⟩
  · rintro ⟨i, z, hz, rfl⟩
    exact ⟨⟨i, z, hz⟩, rfl⟩

/-- The output of finitely many finite retained branches is finite. -/
theorem branchList_finite [Finite I] (f : ∀ i, X i → A) (Z : ∀ i, Set (X i))
    (hZ : ∀ i, (Z i).Finite) : (branchList f Z).Finite := by
  let _ : ∀ i, Finite (Z i) := hZ
  exact Set.finite_range _

/-- Branch coverage, exact fiber reduction, retained-member soundness, and predicate invariance
assemble into classification by the literal retained output list. -/
theorem classifies_branchList {R : A → A → Prop}
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (P : A → Prop)
    (f : ∀ i, X i → A) (Z : ∀ i, Set (X i))
    (hcoverage : ∀ a, P a → ∃ i x, R a (f i x))
    (hreduce : ∀ i x, P (f i x) → ∃ z, z ∈ Z i ∧ R (f i x) (f i z))
    (hsound : ∀ i z, z ∈ Z i → P (f i z))
    (hinvariant : ∀ {a b}, R a b → (P a ↔ P b)) :
    ∀ a, P a ↔ ∃ b ∈ branchList f Z, R a b := by
  intro a
  constructor
  · intro ha
    obtain ⟨i, x, hax⟩ := hcoverage a ha
    have hx : P (f i x) := (hinvariant hax).mp ha
    obtain ⟨z, hz, hxz⟩ := hreduce i x hx
    exact ⟨f i z, (mem_branchList_iff f Z _).2 ⟨i, z, hz, rfl⟩, htrans hax hxz⟩
  · rintro ⟨b, hb, hab⟩
    obtain ⟨i, z, hz, rfl⟩ := (mem_branchList_iff f Z b).1 hb
    exact (hinvariant hab).mpr (hsound i z hz)

/-- If a classified list is covered by a sublist of pairwise inequivalent representatives, every
classified object has exactly one representative in that sublist. -/
theorem classifies_unique_representatives {R : A → A → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a)
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (P : A → Prop) (L C : Set A)
    (hclass : ∀ a, P a ↔ ∃ b ∈ L, R a b) (hCL : C ⊆ L)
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
    exact (hclass a).mpr ⟨c, hCL hcC, hac⟩

end TauCeti

end
