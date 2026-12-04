/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.SymmetricEulerFactor
public import TauCeti.Algebra.MonoidAlgebra.Eval

/-!
# Abstract Stickelberger systems

A Stickelberger system attaches to each finite set `Q` of places an element `Θ_Q` in a monoid
algebra `MonoidAlgebra O (C Q)` whose evaluations at characters of modulus `Q` change by symmetric
Euler factors (`TauCeti.symmetricEulerFactor`) whenever an auxiliary place `P` is inserted
into `Q`.

This file provides the purely algebraic core of this formalism, independent of class-group and
`ℓ`-adic realizations, using the evaluation map `TauCeti.evalMonoidAlgebra`:

* `TauCeti.IsStickelbergerSystem`: the predicate that a twisting character `ϑ`, a list of
  exponents, and a family `Θ_Q` form a Stickelberger system for a base element `g₀` at which `ϑ`
  is nontrivial, with `TauCeti.IsStickelbergerSystem.twistChar_ne_one`, the multi-place norm
  relation `TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_union`, and its empty-base
  specialization `TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_of_isAux`.

The trivial-character evaluations of `Θ_Q` lie in the image of `algebraMap O K` by
`TauCeti.evalMonoidAlgebra_const_one_mem_range`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/Selmer/StickelbergerSystems.lean`:
`New.Selmer.StickelbergerSystem` and
`New.Selmer.StickelbergerSystem.groupRingEval_element_union`.
-/

public section

namespace TauCeti

/-- `IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element`
states that the twisting character `twistChar : G →* Kˣ`, the integer exponents `exponents`, and
the family `element Q ∈ MonoidAlgebra O (C Q)` indexed by finite sets `Q` of places in `ι` form an
abstract Stickelberger system. Here `lift Q : C Q → G` are lifts, `IsAux` is an auxiliary-set
predicate, `HasModulus` a character-modulus predicate, `q : ι → K` place parameters, `IsFrob` a
Frobenius predicate, and `g₀ : G` a base element at which the twisting character is
nontrivial. -/
structure IsStickelbergerSystem (O : Type*) {ι G K : Type*} [DecidableEq ι] [CommSemiring O]
    [Field K] [Algebra O K] [Monoid G] (C : Finset ι → Type*) (lift : ∀ Q : Finset ι, C Q → G)
    (IsAux : Finset ι → Prop) (HasModulus : Finset ι → (G →* K) → Prop)
    (q : ι → K) (IsFrob : ι → G → Prop) (g₀ : G) (twistChar : G →* Kˣ) (exponents : List ℤ)
    (element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)) : Prop where
  /-- The twisting character is nontrivial at the base element `g₀`. -/
  twistChar_apply_ne_one : twistChar g₀ ≠ 1
  /-- The trivial character does not vanish at `element ∅`. -/
  one_element_empty_ne_zero :
    evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅) ≠ 0
  /-- Single-place norm relation: inserting an auxiliary place `P ∉ Q` multiplies evaluations at
  characters of modulus `Q` by the symmetric Euler factor at a Frobenius element `φ` for `P`. -/
  evalMonoidAlgebra_element_insert (Q : Finset ι) (P : ι) (hP : P ∉ Q)
    (hQ : IsAux (insert P Q)) (ψ : G →* K) (hψ : HasModulus Q ψ) (φ : G) (hφ : IsFrob P φ) :
    evalMonoidAlgebra (lift (insert P Q)) ψ (element (insert P Q)) =
      evalMonoidAlgebra (lift Q) ψ (element Q) *
        symmetricEulerFactor exponents ((twistChar φ : K) * ψ φ) (q P)

namespace IsStickelbergerSystem

variable {O ι G K : Type*} [DecidableEq ι] [CommSemiring O] [Field K] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G} {twistChar : G →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)}

/-- The twisting character of a Stickelberger system is nontrivial. -/
theorem twistChar_ne_one
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element) :
    twistChar ≠ 1 := fun h₁ ↦ h.twistChar_apply_ne_one (by simp [h₁])

/-- **Multi-place norm relation.** When `IsAux` is downward-closed and `HasModulus · ψ` is
upward-closed, inserting a finite set `I` disjoint from `Q` with `IsAux (Q ∪ I)` multiplies the
evaluation at `ψ` by the product of the symmetric Euler factors over `I`. -/
theorem evalMonoidAlgebra_element_union
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {Q I : Finset ι} {ψ : G →* K}
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (hdisj : Disjoint Q I) (haux : IsAux (Q ∪ I)) (hψ : HasModulus Q ψ)
    {φ : ι → G} (hφ : ∀ v ∈ I, IsFrob v (φ v)) :
    evalMonoidAlgebra (lift (Q ∪ I)) ψ (element (Q ∪ I)) =
      evalMonoidAlgebra (lift Q) ψ (element Q) *
        ∏ v ∈ I, symmetricEulerFactor exponents ((twistChar (φ v) : K) * ψ (φ v)) (q v) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert v I hv ih =>
    obtain ⟨hvQ, hdisj'⟩ := Finset.disjoint_insert_right.1 hdisj
    obtain ⟨hφv, hφ'⟩ := (Finset.forall_mem_insert ..).1 hφ
    rw [Finset.union_insert] at haux ⊢
    have hinsert := h.evalMonoidAlgebra_element_insert (Q ∪ I) v (Finset.notMem_union.2 ⟨hvQ, hv⟩)
      haux ψ (hMod_mono Finset.subset_union_left hψ) (φ v) hφv
    rw [hinsert, Finset.prod_insert hv,
      ih hdisj' (hAux_anti (Finset.subset_insert _ _) haux) hφ', mul_assoc, mul_comm (∏ _ ∈ _, _)]

/-- Empty-base specialization of `evalMonoidAlgebra_element_union`: for an auxiliary set `I` and
a character `ψ` of modulus `∅`, evaluating `element I` at `ψ` multiplies the `∅`-evaluation by
the product of the symmetric Euler factors over `I`. -/
theorem evalMonoidAlgebra_element_of_isAux
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {I : Finset ι} {ψ : G →* K}
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (haux : IsAux I) (hψ : HasModulus ∅ ψ)
    {φ : ι → G} (hφ : ∀ v ∈ I, IsFrob v (φ v)) :
    evalMonoidAlgebra (lift I) ψ (element I) =
      evalMonoidAlgebra (lift ∅) ψ (element ∅) *
        ∏ v ∈ I, symmetricEulerFactor exponents ((twistChar (φ v) : K) * ψ (φ v)) (q v) := by
  have h' := h.evalMonoidAlgebra_element_union hAux_anti hMod_mono (Finset.disjoint_empty_left I)
    (by simpa using haux) hψ hφ
  rwa [Finset.empty_union] at h'

end IsStickelbergerSystem

end TauCeti
