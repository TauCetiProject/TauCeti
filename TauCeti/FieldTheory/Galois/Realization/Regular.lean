/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.Galois.Realization

/-!
# Regular realizations over `K(T)`

A regular realization of `G` over `K(T)` is a finite Galois extension `L/K(T)` with group `G` in
which `K` is algebraically closed. Regularity is what the constructions of regular realizations
(rigidity, for instance) produce, and what keeps the realization alive after extending the
constants.

## Main definitions

* `TauCeti.HasRegularRealization K G`: `G` is the Galois group of a finite Galois extension of
  `K(T)` in which `K` is algebraically closed.
* `TauCeti.RegularInverseGaloisProblem`: every finite group is realized regularly over `ℚ(T)`.
  This is an open problem.

## Main results

* `TauCeti.FieldRealization.hasRegularRealization`: a field realization over `K(T)` in which `K`
  is algebraically closed gives a regular realization.
* `TauCeti.HasRegularRealization.hasRealization_ratFunc`: a group with a regular realization
  over `K(T)` is realized over `K(T)`.
* `TauCeti.HasRegularRealization.of_mulEquiv`: regular realizability depends only on the
  isomorphism class of the group.

## References

* J.-P. Serre, *Topics in Galois Theory*, Introduction and §3.3.
-/

public section

namespace TauCeti

universe u w

variable {K : Type u} [Field K] {G : Type w} [Group G]

/-- The group `G` has a **regular realization** over `K(T)`: it is the Galois group of a finite
Galois extension `L` of `K(T)` in which `K` is algebraically closed. The extension is taken in the
universe of `K`. -/
def HasRegularRealization (K : Type u) [Field K] (G : Type w) [Group G] : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra (RatFunc K) L) (_ : Algebra K L)
    (_ : IsScalarTower K (RatFunc K) L),
    Nonempty (FieldRealization (RatFunc K) L G) ∧ IsIntegrallyClosedIn K L

/-- Unfolds `TauCeti.HasRegularRealization`: `G` has a regular realization over `K(T)` exactly
when some field realization `L/K(T)` of `G`, in the universe of `K`, has `K` algebraically closed
in `L`. -/
theorem hasRegularRealization_iff : HasRegularRealization K G ↔
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (RatFunc K) L) (_ : Algebra K L)
      (_ : IsScalarTower K (RatFunc K) L),
      Nonempty (FieldRealization (RatFunc K) L G) ∧ IsIntegrallyClosedIn K L :=
  Iff.rfl

/-- A field realization of `G` over `K(T)` in which `K` is algebraically closed is a regular
realization of `G`. -/
theorem FieldRealization.hasRegularRealization {L : Type u} [Field L] [Algebra (RatFunc K) L]
    [Algebra K L] [IsScalarTower K (RatFunc K) L] [IsIntegrallyClosedIn K L]
    (ρ : FieldRealization (RatFunc K) L G) : HasRegularRealization K G :=
  hasRegularRealization_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨ρ⟩, inferInstance⟩

/-- A group with a regular realization over `K(T)` is realized over `K(T)`. -/
theorem HasRegularRealization.hasRealization_ratFunc (h : HasRegularRealization K G) :
    HasRealization (RatFunc K) G :=
  let ⟨_, _, _, _, _, ⟨ρ⟩, _⟩ := hasRegularRealization_iff.mp h
  ρ.hasRealization

/-- A group with a regular realization is finite. -/
theorem HasRegularRealization.finite (h : HasRegularRealization K G) : Finite G :=
  h.hasRealization_ratFunc.finite

/-- Regular realizability over `K(T)` depends only on the isomorphism class of the group. -/
theorem HasRegularRealization.of_mulEquiv {G' : Type*} [Group G'] (h : HasRegularRealization K G)
    (φ : G ≃* G') : HasRegularRealization K G' :=
  let ⟨_, _, _, _, _, ⟨ρ⟩, _⟩ := hasRegularRealization_iff.mp h
  (ρ.congr AlgEquiv.refl φ).hasRegularRealization

/-- The **regular inverse Galois problem** over `ℚ`: every finite group is the Galois group of a
finite Galois extension of `ℚ(T)` in which `ℚ` is algebraically closed. This is an open
problem. -/
def RegularInverseGaloisProblem : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasRegularRealization ℚ G

/-- Unfolds `TauCeti.RegularInverseGaloisProblem`: every finite group has a regular realization
over `ℚ(T)`. -/
theorem regularInverseGaloisProblem_iff :
    RegularInverseGaloisProblem ↔ ∀ (G : Type) [Group G] [Finite G], HasRegularRealization ℚ G :=
  Iff.rfl

end TauCeti
