/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Realizations of finite groups as Galois groups

A finite group `G` is *realized* by a field extension `L/K` when `L/K` is finite Galois and its
Galois group is isomorphic to `G`, and it is realized by a polynomial `f ∈ K[Y]` when `f` is
separable and the Galois group of its splitting field is isomorphic to `G`. These are the two
forms in which inverse Galois theory produces and consumes Galois extensions with prescribed
group: polynomial realizations are what specialization of polynomials in `K(T)[Y]` produces,
and field realizations are what the inverse Galois problem asks for.

A polynomial realization need not come from an irreducible polynomial: `(Y² - 2)(Y² - 3)` realizes
`C₂ × C₂` over `ℚ`. A finite extension need not realize any group: `ℚ(∛2)/ℚ` has degree `3` but is
not Galois, although its defining polynomial `Y³ - 2` realizes `S₃` through its splitting field.

A realization carries its isomorphism with `G`; it is not merely the statement that one exists.
Mathlib's `IsGaloisGroup G K L` records instead a specified faithful action of `G` on `L`;
`TauCeti.FieldRealization.ofIsGaloisGroup` turns such an action into a realization.

## Main definitions

* `TauCeti.FieldRealization K L G`: `L/K` is finite Galois, with an isomorphism
  `Gal(L/K) ≃* G`.
* `TauCeti.PolynomialRealization f G`: `f` is separable, with an isomorphism `f.Gal ≃* G`.
* `TauCeti.HasRealization K G`: `G` is the Galois group of some finite Galois extension of `K`.
* `TauCeti.InverseGaloisProblem`: every finite group is realized over `ℚ`. This is an open problem.

## Main results

* `TauCeti.FieldRealization.finrank_eq_card`: `[L : K] = |G|`.
* `TauCeti.PolynomialRealization.fieldRealization`: the splitting field of a polynomial
  realization is a field realization.
* `TauCeti.FieldRealization.congr`: realizations transport along `K`-algebra isomorphisms and
  group isomorphisms.
* `TauCeti.hasRealization_iff_exists_polynomialRealization`: `G` is realized over `K` by a field
  extension exactly when it is realized by a polynomial over `K`.

## References

* J.-P. Serre, *Topics in Galois Theory*, §1.1 and §3.3.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

universe u v w

/-- A **field realization** of the group `G` by the extension `L/K`: the extension is finite and
Galois, and its Galois group `Gal(L/K)` is identified with `G` by `mulEquiv`. -/
structure FieldRealization (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    (G : Type w) [Group G] where
  /-- The extension `L/K` is finite. -/
  finiteDimensional : FiniteDimensional K L
  /-- The extension `L/K` is Galois. -/
  isGalois : IsGalois K L
  /-- The identification of the Galois group of `L/K` with `G`. -/
  mulEquiv : (L ≃ₐ[K] L) ≃* G

/-- A **polynomial realization** of the group `G` by `f ∈ K[Y]`: `f` is separable, and the Galois
group of its splitting field is identified with `G` by `mulEquiv`. Irreducibility of `f` is not
required. -/
structure PolynomialRealization {K : Type u} [Field K] (f : K[X]) (G : Type w) [Group G] where
  /-- The polynomial is separable. -/
  separable : f.Separable
  /-- The identification of the Galois group of `f` with `G`. -/
  mulEquiv : f.Gal ≃* G

variable {K : Type u} {L : Type v} {L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L]
  [Algebra K L'] {G : Type w} {G' : Type*} [Group G] [Group G']

namespace FieldRealization

@[ext]
theorem ext {ρ ρ' : FieldRealization K L G} (h : ρ.mulEquiv = ρ'.mulEquiv) : ρ = ρ' := by
  cases ρ; cases ρ'; cases h; rfl

/-- The realization given by a finite Galois group `G` of `L/K`, in the sense of Mathlib's
`IsGaloisGroup`: the action of `G` identifies it with `Gal(L/K)`. -/
def ofIsGaloisGroup (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] : FieldRealization K L G :=
  ⟨IsGaloisGroup.finiteDimensional G K L, IsGaloisGroup.isGalois G K L,
    (IsGaloisGroup.mulEquivAlgEquiv G K L).symm⟩

@[simp]
theorem ofIsGaloisGroup_mulEquiv (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] :
    (ofIsGaloisGroup (K := K) G).mulEquiv = (IsGaloisGroup.mulEquivAlgEquiv G K L).symm :=
  (rfl)

/-- The group of a field realization is finite. -/
theorem finite (ρ : FieldRealization K L G) : Finite G :=
  have := ρ.finiteDimensional
  Finite.of_equiv _ ρ.mulEquiv.toEquiv

/-- The degree of a field realization of `G` is the order of `G`. -/
theorem finrank_eq_card (ρ : FieldRealization K L G) : Module.finrank K L = Nat.card G := by
  have := ρ.finiteDimensional
  have := ρ.isGalois
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr ρ.mulEquiv.toEquiv]

/-- Transport a field realization along an isomorphism `L ≃ₐ[K] L'` of extensions and an
isomorphism `G ≃* G'` of groups. -/
def congr (ρ : FieldRealization K L G) (e : L ≃ₐ[K] L') (φ : G ≃* G') : FieldRealization K L' G' :=
  have := ρ.finiteDimensional
  ⟨e.toLinearEquiv.finiteDimensional, have := ρ.isGalois; IsGalois.of_algEquiv e,
    (e.autCongr.symm.trans ρ.mulEquiv).trans φ⟩

@[simp]
theorem congr_mulEquiv (ρ : FieldRealization K L G) (e : L ≃ₐ[K] L') (φ : G ≃* G') :
    (ρ.congr e φ).mulEquiv = (e.autCongr.symm.trans ρ.mulEquiv).trans φ :=
  (rfl)

/-- A field realization of `G` by `L/K` gives a polynomial realization of `G` by every separable
polynomial of which `L` is a splitting field. -/
def polynomialRealization (ρ : FieldRealization K L G) (f : K[X]) (hf : f.Separable)
    [f.IsSplittingField K L] :
    PolynomialRealization f G :=
  ⟨hf, (IsSplittingField.algEquiv L f).autCongr.symm.trans ρ.mulEquiv⟩

@[simp]
theorem polynomialRealization_mulEquiv (ρ : FieldRealization K L G) (f : K[X]) (hf : f.Separable)
    [f.IsSplittingField K L] :
    (ρ.polynomialRealization f hf).mulEquiv =
      (IsSplittingField.algEquiv L f).autCongr.symm.trans ρ.mulEquiv :=
  (rfl)

/-- A group realized by a field extension is realized by a polynomial: a finite Galois extension
is the splitting field of a separable polynomial. -/
theorem exists_polynomialRealization (ρ : FieldRealization K L G) :
    ∃ f : K[X], Nonempty (PolynomialRealization f G) := by
  have := ρ.finiteDimensional
  have := ρ.isGalois
  obtain ⟨f, hf, hfL⟩ := IsGalois.is_separable_splitting_field K L
  exact ⟨f, ⟨ρ.polynomialRealization f hf⟩⟩

end FieldRealization

namespace PolynomialRealization

variable {f : K[X]}

@[ext]
theorem ext {ρ ρ' : PolynomialRealization f G} (h : ρ.mulEquiv = ρ'.mulEquiv) : ρ = ρ' := by
  cases ρ; cases ρ'; cases h; rfl

/-- The splitting field of a polynomial realization of `G` is a field realization of `G`. -/
def fieldRealization (ρ : PolynomialRealization f G) : FieldRealization K f.SplittingField G :=
  ⟨inferInstance, IsGalois.of_separable_splitting_field ρ.separable, ρ.mulEquiv⟩

@[simp]
theorem fieldRealization_mulEquiv (ρ : PolynomialRealization f G) :
    ρ.fieldRealization.mulEquiv = ρ.mulEquiv :=
  (rfl)

/-- The degree of the splitting field of a polynomial realization of `G` is the order of `G`. -/
theorem finrank_splittingField_eq_card (ρ : PolynomialRealization f G) :
    Module.finrank K f.SplittingField = Nat.card G :=
  ρ.fieldRealization.finrank_eq_card

/-- Transport a polynomial realization along an isomorphism `G ≃* G'` of groups. -/
def congr (ρ : PolynomialRealization f G) (φ : G ≃* G') : PolynomialRealization f G' :=
  ⟨ρ.separable, ρ.mulEquiv.trans φ⟩

@[simp]
theorem congr_mulEquiv (ρ : PolynomialRealization f G) (φ : G ≃* G') :
    (ρ.congr φ).mulEquiv = ρ.mulEquiv.trans φ :=
  (rfl)

end PolynomialRealization

/-- The group `G` is **realized over `K`** if it is the Galois group of a finite Galois extension
of `K`. The extension is taken in the universe of `K`. -/
def HasRealization (K : Type u) [Field K] (G : Type w) [Group G] : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Nonempty (FieldRealization K L G)

/-- Unfolds `TauCeti.HasRealization`: `G` is realized over `K` exactly when some extension `L/K`
in the universe of `K` is a field realization of `G`. -/
theorem hasRealization_iff : HasRealization K G ↔
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Nonempty (FieldRealization K L G) :=
  Iff.rfl

/-- A field realization of `G` over `K` shows that `G` is realized over `K`. -/
theorem FieldRealization.hasRealization {L : Type u} [Field L] [Algebra K L]
    (ρ : FieldRealization K L G) : HasRealization K G :=
  hasRealization_iff.mpr ⟨L, inferInstance, inferInstance, ⟨ρ⟩⟩

/-- A polynomial realization of `G` over `K` shows that `G` is realized over `K`, by the splitting
field of the polynomial. -/
theorem PolynomialRealization.hasRealization {f : K[X]} (ρ : PolynomialRealization f G) :
    HasRealization K G :=
  ρ.fieldRealization.hasRealization

/-- A group is realized over `K` by a finite Galois extension exactly when it is realized by a
separable polynomial over `K`. -/
theorem hasRealization_iff_exists_polynomialRealization :
    HasRealization K G ↔ ∃ f : K[X], Nonempty (PolynomialRealization f G) :=
  ⟨fun h ↦ let ⟨_, _, _, ⟨ρ⟩⟩ := hasRealization_iff.mp h; ρ.exists_polynomialRealization,
    fun ⟨_, ⟨ρ⟩⟩ ↦ ρ.hasRealization⟩

/-- A realized group is finite. -/
theorem HasRealization.finite (h : HasRealization K G) : Finite G :=
  let ⟨_, _, _, ⟨ρ⟩⟩ := hasRealization_iff.mp h
  ρ.finite

/-- Realizability over `K` depends only on the isomorphism class of the group. -/
theorem HasRealization.of_mulEquiv (h : HasRealization K G) (φ : G ≃* G') : HasRealization K G' :=
  let ⟨_, _, _, ⟨ρ⟩⟩ := hasRealization_iff.mp h
  (ρ.congr AlgEquiv.refl φ).hasRealization

/-- The **inverse Galois problem** over `ℚ`: every finite group is the Galois group of a finite
Galois extension of `ℚ`. This is an open problem. -/
def InverseGaloisProblem : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasRealization ℚ G

/-- Unfolds `TauCeti.InverseGaloisProblem`: every finite group is realized over `ℚ`. -/
theorem inverseGaloisProblem_iff :
    InverseGaloisProblem ↔ ∀ (G : Type) [Group G] [Finite G], HasRealization ℚ G :=
  Iff.rfl

end TauCeti
