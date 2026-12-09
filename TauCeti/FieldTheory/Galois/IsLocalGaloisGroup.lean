/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup

/-!
# Henselian local field data

A *henselian local field datum* is a profinite group `Γ` acting on an algebraically closed field
`Ω` of characteristic `0` as the Galois group of `Ω / K`, with open stabilizers
(`TauCeti.IsProfiniteGaloisGroup`), such that every element of `Γ` maps a valuation subring `A`
of `Ω` to itself and `A ∩ K` is a discrete valuation ring with finite residue field. The field `K`
need not be complete: the main examples are `Ω` an algebraic closure of a number field `K` and
`Γ` the decomposition group of a place `A` of `Ω`, acting over its fixed field, or `K` a finite
extension of `ℚ_[p]`.

Decomposition and inertia groups and Frobenius elements at `A` (in
`TauCeti/RingTheory/Valuation/Ramification/DecompositionGroup.lean`) are read at this place: the
decomposition group is all of `Γ`, so the inertia group is normal in `Γ` and a Frobenius element
for `q` is an element congruent to the `q`-th power map on `A`; the arithmetic Frobenius elements
are those for `q = residueCard K A`, the order of the residue field of `A ∩ K`.

## Main definitions

* `TauCeti.IsLocalGaloisGroup Γ K A`: the class of henselian local field data.
* `TauCeti.IsLocalGaloisGroup.residueCard K A`: the order `q` of the residue field of `A ∩ K`.

## Main results

* `TauCeti.IsLocalGaloisGroup.decompositionGroup_eq_top`: the decomposition group of `A` is `Γ`.
* `TauCeti.IsLocalGaloisGroup.normal_inertiaGroup`: the inertia group of `A` is normal in `Γ`.
* `TauCeti.IsLocalGaloisGroup.isFrob_iff`: `σ` is a Frobenius element for `q` at `A` exactly
  when `σ • x - x ^ q` lies in the maximal ideal of `A` for every `x ∈ A`.
* `TauCeti.IsLocalGaloisGroup.ne_top`: `A` is a proper valuation subring of `Ω`.
* `TauCeti.IsLocalGaloisGroup.residueCard`, `TauCeti.IsLocalGaloisGroup.one_lt_residueCard`: the
  order `q > 1` of the residue field of `A ∩ K`.

That `A` is then the valuation subring of exactly one finite place of `Ω`, in the sense of
absolute values, is the bijection between finite places and proper valuation subrings, not proved
here.

## Provenance

Adapted from `New.IsLocalGalois` and `New.valRingBelow` in
`src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), here built on `TauCeti.IsProfiniteGaloisGroup` and
the decomposition groups of `ValuationSubring`. The lemmas are new.
-/

public section

namespace TauCeti

/-- **Henselian local field data.** A profinite group `Γ` acting on an algebraically closed field
`Ω` of characteristic `0` as the Galois group of `Ω / K` with open stabilizers, such that every
element of `Γ` maps the valuation subring `A` of `Ω` to itself, and the valuation subring
`A ∩ K = A.comap (algebraMap K Ω)` of `K` is a discrete valuation ring with finite residue field.
The field `K` need not be complete.

`A` is an `outParam`: it is determined by `Γ` and `K` (the place fixed by the Galois group of a
henselian field is unique), and instance search finds the datum from `Γ` and `K` alone. -/
class IsLocalGaloisGroup (Γ K : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K]
    [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A : outParam (ValuationSubring Ω)) : Prop
    extends IsProfiniteGaloisGroup Γ K Ω, IsAlgClosed Ω, CharZero Ω where
  /-- Every element of `Γ` maps `A` to itself: it lies in the decomposition group of `A`. -/
  mem_decompositionGroup (g : Γ) : g ∈ A.decompositionGroup Γ
  /-- The valuation subring `A ∩ K` of `K` is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing (A.comap (algebraMap K Ω))
  /-- The residue field of `A ∩ K` is finite. -/
  finite_residueField : Finite (IsLocalRing.ResidueField (A.comap (algebraMap K Ω)))

namespace IsLocalGaloisGroup

attribute [instance] IsLocalGaloisGroup.isDiscreteValuationRing
  IsLocalGaloisGroup.finite_residueField

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGaloisGroup Γ K A]

variable (K) in
include L in
/-- **The decomposition group is everything.** For a henselian local field datum, the
decomposition group of `A` is all of `Γ`. -/
theorem decompositionGroup_eq_top : A.decompositionGroup Γ = ⊤ :=
  eq_top_iff.2 fun g _ ↦ L.mem_decompositionGroup g

variable (K) in
include L in
/-- **The inertia group is normal.** For a henselian local field datum, the inertia group of `A`
is a normal subgroup of `Γ`. -/
theorem normal_inertiaGroup : (A.inertiaGroup Γ).Normal :=
  ⟨fun _ hσ g ↦ ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup Γ A hσ
    (L.mem_decompositionGroup g)⟩

variable (K) in
include L in
/-- **Frobenius elements of a henselian local field datum.** As the decomposition group of `A` is
all of `Γ`, an element `σ` is a Frobenius element for `q` at `A` exactly when `σ • x - x ^ q` lies
in the maximal ideal of `A` for every `x ∈ A`. -/
theorem isFrob_iff {q : ℕ} {σ : Γ} :
    A.IsFrob Γ q σ ↔ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits := by
  rw [ValuationSubring.isFrob_iff]
  exact and_iff_right (L.mem_decompositionGroup σ)

variable (Γ K) in
include L in
/-- **The place of a henselian local field datum is proper.** `A` is not all of `Ω`: otherwise
`A ∩ K` would be all of `K`, in which every nonzero element is a unit, while a discrete valuation
ring has an irreducible element. -/
theorem ne_top : A ≠ ⊤ := by
  intro h
  have hA (y : K) : algebraMap K Ω y ∈ A := by
    rw [h]
    exact ValuationSubring.mem_top _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (A.comap (algebraMap K Ω))
  have hϖ0 : (ϖ : K) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
  have hmem : (ϖ : K)⁻¹ ∈ A.comap (algebraMap K Ω) := ValuationSubring.mem_comap.2 (hA _)
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (b := ⟨_, hmem⟩) (Subtype.ext (mul_inv_cancel₀ hϖ0)))

variable (K A) in
/-- The order `q` of the residue field of the valuation subring `A ∩ K` of `K`. The arithmetic
Frobenius elements of a henselian local field datum are the Frobenius elements for this `q`. -/
noncomputable def residueCard : ℕ :=
  Nat.card (IsLocalRing.ResidueField (A.comap (algebraMap K Ω)))

variable (Γ K) in
include L in
/-- The residue field of a henselian local field datum has more than one element. -/
theorem one_lt_residueCard : 1 < residueCard K A :=
  Finite.one_lt_card_iff_nontrivial.2 inferInstance

end IsLocalGaloisGroup

end TauCeti
