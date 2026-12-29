/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Datum
public import TauCeti.LinearAlgebra.Dual.RelationLength

/-!
# The local conditions of a Selmer datum as relations

Let `T` be a Selmer datum (`TauCeti.GaloisRep.SelmerDatum`): `G_E = Gal(Ω/E)` acts on `Oⁿ` by a
matrix representation `ρ`, and for each place `w ∣ ℓ` a finitely generated saturated module
`Z_w = T.Z w` of continuous cocycles from the decomposition group at `w` to `Oⁿ` carries the local
condition `L_w ⊆ H¹(E_w, Oⁿ)`.

This file turns those local conditions into linear equations that do not depend on the
coefficients, so that the twisted Selmer groups of `T` modulo every `a ≠ 0` and with divisible
coefficients can all be cut out by one set of relations. A *relation* is a finitely supported
`R : G_E →₀ Mₙ(O)`, obeyed by `c : G_E → Bⁿ` when `∑_g R(g) • c(g) = 0`
(`Finsupp.linearCombination`), and the maps obeying a set of relations form the module
`TauCeti.relationSolutions`.

* `TauCeti.GaloisRep.SelmerDatum.placeRelations`: at a place `w ∣ ℓ`, the relations holding on
  `Z_w` (`TauCeti.relationsOn`).
* `TauCeti.GaloisRep.SelmerDatum.localRelations`: the `placeRelations` at all `w ∣ ℓ`, pushed from
  the decomposition groups to `G_E`.
* `TauCeti.GaloisRep.SelmerDatum.classRelations`: the local conditions together with vanishing at
  `γ_* = T.γ`, which picks out one cocycle in each cohomology class.

## Main results

* `TauCeti.GaloisRep.SelmerDatum.mem_relationSolutions_localRelations_iff`: a function obeys the
  local conditions exactly when, at each `w ∣ ℓ`, its restriction to the decomposition group obeys
  `placeRelations`.
* `TauCeti.GaloisRep.SelmerDatum.length_relationSolutions_placeRelations_le`: the maps from the
  decomposition group at `w ∣ ℓ` into `Bⁿ` obeying `placeRelations` form a module of length at
  most `rk (Z_w) · ℓ(B)`; this bounds the local term at `w`.
* `TauCeti.GaloisRep.SelmerDatum.mem_relationSolutions_classRelations_iff`: a function obeys the
  class relations exactly when it obeys the local conditions and vanishes at `γ_*`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/SelmerData.lean`:
`New.Selmer.SelmerDatum.localRelations`, `New.Selmer.SelmerDatum.mem_obeying_localRelations_iff`,
`New.Selmer.SelmerDatum.length_localCocycles_le_finrank_mul` and
`New.Selmer.SelmerDatum.classRelations`. There the relations use the reference's `obeying`,
`relationsOn` and `selmerModule`; here they use `TauCeti.relationSolutions`, `TauCeti.relationsOn`
and the length bound `Submodule.length_le_finrank_mul_length_of_forall_mem_relationsOn`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: the formal proof whose route these results follow.
-/

public section

open IsDedekindDomain NumberField Module Matrix
open scoped Matrix.Module

namespace TauCeti.GaloisRep

variable {E Ω O n : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype n] [DecidableEq n] {ℓ : ℕ}
  {S₀ : Finset (HeightOneSpectrum (𝓞 E))} {g₀ : Ω ≃ₐ[E] Ω}
  {χ : (Ω ≃ₐ[E] Ω) →* Oˣ} {c : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)}

namespace SelmerDatum

variable (T : SelmerDatum O n ℓ S₀ g₀ χ c)

/-- The local condition of a Selmer datum `T` at a place `w ∣ ℓ`, as linear equations that do not
depend on the coefficients: the relations `∑_g R(g) • z(g) = 0`, with `R : D_w →₀ Mₙ(O)`, that
hold on every `z ∈ Z_w = T.Z w` (`TauCeti.relationsOn`). -/
noncomputable def placeRelations (w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) :
    Set (((T.place w).decompositionSubgroup E) →₀ Matrix n n O) :=
  relationsOn (Matrix n n O) (↑(T.Z w) : Set (((T.place w).decompositionSubgroup E) → n → O))

/-- The local conditions of a Selmer datum `T` as relations that do not depend on the
coefficients: the `placeRelations` at each place `w ∣ ℓ`, pushed forward from the decomposition
group at `w` to `G_E` by `Finsupp.mapDomain`. -/
noncomputable def localRelations : Set ((Ω ≃ₐ[E] Ω) →₀ Matrix n n O) :=
  ⋃ w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal},
    Finsupp.mapDomain ((T.place w).decompositionSubgroup E).subtype '' T.placeRelations w

/-- A function `c : G_E → Bⁿ` obeys the local conditions `T.localRelations` if and only if, at each
`w ∣ ℓ`, its restriction to the decomposition group obeys `placeRelations`. -/
theorem mem_relationSolutions_localRelations_iff {B : Type*} [AddCommGroup B] [Module O B]
    {cc : (Ω ≃ₐ[E] Ω) → n → B} :
    cc ∈ relationSolutions O (n → B) T.localRelations ↔
      ∀ w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal},
        cc ∘ ((T.place w).decompositionSubgroup E).subtype ∈
          relationSolutions O (n → B) (T.placeRelations w) := by
  rw [mem_relationSolutions_iff]
  simp only [localRelations, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro h w
    refine mem_relationSolutions_iff.2 fun R₀ hR₀ ↦ ?_
    have := h (Finsupp.mapDomain _ R₀) ⟨w, R₀, hR₀, rfl⟩
    rwa [Finsupp.linearCombination_mapDomain] at this
  · rintro h R ⟨w, R₀, hR₀, rfl⟩
    rw [Finsupp.linearCombination_mapDomain]
    exact mem_relationSolutions_iff.1 (h w) R₀ hR₀

/-- The local term at a place `w ∣ ℓ`: the maps from the decomposition group at `w` into `Bⁿ` that
obey `placeRelations` form a module of length at most `rk (Z_w) · ℓ(B)`. -/
theorem length_relationSolutions_placeRelations_le {B : Type*} [AddCommGroup B] [Module O B]
    (w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) :
    length O (relationSolutions O (n → B) (T.placeRelations w)) ≤
      finrank O (T.Z w) * length O B := by
  have : Module.Finite O (T.Z w) := T.finite_Z w
  exact (T.Z w).length_le_finrank_mul_length_of_forall_mem_relationsOn
    fun _ hcc R hR ↦ mem_relationSolutions_iff.1 hcc R hR

/-- The local conditions of `T` together with vanishing at `γ_* = T.γ`, which picks out one cocycle
in each cohomology class. -/
noncomputable def classRelations : Set ((Ω ≃ₐ[E] Ω) →₀ Matrix n n O) :=
  T.localRelations ∪ {Finsupp.single T.γ 1}

/-- A function `c : G_E → Bⁿ` obeys the class relations `T.classRelations` if and only if it obeys
the local conditions `T.localRelations` and vanishes at `γ_* = T.γ`. -/
theorem mem_relationSolutions_classRelations_iff {B : Type*} [AddCommGroup B] [Module O B]
    {cc : (Ω ≃ₐ[E] Ω) → n → B} :
    cc ∈ relationSolutions O (n → B) T.classRelations ↔
      cc ∈ relationSolutions O (n → B) T.localRelations ∧ cc T.γ = 0 := by
  constructor
  · intro h
    refine ⟨mem_relationSolutions_iff.2 fun R hR ↦ ?_, ?_⟩
    · exact mem_relationSolutions_iff.1 h R (Or.inl hR)
    · have h1 := mem_relationSolutions_iff.1 h (Finsupp.single T.γ 1) (Or.inr rfl)
      rwa [Finsupp.linearCombination_single, one_smul] at h1
  · rintro ⟨h1, h2⟩
    refine mem_relationSolutions_iff.2 fun R hR ↦ ?_
    rcases hR with hR | hR
    · exact mem_relationSolutions_iff.1 h1 R hR
    · rw [Set.mem_singleton_iff] at hR
      subst hR
      rw [Finsupp.linearCombination_single, one_smul]
      exact h2

end SelmerDatum

end TauCeti.GaloisRep
