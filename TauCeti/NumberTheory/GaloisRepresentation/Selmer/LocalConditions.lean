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
  `γ_* = T.γ`, which picks out one cocycle in each cohomology class (see
  `TauCeti.cocycleSelmerModuleEquivInsertSingleProd` in
  `TauCeti/RepresentationTheory/Homological/GroupCohomology/Cocycle/Selmer/Normalized.lean`).

## Main results

* `TauCeti.GaloisRep.SelmerDatum.mem_placeRelations_iff`,
  `TauCeti.GaloisRep.SelmerDatum.mem_localRelations_iff`,
  `TauCeti.GaloisRep.SelmerDatum.mem_classRelations_iff`: membership in the three sets of relations,
  together with `TauCeti.GaloisRep.SelmerDatum.classRelations_def` exposing `classRelations` as an
  `insert` on `localRelations`.
* `TauCeti.GaloisRep.SelmerDatum.mem_relationSolutions_localRelations_iff`: a function obeys the
  local conditions exactly when, at each `w ∣ ℓ`, its restriction to the decomposition group obeys
  `placeRelations`.
* `TauCeti.GaloisRep.SelmerDatum.length_relationSolutions_placeRelations_le`: the maps from the
  decomposition group at `w ∣ ℓ` into `Bⁿ` obeying `placeRelations` form a module of length at
  most `rk (Z_w) · ℓ(B)`, the length bound for the local condition at `w`.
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

/-- A relation belongs to `T.placeRelations w` if and only if it holds on every cocycle in
`Z_w = T.Z w`. -/
@[simp]
theorem mem_placeRelations_iff {w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}}
    {R : ((T.place w).decompositionSubgroup E) →₀ Matrix n n O} :
    R ∈ T.placeRelations w ↔ ∀ z ∈ T.Z w, Finsupp.linearCombination (Matrix n n O) z R = 0 :=
  mem_relationsOn_iff

/-- The local conditions of a Selmer datum `T` as relations that do not depend on the
coefficients: the `placeRelations` at each place `w ∣ ℓ`, pushed forward from the decomposition
group at `w` to `G_E` by `Finsupp.mapDomain`. -/
noncomputable def localRelations : Set ((Ω ≃ₐ[E] Ω) →₀ Matrix n n O) :=
  ⋃ w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal},
    Finsupp.mapDomain ((T.place w).decompositionSubgroup E).subtype '' T.placeRelations w

/-- A relation belongs to `T.localRelations` if and only if it is the pushforward to `G_E` of a
relation in `T.placeRelations w` for some `w ∣ ℓ`. -/
@[simp]
theorem mem_localRelations_iff {R : (Ω ≃ₐ[E] Ω) →₀ Matrix n n O} :
    R ∈ T.localRelations ↔
      ∃ w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}, ∃ R₀ ∈ T.placeRelations w,
        Finsupp.mapDomain ((T.place w).decompositionSubgroup E).subtype R₀ = R := by
  simp only [localRelations, Set.mem_iUnion, Set.mem_image]

/-- A function `c : G_E → V` into a module over `Mₙ(O)`, for instance `V = Bⁿ`, obeys the local
conditions `T.localRelations` if and only if, at each `w ∣ ℓ`, its restriction to the decomposition
group obeys `placeRelations`. -/
theorem mem_relationSolutions_localRelations_iff {V : Type*} [AddCommMonoid V]
    [Module (Matrix n n O) V] [Module O V] [SMulCommClass (Matrix n n O) O V]
    {cc : (Ω ≃ₐ[E] Ω) → V} :
    cc ∈ relationSolutions O V T.localRelations ↔
      ∀ w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal},
        cc ∘ ((T.place w).decompositionSubgroup E).subtype ∈
          relationSolutions O V (T.placeRelations w) := by
  simp only [localRelations, relationSolutions_iUnion, Submodule.mem_iInf,
    mem_relationSolutions_image_mapDomain_iff]

/-- The length bound for the local condition at a place `w ∣ ℓ`: the maps from the decomposition
group at `w` into `Bⁿ` that obey `placeRelations` form a module of length at most
`rk (Z_w) · ℓ(B)`. -/
theorem length_relationSolutions_placeRelations_le {B : Type*} [AddCommGroup B] [Module O B]
    (w : {w : T.places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) :
    length O (relationSolutions O (n → B) (T.placeRelations w)) ≤
      finrank O (T.Z w) * length O B := by
  have : Module.Finite O (T.Z w) := T.finite_Z w
  exact (T.Z w).length_le_finrank_mul_length_of_forall_mem_relationsOn
    fun _ hcc R hR ↦ mem_relationSolutions_iff.1 hcc R hR

/-- The local conditions of `T` together with vanishing at `γ_* = T.γ`, which picks out one cocycle
in each cohomology class (see `TauCeti.cocycleSelmerModuleEquivInsertSingleProd` in
`TauCeti/RepresentationTheory/Homological/GroupCohomology/Cocycle/Selmer/Normalized.lean`). -/
noncomputable def classRelations : Set ((Ω ≃ₐ[E] Ω) →₀ Matrix n n O) :=
  insert (Finsupp.single T.γ 1) T.localRelations

/-- `T.classRelations` is `T.localRelations` with the normalisation relation `Finsupp.single T.γ 1`
inserted, matching the form expected by
`TauCeti/RepresentationTheory/Homological/GroupCohomology/Cocycle/Selmer/Normalized.lean`. -/
theorem classRelations_def :
    T.classRelations = insert (Finsupp.single T.γ 1) T.localRelations := by
  rfl

/-- A relation belongs to `T.classRelations` if and only if it is the relation `c(γ_*) = 0` or
belongs to `T.localRelations`. -/
@[simp]
theorem mem_classRelations_iff {R : (Ω ≃ₐ[E] Ω) →₀ Matrix n n O} :
    R ∈ T.classRelations ↔ R = Finsupp.single T.γ 1 ∨ R ∈ T.localRelations :=
  Iff.rfl

/-- A function `c : G_E → V` into a module over `Mₙ(O)`, for instance `V = Bⁿ`, obeys the class
relations `T.classRelations` if and only if it obeys the local conditions `T.localRelations` and
vanishes at `γ_* = T.γ`. -/
theorem mem_relationSolutions_classRelations_iff {V : Type*} [AddCommMonoid V]
    [Module (Matrix n n O) V] [Module O V] [SMulCommClass (Matrix n n O) O V]
    {cc : (Ω ≃ₐ[E] Ω) → V} :
    cc ∈ relationSolutions O V T.classRelations ↔
      cc ∈ relationSolutions O V T.localRelations ∧ cc T.γ = 0 := by
  simp only [mem_relationSolutions_iff, mem_classRelations_iff, forall_eq_or_imp,
    Finsupp.linearCombination_single, one_smul, and_comm]

end SelmerDatum

end TauCeti.GaloisRep
