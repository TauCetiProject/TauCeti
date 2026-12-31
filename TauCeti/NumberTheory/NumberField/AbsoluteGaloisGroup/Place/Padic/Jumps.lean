/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite

/-!
# Hodge–Tate jumps of a Galois representation at a place of `Ω`

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `A` a place of `Ω`
(a valuation subring) and `ρ` a representation of `Gal(Ω/K)` over `ℚ_ℓᵃˡᵍ = PadicAlgCl ℓ`. A
*local datum* at `A` (`TauCeti.GaloisRep.PadicPlaceEmbedding ℓ A`) is an embedding
`e : Ω →+* ℚ_ℓᵃˡᵍ` under which the valuation ring of `ℚ_ℓᵃˡᵍ` pulls back to `A`. Along it the
decomposition group `D_A` maps to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` by `j = decompositionSubgroupEquiv K e`, with
`j(g)(e x) = e(g x)`, so the restriction `ρ|_{D_A}` (`TauCeti.GaloisRep.decompRep`) has
Hodge–Tate jumps `PadicComplex.hodgeTateJump j ρ|_{D_A} γ u` at each coefficient embedding
`γ : ℚ_ℓᵃˡᵍ →+* ℂ_ℓ`. The map `j` matches Frobenius elements and inertia groups
(`TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`,
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`).

Fix `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ` and multisets `J σ` of integers, one for each `σ : K →+* ℂ`. For a relation
`R` on multiplicities, `TauCeti.GaloisRep.JumpsRelAt K ρ A ι R J` asks that for every local datum
`e`, every `g ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` and every `u`, the multiplicity of `u` in `J (ι⁻¹ ∘ g⁻¹ ∘ e|_K)`
is related by `R` to the jump of `ρ|_{D_A}` in weight `u` at the coefficient embedding `g`.
For `R = Eq` the jumps are exactly `J` (`TauCeti.GaloisRep.HasJumpsAt`); for
`R = TauCeti.GaloisRep.OccursIn` every member of `J` occurs among the jumps. Both hold vacuously
when there is no local datum, for instance when `A` does not lie above `ℓ`.

## Main definitions

* `TauCeti.GaloisRep.PadicPlaceEmbedding ℓ A`: an embedding of `Ω` in `ℚ_ℓᵃˡᵍ` inducing `A`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.toGal K L`: the map `j : D_A →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`.
* `TauCeti.GaloisRep.decompRep K ρ A`: the restriction of `ρ` to `D_A`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.comap`: the local datum `e ∘ f` at `f⁻¹(A)`, for a ring
  homomorphism `f : Ω' →+* Ω` of fields.
* `TauCeti.GaloisRep.JumpsRelAt`, `TauCeti.GaloisRep.HasJumpsAt`, `TauCeti.GaloisRep.OccursIn`.

## Main results

* `TauCeti.GaloisRep.PadicPlaceEmbedding.nonempty_of_liesOver`: every place of the algebraic
  closure of a number field above `ℓ` has a local datum.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.valuation_natCast_lt_one`,
  `TauCeti.GaloisRep.PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one`: a local datum
  forces `A.valuation (ℓ : Ω) < 1`, so there is none when `ℓ` is a unit at `A`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.toGal_apply`: `j` is `decompositionSubgroupEquiv K e`,
  so the Frobenius and inertia results above apply to it.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.toGal_apply_apply`: `j(g)(e x) = e(g x)`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.isFrob_toGal_iff`,
  `TauCeti.GaloisRep.PadicPlaceEmbedding.isWeilPair_toGal_zero_iff`: `j` matches `q`-Frobenius
  elements and inertia (`IsWeilPair ℓ _ 0`).
* `TauCeti.GaloisRep.PadicPlaceEmbedding.isEmbedding_toGal`,
  `TauCeti.GaloisRep.PadicPlaceEmbedding.nhds_one_eq_comap_toGal`: `j` is a topological embedding,
  so the neighbourhoods of `1` in `D_A` are pulled back along `j`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.isOpenEmbedding_toGal`: for a number field, `j` is an
  open embedding.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.cyclotomicCharacter_toGal`: `j` preserves the cyclotomic
  character.
* `TauCeti.GaloisRep.hasJumpsAt_iff`: `HasJumpsAt` is `PadicComplex.HasHodgeTateJumps` at each `g`.
* `TauCeti.GaloisRep.HasJumpsAt.occursIn`: exact jumps imply that every member occurs.
* `TauCeti.GaloisRep.JumpsRelAt.hasJumpsAt_of_nodup_of_card_le`,
  `TauCeti.GaloisRep.JumpsRelAt.hasJumpsAt_of_nodup_of_card_eq_finrank`: if every weight in a list
  of distinct weights occurs, a bound on the total number of jumps by the length of the list makes
  the list the exact multiset of jumps; the rank of the representation supplies such a bound.
* `TauCeti.GaloisRep.hasJumpsAt_trivial`: for a number field, the trivial representation on a
  space of dimension `n` has the jump `0` with multiplicity `n` at every place.

## Provenance

The definitions follow `New.GaloisRep.PadicPlaceEmbedding`, `New.GaloisRep.decompRep`,
`New.GaloisRep.JumpsRelAt`, `New.GaloisRep.HasJumpsAt`, `New.GaloisRep.OccursIn` and
`New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar`
(`grh/src/Lib/GaloisRep/Main/LocalConditions.lean`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the map
`j` is not data but Tau Ceti's `TauCeti.PadicAlgCl.decompositionSubgroupEquiv`, the isomorphism `ι`
is an argument rather than an instance, `ρ` is any representation rather than a matrix-valued
homomorphism, and the jumps are taken at the coefficient embedding `g : ℚ_ℓᵃˡᵍ → ℂ_ℓ` itself rather
than at every ring map agreeing with it.

`TauCeti.GaloisRep.PadicPlaceEmbedding.comap` follows the private
`New.GaloisRep.PadicPlaceEmbedding.comap` of the same file and commit.

`TauCeti.GaloisRep.PadicPlaceEmbedding.isFrob_toGal_iff` and
`TauCeti.GaloisRep.PadicPlaceEmbedding.isWeilPair_toGal_zero_iff` are adapted from
`New.GaloisRep.PadicPlaceEmbedding.isFrob_iff` and
`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

`TauCeti.GaloisRep.JumpsRelAt.hasJumpsAt_of_nodup_of_card_le` and
`TauCeti.GaloisRep.JumpsRelAt.hasJumpsAt_of_nodup_of_card_eq_finrank` are adapted from the closing
argument of `New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding`,
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open PadicAlgCl TauCeti.PadicAlgCl Topology

namespace TauCeti.GaloisRep

variable (ℓ : ℕ) [Fact ℓ.Prime] {Ω : Type*} [Field Ω]

/-- A *local datum* at a place `A` of `Ω`: an embedding `e : Ω →+* ℚ_ℓᵃˡᵍ` under which the
valuation ring of `ℚ_ℓᵃˡᵍ` pulls back to `A`. It exists only if `A` lies above `ℓ`. -/
@[ext]
structure PadicPlaceEmbedding (A : ValuationSubring Ω) where
  /-- The embedding of `Ω` in `ℚ_ℓᵃˡᵍ`. -/
  e : Ω →+* PadicAlgCl ℓ
  /-- The embedding induces the place `A`. -/
  comap_eq : (integerValuationSubring ℓ).comap e = A

/-- **Local data exist above `ℓ`.** Every place `A` of `AlgebraicClosure K` above a finite place
`v` of a number field `K` lying over `ℓ` has a local datum. -/
theorem PadicPlaceEmbedding.nonempty_of_liesOver {K : Type*} [Field K] [NumberField K]
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {A : ValuationSubring (AlgebraicClosure K)}
    (hv : (ℓ : NumberField.RingOfIntegers K) ∈ v.asIdeal) (h : A.LiesOver v) :
    Nonempty (PadicPlaceEmbedding ℓ A) :=
  let ⟨e, he⟩ := ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq ℓ hv h
  ⟨⟨e, he⟩⟩

variable {ℓ} in
/-- A place `A` of `Ω` admitting a local datum `L : PadicPlaceEmbedding ℓ A` has
`A.valuation (ℓ : Ω) < 1`. -/
theorem PadicPlaceEmbedding.valuation_natCast_lt_one {A : ValuationSubring Ω}
    (L : PadicPlaceEmbedding ℓ A) : A.valuation (ℓ : Ω) < 1 := by
  rw [← L.comap_eq]
  exact ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one ℓ L.e

variable {ℓ} in
/-- There is no `ℓ`-adic local datum at a place `A` where `ℓ` is a unit. -/
theorem PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one {A : ValuationSubring Ω}
    (h : A.valuation (ℓ : Ω) = 1) : IsEmpty (PadicPlaceEmbedding ℓ A) :=
  ⟨fun L ↦ L.valuation_natCast_lt_one.ne h⟩

variable {ℓ} (K : Type*) [Field K] [Algebra K Ω] {A : ValuationSubring Ω}

namespace PadicPlaceEmbedding

/-- The complex embedding `ι⁻¹ ∘ g⁻¹ ∘ e|_K` of `K` given by a local datum `L` and an element
`g ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, for a fixed isomorphism `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`. -/
noncomputable def complexEmbedding (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : K →+* ℂ :=
  (ι.symm : PadicAlgCl ℓ →+* ℂ).comp <|
    (g.symm : PadicAlgCl ℓ →+* PadicAlgCl ℓ).comp (L.e.comp (algebraMap K Ω))

/-- The complex embedding of a local datum sends `x` to `ι⁻¹ (g⁻¹ (e x))`. -/
@[simp]
theorem complexEmbedding_apply (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : K) :
    L.complexEmbedding K ι g x = ι.symm (g.symm (L.e (algebraMap K Ω x))) :=
  (rfl)

/-- The local datum `e ∘ f` at the place `f⁻¹(A)`, for a local datum `e` at `A` and a ring
homomorphism `f : Ω' →+* Ω` of fields. -/
noncomputable def comap (L : PadicPlaceEmbedding ℓ A) {Ω' : Type*} [Field Ω'] (f : Ω' →+* Ω) :
    PadicPlaceEmbedding ℓ (A.comap f) where
  e := L.e.comp f
  comap_eq := by rw [← ValuationSubring.comap_comap, L.comap_eq]

@[simp]
theorem comap_e (L : PadicPlaceEmbedding ℓ A) {Ω' : Type*} [Field Ω'] (f : Ω' →+* Ω) :
    (L.comap f).e = L.e.comp f :=
  (rfl)

end PadicPlaceEmbedding

variable {V : Type*} [AddCommMonoid V] [Module (PadicAlgCl ℓ) V]
  (ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V)

/-- The restriction `ρ|_{D_A}` of a representation of `Gal(Ω/K)` to the decomposition group of
the place `A`. -/
noncomputable abbrev decompRep (A : ValuationSubring Ω) :
    Representation (PadicAlgCl ℓ) (A.decompositionSubgroup K) V :=
  ρ.comp (A.decompositionSubgroup K).subtype

variable [Normal K Ω] [IsAlgClosed Ω]

namespace PadicPlaceEmbedding

/-- The map `j : D_A →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` of a local datum `L` at `A`: the decomposition group of
`A` is that of the place induced by `L.e`, which `TauCeti.PadicAlgCl.decompositionSubgroupEquiv`
identifies with the automorphisms of `ℚ_ℓᵃˡᵍ` fixing the image of `K`. -/
noncomputable def toGal (L : PadicPlaceEmbedding ℓ A) :
    A.decompositionSubgroup K →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :=
  (Subgroup.subtype _).comp <| (decompositionSubgroupEquiv K L.e).toMonoidHom.comp
    (MulEquiv.subgroupCongr (congrArg (ValuationSubring.decompositionSubgroup K)
      L.comap_eq.symm)).toMonoidHom

/-- The map `j` of a local datum is `TauCeti.PadicAlgCl.decompositionSubgroupEquiv K L.e`, with
`g ∈ D_A` viewed in the decomposition group of the place induced by `L.e`. Through it the
Frobenius and inertia results on `decompositionSubgroupEquiv` apply to `j`. -/
theorem toGal_apply (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) :
    L.toGal K g = decompositionSubgroupEquiv K L.e ⟨g, by rw [L.comap_eq]; exact g.property⟩ :=
  -- `MulEquiv.subgroupCongr` keeps the underlying automorphism, by construction
  (rfl)

/-- `L.toGal K g` is a `q`-Frobenius element for `𝒪_{ℚ_ℓᵃˡᵍ}` if and only if `g` acts as
`x ↦ x ^ q` on the residue field of `A`. -/
theorem isFrob_toGal_iff (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) (q : ℕ) :
    (integerValuationSubring ℓ).IsFrob (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) q (L.toGal K g) ↔
      ∀ x : A, IsLocalRing.residue A (g • x) = IsLocalRing.residue A x ^ q := by
  obtain ⟨e, rfl⟩ := L
  rw [toGal_apply]
  exact isFrob_decompositionSubgroupEquiv_iff K e g q

/-- `(L.toGal K g, 0)` is a Weil pair if and only if `g` lies in the inertia subgroup of `A`. -/
theorem isWeilPair_toGal_zero_iff (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) :
    IsWeilPair ℓ (L.toGal K g) 0 ↔ g ∈ A.inertiaSubgroup K := by
  obtain ⟨e, rfl⟩ := L
  rw [toGal_apply, isWeilPair_zero_iff]
  exact decompositionSubgroupEquiv_mem_inertiaGroup_iff K e g

/-- The map `j` of a local datum is injective. -/
theorem toGal_injective (L : PadicPlaceEmbedding ℓ A) : Function.Injective (L.toGal K) :=
  fun g h hgh ↦ by
    rw [toGal_apply, toGal_apply, SetLike.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq,
      Subtype.mk.injEq] at hgh
    exact Subtype.ext hgh

/-- The map `j` of a local datum is intertwined with the action on `Ω` by `e`:
`j(g)(e x) = e(g x)`. -/
@[simp]
theorem toGal_apply_apply (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) (x : Ω) :
    L.toGal K g (L.e x) = L.e ((g : Ω ≃ₐ[K] Ω) x) := by
  rw [toGal_apply, decompositionSubgroupEquiv_apply_apply]

/-- The map `j` of a local datum is a topological embedding of `D_A` in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
theorem isEmbedding_toGal (L : PadicPlaceEmbedding ℓ A) : Topology.IsEmbedding (L.toGal K) := by
  obtain ⟨e, rfl⟩ := L
  -- with `A` the place induced by `e`, `j` is `decompositionSubgroupEquiv K e` by `toGal_apply`
  -- and subtype eta
  convert Topology.IsEmbedding.subtypeVal.comp
    (decompositionSubgroupEquiv K e).toHomeomorph.isEmbedding using 1
  exact funext fun g ↦ toGal_apply K _ g

/-- The neighbourhoods of `1` in `D_A` are the preimages under `j` of the neighbourhoods of `1` in
`Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
theorem nhds_one_eq_comap_toGal (L : PadicPlaceEmbedding ℓ A) :
    𝓝 (1 : A.decompositionSubgroup K) = (𝓝 1).comap (L.toGal K) := by
  rw [(L.isEmbedding_toGal K).nhds_eq_comap, map_one]

/-- For a number field `K`, the map `j` of a local datum is an open embedding of `D_A` in
`Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. -/
theorem isOpenEmbedding_toGal [NumberField K] (L : PadicPlaceEmbedding ℓ A) :
    Topology.IsOpenEmbedding (L.toGal K) := by
  obtain ⟨e, rfl⟩ := L
  -- with `A` the place induced by `e`, `j` is `decompositionSubgroupEquiv K e` by `toGal_apply`
  -- and subtype eta
  convert isOpenEmbedding_decompositionSubgroupEquiv K e using 1
  exact funext fun g ↦ toGal_apply K _ g

/-- The map `j` of a local datum preserves the `ℓ`-adic cyclotomic character: that of `j g` on
`ℚ_ℓᵃˡᵍ` equals that of `g` on `Ω`. -/
theorem cyclotomicCharacter_toGal (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) :
    cyclotomicCharacter (PadicAlgCl ℓ) ℓ (L.toGal K g).toRingEquiv =
      cyclotomicCharacter Ω ℓ (g : Ω ≃ₐ[K] Ω).toRingEquiv := by
  refine cyclotomicCharacter_eq_of_injective ℓ L.e.injective
    (fun _ x _ ↦ toGal_apply_apply K L g x) fun _ i ↦ ?_
  -- `ℓ ^ i` is nonzero in `ℚ_ℓᵃˡᵍ`, hence in `Ω`, which is algebraically closed
  have : NeZero ((ℓ ^ i : ℕ) : Ω) := .of_map L.e (neZero := by rw [map_natCast]; infer_instance)
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω _

end PadicPlaceEmbedding

/-- Comparison of the Hodge–Tate jumps of `ρ` at the place `A` with multisets `J σ`, one for each
complex embedding `σ` of `K`. For every local datum `L` at `A`, every `g ∈ Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` and
every `u : ℤ`, the relation `R` holds between the multiplicity of `u` in `J (ι⁻¹ ∘ g⁻¹ ∘ e|_K)` and
the jump of `ρ|_{D_A}` in weight `u` at the coefficient embedding `g : ℚ_ℓᵃˡᵍ → ℂ_ℓ`, read along
`j = L.toGal K`. It holds vacuously when there is no local datum at `A`. -/
def JumpsRelAt (A : ValuationSubring Ω) (ι : ℂ ≃+* PadicAlgCl ℓ) (R : ℕ → ℕ → Prop)
    (J : (K →+* ℂ) → Multiset ℤ) : Prop :=
  ∀ (L : PadicPlaceEmbedding ℓ A) (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (u : ℤ),
    R ((J (L.complexEmbedding K ι g)).count u)
      (PadicComplex.hodgeTateJump (L.toGal K) (decompRep K ρ A)
        ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) u)

/-- `ρ` *has the jumps* `J` at `A`: along every local datum `L` and every `g` in
`Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, the Hodge–Tate jumps of `ρ|_{D_A}` at `g`, with multiplicity, are
`J (ι⁻¹ ∘ g⁻¹ ∘ e|_K)`. -/
abbrev HasJumpsAt (A : ValuationSubring Ω) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (J : (K →+* ℂ) → Multiset ℤ) : Prop :=
  JumpsRelAt K ρ A ι Eq J

/-- Occurrence, as a relation between multiplicities: if `m` is nonzero, so is `n`. With
`TauCeti.GaloisRep.JumpsRelAt`, every member of `J` occurs among the jumps. -/
abbrev OccursIn (m n : ℕ) : Prop := m ≠ 0 → n ≠ 0

variable {K ρ} {ι : ℂ ≃+* PadicAlgCl ℓ} {J : (K →+* ℂ) → Multiset ℤ}

/-- Unfolding of `TauCeti.GaloisRep.JumpsRelAt`: for every local datum `L`, every `g` and every
`u`, `R` relates the multiplicity of `u` in `J (ι⁻¹ ∘ g⁻¹ ∘ e|_K)` to the jump of `ρ|_{D_A}` in
weight `u` at `g`. -/
theorem jumpsRelAt_iff {R : ℕ → ℕ → Prop} :
    JumpsRelAt K ρ A ι R J ↔ ∀ (L : PadicPlaceEmbedding ℓ A)
      (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (u : ℤ),
      R ((J (L.complexEmbedding K ι g)).count u)
        (PadicComplex.hodgeTateJump (L.toGal K) (decompRep K ρ A)
          ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) u) :=
  .rfl

/-- **Exact jumps are Hodge–Tate jumps.** `ρ` has the jumps `J` at `A` exactly when, for every
local datum `L` and every `g`, `J (ι⁻¹ ∘ g⁻¹ ∘ e|_K)` is the multiset of Hodge–Tate jumps of
`ρ|_{D_A}` at the coefficient embedding `g : ℚ_ℓᵃˡᵍ → ℂ_ℓ`. -/
theorem hasJumpsAt_iff :
    HasJumpsAt K ρ A ι J ↔ ∀ (L : PadicPlaceEmbedding ℓ A)
      (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ),
      PadicComplex.HasHodgeTateJumps (L.toGal K) (decompRep K ρ A)
        ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) (J (L.complexEmbedding K ι g)) := by
  simp only [HasJumpsAt, jumpsRelAt_iff, PadicComplex.hasHodgeTateJumps_iff, eq_comm]

/-- A comparison of jumps by `R` gives one by any weaker relation `R'`. -/
theorem JumpsRelAt.mono {R R' : ℕ → ℕ → Prop} (h : JumpsRelAt K ρ A ι R J)
    (hR : ∀ m n, R m n → R' m n) : JumpsRelAt K ρ A ι R' J :=
  jumpsRelAt_iff.2 fun L g u ↦ hR _ _ (jumpsRelAt_iff.1 h L g u)

/-- If the jumps of `ρ` at `A` are exactly `J`, then every member of `J` occurs among them. -/
theorem HasJumpsAt.occursIn (h : HasJumpsAt K ρ A ι J) : JumpsRelAt K ρ A ι OccursIn J :=
  h.mono fun _ _ hmn hm ↦ hmn ▸ hm

/-- If every listed jump occurs, the lists have no repeated entries, and the total number of
actual jumps is bounded by the size of the corresponding list, then the jumps agree exactly. -/
theorem JumpsRelAt.hasJumpsAt_of_nodup_of_card_le
    (h : JumpsRelAt K ρ A ι OccursIn J) (hn : ∀ σ, (J σ).Nodup)
    (hcard : ∀ (L : PadicPlaceEmbedding ℓ A) (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ),
      ∃ M : Multiset ℤ, M.card ≤ (J (L.complexEmbedding K ι g)).card ∧
        PadicComplex.HasHodgeTateJumps (L.toGal K) (decompRep K ρ A)
          ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) M) :
    HasJumpsAt K ρ A ι J := by
  refine hasJumpsAt_iff.2 fun L g ↦ ?_
  obtain ⟨M, hMcard, hM⟩ := hcard L g
  have hle : J (L.complexEmbedding K ι g) ≤ M := by
    apply (Multiset.le_iff_subset (hn _)).2
    intro z hz
    have hz' := jumpsRelAt_iff.1 h L g z (Multiset.count_ne_zero.mpr hz)
    rw [(PadicComplex.hasHodgeTateJumps_iff _ _ _ _).1 hM z] at hz'
    exact Multiset.count_ne_zero.mp hz'
  rw [Multiset.eq_of_le_of_card_le hle hMcard]
  exact hM

/-- A list of distinct weights of length the rank of the representation is the full list of
jumps if every weight in it occurs. -/
theorem JumpsRelAt.hasJumpsAt_of_nodup_of_card_eq_finrank [NumberField K]
    [Module.Finite (PadicAlgCl ℓ) V] (h : JumpsRelAt K ρ A ι OccursIn J)
    (hn : ∀ σ, (J σ).Nodup) (hc : ∀ σ, (J σ).card = Module.finrank (PadicAlgCl ℓ) V) :
    HasJumpsAt K ρ A ι J := by
  -- a module over a field is an additive group, hence free (`Module.Free.of_divisionRing`)
  let := Module.addCommMonoidToAddCommGroup (PadicAlgCl ℓ) (M := V)
  refine h.hasJumpsAt_of_nodup_of_card_le hn fun L g ↦ ?_
  let γ := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ)
  let b := Module.finBasis (PadicAlgCl ℓ) V
  let bγ := Module.Basis.ofEquivFun (b.semilinearMapEquivFun ℂ_[ℓ] γ)
  let _ : Module.Finite ℂ_[ℓ] (V →ₛₗ[γ] ℂ_[ℓ]) := Module.Finite.of_basis bγ
  have hj : Set.range (L.toGal K) ∈ 𝓝 1 :=
    (L.isOpenEmbedding_toGal K).isOpen_range.mem_nhds ⟨1, map_one _⟩
  obtain ⟨M, hM⟩ := PadicComplex.exists_hasHodgeTateJumps (ρ := decompRep K ρ A) (γ := γ) hj
  refine ⟨M, ?_, hM⟩
  have hsum := PadicComplex.sum_hodgeTateJump_le_finrank (ρ := decompRep K ρ A) (γ := γ) hj
    M.toFinset
  simp_rw [(PadicComplex.hasHodgeTateJumps_iff _ _ _ _).1 hM] at hsum
  rw [Multiset.toFinset_sum_count_eq, Module.finrank_eq_card_basis bγ, Fintype.card_fin] at hsum
  rwa [hc]

/-- With no local datum at `A`, for instance when `A` does not lie above `ℓ`, every comparison of
jumps holds. -/
theorem jumpsRelAt_of_isEmpty [IsEmpty (PadicPlaceEmbedding ℓ A)] {R : ℕ → ℕ → Prop} :
    JumpsRelAt K ρ A ι R J :=
  jumpsRelAt_iff.2 fun L ↦ isEmptyElim L

/-- **The trivial representation has the jump `0`.** For a number field `K`, the trivial
representation of `Gal(Ω/K)` on a finite-dimensional space `V` over `ℚ_ℓᵃˡᵍ` has, at every place
`A`, the jumps `J σ = {0, …, 0}`, with `0` of multiplicity the dimension of `V`, for every `σ`. -/
theorem hasJumpsAt_trivial [NumberField K] [Module.Finite (PadicAlgCl ℓ) V] :
    HasJumpsAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A ι
      fun _ ↦ Multiset.replicate (Module.finrank (PadicAlgCl ℓ) V) 0 :=
  -- a module over a field is an additive group, hence free (`Module.Free.of_divisionRing`)
  letI := Module.addCommMonoidToAddCommGroup (PadicAlgCl ℓ) (M := V)
  hasJumpsAt_iff.2 fun L g ↦ PadicComplex.hasHodgeTateJumps_trivial
    ((L.isOpenEmbedding_toGal K).isOpen_range.mem_nhds ⟨1, map_one _⟩)
    fun r ↦ (PadicComplex.mem_range_coe_iff_eventually_smul_eq.1 ⟨g r, rfl⟩).comap _

end TauCeti.GaloisRep
