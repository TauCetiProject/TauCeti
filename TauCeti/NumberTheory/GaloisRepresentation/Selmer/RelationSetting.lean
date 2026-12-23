/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Group
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Relation settings and relations

Let `K` be a number field, `Ω` a field extension of `K`, meant to be an algebraic closure, and
`G = Gal(Ω/K)` with its Krull topology, acting on a topological abelian group `M`. A
complex conjugation is a `c ∈ G` with `ι ∘ c = conj ∘ ι` for some embedding `ι : Ω →+* ℂ`. A
**relation setting** (`TauCeti.GaloisRep.RelationSetting`) for `M` and an integer `m` consists of:
an open normal subgroup `U` of `G` fixing `M` and the `m`-th roots of unity and containing no
complex conjugation; a primitive `m`-th root of unity `ζ`; a finite set `S` of finite places
outside which `M` is unramified; and, at each `v ∈ S`, a place `A_v` of `Ω` above `v` and a group
`L_v` of allowed functions on the decomposition group of `A_v`, containing the coboundaries. Here
`m` kills `M` and the complex conjugations fix `M`. If `Ω` has a real embedding, the identity is a
complex conjugation and there is no relation setting.

Its Selmer cocycles `Z(P)`, for a set `P` of finite places, are Tau Ceti's
`TauCeti.GaloisRep.selmerCocycles` for the places `A_v` and the groups `L_v`; they contain the
coboundaries (`TauCeti.GaloisRep.RelationSetting.B1_le_selmerCocycles`) and grow with `P`
(`TauCeti.GaloisRep.selmerCocycles_mono`).

A **split prime** (`TauCeti.GaloisRep.SplitPrime`) for `U`, `m` and an element `ζ : Ω` is a
finite place `w` with an arithmetic Frobenius `φ ∈ U` and an element `γ` of inertia at a place of
`Ω` above `w` with `γ y = ζ y` for an `m`-th root `y` of a uniformiser at `w`. By convention `γ` is
called the tame generator; the structure asks neither that it generate tame inertia nor that `w`
not divide `m`, and `ζ` is primitive only when it is the root of a relation setting.

A **relation off a finite set `T`** (`TauCeti.GaloisRep.RelationSetting.IsRelation`) is a locally
constant function `y` from `G` to the characters of `M`, supported on `U`, additive on `U`,
twisted by the cyclotomic character modulo `m` under conjugation (`y (g u g⁻¹) = k • y u ∘ g⁻¹`
when `g ζ = ζ ^ k`), unramified outside `T`, and such that `∑ j, y (φ j) (z (γ j)) = 0` for every
finite family of split primes at distinct places outside `T` and every `z ∈ Z(P)`, `P` the places
of the family. The relations off `T` form a subgroup
(`TauCeti.GaloisRep.RelationSetting.relations`), monotone in `T`.

Relations have the properties of the restrictions to `U` of the cocycles of the dual Selmer group,
with values in `Hom(M, μ_m)`, read as characters of `M` through `ζ`: the vanishing sum is the
reciprocity law at split primes. They stand in for the dual Selmer group when bounding Selmer
groups from below, as in the method of Greenberg–Wiles.

## Main definitions

* `TauCeti.GaloisRep.SplitPrime`: a split prime.
* `TauCeti.GaloisRep.RelationSetting`: a relation setting.
* `TauCeti.GaloisRep.RelationSetting.IsRelation`, `TauCeti.GaloisRep.RelationSetting.relations`:
  the relations off `T`.

## Main results

* `TauCeti.GaloisRep.RelationSetting.B1_le_selmerCocycles`: `Z(P)` contains the coboundaries.
* `TauCeti.GaloisRep.RelationSetting.IsRelation.sum_eq_zero`: the reciprocity law, for families
  indexed by any finite type.
* `TauCeti.GaloisRep.RelationSetting.relations_mono`: the relations off `T` are relations off
  every larger set.
* `TauCeti.GaloisRep.RelationSetting.IsRelation.map_one`,
  `TauCeti.GaloisRep.RelationSetting.IsRelation.map_inv`,
  `TauCeti.GaloisRep.RelationSetting.IsRelation.eq_zero_of_isConj`: a relation is a homomorphism
  on `U` and vanishes at the complex conjugations.

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/Lib/ClassField/GreenbergWiles/Relations.lean` (`New.SplitPrime`, `New.RelationSetting`,
`New.RelationSetting.IsRelation`, `New.RelationSetting.relations`). There `Ω` is the algebraic
closure of `ℚ` and the tame generators use a fixed root of unity of it; here `Ω` is any extension
of `K`, the places of `Ω` above `v` are `ValuationSubring.LiesOver`, Frobenius elements are
`ValuationSubring.IsFrob`, the cocycles are Tau Ceti's Selmer cocycles, and the cyclotomic
character enters through the root `ζ`, which is part of the setting. Unlike
`ValuationSubring.IsTameGeneratorAt`, the tame generator of a split prime is normalised by the
fixed root `ζ`, as the reciprocity sums require, and only the exponent `m` is tested, not every
`n` prime to the residue characteristic.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

/-- A **split prime** for an open normal subgroup `U` of `Gal(Ω/K)`, the integer `m` and an
element `ζ : Ω` (primitive when it is `RelationSetting.root`): a finite place `v` of `K`, a place
`A` of `Ω` above it, an arithmetic Frobenius `φ ∈ U` at `A`, and an element `γ` of inertia at `A`
that multiplies an `m`-th root of a uniformiser at `v` by `ζ`, called the tame generator by
convention (that it generates tame inertia, or that `v ∤ m`, is not assumed). -/
structure SplitPrime (m : ℕ) (ζ : Ω) (U : OpenNormalSubgroup Gal(Ω/K)) where
  /-- The finite place of `K`. -/
  prime : HeightOneSpectrum (𝓞 K)
  /-- The place of `Ω` above it. -/
  place : ValuationSubring Ω
  /-- The place lies above the prime. -/
  liesOver : place.LiesOver prime
  /-- The Frobenius element. -/
  frob : Gal(Ω/K)
  /-- `frob` is an arithmetic Frobenius at the place. -/
  isFrob : place.IsFrob Gal(Ω/K) (Nat.card (𝓞 K ⧸ prime.asIdeal)) frob
  /-- `frob` lies in `U`. -/
  frob_mem : frob ∈ U
  /-- The tame generator: an element of inertia normalised by `ζ`. -/
  tameGenerator : Gal(Ω/K)
  /-- `tameGenerator` lies in the inertia group of the place. -/
  tameGenerator_mem_inertia : tameGenerator ∈ (place.inertiaSubgroup K).map
    (place.decompositionSubgroup K).subtype
  /-- `tameGenerator` multiplies an `m`-th root of a uniformiser at `prime` by `ζ`. -/
  exists_root : ∃ π : K, prime.valuation K π = WithZero.exp (-1) ∧
    ∃ y : Ω, y ^ m = algebraMap K Ω π ∧ tameGenerator y = ζ * y

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction Gal(Ω/K) M]

/-- A **relation setting** for the `Gal(Ω/K)`-module `M` and the integer `m`: `m` kills `M`; an
open normal subgroup `U` fixes `M` and the `m`-th roots of unity and contains no complex
conjugation; the complex conjugations fix `M`; a primitive `m`-th root of unity `ζ` normalises the
tame generators; `M` is unramified outside a finite set `S` of finite places; and at each `v ∈ S`,
at a chosen place `A_v` of `Ω` above `v`, a group of functions on the decomposition group of `A_v`
containing the coboundaries gives the local condition. -/
structure RelationSetting (m : ℕ) where
  /-- `m` kills `M`. -/
  nsmul_eq_zero (a : M) : m • a = 0
  /-- The open normal subgroup `U`. -/
  subgroup : OpenNormalSubgroup Gal(Ω/K)
  /-- `U` fixes `M`. -/
  smul_eq_of_mem : ∀ g ∈ subgroup, ∀ a : M, g • a = a
  /-- `U` fixes the `m`-th roots of unity. -/
  apply_eq_of_pow_eq_one : ∀ g ∈ subgroup, ∀ x : Ω, x ^ m = 1 → g x = x
  /-- `U` contains no complex conjugation. -/
  notMem_of_isConj {c : Gal(Ω/K)} (ι : Ω →+* ℂ) : ComplexEmbedding.IsConj ι c → c ∉ subgroup
  /-- The complex conjugations fix `M`. -/
  smul_eq_of_isConj {c : Gal(Ω/K)} (ι : Ω →+* ℂ) : ComplexEmbedding.IsConj ι c →
    ∀ a : M, c • a = a
  /-- The primitive `m`-th root of unity that normalises the tame generators. -/
  root : Ω
  /-- `root` is a primitive `m`-th root of unity. -/
  isPrimitiveRoot_root : IsPrimitiveRoot root m
  /-- The finite set `S` of places with local conditions. -/
  localPrimes : Finset (HeightOneSpectrum (𝓞 K))
  /-- `M` is unramified outside `S`. -/
  smul_eq_of_mem_inertiaSubgroup : ∀ v ∉ localPrimes, ∀ B : ValuationSubring Ω, B.LiesOver v →
    ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K → ∀ a : M, (σ : Gal(Ω/K)) • a = a
  /-- The chosen place of `Ω` above each place of `S`. -/
  place (v : (localPrimes : Set (HeightOneSpectrum (𝓞 K)))) :
    {B : ValuationSubring Ω // B.LiesOver v.val}
  /-- The local condition at `v ∈ S`: the allowed functions on the decomposition group. -/
  allowed (v : (localPrimes : Set (HeightOneSpectrum (𝓞 K)))) :
    AddSubgroup ((place v).val.decompositionSubgroup K → M)
  /-- The local coboundaries are allowed. -/
  B1_le_allowed (v : (localPrimes : Set (HeightOneSpectrum (𝓞 K)))) : B1 _ M ≤ allowed v

variable {M}

namespace RelationSetting

variable {m : ℕ} (D : RelationSetting (K := K) (Ω := Ω) M m)

omit [NumberField K] in
/-- **Coboundaries are Selmer cocycles**: `B¹ ≤ Z(P)` for every `P`. They are continuous as the open
subgroup `U` fixes `M`, whether or not the action of `Gal(Ω/K)` on `M` is continuous. -/
theorem B1_le_selmerCocycles (P : Set (HeightOneSpectrum (𝓞 K))) :
    B1 _ M ≤ selmerCocycles M D.place D.allowed P := by
  intro b hb
  obtain ⟨a, ha⟩ := mem_B1_iff.1 hb
  -- `b` is constant on the cosets of the open subgroup `U`
  have hcont : Continuous b := by
    refine ((IsLocallyConstant.iff_eventually_eq b).2 fun g ↦ ?_).continuous
    have hU : ∀ᶠ h in nhds g, g⁻¹ * h ∈ D.subgroup :=
      (continuous_const_mul g⁻¹).continuousAt.eventually_mem
        (D.subgroup.isOpen.mem_nhds (by simp [one_mem]))
    filter_upwards [hU] with h hh
    rw [← ha, ← ha, ← mul_inv_cancel_left g h, mul_smul, D.smul_eq_of_mem _ hh]
  refine mem_selmerCocycles_iff.2 ⟨mem_Z1_iff.2 ⟨hcont, fun g h ↦ ?_⟩,
    fun v ↦ D.B1_le_allowed v (mem_B1_iff.2 ⟨a, fun g ↦ ha g⟩),
    fun v hv _ B hB σ hσ ↦ ?_, fun c ⟨ι, hι⟩ ↦ ?_⟩
  · simp only [← ha, mul_smul, smul_sub]
    abel
  · rw [← ha, D.smul_eq_of_mem_inertiaSubgroup v hv B hB σ hσ a, sub_self]
  · rw [← ha, D.smul_eq_of_isConj ι hι a, sub_self]

/-- A **relation off a finite set `T`**: a locally constant function `y` on `Gal(Ω/K)` with values
in the character group of `M`, zero outside `U`, a homomorphism on `U` with
`y (g u g⁻¹) a = k • y u (g⁻¹ • a)` whenever `g ζ = ζ ^ k`, zero on the inertia above the places
outside `T`, and such that `∑_j y(φ_j)(z(γ_j)) = 0` for every family of split primes at distinct
places outside `T` and every `z ∈ Z(P)`, `P` the places of the family. -/
structure IsRelation (T : Finset (HeightOneSpectrum (𝓞 K)))
    (y : Gal(Ω/K) → CharacterModule M) : Prop where
  /-- `y` is locally constant. -/
  isLocallyConstant : IsLocallyConstant y
  /-- `y` vanishes outside `U`. -/
  eq_zero_of_notMem : ∀ g ∉ D.subgroup, y g = (0 : CharacterModule M)
  /-- `y` is a homomorphism on `U`. -/
  map_mul : ∀ a ∈ D.subgroup, ∀ b ∈ D.subgroup, y (a * b) = y a + y b
  /-- `y (g u g⁻¹) a = k • y u (g⁻¹ • a)` when `g ζ = ζ ^ k`. -/
  map_conj (g : Gal(Ω/K)) (k : ℕ) : g D.root = D.root ^ k → ∀ u ∈ D.subgroup, ∀ a : M,
    y (g * u * g⁻¹) a = k • y u (g⁻¹ • a)
  /-- `y` vanishes on the inertia above the places outside `T`. -/
  eq_zero_of_mem_inertiaAbove :
    ∀ g ∈ inertiaAbove K Ω (↑T)ᶜ, y g = (0 : CharacterModule M)
  /-- Reciprocity at every finite family of split primes at distinct places outside `T`, indexed
  by `Fin n`; `IsRelation.sum_eq_zero` allows any finite index type. -/
  sum_eq_zero_fin {n : ℕ} (p : Fin n → SplitPrime m D.root D.subgroup) :
    Function.Injective (fun j ↦ (p j).prime) → (∀ j, (p j).prime ∉ T) →
    ∀ z ∈ selmerCocycles M D.place D.allowed (Set.range fun j ↦ (p j).prime),
      ∑ j, y (p j).frob (z (p j).tameGenerator) = 0

/-- The group of the relations off `T`. -/
def relations (T : Finset (HeightOneSpectrum (𝓞 K))) :
    AddSubgroup (Gal(Ω/K) → CharacterModule M) where
  carrier := {y | D.IsRelation T y}
  zero_mem' :=
    { isLocallyConstant := .const 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      map_mul := fun _ _ _ _ ↦ (add_zero _).symm
      map_conj := fun _ _ _ _ _ _ ↦ (nsmul_zero _).symm
      eq_zero_of_mem_inertiaAbove := fun _ _ ↦ rfl
      sum_eq_zero_fin := fun _ _ _ _ _ ↦ Finset.sum_const_zero }
  add_mem' {y y'} hy hy' :=
    { isLocallyConstant := hy.isLocallyConstant.add hy'.isLocallyConstant
      eq_zero_of_notMem := fun g hg ↦ by
        simp [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by
        simp [hy.map_mul a ha b hb, hy'.map_mul a ha b hb, add_add_add_comm]
      map_conj := fun g k hk u hu a ↦ by
        -- characters are added pointwise
        change y (g * u * g⁻¹) a + y' (g * u * g⁻¹) a = k • (y u (g⁻¹ • a) + y' u (g⁻¹ • a))
        rw [hy.map_conj g k hk u hu, hy'.map_conj g k hk u hu, nsmul_add]
      eq_zero_of_mem_inertiaAbove := fun g hg ↦ by
        simp [hy.eq_zero_of_mem_inertiaAbove g hg, hy'.eq_zero_of_mem_inertiaAbove g hg]
      sum_eq_zero_fin := fun p hp hT z hz ↦ by
        -- characters are added pointwise
        change ∑ j, (y (p j).frob (z (p j).tameGenerator) + y' (p j).frob (z (p j).tameGenerator)) =
          0
        rw [Finset.sum_add_distrib, hy.sum_eq_zero_fin p hp hT z hz,
          hy'.sum_eq_zero_fin p hp hT z hz, add_zero] }
  neg_mem' {y} hy :=
    { isLocallyConstant := hy.isLocallyConstant.neg
      eq_zero_of_notMem := fun g hg ↦ by simp [hy.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by simp [hy.map_mul a ha b hb, add_comm]
      map_conj := fun g k hk u hu a ↦ by
        -- characters are negated pointwise
        change -y (g * u * g⁻¹) a = k • -y u (g⁻¹ • a)
        rw [hy.map_conj g k hk u hu, smul_neg]
      eq_zero_of_mem_inertiaAbove := fun g hg ↦ by simp [hy.eq_zero_of_mem_inertiaAbove g hg]
      sum_eq_zero_fin := fun p hp hT z hz ↦ by
        -- characters are negated pointwise
        change ∑ j, -y (p j).frob (z (p j).tameGenerator) = 0
        rw [Finset.sum_neg_distrib, hy.sum_eq_zero_fin p hp hT z hz, neg_zero] }

variable {D} {T : Finset (HeightOneSpectrum (𝓞 K))} {y : Gal(Ω/K) → CharacterModule M}

@[simp]
theorem mem_relations : y ∈ D.relations T ↔ D.IsRelation T y :=
  Iff.rfl

/-- A relation off `T` is a relation off every larger set. -/
theorem relations_mono {T' : Finset (HeightOneSpectrum (𝓞 K))} (h : T ⊆ T') :
    D.relations T ≤ D.relations T' := fun _ hy ↦
  { isLocallyConstant := hy.isLocallyConstant
    eq_zero_of_notMem := hy.eq_zero_of_notMem
    map_mul := hy.map_mul
    map_conj := hy.map_conj
    eq_zero_of_mem_inertiaAbove := fun g hg ↦ hy.eq_zero_of_mem_inertiaAbove g
      (inertiaAbove_mono (Set.compl_subset_compl.2 (Finset.coe_subset.2 h)) hg)
    sum_eq_zero_fin := fun p hp hT z hz ↦ hy.sum_eq_zero_fin p hp (fun j hj ↦ hT j (h hj)) z hz }

namespace IsRelation

variable (hy : D.IsRelation T y)
include hy

/-- A relation vanishes at `1`. -/
theorem map_one : y 1 = 0 := by
  have h := hy.map_mul 1 (one_mem _) 1 (one_mem _)
  rwa [one_mul, left_eq_add] at h

/-- A relation takes inverses to negatives: on `U` as it is a homomorphism there, and outside `U`
as it vanishes there. -/
theorem map_inv (u : Gal(Ω/K)) : y u⁻¹ = -y u := by
  by_cases hu : u ∈ D.subgroup
  · have h := hy.map_mul u hu u⁻¹ (inv_mem hu)
    rw [mul_inv_cancel, hy.map_one] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  · have hu' : u⁻¹ ∉ D.subgroup := fun h ↦ hu (by simpa using inv_mem h)
    rw [hy.eq_zero_of_notMem u hu, hy.eq_zero_of_notMem u⁻¹ hu', neg_zero]

/-- **The reciprocity law** at a finite family of split primes at distinct places outside `T`,
indexed by any finite type: `∑ j, y(φ_j)(z(γ_j)) = 0` for every `z ∈ Z(P)`, `P` the places of the
family. -/
theorem sum_eq_zero {J : Type*} [Fintype J] (p : J → SplitPrime m D.root D.subgroup)
    (hp : Function.Injective fun j ↦ (p j).prime) (hT : ∀ j, (p j).prime ∉ T)
    (z : Gal(Ω/K) → M)
    (hz : z ∈ selmerCocycles M D.place D.allowed (Set.range fun j ↦ (p j).prime)) :
    ∑ j, y (p j).frob (z (p j).tameGenerator) = 0 := by
  -- reindex along `J ≃ Fin n`
  let e := Fintype.equivFin J
  have hrange : (Set.range fun i ↦ (p (e.symm i)).prime) = Set.range fun j ↦ (p j).prime :=
    e.symm.surjective.range_comp fun j ↦ (p j).prime
  have h := hy.sum_eq_zero_fin (p ∘ e.symm) (hp.comp e.symm.injective) (fun i ↦ hT _) z
    (hrange ▸ hz)
  rwa [← e.symm.sum_comp]

/-- A relation vanishes at the complex conjugations. -/
theorem eq_zero_of_isConj {ι : Ω →+* ℂ} {c : Gal(Ω/K)} (hc : ComplexEmbedding.IsConj ι c) :
    y c = 0 :=
  hy.eq_zero_of_notMem c (D.notMem_of_isConj ι hc)

end IsRelation

end RelationSetting

end TauCeti.GaloisRep
