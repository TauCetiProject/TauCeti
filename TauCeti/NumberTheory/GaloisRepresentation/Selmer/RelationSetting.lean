/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator

/-!
# Relation settings and relations

Let `K` be a number field, `K^alg = AlgebraicClosure K` and `G_K = Gal(K^alg/K)`. A **relation
setting** (`TauCeti.GaloisRep.RelationSetting`) for a representation `ρ` of `G_K` on an
`R`-module `M` and an integer `m` consists of: an open normal subgroup `U` of `G_K` fixing `M` and
the `m`-th roots of unity and containing no complex conjugation; a primitive `m`-th root of unity
`ζ`; a finite set `S` of finite places outside which `M` is unramified; and, at each `v ∈ S`, a
module of allowed functions on the decomposition group at a chosen place of `K^alg` above `v`,
containing the local coboundaries. Here `m` kills `M` and the complex conjugations fix `M`.

For a set `P` of finite places, `Z(P)` (`TauCeti.GaloisRep.RelationSetting.cocycles`) is the
module of the locally constant cocycles that are allowed at the places of `S`, vanish at the
complex conjugations and are unramified outside `S ∪ P`.

A **split prime** (`TauCeti.GaloisRep.SplitPrime`) for `U`, `m` and `ζ` is a finite place `w`
with an arithmetic Frobenius `φ ∈ U` and a tame generator `γ` of inertia at a place of `K^alg`
above `w`, normalised by `γ y = ζ y` for an `m`-th root `y` of a uniformiser at `w`.

A **relation off a finite set `T`** (`TauCeti.GaloisRep.RelationSetting.IsRelation`) is a locally
constant function `y` from `G_K` to the characters of `M`, supported on `U`, additive on `U`,
twisted by the cyclotomic character modulo `m` under conjugation, unramified outside `T`, and such
that `∑ j, y (φ j) (z (γ j)) = 0` for every finite family of split primes at distinct places
outside `T` and every cocycle `z` of `Z(P)`, `P` the places of the family. The relations off `T`
form a submodule (`TauCeti.GaloisRep.RelationSetting.relations`), monotone in `T`.

## Main definitions

* `TauCeti.GaloisRep.SplitPrime`: a split prime.
* `TauCeti.GaloisRep.RelationSetting`: a relation setting.
* `TauCeti.GaloisRep.RelationSetting.cocycles`: the module `Z(P)`.
* `TauCeti.GaloisRep.RelationSetting.IsRelation`, `TauCeti.GaloisRep.RelationSetting.relations`:
  the relations off `T`.

## Main results

* `TauCeti.GaloisRep.RelationSetting.cocycles_mono`: `Z(P)` is monotone in `P`.
* `TauCeti.GaloisRep.RelationSetting.coboundary_mem_cocycles`: `Z(P)` contains the coboundaries.
* `TauCeti.GaloisRep.RelationSetting.relations_mono`: the relations off `T` are relations off
  every larger set.
* `TauCeti.GaloisRep.RelationSetting.IsRelation.map_one`,
  `TauCeti.GaloisRep.RelationSetting.IsRelation.map_inv`,
  `TauCeti.GaloisRep.RelationSetting.IsRelation.eq_zero_of_isSomeComplexConjugation`: a relation
  is a homomorphism on `U` and vanishes at the complex conjugations.

## Provenance

Adapted from the folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache
2.0, descended from https://github.com/lsernau/grh-lean), file
`src/Lib/ClassField/GreenbergWiles/Relations.lean` (`New.SplitPrime`, `New.RelationSetting`,
`New.RelationSetting.cocycles`, `New.RelationSetting.IsRelation`,
`New.RelationSetting.relations`). The places are height-one primes of `𝓞 K` and the places of
`K^alg` above them are valuation subrings (`ValuationSubring.IsCenteredAt`); unramifiedness is
stated with `TauCeti.GaloisRep.inertiaAbove`, and `Z(P)` is a `TauCeti.cocycleSelmerModule` cut
down by the local conditions. Unlike `ValuationSubring.IsTameGeneratorAt`, the tame generator of a
split prime is normalised by the fixed root `ζ`, as the reciprocity sums require.
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] [NumberField K]

/-- `c ∈ G_K` is a complex conjugation at some infinite place of `K`. -/
def IsSomeComplexConjugation (c : Gal(AlgebraicClosure K/K)) : Prop :=
  ∃ v : InfinitePlace K, IsComplexConjugation v c

/-- A **split prime** for an open normal subgroup `U` of `G_K`, the integer `m` and the primitive
`m`-th root of unity `ζ`: a finite place `v` of `K`, a place `A` of `K^alg` above it, an arithmetic
Frobenius `φ ∈ U` at `A`, and a tame generator `γ` of inertia at `A` that multiplies an `m`-th
root of a uniformiser at `v` by `ζ`. -/
structure SplitPrime (m : ℕ) (ζ : AlgebraicClosure K)
    (U : OpenNormalSubgroup Gal(AlgebraicClosure K/K)) where
  /-- The finite place of `K`. -/
  prime : HeightOneSpectrum (𝓞 K)
  /-- The place of `K^alg` above it. -/
  place : ValuationSubring (AlgebraicClosure K)
  /-- The place lies above the prime. -/
  isCenteredAt : place.IsCenteredAt prime.asIdeal
  /-- The Frobenius element. -/
  frob : Gal(AlgebraicClosure K/K)
  /-- `frob` lies in the decomposition group of the place. -/
  frob_mem_decompositionSubgroup : frob ∈ place.decompositionSubgroup K
  /-- `frob` acts on the residue field of the place as `x ↦ x ^ q`, `q` the norm of `prime`. -/
  valuation_apply_sub_pow_lt_one (x : AlgebraicClosure K) : place.valuation x ≤ 1 →
    place.valuation (frob x - x ^ Nat.card (𝓞 K ⧸ prime.asIdeal)) < 1
  /-- `frob` lies in `U`. -/
  frob_mem : frob ∈ U
  /-- The tame generator. -/
  tameGenerator : Gal(AlgebraicClosure K/K)
  /-- `tameGenerator` lies in the inertia group of the place. -/
  tameGenerator_mem_inertia : tameGenerator ∈ (place.inertiaSubgroup K).map
    (place.decompositionSubgroup K).subtype
  /-- `tameGenerator` multiplies an `m`-th root of a uniformiser at `prime` by `ζ`. -/
  exists_root : ∃ π : K, prime.valuation K π = WithZero.exp (-1) ∧
    ∃ y : AlgebraicClosure K, y ^ m = algebraMap K (AlgebraicClosure K) π ∧ tameGenerator y = ζ * y

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A **relation setting** for the representation `ρ` of `G_K` on `M` and the integer `m`:
`m` kills `M`; an open normal subgroup `U` fixes `M` and the `m`-th roots of unity and contains no
complex conjugation; the complex conjugations fix `M`; a primitive `m`-th root of unity `ζ`
normalises the tame generators; `M` is unramified outside a finite set `S` of finite places; and
at each `v ∈ S`, at a chosen place `A_v` of `K^alg` above `v`, a module of functions on the
decomposition group of `A_v` containing the coboundaries gives the local condition. -/
structure RelationSetting (ρ : Representation R (Gal(AlgebraicClosure K/K)) M) (m : ℕ) where
  /-- `m` kills `M`. -/
  nsmul_eq_zero (a : M) : m • a = 0
  /-- The open normal subgroup `U`. -/
  subgroup : OpenNormalSubgroup (Gal(AlgebraicClosure K/K))
  /-- `U` fixes `M`. -/
  apply_eq_of_mem : ∀ g ∈ subgroup, ∀ a : M, ρ g a = a
  /-- `U` fixes the `m`-th roots of unity. -/
  apply_eq_of_pow_eq_one : ∀ g ∈ subgroup, ∀ x : AlgebraicClosure K, x ^ m = 1 → g x = x
  /-- `U` contains no complex conjugation. -/
  notMem_of_isSomeComplexConjugation {c : Gal(AlgebraicClosure K/K)} :
    IsSomeComplexConjugation c → c ∉ subgroup
  /-- The complex conjugations fix `M`. -/
  apply_eq_of_isSomeComplexConjugation {c : Gal(AlgebraicClosure K/K)} :
    IsSomeComplexConjugation c → ∀ a : M, ρ c a = a
  /-- The primitive `m`-th root of unity that normalises the tame generators. -/
  root : AlgebraicClosure K
  /-- `root` is a primitive `m`-th root of unity. -/
  isPrimitiveRoot_root : IsPrimitiveRoot root m
  /-- The finite set `S` of places with local conditions. -/
  localPrimes : Finset (HeightOneSpectrum (𝓞 K))
  /-- `M` is unramified outside `S`. -/
  apply_eq_of_mem_inertiaAbove :
    ∀ g ∈ inertiaAbove K (AlgebraicClosure K) (↑localPrimes)ᶜ, ∀ a : M, ρ g a = a
  /-- The chosen place of `K^alg` above each finite place. -/
  place : HeightOneSpectrum (𝓞 K) → ValuationSubring (AlgebraicClosure K)
  /-- The chosen place lies above the place. -/
  isCenteredAt (v : HeightOneSpectrum (𝓞 K)) : (place v).IsCenteredAt v.asIdeal
  /-- The local condition at `v`: the allowed functions on the decomposition group. -/
  allowed (v : HeightOneSpectrum (𝓞 K)) : Submodule R ((place v).decompositionSubgroup K → M)
  /-- The local coboundaries are allowed at the places of `S`. -/
  coboundary_mem : ∀ v ∈ localPrimes, ∀ a : M,
    (fun g : (place v).decompositionSubgroup K ↦
      ρ (((place v).decompositionSubgroup K).subtype g) a - a) ∈ allowed v

namespace RelationSetting

variable {ρ : Representation R Gal(AlgebraicClosure K/K) M} {m : ℕ} (D : RelationSetting ρ m)

/-- The module `Z(P)` of the locally constant cocycles that satisfy the local conditions at the
places of `S`, vanish at the complex conjugations and are unramified outside `S ∪ P`. -/
def cocycles (P : Set (HeightOneSpectrum (𝓞 K))) : Submodule R (Gal(AlgebraicClosure K/K) → M) :=
  cocycleSelmerModule (A := Module.End R M) R M (fun g : Gal(AlgebraicClosure K/K) ↦ ρ g)
      (inertiaAbove K (AlgebraicClosure K) (↑D.localPrimes ∪ P)ᶜ ∪
        {c | IsSomeComplexConjugation c}) ∅ ⊓
    ⨅ v ∈ D.localPrimes, (D.allowed v).comap
      (LinearMap.funLeft R M ((D.place v).decompositionSubgroup K).subtype)

omit [NumberField K] in
/-- Allowing ramification at more places enlarges `Z(P)`. -/
theorem cocycles_mono : Monotone D.cocycles := fun _ _ h ↦
  inf_le_inf_right _ (cocycleSelmerModule_anti (Set.union_subset_union_left _
    (inertiaAbove_mono (Set.compl_subset_compl.2 (Set.union_subset_union_right _ h)))) le_rfl)

omit [NumberField K] in
/-- A cocycle of `Z(P)` vanishes at the complex conjugations. -/
theorem apply_eq_zero_of_mem_cocycles {P : Set (HeightOneSpectrum (𝓞 K))}
    {z : Gal(AlgebraicClosure K/K) → M} (hz : z ∈ D.cocycles P) {c : Gal(AlgebraicClosure K/K)}
    (hc : IsSomeComplexConjugation c) : z c = 0 :=
  apply_eq_zero_of_mem_cocycleSelmerModule hz.1 (Or.inr hc)

omit [NumberField K] in
/-- A cocycle of `Z(P)` vanishes on the inertia above the places outside `S ∪ P`. -/
theorem apply_eq_zero_of_mem_cocycles_of_mem_inertiaAbove {P : Set (HeightOneSpectrum (𝓞 K))}
    {z : Gal(AlgebraicClosure K/K) → M} (hz : z ∈ D.cocycles P) {g : Gal(AlgebraicClosure K/K)}
    (hg : g ∈ inertiaAbove K (AlgebraicClosure K) (↑D.localPrimes ∪ P)ᶜ) : z g = 0 :=
  apply_eq_zero_of_mem_cocycleSelmerModule hz.1 (Or.inl hg)

omit [NumberField K] in
/-- A cocycle of `Z(P)` satisfies the local condition at every place of `S`. -/
theorem comp_subtype_mem_allowed {P : Set (HeightOneSpectrum (𝓞 K))}
    {z : Gal(AlgebraicClosure K/K) → M} (hz : z ∈ D.cocycles P) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ D.localPrimes) : z ∘ ((D.place v).decompositionSubgroup K).subtype ∈ D.allowed v :=
  Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hz.2 v) hv

omit [NumberField K] in
include D in
/-- The orbit maps `g ↦ ρ g a` are locally constant, as the open subgroup `U` fixes `M`. -/
theorem isLocallyConstant_apply (a : M) :
    IsLocallyConstant fun g : Gal(AlgebraicClosure K/K) ↦ ρ g a := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun g ↦
    ⟨(g⁻¹ * ·) ⁻¹' (D.subgroup : Set _),
      D.subgroup.isOpen.preimage (continuous_const.mul continuous_id : Continuous (g⁻¹ * ·)),
      by simp, fun h hh ↦ ?_⟩
  rw [← mul_inv_cancel_left g h, map_mul, mul_apply_eq_comp, D.apply_eq_of_mem _ hh]

omit [NumberField K] in
/-- **Coboundaries are Selmer cocycles**: `g ↦ ρ g a - a` lies in `Z(P)` for every `P`. -/
theorem coboundary_mem_cocycles (P : Set (HeightOneSpectrum (𝓞 K))) (a : M) :
    (fun g : Gal(AlgebraicClosure K/K) ↦ ρ g a - a) ∈ D.cocycles P := by
  obtain ⟨hlc, hcoc, -, -⟩ := mem_cocycleSelmerModule_iff.1 <|
    smul_sub_mem_cocycleSelmerModule (O := R) (V := M)
      (ρ := fun g : Gal(AlgebraicClosure K/K) ↦ ρ g) (map_mul ρ) (D.isLocallyConstant_apply a)
  refine ⟨mem_cocycleSelmerModule_iff.2 ⟨hlc, hcoc, fun g hg ↦ ?_, by simp⟩,
    Submodule.mem_iInf _ |>.2 fun v ↦ Submodule.mem_iInf _ |>.2 fun hv ↦ D.coboundary_mem v hv a⟩
  rcases hg with hg | hg
  · rw [D.apply_eq_of_mem_inertiaAbove g (inertiaAbove_mono
      (Set.compl_subset_compl.2 Set.subset_union_left) hg), sub_self]
  · rw [D.apply_eq_of_isSomeComplexConjugation hg, sub_self]

variable [NeZero (m : K)]

/-- A **relation off a finite set `T`**: a locally constant function `y` on `G_K` with values in
the character module of `M`, zero outside `U`, a homomorphism on `U` with
`y (g u g⁻¹) a = χ(g) • y u (ρ g⁻¹ a)` for the cyclotomic character `χ` modulo `m`, zero on the
inertia above the places outside `T`, and such that `∑_j y(φ_j)(z(γ_j)) = 0` for every family of
split primes at distinct places outside `T` and every cocycle `z` of `Z(P)`, `P` the places of the
family. -/
structure IsRelation (T : Finset (HeightOneSpectrum (𝓞 K)))
    (y : Gal(AlgebraicClosure K/K) → CharacterModule M) : Prop where
  /-- `y` is locally constant. -/
  isLocallyConstant : IsLocallyConstant y
  /-- `y` vanishes outside `U`. -/
  eq_zero_of_notMem : ∀ g ∉ D.subgroup, y g = (0 : CharacterModule M)
  /-- `y` is a homomorphism on `U`. -/
  map_mul : ∀ a ∈ D.subgroup, ∀ b ∈ D.subgroup, y (a * b) = y a + y b
  /-- `y (g u g⁻¹) a = χ(g) • y u (ρ g⁻¹ a)`. -/
  map_conj (g : Gal(AlgebraicClosure K/K)) : ∀ u ∈ D.subgroup, ∀ a : M,
    y (g * u * g⁻¹) a = (localModularCyclotomicCharacter K m g : ZMod m).val • y u (ρ g⁻¹ a)
  /-- `y` vanishes on the inertia above the places outside `T`. -/
  eq_zero_of_mem_inertiaAbove :
    ∀ g ∈ inertiaAbove K (AlgebraicClosure K) (↑T)ᶜ, y g = (0 : CharacterModule M)
  /-- Reciprocity at every finite family of split primes at distinct places outside `T`. -/
  sum_eq_zero {J : Type} [Fintype J] (p : J → SplitPrime m D.root D.subgroup) :
    Function.Injective (fun j ↦ (p j).prime) → (∀ j, (p j).prime ∉ T) →
    ∀ z ∈ D.cocycles (Set.range fun j ↦ (p j).prime),
      ∑ j, y (p j).frob (z (p j).tameGenerator) = 0

/-- The module of the relations off `T`. -/
def relations (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Submodule R (Gal(AlgebraicClosure K/K) → CharacterModule M) where
  carrier := {y | D.IsRelation T y}
  zero_mem' :=
    { isLocallyConstant := .const 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      map_mul := fun _ _ _ _ ↦ (add_zero _).symm
      map_conj := fun _ _ _ _ ↦ (nsmul_zero _).symm
      eq_zero_of_mem_inertiaAbove := fun _ _ ↦ rfl
      sum_eq_zero := fun _ _ _ _ _ ↦ Finset.sum_const_zero }
  add_mem' {y y'} hy hy' :=
    { isLocallyConstant := hy.isLocallyConstant.add hy'.isLocallyConstant
      eq_zero_of_notMem := fun g hg ↦ by
        simp [hy.eq_zero_of_notMem g hg, hy'.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by
        simp [hy.map_mul a ha b hb, hy'.map_mul a ha b hb, add_add_add_comm]
      map_conj := fun g u hu a ↦ by
        -- characters are added pointwise
        change y (g * u * g⁻¹) a + y' (g * u * g⁻¹) a =
          (localModularCyclotomicCharacter K m g : ZMod m).val •
            (y u (ρ g⁻¹ a) + y' u (ρ g⁻¹ a))
        rw [hy.map_conj g u hu, hy'.map_conj g u hu, nsmul_add]
      eq_zero_of_mem_inertiaAbove := fun g hg ↦ by
        simp [hy.eq_zero_of_mem_inertiaAbove g hg, hy'.eq_zero_of_mem_inertiaAbove g hg]
      sum_eq_zero := fun p hp hT z hz ↦ by
        -- characters are added pointwise
        change ∑ j, (y (p j).frob (z (p j).tameGenerator) + y' (p j).frob (z (p j).tameGenerator)) =
          0
        rw [Finset.sum_add_distrib, hy.sum_eq_zero p hp hT z hz, hy'.sum_eq_zero p hp hT z hz,
          add_zero] }
  smul_mem' r y hy :=
    { isLocallyConstant := hy.isLocallyConstant.comp (r • ·)
      eq_zero_of_notMem := fun g hg ↦ by simp [hy.eq_zero_of_notMem g hg]
      map_mul := fun a ha b hb ↦ by simp [hy.map_mul a ha b hb]
      map_conj := fun g u hu a ↦ by simp [hy.map_conj g u hu]
      eq_zero_of_mem_inertiaAbove := fun g hg ↦ by simp [hy.eq_zero_of_mem_inertiaAbove g hg]
      sum_eq_zero := fun p hp hT z hz ↦ by
        simpa using hy.sum_eq_zero p hp hT (r • z) (Submodule.smul_mem _ r hz) }

variable {D} {T : Finset (HeightOneSpectrum (𝓞 K))}
  {y : Gal(AlgebraicClosure K/K) → CharacterModule M}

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
    sum_eq_zero := fun p hp hT z hz ↦ hy.sum_eq_zero p hp (fun j hj ↦ hT j (h hj)) z hz }

namespace IsRelation

variable (hy : D.IsRelation T y)
include hy

/-- A relation vanishes at `1`. -/
theorem map_one : y 1 = 0 := by
  have h := hy.map_mul 1 (one_mem _) 1 (one_mem _)
  rwa [one_mul, left_eq_add] at h

/-- On `U`, a relation takes inverses to negatives. -/
theorem map_inv {u : Gal(AlgebraicClosure K/K)} (hu : u ∈ D.subgroup) : y u⁻¹ = -y u := by
  have h := hy.map_mul u hu u⁻¹ (inv_mem hu)
  rw [mul_inv_cancel, hy.map_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- A relation vanishes at the complex conjugations. -/
theorem eq_zero_of_isSomeComplexConjugation {c : Gal(AlgebraicClosure K/K)}
    (hc : IsSomeComplexConjugation c) : y c = 0 :=
  hy.eq_zero_of_notMem c (D.notMem_of_isSomeComplexConjugation hc)

end IsRelation

end RelationSetting

end TauCeti.GaloisRep
