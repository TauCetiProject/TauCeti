/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# `N`-units and split places

Let `Ω` be a field, `G` a group acting on `Ω` by ring automorphisms, for instance the absolute
Galois group of a number field `K` acting on a fixed algebraic closure `Ω`, and `N` a natural
number. A finite place of `Ω` is read as a valuation subring `A` of `Ω`.

* The *`N`-units* of `Ω` (`TauCeti.GaloisRep.sUnits Ω N`) are the `x ∈ Ωˣ` that are units at
  every place `A` at which `N` is a unit. For a subgroup `U` of `G`, the `N`-units fixed by `U`
  (`TauCeti.GaloisRep.fixedSUnits Ω N U`) are the `N`-units of the fixed field of `U`.
* For `K` a number field inside `Ω` (any field extension of `K`), an element of `Kˣ` is an `N`-unit
  of `Ω` exactly when it is an `S`-unit of `K` (Mathlib's `Set.unit`) for `S` the set of primes of
  `K` dividing `N` (`TauCeti.GaloisRep.units_map_algebraMap_mem_sUnits_iff`).
* *Split places* (`TauCeti.GaloisRep.SplitPlaces K Ω m N I U ι`) for a subgroup `U` of `G`: `U`
  fixes the `m`-th roots of unity and `m ∣ N`; distinct primes `v i` of `K` (`i : ι`) not dividing
  `N`, places `A i` of `Ω` above them and arithmetic Frobenius elements `φ i ∈ U` at `A i`; the set
  `I ⊆ G` is the union of the inertia groups above the primes not dividing `N` other than the
  `v i`; the inertia group of every place above a prime not dividing `N` lies in `U`; and for every
  number field `F` between `K` and the fixed field of `U`, the principal finite ideles and the
  finite ideles that are units away from the primes dividing `N` generate all finite ideles,
  `F^× · U_F^T = 𝔸_{F,f}^×` (equivalently, the primes of `F` dividing `N` generate the class group
  of `F`).
* The Frobenius elements of split places *detect roots*
  (`TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots`) if every `y ∈ Ωˣ` with `y ^ m` an `N`-unit
  fixed by `U` that is fixed by all `φ i` is fixed by `U`.

The basic results are: an element whose `m`-th power is an `N`-unit, `m ≠ 0`, is an `N`-unit
(`TauCeti.GaloisRep.mem_sUnits_of_pow_mem`); and the set `I` of split places lies in `U` and is
stable under conjugation (`TauCeti.GaloisRep.SplitPlaces.mem_and_conj_mem`).

## Main definitions

* `TauCeti.GaloisRep.sUnits Ω N`: the `N`-units of `Ω`.
* `TauCeti.GaloisRep.fixedSUnits Ω N U`: the `N`-units of `Ω` fixed by `U`.
* `TauCeti.GaloisRep.SplitPlaces K Ω m N I U ι`: split places for `(m, N, I, U, ι)`.
* `TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots`: the Frobenius elements detect `m`-th roots.

## Main results

* `TauCeti.GaloisRep.mem_sUnits_iff`: membership in the `N`-units.
* `TauCeti.GaloisRep.units_map_algebraMap_mem_sUnits_iff`: the `N`-units of `Ω` in `Kˣ` are the
  `S`-units of `K` for `S` the primes dividing `N`.
* `TauCeti.GaloisRep.mem_sUnits_of_pow_mem`: `m`-th roots of `N`-units are `N`-units.
* `TauCeti.GaloisRep.SplitPlaces.mem_and_conj_mem`: `I ⊆ U`, and `I` is stable under
  conjugation.
* `TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots.le_stabilizer`: root detection descends to
  divisors `ℓ ∣ m` and to subgroups `O ≥ U`.
* `TauCeti.GaloisRep.SplitPlaces.frobeniiDetectRoots_of_closure_range_eq`: Frobenius elements that
  generate `U` detect roots.

## Implementation notes

The source works with `Ωˣ` written additively; here the `N`-units are a `Subgroup Ωˣ`. That `U`
fixes the `m`-th roots of unity is stated directly, `g • ζ = ζ` for `g ∈ U` and `ζ ^ m = 1`, rather
than through the cyclotomic character modulo `m`; and that `F` lies in the fixed field of `U` is
stated as `g • x = x` for `g ∈ U` and `x ∈ F`. The places at which `N` is a unit are those with
`A.valuation N = 1`; since every valuation subring contains `ℤ`, these are the places with
`N ∉ 𝔪_A`.

## Provenance

The definitions and statements follow `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.mem_sUnits_iff`,
`New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.SplitPlaces`,
`New.IsLargeLevel.ofBase_mem_sUnits`, `New.IsLargeLevel.SplitPlaces.FrobeniiDetectRoots`,
`New.IsLargeLevel.mem_sUnits_of_nsmul_mem` and `New.IsLargeLevel.SplitPlaces.mem_and_conj_mem` in
`grh/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean`, and
`SplitPlaces.FrobeniiDetectRoots.le_stabilizer` follows `New.IsLargeLevel.SplitPlaces.le_stabilizer`
in `grh/src/Lib/ClassField/GreenbergWiles/RelationsModL.lean`, of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated with Tau Ceti's places of `Ω` above a prime
(`ValuationSubring.LiesOver`), Frobenius elements and inertia groups
(`ValuationSubring.IsFrob`, `ValuationSubring.inertiaGroup`) and finite ideles
(`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`) in place of the source's own types.
-/

public section

open NumberField IsDedekindDomain

open scoped Pointwise

namespace TauCeti.GaloisRep

section NUnits

variable (Ω : Type*) [Field Ω] (N : ℕ)

/-- **The `N`-units of `Ω`.** The elements of `Ωˣ` that are units, that is have valuation `1`, at
every place `A` of `Ω` at which `N` is a unit. -/
noncomputable def sUnits : Subgroup Ωˣ :=
  ⨅ (A : ValuationSubring Ω) (_ : A.valuation (N : Ω) = 1), A.unitGroup

variable {Ω N}

@[simp]
theorem mem_sUnits_iff {x : Ωˣ} :
    x ∈ sUnits Ω N ↔
      ∀ A : ValuationSubring Ω, A.valuation (N : Ω) = 1 → A.valuation (x : Ω) = 1 := by
  simp only [sUnits, Subgroup.mem_iInf, ValuationSubring.mem_unitGroup_iff]

/-- **Roots of `N`-units are `N`-units.** For `m ≠ 0`, an element of `Ωˣ` whose `m`-th power is
an `N`-unit is an `N`-unit. -/
theorem mem_sUnits_of_pow_mem {m : ℕ} (hm : m ≠ 0) {y : Ωˣ} (hy : y ^ m ∈ sUnits Ω N) :
    y ∈ sUnits Ω N := by
  rw [mem_sUnits_iff] at hy ⊢
  intro A hA
  have h := hy A hA
  rw [Units.val_pow_eq_pow_val, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hm).1 h

variable (Ω N) {G : Type*} [Group G] [MulSemiringAction G Ω]

/-- **The `N`-units fixed by `U`.** The `N`-units of `Ω` fixed by every element of the subgroup
`U` of `G`; for `G` the Galois group of `Ω` over a number field, these are the `N`-units of the
fixed field of `U`. -/
noncomputable def fixedSUnits (U : Subgroup G) : Subgroup Ωˣ where
  carrier := {x | x ∈ sUnits Ω N ∧ ∀ g ∈ U, g • (x : Ω) = x}
  mul_mem' {x y} hx hy :=
    ⟨mul_mem hx.1 hy.1, fun g hg ↦ by rw [Units.val_mul, smul_mul', hx.2 g hg, hy.2 g hg]⟩
  one_mem' := ⟨one_mem _, fun g _ ↦ by rw [Units.val_one, smul_one]⟩
  inv_mem' {x} hx :=
    ⟨inv_mem hx.1, fun g hg ↦ by rw [Units.val_inv_eq_inv_val, smul_inv'', hx.2 g hg]⟩

variable {Ω N}

@[simp]
theorem mem_fixedSUnits_iff {U : Subgroup G} {x : Ωˣ} :
    x ∈ fixedSUnits Ω N U ↔ x ∈ sUnits Ω N ∧ ∀ g ∈ U, g • (x : Ω) = x :=
  Iff.rfl

theorem fixedSUnits_le_sUnits (U : Subgroup G) : fixedSUnits Ω N U ≤ sUnits Ω N :=
  fun _ hx ↦ hx.1

end NUnits

section NumberField

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {N : ℕ}

variable (Ω) in
/-- **`N`-units of `K`.** For any field extension `Ω` of the number field `K`, an element of `Kˣ`
is an `N`-unit of `Ω` exactly when it is an `S`-unit of `K` for `S` the set of primes of `K`
dividing `N`: a unit at the places of `Ω` not above `N` exactly when it is one at the primes of
`K` not dividing `N`. A place of `Ω` at which an element of `K` is not a unit lies over a prime
of `K`, so no algebraicity of `Ω` over `K` is needed. -/
theorem units_map_algebraMap_mem_sUnits_iff {x : Kˣ} :
    Units.map (algebraMap K Ω : K →* Ω) x ∈ sUnits Ω N ↔
      x ∈ ({w | (N : 𝓞 K) ∈ w.asIdeal} : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  rw [mem_sUnits_iff]
  refine ⟨fun h w hw ↦ ?_, fun h A hA ↦ by_contra fun hx ↦ ?_⟩
  · -- a place of `Ω` over `w` sees `N` as a unit, so it sees `x` as a unit
    obtain ⟨A, hA⟩ := HeightOneSpectrum.exists_liesOver Ω w
    exact (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hA (x : K)).1
      (h A ((ValuationSubring.LiesOver.valuation_natCast_eq_one_iff A hA N).2 hw))
  · -- if `x` is not a unit at `A`, then `A` is nontrivial on `K` and lies over a prime `w`
    have hx' : A.valuation (algebraMap K Ω x) ≠ 1 := hx
    obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum (𝓞 K), A.LiesOver w := by
      refine A.exists_liesOver ?_
      rcases hx'.lt_or_gt with hlt | hgt
      · exact ⟨x, x.ne_zero, hlt⟩
      · refine ⟨(x : K)⁻¹, inv_ne_zero x.ne_zero, ?_⟩
        rw [map_inv₀, map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    exact hx ((ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hw (x : K)).2
      (h w ((ValuationSubring.LiesOver.valuation_natCast_eq_one_iff A hw N).1 hA)))

end NumberField

section SplitPlaces

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
  {G : Type*} [Group G] [MulSemiringAction G Ω] (m N : ℕ) (I : Set G) (U : Subgroup G)
  (ι : Type*)

/-- **Split places** for `(m, N, I, U, ι)`. The subgroup `U` fixes the `m`-th roots of unity, and
`m` divides `N`. The primes `v i` of `K` are distinct and do not divide `N`; each has a place
`place i` of `Ω` above it with an arithmetic Frobenius element `φ i ∈ U`. The set `I` is the union
of the inertia groups of the places above the other primes not dividing `N`. The inertia group of
every place above a prime not dividing `N` lies in `U`. For every number field `F` between `K` and
the fixed field of `U`, the principal finite ideles and the finite ideles that are units away from
the primes dividing `N` generate all finite ideles. -/
structure SplitPlaces where
  /-- `U` fixes the `m`-th roots of unity. -/
  smul_eq_of_pow_eq_one : ∀ g ∈ U, ∀ ζ : Ω, ζ ^ m = 1 → g • ζ = ζ
  /-- `m` divides `N`. -/
  dvd_level : m ∣ N
  /-- The chosen primes of `K`. -/
  v : ι → HeightOneSpectrum (𝓞 K)
  /-- The chosen primes are distinct. -/
  v_injective : Function.Injective v
  /-- No chosen prime divides `N`. -/
  natCast_notMem (i : ι) : (N : 𝓞 K) ∉ (v i).asIdeal
  /-- A place of `Ω` for each chosen prime. -/
  place : ι → ValuationSubring Ω
  /-- The place `place i` lies over `v i`. -/
  liesOver (i : ι) : (place i).LiesOver (v i)
  /-- An element of `G` for each chosen prime. -/
  φ : ι → G
  /-- `φ i` is an arithmetic Frobenius element at `place i`. -/
  isFrob (i : ι) : (place i).IsFrob G (Nat.card (𝓞 K ⧸ (v i).asIdeal)) (φ i)
  /-- `φ i` lies in `U`. -/
  φ_mem (i : ι) : φ i ∈ U
  /-- `I` is the union of the inertia groups of the places over the primes of `K` that are not
  chosen and do not divide `N`. -/
  mem_iff (g : G) :
    g ∈ I ↔ ∃ w : HeightOneSpectrum (𝓞 K), (N : 𝓞 K) ∉ w.asIdeal ∧ w ∉ Set.range v ∧
      ∃ A : ValuationSubring Ω, A.LiesOver w ∧ g ∈ A.inertiaGroup G
  /-- The inertia group of every place over a prime not dividing `N` lies in `U`. -/
  inertiaGroup_le {w : HeightOneSpectrum (𝓞 K)} {A : ValuationSubring Ω} :
    (N : 𝓞 K) ∉ w.asIdeal → A.LiesOver w → A.inertiaGroup G ≤ U
  /-- For every number field `F` between `K` and the fixed field of `U`, the principal finite
  ideles and the finite ideles that are units away from the primes dividing `N` generate all
  finite ideles. -/
  range_unitEmbedding_sup_sIntegralUnits (F : IntermediateField K Ω) [NumberField F] :
    (∀ g ∈ U, ∀ x : F, g • (x : Ω) = x) →
      (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range ⊔
          FiniteAdeleRing.sIntegralUnits (𝓞 F) F {w | (N : 𝓞 F) ∈ w.asIdeal} = ⊤

variable {K Ω m N I U ι}

/-- **The Frobenius elements detect `m`-th roots.** Every `y ∈ Ωˣ` whose `m`-th power is an
`N`-unit fixed by `U`, and which every `s.φ i` fixes, is fixed by all of `U`. -/
structure SplitPlaces.FrobeniiDetectRoots (s : SplitPlaces K Ω m N I U ι) : Prop where
  /-- An element whose `m`-th power is an `N`-unit fixed by `U`, and which every `s.φ i` fixes,
  is fixed by every element of `U`. -/
  smul_eq_self (y : Ωˣ) (hy : y ^ m ∈ fixedSUnits Ω N U) (hφ : ∀ i, s.φ i • (y : Ω) = y)
    (g : G) (hg : g ∈ U) : g • (y : Ω) = y

/-- **Descent of root detection.** If the Frobenius elements of split places `s` detect `m`-th
roots, `ℓ ∣ m` and `U ≤ O`, then `U` fixes every `y ∈ Ωˣ` whose `ℓ`-th power is an `N`-unit fixed
by `O` and which every `s.φ i` fixes. -/
theorem SplitPlaces.FrobeniiDetectRoots.le_stabilizer {s : SplitPlaces K Ω m N I U ι}
    (h : s.FrobeniiDetectRoots) {ℓ : ℕ} (hℓ : ℓ ∣ m) {O : Subgroup G} (hUO : U ≤ O) {y : Ωˣ}
    (hy : y ^ ℓ ∈ fixedSUnits Ω N O) (hφ : ∀ i, s.φ i • (y : Ω) = y) :
    U ≤ MulAction.stabilizer G (y : Ω) := by
  obtain ⟨k, rfl⟩ := hℓ
  have hyU : y ^ ℓ ∈ fixedSUnits Ω N U := ⟨hy.1, fun g hg ↦ hy.2 g (hUO hg)⟩
  have hym : y ^ (ℓ * k) ∈ fixedSUnits Ω N U := by
    rw [pow_mul]
    exact pow_mem hyU k
  exact fun g hg ↦ h.smul_eq_self y hym hφ g hg

/-- **Frobenius elements generating `U` detect roots.** If the elements `s.φ i` generate `U`, then
they detect `m`-th roots: the stabilizer of any `y` they all fix contains `U`. -/
theorem SplitPlaces.frobeniiDetectRoots_of_closure_range_eq (s : SplitPlaces K Ω m N I U ι)
    (h : Subgroup.closure (Set.range s.φ) = U) : s.FrobeniiDetectRoots where
  smul_eq_self y _ hφ g hg := by
    have hle : Subgroup.closure (Set.range s.φ) ≤ MulAction.stabilizer G (y : Ω) :=
      (Subgroup.closure_le _).2 (Set.range_subset_iff.2 hφ)
    exact hle (by rwa [h])

/-- For split places `s`, the set `I` lies in `U`. -/
theorem SplitPlaces.subset (s : SplitPlaces K Ω m N I U ι) : I ⊆ U := fun g hg ↦ by
  obtain ⟨w, hN, -, A, hA, hgA⟩ := (s.mem_iff g).1 hg
  exact s.inertiaGroup_le hN hA hgA

/-- **The inertia set of split places.** For split places `s`, the set `I` (the union of the
inertia groups above the primes that are not chosen and do not divide `N`) lies in `U` and is
stable under conjugation. -/
theorem SplitPlaces.mem_and_conj_mem [SMulCommClass G K Ω] (s : SplitPlaces K Ω m N I U ι)
    {g : G} (hg : g ∈ I) : g ∈ U ∧ ∀ t : G, t⁻¹ * g * t ∈ I := by
  obtain ⟨w, hN, hw, A, hA, hgA⟩ := (s.mem_iff g).1 hg
  refine ⟨s.subset hg, fun t ↦ (s.mem_iff _).2 ⟨w, hN, hw, t⁻¹ • A, ?_, ?_⟩⟩
  · -- `G` fixes the integers of `K`, so the translate of `A` lies over the same prime
    refine hA.smul_of_forall_smul_algebraMap fun b ↦ ?_
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, smul_algebraMap]
  · -- the inertia group of the translate is the conjugate
    rw [ValuationSubring.inertiaGroup_smul]
    exact ⟨g, hgA, by simp⟩

end SplitPlaces

end TauCeti.GaloisRep
