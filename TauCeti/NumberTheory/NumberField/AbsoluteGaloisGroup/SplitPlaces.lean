/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.GroupTheory.GroupAction.Closure
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# `N`-units and split places

Let `Ω` be a field, `G` a group acting on `Ω` by ring automorphisms, for instance the absolute
Galois group of a number field `K` acting on a fixed algebraic closure `Ω`, and `N` a natural
number. A finite place of `Ω` is read as a valuation subring `A` of `Ω`.

* The *`N`-units* of `Ω` (`TauCeti.GaloisRep.nUnits Ω N`) are the `x ∈ Ωˣ` that are units at
  every place `A` at which `N` is a unit. For a subgroup `U` of `G`, the `N`-units fixed by `U`
  (`TauCeti.GaloisRep.fixedNUnits Ω N U`) are the `N`-units of the fixed field of `U`.
* For `K` a number field inside `Ω` (any field extension of `K`), an element of `Kˣ` is an `N`-unit
  of `Ω` exactly when it is an `S`-unit of `K` (Mathlib's `Set.unit`) for `S` the set of primes of
  `K` dividing `N` (`TauCeti.GaloisRep.units_map_algebraMap_mem_nUnits_iff`).
* *Split places* (`TauCeti.GaloisRep.SplitPlaces K Ω m N I U ι`) for a subgroup `U` of `G`: `U`
  fixes the `m`-th roots of unity and `m ∣ N`; distinct primes `v i` of `K` (`i : ι`) not dividing
  `N`, places `A i` of `Ω` above them and arithmetic Frobenius elements `φ i ∈ U` at `A i`; the set
  `I ⊆ G` is the union of the inertia groups above the primes not dividing `N` other than the
  `v i`; the inertia group of every place above a prime not dividing `N` lies in `U`; and for every
  number field `F` between `K` and the fixed field of `U`, the finite ideles that are units away
  from the primes dividing `N` and the principal finite ideles generate all finite ideles,
  `U_F^T · F^× = 𝔸_{F,f}^×` (equivalently, the primes of `F` dividing `N` generate the class group
  of `F`).
* The Frobenius elements of split places *detect roots*
  (`TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots`) if every `y ∈ Ωˣ` with `y ^ m` an `N`-unit
  fixed by `U` that is fixed by all `φ i` is fixed by `U`.

The basic results are: an element whose `m`-th power is an `N`-unit, `m ≠ 0`, is an `N`-unit
(`TauCeti.GaloisRep.mem_nUnits_of_pow_mem`); and the inertia set `I` lies in `U`
(`TauCeti.GaloisRep.SplitPlaces.subset`) and, when `G` acts by `K`-algebra automorphisms, is stable
under conjugation (`TauCeti.GaloisRep.SplitPlaces.conj_mem`).

## Main definitions

* `TauCeti.GaloisRep.nUnits Ω N`: the `N`-units of `Ω`.
* `TauCeti.GaloisRep.fixedNUnits Ω N U`: the `N`-units of `Ω` fixed by `U`.
* `TauCeti.GaloisRep.SplitPlaces K Ω m N I U ι`: split places for `(m, N, I, U, ι)`.
* `TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots`: the Frobenius elements detect `m`-th roots.

## Main results

* `TauCeti.GaloisRep.mem_nUnits_iff`: membership in the `N`-units.
* `TauCeti.GaloisRep.units_map_algebraMap_mem_nUnits_iff`: the `N`-units of `Ω` in `Kˣ` are the
  `S`-units of `K` for `S` the primes dividing `N`.
* `TauCeti.GaloisRep.mem_nUnits_of_pow_mem`: `m`-th roots of `N`-units are `N`-units.
* `TauCeti.GaloisRep.fixedNUnits_anti`: the fixed `N`-units are antitone in the subgroup.
* `TauCeti.GaloisRep.units_map_toRingHom_mem_nUnits_iff`,
  `TauCeti.GaloisRep.units_map_toRingHom_mem_fixedNUnits_iff`: the `N`-units, and for `U` normal in
  `G` the `N`-units fixed by `U`, are stable under `G`.
* `TauCeti.GaloisRep.SplitPlaces.subset`, `TauCeti.GaloisRep.SplitPlaces.conj_mem`: `I ⊆ U`, and
  `I` is stable under conjugation.
* `TauCeti.GaloisRep.SplitPlaces.FrobeniiDetectRoots.le_stabilizer`: if the Frobenius elements
  detect `m`-th roots, `ℓ ∣ m` and `U ≤ O`, then `U` fixes every `y` that all `φ i` fix and whose
  `ℓ`-th power is an `N`-unit fixed by `O`.
* `TauCeti.GaloisRep.SplitPlaces.frobeniiDetectRoots_of_closure_range_eq`: Frobenius elements that
  generate `U` detect roots.

## Implementation notes

The source works with `Ωˣ` written additively; here the `N`-units are a `Subgroup Ωˣ`. That `U`
fixes the `m`-th roots of unity is stated directly, `g • ζ = ζ` for `g ∈ U` and `ζ ^ m = 1`, rather
than through the cyclotomic character modulo `m`; and that `F` lies in the fixed field of `U` is
stated as `g • x = x` for `g ∈ U` and `x ∈ F`. The places at which `N` is a unit are those with
`A.valuation N = 1`; since every valuation subring contains `ℤ`, these are the places with
`N ∉ 𝔪_A`. The source's `sUnits` is called `nUnits` here, since in Tau Ceti `sUnits` names
refer to Mathlib's `S`-units `Set.unit`; and its `mem_and_conj_mem` is split into
`SplitPlaces.subset` and `SplitPlaces.conj_mem`.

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
noncomputable def nUnits : Subgroup Ωˣ :=
  ⨅ (A : ValuationSubring Ω) (_ : A.valuation (N : Ω) = 1), A.unitGroup

variable {Ω N}

/-- **Membership in the `N`-units.** `x` is an `N`-unit exactly when it has valuation `1` at every
place `A` of `Ω` at which `N` has valuation `1`. -/
@[simp]
theorem mem_nUnits_iff {x : Ωˣ} :
    x ∈ nUnits Ω N ↔
      ∀ A : ValuationSubring Ω, A.valuation (N : Ω) = 1 → A.valuation (x : Ω) = 1 := by
  simp only [nUnits, Subgroup.mem_iInf, ValuationSubring.mem_unitGroup_iff]

/-- **Roots of `N`-units are `N`-units.** For `m ≠ 0`, an element of `Ωˣ` whose `m`-th power is
an `N`-unit is an `N`-unit. -/
theorem mem_nUnits_of_pow_mem {m : ℕ} (hm : m ≠ 0) {y : Ωˣ} (hy : y ^ m ∈ nUnits Ω N) :
    y ∈ nUnits Ω N := by
  simp only [nUnits, Subgroup.mem_iInf] at hy ⊢
  exact fun A hA ↦ (A.pow_mem_unitGroup_iff hm).1 (hy A hA)

variable {G : Type*} [Group G] [MulSemiringAction G Ω]

/-- **The `N`-units are stable under `G`.** For `g ∈ G`, the image `g • x` of `x ∈ Ωˣ` is an
`N`-unit exactly when `x` is. -/
theorem units_map_toRingHom_mem_nUnits_iff (g : G) {x : Ωˣ} :
    Units.map (MulSemiringAction.toRingHom G Ω g : Ω →* Ω) x ∈ nUnits Ω N ↔ x ∈ nUnits Ω N := by
  -- `g` permutes the places of `Ω` and fixes `N`
  have hN (A : ValuationSubring Ω) :
      (g • A).valuation (N : Ω) = 1 ↔ A.valuation (N : Ω) = 1 := by
    have hg : g • (N : Ω) = N := map_natCast (MulSemiringAction.toRingHom G Ω g) N
    rw [← ValuationSubring.valuation_pointwise_smul_smul_eq_one_iff (g := g) (A := A), hg]
  simp only [mem_nUnits_iff, Units.coe_map, MonoidHom.coe_ofClass,
    MulSemiringAction.toRingHom_apply]
  rw [(MulAction.surjective g).forall]
  simp only [hN, ValuationSubring.valuation_pointwise_smul_smul_eq_one_iff]

variable (Ω N)

/-- **The `N`-units fixed by `U`.** The `N`-units of `Ω` fixed by every element of the subgroup
`U` of `G`; for `G` the Galois group of `Ω` over a number field, these are the `N`-units of the
fixed field of `U`. -/
noncomputable def fixedNUnits (U : Subgroup G) : Subgroup Ωˣ :=
  letI := Units.mulDistribMulActionRight (M := U) (N := Ω)
  nUnits Ω N ⊓ FixedPoints.subgroup U Ωˣ

variable {Ω N}

@[simp]
theorem mem_fixedNUnits_iff {U : Subgroup G} {x : Ωˣ} :
    x ∈ fixedNUnits Ω N U ↔ x ∈ nUnits Ω N ∧ ∀ g ∈ U, g • (x : Ω) = x :=
  -- membership in the infimum is the conjunction (`Subgroup.mem_inf`), membership in
  -- `FixedPoints.subgroup U Ωˣ` is `∀ g : U, g • x = x` (`FixedPoints.mem_subgroup`), and under
  -- `Units.mulDistribMulActionRight` the value of `g • x` is `g • (x : Ω)` (`Units.coe_smul`)
  and_congr_right'
    ⟨fun h g hg ↦ congrArg Units.val (h ⟨g, hg⟩), fun h g ↦ Units.ext (h g g.property)⟩

theorem fixedNUnits_le_nUnits (U : Subgroup G) : fixedNUnits Ω N U ≤ nUnits Ω N :=
  inf_le_left

/-- **Fixed `N`-units are antitone in the subgroup.** The `N`-units fixed by `O` are fixed by every
subgroup `U ≤ O`. -/
theorem fixedNUnits_anti {U O : Subgroup G} (h : U ≤ O) : fixedNUnits Ω N O ≤ fixedNUnits Ω N U :=
  fun _ hx ↦ by
    rw [mem_fixedNUnits_iff] at hx ⊢
    exact ⟨hx.1, fun g hg ↦ hx.2 g (h hg)⟩

/-- **The `N`-units fixed by a normal subgroup are stable under `G`.** For `U` normal in `G` and
`g ∈ G`, the image `g • x` of `x ∈ Ωˣ` is an `N`-unit fixed by `U` exactly when `x` is. -/
theorem units_map_toRingHom_mem_fixedNUnits_iff {U : Subgroup G} [U.Normal] (g : G) {x : Ωˣ} :
    Units.map (MulSemiringAction.toRingHom G Ω g : Ω →* Ω) x ∈ fixedNUnits Ω N U ↔
      x ∈ fixedNUnits Ω N U := by
  rw [mem_fixedNUnits_iff, mem_fixedNUnits_iff, units_map_toRingHom_mem_nUnits_iff]
  -- the points of `Ω` fixed by the normal subgroup `U` are stable under `G`
  have h : (∀ u : U, u • g • (x : Ω) = g • (x : Ω)) ↔ ∀ u : U, u • (x : Ω) = x :=
    (fixedPointsSubMulOfNormal (H := U) (α := Ω)).smul_mem_iff' g
  exact and_congr_right' (by simpa [Subgroup.smul_def] using h)

end NUnits

section NumberField

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {N : ℕ}

variable (Ω) in
/-- **`N`-units of `K`.** For any field extension `Ω` of the number field `K`, an element of `Kˣ`
is an `N`-unit of `Ω` exactly when it is an `S`-unit of `K` for `S` the set of primes of `K`
dividing `N`: a unit at the places of `Ω` not above `N` exactly when it is one at the primes of
`K` not dividing `N`. Here `Ω` is an arbitrary field extension of `K`, not necessarily
algebraic. -/
theorem units_map_algebraMap_mem_nUnits_iff {x : Kˣ} :
    Units.map (algebraMap K Ω : K →* Ω) x ∈ nUnits Ω N ↔
      x ∈ ({w | (N : 𝓞 K) ∈ w.asIdeal} : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  simp only [mem_nUnits_iff, Units.coe_map, MonoidHom.coe_ofClass]
  refine ⟨fun h w hw ↦ ?_, fun h A hA ↦ by_contra fun hx ↦ ?_⟩
  · -- a place of `Ω` over `w` sees `N` as a unit, so it sees `x` as a unit
    obtain ⟨A, hA⟩ := HeightOneSpectrum.exists_liesOver Ω w
    exact (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hA (x : K)).1
      (h A ((ValuationSubring.IsCenteredAt.valuation_natCast_eq_one_iff hA N).2 hw))
  · -- if `x` is not a unit at `A`, then `A` is nontrivial on `K` and lies over a prime `w`; this
    -- is why no algebraicity of `Ω` over `K` is needed
    obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum (𝓞 K), A.LiesOver w := by
      exact A.exists_liesOver ((Valuation.isNontrivial_iff_exists_lt_one
        (A.valuation.comap (algebraMap K Ω))).1 (Valuation.isNontrivial_iff_exists_unit.2 ⟨x, hx⟩))
    exact hx ((ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hw (x : K)).2
      (h w ((ValuationSubring.IsCenteredAt.valuation_natCast_eq_one_iff hw N).1 hA)))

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
the fixed field of `U`, the finite ideles that are units away from the primes dividing `N` and the
principal finite ideles generate all finite ideles. -/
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
  /-- For every number field `F` between `K` and the fixed field of `U`, the finite ideles that
  are units away from the primes dividing `N` and the principal finite ideles generate all finite
  ideles. -/
  sIntegralUnits_sup_range_unitEmbedding_eq_top (F : IntermediateField K Ω) [NumberField F] :
    (∀ g ∈ U, ∀ x : F, g • (x : Ω) = x) →
      FiniteAdeleRing.sIntegralUnits (𝓞 F) F {w | (N : 𝓞 F) ∈ w.asIdeal} ⊔
          (FiniteAdeleRing.unitEmbedding (𝓞 F) F).range = ⊤

variable {K Ω m N I U ι}

/-- **The Frobenius elements detect `m`-th roots.** Every `y ∈ Ωˣ` whose `m`-th power is an
`N`-unit fixed by `U`, and which every `s.φ i` fixes, is fixed by all of `U`. -/
structure SplitPlaces.FrobeniiDetectRoots (s : SplitPlaces K Ω m N I U ι) : Prop where
  /-- An element whose `m`-th power is an `N`-unit fixed by `U`, and which every `s.φ i` fixes,
  is fixed by every element of `U`. -/
  smul_eq_self (y : Ωˣ) (hy : y ^ m ∈ fixedNUnits Ω N U) (hφ : ∀ i, s.φ i • (y : Ω) = y)
    (g : G) (hg : g ∈ U) : g • (y : Ω) = y

/-- **Descent of root detection.** If the Frobenius elements of split places `s` detect `m`-th
roots, `ℓ ∣ m` and `U ≤ O`, then `U` fixes every `y ∈ Ωˣ` whose `ℓ`-th power is an `N`-unit fixed
by `O` and which every `s.φ i` fixes. -/
theorem SplitPlaces.FrobeniiDetectRoots.le_stabilizer {s : SplitPlaces K Ω m N I U ι}
    (h : s.FrobeniiDetectRoots) {ℓ : ℕ} (hℓ : ℓ ∣ m) {O : Subgroup G} (hUO : U ≤ O) {y : Ωˣ}
    (hy : y ^ ℓ ∈ fixedNUnits Ω N O) (hφ : ∀ i, s.φ i • (y : Ω) = y) :
    U ≤ MulAction.stabilizer G (y : Ω) := by
  obtain ⟨k, rfl⟩ := hℓ
  have hyU : y ^ ℓ ∈ fixedNUnits Ω N U := fixedNUnits_anti hUO hy
  have hym : y ^ (ℓ * k) ∈ fixedNUnits Ω N U := by
    rw [pow_mul]
    exact pow_mem hyU k
  exact fun g hg ↦ h.smul_eq_self y hym hφ g hg

/-- **Frobenius elements generating `U` detect roots.** If the elements `s.φ i` generate `U`, then
they detect `m`-th roots: the stabilizer of any `y` they all fix contains `U`. -/
theorem SplitPlaces.frobeniiDetectRoots_of_closure_range_eq (s : SplitPlaces K Ω m N I U ι)
    (h : Subgroup.closure (Set.range s.φ) = U) : s.FrobeniiDetectRoots where
  smul_eq_self y _ hφ g hg := by
    exact TauCeti.forall_mem_closure_smul_eq_self_iff.2 (Set.forall_mem_range.2 hφ) g (by rwa [h])

/-- **The inertia set of split places lies in `U`.** For split places `s`, the set `I` (the union
of the inertia groups above the primes that are not chosen and do not divide `N`) lies in `U`. -/
theorem SplitPlaces.subset (s : SplitPlaces K Ω m N I U ι) : I ⊆ U := fun g hg ↦ by
  obtain ⟨w, hN, -, A, hA, hgA⟩ := (s.mem_iff g).1 hg
  exact s.inertiaGroup_le hN hA hgA

/-- **The inertia set of split places is stable under conjugation.** For split places `s` and an
action of `G` by `K`-algebra automorphisms, the set `I` (the union of the inertia groups above the
primes that are not chosen and do not divide `N`) is stable under conjugation. -/
theorem SplitPlaces.conj_mem [SMulCommClass G K Ω] (s : SplitPlaces K Ω m N I U ι)
    {g : G} (hg : g ∈ I) (t : G) : t * g * t⁻¹ ∈ I := by
  obtain ⟨w, hN, hw, A, hA, hgA⟩ := (s.mem_iff g).1 hg
  refine (s.mem_iff _).2 ⟨w, hN, hw, t • A, ?_, ?_⟩
  · -- `G` fixes the integers of `K`, so the translate of `A` lies over the same prime
    refine hA.smul_of_forall_smul_algebraMap fun b ↦ ?_
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, smul_algebraMap]
  · -- the inertia group of the translate is the conjugate
    rw [ValuationSubring.inertiaGroup_smul]
    exact ⟨g, hgA, by simp⟩

end SplitPlaces

end TauCeti.GaloisRep
