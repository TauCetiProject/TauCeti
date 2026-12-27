/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Functoriality

/-!
# Local conditions on `ℓ`-adic Galois representations at a place of `Ω`

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `A` a place of `Ω`
(a valuation subring) and `ρ` a representation of `Gal(Ω/K)` on a `ℚ_ℓᵃˡᵍ`-vector space `V`
(with compatible `ℤ_[ℓ]`-module structure). This file defines the local conditions on `ρ` at `A`,
each with a clause away from `ℓ` (when `A.valuation (ℓ : Ω) = 1`) and a clause above `ℓ` stated
along every local datum `L : TauCeti.GaloisRep.PadicPlaceEmbedding ℓ A` through
`L.toGal K : D_A →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`:

* `TauCeti.GaloisRep.IsGoodAt`: trivial on the inertia group `I_A` when `ℓ` is a unit at `A`, and
  `B_max`-admissible (`TauCeti.GaloisRep.IsMaxAdmissible`) along every local datum at `A`.
* `TauCeti.GaloisRep.IsFiniteTypeAt`: trivial on `I_A` in a neighborhood of `1` when `ℓ` is a unit
  at `A`, and potentially `B_max`-admissible (`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible`) along
  every local datum at `A`.
* `TauCeti.GaloisRep.PolyKillsAt`: `P` vanishes at `ρ s` when `ℓ` is a unit at `A`, and
  `TauCeti.GaloisRep.IsKilledBy` holds for every Weil pair `(L.toGal K ⟨s, hs⟩, k)` along every
  local datum at `A`.
* `TauCeti.GaloisRep.IsSphericalAbove`: at every place `A` of `Ω` lying over a finite place `w` of
  `K`, `ρ` is good at `A`, its jumps are related to `J` by `R` (`TauCeti.GaloisRep.JumpsRelAt`),
  and `P` kills every geometric Frobenius element at `A` of norm `#(𝓞 K ⧸ w)`.

When `ℓ` is a unit at `A`, no local datum exists at `A`
(`TauCeti.GaloisRep.PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one`), so the clauses
above `ℓ` hold vacuously. Every good representation is of finite type
(`TauCeti.GaloisRep.IsGoodAt.isFiniteTypeAt`), the trivial representation satisfies all four
conditions (`TauCeti.GaloisRep.isGoodAt_trivial`, `TauCeti.GaloisRep.isFiniteTypeAt_trivial`,
`TauCeti.GaloisRep.polyKillsAt_trivial_of_valuation_eq_one`,
`TauCeti.GaloisRep.isSphericalAbove_trivial_of_notMem`), goodness and finite type pass to
quotients (`TauCeti.GaloisRep.IsGoodAt.of_surjective`,
`TauCeti.GaloisRep.IsFiniteTypeAt.of_surjective`), and `PolyKillsAt` is preserved by
`ℚ_ℓᵃˡᵍ`-linear equivalences (`TauCeti.GaloisRep.PolyKillsAt.of_equiv`).

## Main definitions

* `TauCeti.GaloisRep.IsGoodAt`: unramified away from `ℓ`, `B_max`-admissible above `ℓ`.
* `TauCeti.GaloisRep.IsFiniteTypeAt`: locally trivial on inertia away from `ℓ`, potentially
  `B_max`-admissible above `ℓ`.
* `TauCeti.GaloisRep.PolyKillsAt`: `P` kills `s` at `A`.
* `TauCeti.GaloisRep.IsSphericalAbove`: good, prescribed jumps, and `P` kills geometric Frobenii
  above a finite place `w`.

## Main results

* `TauCeti.GaloisRep.PadicPlaceEmbedding.valuation_natCast_lt_one`,
  `TauCeti.GaloisRep.PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one`: a local datum
  forces `A.valuation (ℓ : Ω) < 1`, so there is none when `ℓ` is a unit at `A`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.isFrob_toGal_iff`,
  `TauCeti.GaloisRep.PadicPlaceEmbedding.isWeilPair_toGal_zero_iff`: `L.toGal K` matches
  `q`-Frobenius elements and inertia (`IsWeilPair ℓ _ 0`).
* `TauCeti.GaloisRep.IsGoodAt.isFiniteTypeAt`: goodness implies finite type.
* `TauCeti.GaloisRep.isGoodAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.isFiniteTypeAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.polyKillsAt_iff_of_valuation_eq_one`: away from `ℓ`, only the first clause
  remains.
* `TauCeti.GaloisRep.PolyKillsAt.of_dvd`, `TauCeti.GaloisRep.PolyKillsAt.mul_left`,
  `TauCeti.GaloisRep.PolyKillsAt.mul_right`: multiples of a killing polynomial also kill `s`.
* `TauCeti.GaloisRep.IsGoodAt.of_surjective`, `TauCeti.GaloisRep.IsFiniteTypeAt.of_surjective`,
  `TauCeti.GaloisRep.PolyKillsAt.of_equiv`: passage to quotients and invariance under
  `ℚ_ℓᵃˡᵍ`-linear equivalences of representations.
* `TauCeti.GaloisRep.isGoodAt_trivial`, `TauCeti.GaloisRep.isFiniteTypeAt_trivial`,
  `TauCeti.GaloisRep.polyKillsAt_trivial_of_valuation_eq_one`,
  `TauCeti.GaloisRep.isSphericalAbove_trivial_of_notMem`: witnesses on the trivial representation.

## Provenance

Adapted from `New.GaloisRep.IsGoodAt`, `New.GaloisRep.IsFiniteTypeAt`,
`New.GaloisRep.PolyKillsAt`, `New.GaloisRep.IsSphericalAbove`,
`New.GaloisRep.PadicPlaceEmbedding.isFrob_iff` and
`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
for arbitrary `ℚ_ℓᵃˡᵍ`-representations of `Gal(Ω/K)` in the style of
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Place/Padic/Jumps.lean`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl Polynomial TauCeti.PadicAlgCl Topology
  ValuationSubring
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.GaloisRep

section PadicPlaceEmbedding

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type*} [Field Ω] {A : ValuationSubring Ω}

/-- A place `A` of `Ω` admitting a local datum `L : PadicPlaceEmbedding ℓ A` has
`A.valuation (ℓ : Ω) < 1`. -/
theorem PadicPlaceEmbedding.valuation_natCast_lt_one (L : PadicPlaceEmbedding ℓ A) :
    A.valuation (ℓ : Ω) < 1 := by
  rw [← L.comap_eq]
  exact ValuationSubring.valuation_comap_integerValuationSubring_natCast_lt_one ℓ L.e

/-- There is no `ℓ`-adic local datum at a place `A` where `ℓ` is a unit. -/
theorem PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one
    (h : A.valuation (ℓ : Ω) = 1) : IsEmpty (PadicPlaceEmbedding ℓ A) :=
  ⟨fun L ↦ (L.valuation_natCast_lt_one).ne h⟩

variable (K : Type*) [Field K] [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω]

/-- `L.toGal K g` is a `q`-Frobenius element for `𝒪_{ℚ_ℓᵃˡᵍ}` if and only if `g` acts as
`x ↦ x ^ q` on the residue field of `A`. -/
theorem PadicPlaceEmbedding.isFrob_toGal_iff (L : PadicPlaceEmbedding ℓ A)
    (g : A.decompositionSubgroup K) (q : ℕ) :
    (integerValuationSubring ℓ).IsFrob (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) q (L.toGal K g) ↔
      ∀ x : A, IsLocalRing.residue A (g • x) = IsLocalRing.residue A x ^ q := by
  obtain ⟨e, rfl⟩ := L
  rw [PadicPlaceEmbedding.toGal_apply]
  exact isFrob_decompositionSubgroupEquiv_iff K e g q

/-- `(L.toGal K g, 0)` is a Weil pair if and only if `g` lies in the inertia subgroup of `A`. -/
theorem PadicPlaceEmbedding.isWeilPair_toGal_zero_iff (L : PadicPlaceEmbedding ℓ A)
    (g : A.decompositionSubgroup K) :
    IsWeilPair ℓ (L.toGal K g) 0 ↔ g ∈ A.inertiaSubgroup K := by
  obtain ⟨e, rfl⟩ := L
  rw [PadicPlaceEmbedding.toGal_apply, isWeilPair_zero_iff]
  exact decompositionSubgroupEquiv_mem_inertiaGroup_iff K e g

end PadicPlaceEmbedding

variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω]
  {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V] (ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V)

/-- `ρ` is **good** at the place `A` of `Ω`: it is trivial on the inertia group `I_A` when `ℓ` is
a unit at `A`, and its restriction to `D_A` is `B_max`-admissible along every local datum at `A`. -/
def IsGoodAt (A : ValuationSubring Ω) : Prop :=
  (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
  ∀ L : PadicPlaceEmbedding ℓ A,
    IsMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- `ρ` is **of finite type** at the place `A` of `Ω`: it is trivial on `I_A` in a neighborhood of
`1` when `ℓ` is a unit at `A`, and its restriction to `D_A` is potentially `B_max`-admissible along
every local datum at `A`. -/
def IsFiniteTypeAt (A : ValuationSubring Ω) : Prop :=
  (A.valuation (ℓ : Ω) = 1 →
      ∀ᶠ s : Ω ≃ₐ[K] Ω in 𝓝 1, s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
  ∀ L : PadicPlaceEmbedding ℓ A,
    IsPotentiallyMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- The polynomial `P ∈ ℚ_ℓᵃˡᵍ[X]` **kills** `s ∈ Gal(Ω/K)` at the place `A` for `ρ`: `P(ρ s) = 0`
when `ℓ` is a unit at `A`, and for every local datum `L` at `A`, if `s ∈ D_A` and
`(L.toGal K ⟨s, hs⟩, k)` is a Weil pair, then `P` kills `(⟨s, hs⟩, k)` on the periods of
`ρ|_{D_A}` (`TauCeti.GaloisRep.IsKilledBy`). -/
def PolyKillsAt (A : ValuationSubring Ω) (s : Ω ≃ₐ[K] Ω) (P : (PadicAlgCl ℓ)[X]) : Prop :=
  (A.valuation (ℓ : Ω) = 1 → Polynomial.aeval (ρ s) P = 0) ∧
  ∀ (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K) (k : ℕ),
    IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) k →
      IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ k P

/-- `ρ` is **spherical above** a finite place `w` of `K` with jumps `J` (compared by `R`) and
polynomial `P`: at every place `A` of `Ω` lying over `w`, `ρ` is good at `A`, its jumps are
related to `J` by `R`, and `P` kills every geometric Frobenius element at `A` of norm
`#(𝓞 K ⧸ w)`. -/
def IsSphericalAbove (w : HeightOneSpectrum (𝓞 K)) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (R : ℕ → ℕ → Prop) (J : (K →+* ℂ) → Multiset ℤ) (P : (PadicAlgCl ℓ)[X]) : Prop :=
  ∀ ⦃A : ValuationSubring Ω⦄, A.LiesOver w →
    IsGoodAt K ρ A ∧
    JumpsRelAt K ρ A ι R J ∧
    ∀ s : Ω ≃ₐ[K] Ω, A.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ w.asIdeal)) s⁻¹ →
      PolyKillsAt K ρ A s P

variable {K ρ} {A : ValuationSubring Ω} {s : Ω ≃ₐ[K] Ω} {P Q : (PadicAlgCl ℓ)[X]}

/-! ### Characteristic lemmas -/

/-- Unfolding of `TauCeti.GaloisRep.IsGoodAt`. -/
theorem isGoodAt_iff :
    IsGoodAt K ρ A ↔
      (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
      ∀ L : PadicPlaceEmbedding ℓ A,
        IsMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  Iff.rfl

/-- If `ρ` is good at `A` and `ℓ` is a unit at `A`, then `ρ` is trivial on `I_A`. -/
theorem IsGoodAt.eq_one_of_mem_inertiaGroup (h : IsGoodAt K ρ A)
    (hℓ : A.valuation (ℓ : Ω) = 1) {s : Ω ≃ₐ[K] Ω} (hs : s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω)) :
    ρ s = 1 :=
  h.1 hℓ s hs

/-- If `ρ` is good at `A`, then `ρ|_{D_A}` is `B_max`-admissible along every local datum at `A`. -/
theorem IsGoodAt.isMaxAdmissible (h : IsGoodAt K ρ A) (L : PadicPlaceEmbedding ℓ A) :
    IsMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  h.2 L

/-- Away from `ℓ`, `ρ` is good at `A` if and only if it is trivial on `I_A`. -/
theorem isGoodAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) :
    IsGoodAt K ρ A ↔ ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1 := by
  have := PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one hℓ
  exact ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, fun L ↦ isEmptyElim L⟩⟩

/-- Unfolding of `TauCeti.GaloisRep.IsFiniteTypeAt`. -/
theorem isFiniteTypeAt_iff :
    IsFiniteTypeAt K ρ A ↔
      (A.valuation (ℓ : Ω) = 1 →
        ∀ᶠ s : Ω ≃ₐ[K] Ω in 𝓝 1, s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
      ∀ L : PadicPlaceEmbedding ℓ A,
        IsPotentiallyMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  Iff.rfl

/-- If `ρ` is of finite type at `A` and `ℓ` is a unit at `A`, then `ρ` is trivial on `I_A` near
`1`. -/
theorem IsFiniteTypeAt.eventually_eq_one_of_mem_inertiaGroup (h : IsFiniteTypeAt K ρ A)
    (hℓ : A.valuation (ℓ : Ω) = 1) :
    ∀ᶠ s : Ω ≃ₐ[K] Ω in 𝓝 1, s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1 :=
  h.1 hℓ

/-- If `ρ` is of finite type at `A`, then `ρ|_{D_A}` is potentially `B_max`-admissible along every
local datum at `A`. -/
theorem IsFiniteTypeAt.isPotentiallyMaxAdmissible (h : IsFiniteTypeAt K ρ A)
    (L : PadicPlaceEmbedding ℓ A) :
    IsPotentiallyMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  h.2 L

/-- Away from `ℓ`, `ρ` is of finite type at `A` if and only if it is trivial on `I_A` near `1`. -/
theorem isFiniteTypeAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) :
    IsFiniteTypeAt K ρ A ↔
      ∀ᶠ s : Ω ≃ₐ[K] Ω in 𝓝 1, s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1 := by
  have := PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one hℓ
  exact ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, fun L ↦ isEmptyElim L⟩⟩

/-- Every good representation at `A` is of finite type at `A`. -/
theorem IsGoodAt.isFiniteTypeAt (h : IsGoodAt K ρ A) : IsFiniteTypeAt K ρ A :=
  ⟨fun hℓ ↦ Filter.Eventually.of_forall (h.1 hℓ),
    fun L ↦ (h.2 L).potentiallyMaxAdmissible⟩

/-- Unfolding of `TauCeti.GaloisRep.PolyKillsAt`. -/
theorem polyKillsAt_iff :
    PolyKillsAt K ρ A s P ↔
      (A.valuation (ℓ : Ω) = 1 → Polynomial.aeval (ρ s) P = 0) ∧
      ∀ (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K) (k : ℕ),
        IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) k →
          IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ k P :=
  Iff.rfl

/-- If `P` kills `s` at `A` and `ℓ` is a unit at `A`, then `P(ρ s) = 0`. -/
theorem PolyKillsAt.aeval_eq_zero (h : PolyKillsAt K ρ A s P) (hℓ : A.valuation (ℓ : Ω) = 1) :
    Polynomial.aeval (ρ s) P = 0 :=
  h.1 hℓ

/-- If `P` kills `s` at `A`, then `P` kills `(⟨s, hs⟩, k)` on the periods of `ρ|_{D_A}` for every
local datum `L` and Weil pair `(L.toGal K ⟨s, hs⟩, k)`. -/
theorem PolyKillsAt.isKilledBy (h : PolyKillsAt K ρ A s P) (L : PadicPlaceEmbedding ℓ A)
    {hs : s ∈ A.decompositionSubgroup K} {k : ℕ} (hk : IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) k) :
    IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ k P :=
  h.2 L hs k hk

/-- Away from `ℓ`, `P` kills `s` at `A` if and only if `P(ρ s) = 0`. -/
theorem polyKillsAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) :
    PolyKillsAt K ρ A s P ↔ Polynomial.aeval (ρ s) P = 0 := by
  have := PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one hℓ
  exact ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, fun L ↦ isEmptyElim L⟩⟩

/-- If `P` kills `s` at `A`, then any left multiple `Q * P` kills `s` at `A`. -/
theorem PolyKillsAt.mul_left (h : PolyKillsAt K ρ A s P) (Q : (PadicAlgCl ℓ)[X]) :
    PolyKillsAt K ρ A s (Q * P) := by
  refine ⟨fun hℓ ↦ by rw [map_mul, h.1 hℓ, mul_zero], fun L hs k hk ↦ ?_⟩
  have hkilled := h.2 L hs k hk
  refine hkilled.isLinearFrob.isKilledBy hkilled.isPotentiallyMaxAdmissible ?_
  have hcomm : ∀ a : PadicAlgCl ℓ,
      Commute (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V a)
        (linearFrob (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ k) := by
    intro a
    refine LinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, baseChangeToModuleEnd_apply]
    exact hkilled.isLinearFrob.baseChange_apply (f := Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] V a)
      hkilled.isLinearFrob hkilled.isPotentiallyMaxAdmissible
      (Filter.Eventually.of_forall fun g v ↦ by
        simp [Representation.restrictScalars_apply, decompRep])
      (fun v ↦ by simp [Representation.restrictScalars_apply, decompRep]) x
  rw [Polynomial.eval₂_mul_noncomm _ _ (fun k ↦ hcomm (P.coeff k)), hkilled.eval₂_eq_zero, mul_zero]

/-- If `P` kills `s` at `A`, then any right multiple `P * Q` kills `s` at `A`. -/
theorem PolyKillsAt.mul_right (h : PolyKillsAt K ρ A s P) (Q : (PadicAlgCl ℓ)[X]) :
    PolyKillsAt K ρ A s (P * Q) := by
  rw [mul_comm]
  exact h.mul_left Q

/-- If `P` divides `Q` and `P` kills `s` at `A`, then `Q` kills `s` at `A`. -/
theorem PolyKillsAt.of_dvd (h : PolyKillsAt K ρ A s P) (hdvd : P ∣ Q) :
    PolyKillsAt K ρ A s Q := by
  obtain ⟨R, rfl⟩ := hdvd
  exact h.mul_right R

/-- Unfolding of `TauCeti.GaloisRep.IsSphericalAbove`. -/
theorem isSphericalAbove_iff {w : HeightOneSpectrum (𝓞 K)}
    {ι : ℂ ≃+* PadicAlgCl ℓ} {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ} :
    IsSphericalAbove K ρ w ι R J P ↔
      ∀ ⦃A : ValuationSubring Ω⦄, A.LiesOver w →
        IsGoodAt K ρ A ∧
        JumpsRelAt K ρ A ι R J ∧
        ∀ s : Ω ≃ₐ[K] Ω, A.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ w.asIdeal)) s⁻¹ →
          PolyKillsAt K ρ A s P :=
  Iff.rfl

/-- If `ρ` is spherical above `w`, then `ρ` is good at every place `A` over `w`. -/
theorem IsSphericalAbove.isGoodAt {w : HeightOneSpectrum (𝓞 K)}
    {ι : ℂ ≃+* PadicAlgCl ℓ} {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ}
    (h : IsSphericalAbove K ρ w ι R J P) (hA : A.LiesOver w) : IsGoodAt K ρ A :=
  (h hA).1

/-- If `ρ` is spherical above `w`, then its jumps at every place `A` over `w` are related to `J`
by `R`. -/
theorem IsSphericalAbove.jumpsRelAt {w : HeightOneSpectrum (𝓞 K)}
    {ι : ℂ ≃+* PadicAlgCl ℓ} {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ}
    (h : IsSphericalAbove K ρ w ι R J P) (hA : A.LiesOver w) : JumpsRelAt K ρ A ι R J :=
  (h hA).2.1

/-- If `ρ` is spherical above `w`, then `P` kills every geometric Frobenius element at every place
`A` over `w`. -/
theorem IsSphericalAbove.polyKillsAt {w : HeightOneSpectrum (𝓞 K)}
    {ι : ℂ ≃+* PadicAlgCl ℓ} {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ}
    (h : IsSphericalAbove K ρ w ι R J P) (hA : A.LiesOver w)
    (hs : A.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ w.asIdeal)) s⁻¹) :
    PolyKillsAt K ρ A s P :=
  (h hA).2.2 s hs

/-! ### Passage to quotients and equivalences of representations -/

section Functoriality

variable {W : Type*} [AddCommGroup W] [Module (PadicAlgCl ℓ) W] [Module ℤ_[ℓ] W]
  [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) W] {ρ' : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) W}

/-- Goodness at `A` passes to quotients: it is preserved along any surjective equivariant
`ℚ_ℓᵃˡᵍ`-linear map. -/
theorem IsGoodAt.of_surjective (h : IsGoodAt K ρ A) (f : V →ₗ[PadicAlgCl ℓ] W)
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hsurj : Function.Surjective f) : IsGoodAt K ρ' A := by
  refine ⟨fun hℓ s hs ↦ ?_, fun L ↦ ?_⟩
  · ext w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← hf s v, h.1 hℓ s hs, one_apply_eq_self, one_apply_eq_self]
  · exact (h.2 L).of_surjective (f.restrictScalars ℤ_[ℓ])
      (fun g v ↦ by
        simp only [Representation.restrictScalars_apply, decompRep, MonoidHom.comp_apply,
          Subgroup.coe_subtype, LinearMap.restrictScalars_apply]
        exact hf g.val v)
      hsurj

/-- Finite type at `A` passes to quotients: it is preserved along any surjective equivariant
`ℚ_ℓᵃˡᵍ`-linear map. -/
theorem IsFiniteTypeAt.of_surjective (h : IsFiniteTypeAt K ρ A) (f : V →ₗ[PadicAlgCl ℓ] W)
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hsurj : Function.Surjective f) :
    IsFiniteTypeAt K ρ' A := by
  refine ⟨fun hℓ ↦ (h.1 hℓ).mono fun s hs hI ↦ ?_, fun L ↦ ?_⟩
  · ext w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← hf s v, hs hI, one_apply_eq_self, one_apply_eq_self]
  · exact (h.2 L).of_surjective (f.restrictScalars ℤ_[ℓ])
      (Filter.Eventually.of_forall fun g v ↦ by
        simp only [Representation.restrictScalars_apply, decompRep, MonoidHom.comp_apply,
          Subgroup.coe_subtype, LinearMap.restrictScalars_apply]
        exact hf g.val v)
      hsurj

/-- Polynomial killing at `A` is preserved by a `ℚ_ℓᵃˡᵍ`-linear equivalence of representations. -/
theorem PolyKillsAt.of_equiv (h : PolyKillsAt K ρ A s P) (e : V ≃ₗ[PadicAlgCl ℓ] W)
    (he : ∀ g v, e (ρ g v) = ρ' g (e v)) : PolyKillsAt K ρ' A s P := by
  refine ⟨fun hℓ ↦ ?_, fun L hs k hk ↦ ?_⟩
  · have hconj : (e.conjAlgEquiv (PadicAlgCl ℓ) : _ →ₐ[PadicAlgCl ℓ] _) (ρ s) = ρ' s := by
      ext w
      simp [he s (e.symm w)]
    rw [← hconj, Polynomial.aeval_algHom_apply, h.1 hℓ, map_zero]
  · exact (h.2 L hs k hk).of_linearEquiv (e.restrictScalars ℤ_[ℓ])
      (Filter.Eventually.of_forall fun g v ↦ by
        simp only [Representation.restrictScalars_apply, decompRep, MonoidHom.comp_apply,
          Subgroup.coe_subtype, LinearEquiv.restrictScalars_apply]
        exact he g.val v)
      (fun v ↦ by
        simp only [Representation.restrictScalars_apply, decompRep, MonoidHom.comp_apply,
          Subgroup.coe_subtype, LinearEquiv.restrictScalars_apply]
        exact he s v)
      (fun a v ↦ e.map_smul a v)

end Functoriality

/-! ### Witnesses on the trivial representation -/

omit [Normal K Ω] [IsAlgClosed Ω] in
private theorem restrictScalars_decompRep_trivial :
    (decompRep K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A).restrictScalars ℤ_[ℓ] =
      Representation.trivial ℤ_[ℓ] (A.decompositionSubgroup K) V := by
  ext g v
  simp [decompRep, Representation.restrictScalars_apply]

/-- The trivial representation is good at every place `A`. -/
theorem isGoodAt_trivial :
    IsGoodAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A :=
  ⟨fun _ _ _ ↦ rfl, fun L ↦ by
    rw [restrictScalars_decompRep_trivial]
    exact isMaxAdmissible_trivial (L.toGal K)⟩

/-- The trivial representation is of finite type at every place `A`. -/
theorem isFiniteTypeAt_trivial :
    IsFiniteTypeAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A :=
  isGoodAt_trivial.isFiniteTypeAt

/-- Away from `ℓ`, every polynomial vanishing at `1` kills every `s ∈ Gal(Ω/K)` on the trivial
representation. -/
theorem polyKillsAt_trivial_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1)
    (hP : P.eval 1 = 0) :
    PolyKillsAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A s P :=
  (polyKillsAt_iff_of_valuation_eq_one hℓ).2 <| by
    have h1 : Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V s = 1 := rfl
    rw [h1, Polynomial.aeval_def, Polynomial.eval₂_at_one, hP, map_zero]

/-- For a finite place `w` of a number field `K` not dividing `ℓ`, the trivial representation on a
finite-dimensional `ℚ_ℓᵃˡᵍ`-space `V` is spherical above `w` with jumps `0` (of multiplicity
`dim V`) and any polynomial vanishing at `1`. -/
theorem isSphericalAbove_trivial_of_notMem [NumberField K] [Module.Finite (PadicAlgCl ℓ) V]
    {w : HeightOneSpectrum (𝓞 K)} (hw : (ℓ : 𝓞 K) ∉ w.asIdeal) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (hP : P.eval 1 = 0) :
    IsSphericalAbove K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) w ι Eq
      (fun _ ↦ Multiset.replicate (Module.finrank (PadicAlgCl ℓ) V) 0) P := by
  intro A hA
  have hℓ : A.valuation (ℓ : Ω) = 1 := by
    have h1 : (algebraMap (𝓞 K) Ω (ℓ : 𝓞 K)) ∉ A.nonunits :=
      mt ((ValuationSubring.liesOver_iff A).1 hA (ℓ : 𝓞 K)).1 hw
    rw [map_natCast, ValuationSubring.mem_nonunits_iff, not_lt] at h1
    exact le_antisymm ((A.valuation_le_one_iff _).2 (natCast_mem A ℓ)) h1
  exact ⟨isGoodAt_trivial, hasJumpsAt_trivial,
    fun _ _ ↦ polyKillsAt_trivial_of_valuation_eq_one hℓ hP⟩

end TauCeti.GaloisRep
