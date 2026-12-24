/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.FiniteExtension
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Local conditions on `ℓ`-adic Galois representations

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `ρ` a representation of
`Gal(Ω/K)` over `ℚ_ℓᵃˡᵍ` and `A` a place of `Ω` (a valuation subring). A local datum at `A` is an
embedding of `Ω` into `ℚ_ℓᵃˡᵍ` inducing `A` (`TauCeti.GaloisRep.PadicPlaceEmbedding`), through
which the decomposition group of `A` maps to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. This file defines the conditions on
`ρ` at `A` that describe Galois representations attached to automorphic forms. Above `ℓ`, *good*
means crystalline (`TauCeti.GaloisRep.IsCrystalline`) and *of finite type* means potentially
crystalline (`TauCeti.GaloisRep.IsPotentiallyCrystalline`), both defined with the period ring
`B_max`; the classical definitions use `B_cris`, and the comparison is not proved here.

## Main definitions

* `TauCeti.GaloisRep.IsGoodAt K ρ A`: `ρ` is unramified at `A` when `ℓ` is a unit at `A`, and
  crystalline along every local datum at `A`.
* `TauCeti.GaloisRep.IsFiniteTypeAt K ρ A`: `ρ` is trivial on the inertia elements near `1` when
  `ℓ` is a unit at `A`, and potentially crystalline along every local datum at `A`.
* `TauCeti.GaloisRep.PolyKillsAt K ρ A s P`: `P (ρ s) = 0` when `ℓ` is a unit at `A`, and `P`
  kills `(s, m)` (`TauCeti.GaloisRep.IsKilledBy`) for every Weil pair `(s, m)` along every local
  datum at `A`.

## Main results

* `TauCeti.GaloisRep.isGoodAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.isFiniteTypeAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.polyKillsAt_iff_of_valuation_eq_one`: at a place where `ℓ` is a unit there are
  no local data, so the conditions say that `ρ` is trivial on inertia, that it is trivial on the
  inertia elements near `1`, and that `P (ρ s) = 0`.
* `TauCeti.GaloisRep.isGoodAt_iff_isMaxAdmissible`,
  `TauCeti.GaloisRep.isFiniteTypeAt_iff_isPotentiallyMaxAdmissible`: the `B_max` criteria, good
  means that the periods span along every local datum, and, for finite-dimensional `ρ`, finite type
  means that the periods fixed near `1` span.
* `TauCeti.GaloisRep.isGoodAt_trivial`: the trivial representation is good at every place.
* `TauCeti.GaloisRep.IsFiniteTypeAt.exists_finiteDimensional`: a representation of finite type at
  `A` is, along every local datum at `A`, `B_max`-admissible over one finite extension of `ℚ_ℓ`.
* `TauCeti.GaloisRep.PolyKillsAt.exists_linearFrob`: along every local datum at `A`, a polynomial
  that kills `s` vanishes at a linear Frobenius of `s`.

## References

Adapted from `New.GaloisRep.IsGoodAt`, `New.GaloisRep.IsFiniteTypeAt` and
`New.GaloisRep.PolyKillsAt` in `src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
representation takes values in `GL_m(ℚ_ℓᵃˡᵍ)` and the local data are instances; here it is a
`Representation` on any `ℚ_ℓᵃˡᵍ`-module and the local data are quantified.
-/

public section

noncomputable section

open Topology Filter Polynomial
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V]
  (ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) (A : ValuationSubring Ω)

/-- `ρ` is **good** at the place `A` of `Ω`: it is trivial on the inertia group of `A` when `ℓ` is a
unit at `A`, and its restriction to the decomposition group of `A` is crystalline along every
local datum at `A`. -/
def IsGoodAt : Prop :=
  (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- Restate the two defining clauses of `IsGoodAt`. -/
theorem isGoodAt_iff : IsGoodAt K ρ A ↔
  (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  Iff.rfl

/-- **The `B_max` criterion for good reduction.** `ρ` is good at `A` if and only if it is trivial on
inertia when `ℓ` is a unit at `A`, and `B_max`-admissible along every local datum at `A`. -/
theorem isGoodAt_iff_isMaxAdmissible : IsGoodAt K ρ A ↔
    (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
      ∀ L : PadicPlaceEmbedding ℓ A,
        IsMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  and_congr_right' (forall_congr' fun _ ↦ isCrystalline_iff_isMaxAdmissible)

/-- `ρ` is **of finite type** at `A`: it is trivial on the inertia elements near `1` when `ℓ` is a
unit at `A`, and its restriction to the decomposition group of `A` is potentially crystalline,
that is, crystalline over one finite extension of `ℚ_ℓ`, along every local datum at `A`. -/
def IsFiniteTypeAt : Prop :=
  (A.valuation (ℓ : Ω) = 1 →
      ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[K] Ω), s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsPotentiallyCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- Restate the two defining clauses of `IsFiniteTypeAt`. -/
theorem isFiniteTypeAt_iff : IsFiniteTypeAt K ρ A ↔
  (A.valuation (ℓ : Ω) = 1 →
      ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[K] Ω), s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsPotentiallyCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  Iff.rfl

/-- **The `B_max` criterion for finite type.** A finite-dimensional `ρ` is of finite type at `A` if
and only if it is trivial on the inertia elements near `1` when `ℓ` is a unit at `A`, and
potentially `B_max`-admissible along every local datum at `A`. -/
theorem isFiniteTypeAt_iff_isPotentiallyMaxAdmissible [Module.Finite (PadicAlgCl ℓ) V] :
    IsFiniteTypeAt K ρ A ↔
      (A.valuation (ℓ : Ω) = 1 →
        ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[K] Ω), s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
      ∀ L : PadicPlaceEmbedding ℓ A,
        IsPotentiallyMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  and_congr_right' (forall_congr' fun _ ↦ isPotentiallyCrystalline_iff_isPotentiallyMaxAdmissible)

/-- The polynomial `P` **kills** `s` at `A` for `ρ`: `P (ρ s) = 0` when `ℓ` is a unit at `A`, and,
for every local datum at `A`, if `s` lies in the decomposition group, `P` kills `(s, m)`
(`TauCeti.GaloisRep.IsKilledBy`) for every Weil pair `(j s, m)`. -/
def PolyKillsAt (s : Ω ≃ₐ[K] Ω) (P : (PadicAlgCl ℓ)[X]) : Prop :=
  (A.valuation (ℓ : Ω) = 1 → aeval (ρ s) P = 0) ∧
    ∀ (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K) (m : ℕ),
      IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) m →
        IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ m P

/-- Restate the two defining clauses of `PolyKillsAt`. -/
theorem polyKillsAt_iff (s : Ω ≃ₐ[K] Ω) (P : (PadicAlgCl ℓ)[X]) : PolyKillsAt K ρ A s P ↔
  (A.valuation (ℓ : Ω) = 1 → aeval (ρ s) P = 0) ∧
    ∀ (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K) (m : ℕ),
      IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) m →
        IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ m P :=
  Iff.rfl

variable {K ρ A} in
/-- Good reduction gives `B_max`-admissibility for every local datum. -/
theorem IsGoodAt.isMaxAdmissible (h : IsGoodAt K ρ A) (L : PadicPlaceEmbedding ℓ A) :
    IsMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  (h.2 L).isMaxAdmissible

variable {K ρ A} in
/-- Finite type gives potential `B_max`-admissibility for every local datum. -/
theorem IsFiniteTypeAt.isPotentiallyMaxAdmissible (h : IsFiniteTypeAt K ρ A)
    (L : PadicPlaceEmbedding ℓ A) :
    IsPotentiallyMaxAdmissible (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) :=
  (h.2 L).isPotentiallyMaxAdmissible

variable {K ρ A} in
/-- The local polynomial condition gives annihilation on the periods of each Weil pair. -/
theorem PolyKillsAt.isKilledBy {s : Ω ≃ₐ[K] Ω} {P : (PadicAlgCl ℓ)[X]}
    (h : PolyKillsAt K ρ A s P) (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K)
    (m : ℕ) (hm : IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) m) :
    IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ m P :=
  (polyKillsAt_iff K ρ A s P).1 h |>.2 L hs m hm

variable {K ρ A} in
/-- A representation that is good at `A` is of finite type at `A`. -/
theorem IsGoodAt.isFiniteTypeAt (h : IsGoodAt K ρ A) : IsFiniteTypeAt K ρ A :=
  ⟨fun hℓ ↦ Filter.Eventually.of_forall fun s hs ↦ h.1 hℓ s hs,
    fun L ↦ (h.2 L).isPotentiallyCrystalline⟩

variable {K ρ A} in
/-- At a place where `ℓ` is a unit, `ρ` is good if and only if it is trivial on inertia. -/
theorem isGoodAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) :
    IsGoodAt K ρ A ↔ ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1 :=
  ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, (isEmpty_padicPlaceEmbedding hℓ).elim⟩⟩

variable {K ρ A} in
/-- At a place where `ℓ` is a unit, `ρ` is of finite type if and only if it is trivial on the
inertia elements near `1`. -/
theorem isFiniteTypeAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) :
    IsFiniteTypeAt K ρ A ↔
      ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[K] Ω), s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1 :=
  ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, (isEmpty_padicPlaceEmbedding hℓ).elim⟩⟩

variable {K ρ A} in
/-- At a place where `ℓ` is a unit, `P` kills `s` if and only if `P (ρ s) = 0`. -/
theorem polyKillsAt_iff_of_valuation_eq_one (hℓ : A.valuation (ℓ : Ω) = 1) {s : Ω ≃ₐ[K] Ω}
    {P : (PadicAlgCl ℓ)[X]} : PolyKillsAt K ρ A s P ↔ aeval (ρ s) P = 0 :=
  ⟨fun h ↦ h.1 hℓ, fun h ↦ ⟨fun _ ↦ h, (isEmpty_padicPlaceEmbedding hℓ).elim⟩⟩

variable (V) in
/-- The trivial representation is good at every place. -/
theorem isGoodAt_trivial :
    IsGoodAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A := by
  refine ⟨fun _ s _ ↦ LinearMap.ext fun v ↦ Representation.trivial_apply _ _ v, fun L ↦ ?_⟩
  have h : (decompRep K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A).restrictScalars
      ℤ_[ℓ] = Representation.trivial ℤ_[ℓ] (A.decompositionSubgroup K) V := by
    ext g v
    simp [Representation.restrictScalars_apply]
  rw [h]
  exact isCrystalline_trivial _

variable {K ρ A} in
/-- A representation of finite type at `A` becomes `B_max`-admissible, along a local datum at `A`,
over one finite extension `L'` of `ℚ_ℓ`: on the elements of the decomposition group of `A` that map
to `Gal(ℚ_ℓᵃˡᵍ/L')`. -/
theorem IsFiniteTypeAt.exists_finiteDimensional (h : IsFiniteTypeAt K ρ A)
    (L : PadicPlaceEmbedding ℓ A) :
    ∃ L' : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L' ∧
      IsMaxAdmissible ((L.toGal K).comp (L'.fixingSubgroup.comap (L.toGal K)).subtype)
        (((decompRep K ρ A).restrictScalars ℤ_[ℓ]).comp
          (L'.fixingSubgroup.comap (L.toGal K)).subtype) := by
  obtain ⟨L', hL', hc⟩ := isPotentiallyCrystalline_iff.1 (h.2 L)
  exact ⟨L', hL', hc.isMaxAdmissible⟩

variable {K ρ A} in
/-- If `P` kills `s` at `A`, then, along every local datum at `A` and for every Weil pair `(s, m)`,
there is a linear Frobenius of `(s, m)`, and `P` vanishes at it. -/
theorem PolyKillsAt.exists_linearFrob {s : Ω ≃ₐ[K] Ω} {P : (PadicAlgCl ℓ)[X]}
    (h : PolyKillsAt K ρ A s P) (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K)
    {m : ℕ} (hm : IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) m) :
    ∃ β, IsLinearFrob (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ m β ∧
      P.eval₂ (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V) β = 0 :=
  (isKilledBy_iff_exists.1 (h.2 L hs m hm)).2

end TauCeti.GaloisRep
