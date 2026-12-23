/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Crystalline
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Local conditions on `ℓ`-adic Galois representations

Let `K` be a field, `Ω` an algebraically closed normal extension of `K`, `ρ` a representation of
`Gal(Ω/K)` over `ℚ_ℓᵃˡᵍ` and `A` a place of `Ω` (a valuation subring). A local datum at `A` is an
embedding of `Ω` into `ℚ_ℓᵃˡᵍ` inducing `A` (`TauCeti.GaloisRep.PadicPlaceEmbedding`), through
which the decomposition group of `A` maps to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`. This file defines the conditions on
`ρ` at `A` that describe Galois representations attached to automorphic forms, in terms of the
crystalline conditions of `TauCeti.GaloisRep.IsCrystalline`.

## Main definitions

* `TauCeti.GaloisRep.IsGoodAt K ρ A`: `ρ` is unramified at `A` when `ℓ` is a unit at `A`, and
  crystalline along every local datum at `A`.
* `TauCeti.GaloisRep.IsFiniteTypeAt K ρ A`: `ρ` is trivial on the inertia elements near `1` when
  `ℓ` is a unit at `A`, and potentially crystalline along every local datum at `A`.
* `TauCeti.GaloisRep.PolyKillsAt K ρ A s P`: `P (ρ s) = 0` when `ℓ` is a unit at `A`, and `P`
  kills `(s, m)` (`TauCeti.GaloisRep.IsKilledBy`) for every Weil pair `(s, m)` along every local
  datum at `A`.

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

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V]
  (ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) (A : ValuationSubring Ω)

/-- `ρ` is **good** at the place `A` of `Ω`: it is trivial on the inertia group of `A` when `ℓ` is a
unit at `A`, and its restriction to the decomposition group of `A` is crystalline along every local
datum at `A`. -/
def IsGoodAt : Prop :=
  (A.valuation (ℓ : Ω) = 1 → ∀ s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω), ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- `ρ` is **of finite type** at `A`: it is trivial on the inertia elements near `1` when `ℓ` is a
unit at `A`, and its restriction to the decomposition group of `A` is potentially crystalline
along every local datum at `A`. -/
def IsFiniteTypeAt : Prop :=
  (A.valuation (ℓ : Ω) = 1 →
      ∀ᶠ s in 𝓝 (1 : Ω ≃ₐ[K] Ω), s ∈ A.inertiaGroup (Ω ≃ₐ[K] Ω) → ρ s = 1) ∧
    ∀ L : PadicPlaceEmbedding ℓ A,
      IsPotentiallyCrystalline (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ])

/-- The polynomial `P` **kills** `s` at `A` for `ρ`: `P (ρ s) = 0` when `ℓ` is a unit at `A`, and,
for every local datum at `A`, if `s` lies in the decomposition group, `P` kills `(s, m)`
(`TauCeti.GaloisRep.IsKilledBy`) for every Weil pair `(j s, m)`. -/
def PolyKillsAt (s : Ω ≃ₐ[K] Ω) (P : (PadicAlgCl ℓ)[X]) : Prop :=
  (A.valuation (ℓ : Ω) = 1 → aeval (ρ s) P = 0) ∧
    ∀ (L : PadicPlaceEmbedding ℓ A) (hs : s ∈ A.decompositionSubgroup K) (m : ℕ),
      IsWeilPair ℓ (L.toGal K ⟨s, hs⟩) m →
        IsKilledBy (L.toGal K) ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ⟨s, hs⟩ m P

variable {K ρ A} in
/-- A representation that is good at `A` is of finite type at `A`. -/
theorem IsGoodAt.isFiniteTypeAt (h : IsGoodAt K ρ A) : IsFiniteTypeAt K ρ A :=
  ⟨fun hℓ ↦ Filter.Eventually.of_forall fun s hs ↦ h.1 hℓ s hs,
    fun L ↦ (h.2 L).isPotentiallyCrystalline⟩

end TauCeti.GaloisRep
