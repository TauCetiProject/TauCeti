/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Functoriality
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.WeilPair
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup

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
(`TauCeti.GaloisRep.IsGoodAt.isFiniteTypeAt`). Goodness and finite type pass to `ℤ_[ℓ]`-linear
quotients (`TauCeti.GaloisRep.IsGoodAt.of_surjective`,
`TauCeti.GaloisRep.IsFiniteTypeAt.of_surjective`), needing equivariance only on `D_A`
(respectively, near `1` in `D_A`), and `PolyKillsAt` is preserved by `ℚ_ℓᵃˡᵍ`-linear equivalences
(`TauCeti.GaloisRep.PolyKillsAt.of_equiv`) that are equivariant near `1` in `D_A` and separately
at `s`.

The trivial representation is good and of finite type at every place
(`TauCeti.GaloisRep.isGoodAt_trivial`, `TauCeti.GaloisRep.isFiniteTypeAt_trivial`). Away from `ℓ`,
it is killed by every polynomial `P` with `P(1) = 0`
(`TauCeti.GaloisRep.polyKillsAt_trivial_of_valuation_eq_one`) and is spherical above `w ∤ ℓ` for
every such `P` and any prescribed jumps (`TauCeti.GaloisRep.isSphericalAbove_trivial_of_notMem`).

## Main definitions

* `TauCeti.GaloisRep.IsGoodAt`: unramified away from `ℓ`, `B_max`-admissible above `ℓ`.
* `TauCeti.GaloisRep.IsFiniteTypeAt`: locally trivial on inertia away from `ℓ`, potentially
  `B_max`-admissible above `ℓ`.
* `TauCeti.GaloisRep.PolyKillsAt`: `P` kills `s` at `A`.
* `TauCeti.GaloisRep.IsSphericalAbove`: good, prescribed jumps, and `P` kills geometric Frobenii
  above a finite place `w`.

## Main results

* `TauCeti.GaloisRep.IsGoodAt.isFiniteTypeAt`: goodness implies finite type.
* `TauCeti.GaloisRep.isGoodAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.isFiniteTypeAt_iff_of_valuation_eq_one`,
  `TauCeti.GaloisRep.polyKillsAt_iff_of_valuation_eq_one`: away from `ℓ`, only the first clause
  remains.
* `TauCeti.GaloisRep.PolyKillsAt.of_dvd`, `TauCeti.GaloisRep.PolyKillsAt.mul_left`,
  `TauCeti.GaloisRep.PolyKillsAt.mul_right`: multiples of a killing polynomial also kill `s`.
* `TauCeti.GaloisRep.IsGoodAt.of_surjective`, `TauCeti.GaloisRep.IsFiniteTypeAt.of_surjective`,
  `TauCeti.GaloisRep.PolyKillsAt.of_equiv`: passage to `ℤ_[ℓ]`-linear quotients and invariance
  under `ℚ_ℓᵃˡᵍ`-linear equivalences of representations.
* `TauCeti.GaloisRep.isGoodAt_trivial`, `TauCeti.GaloisRep.isFiniteTypeAt_trivial`,
  `TauCeti.GaloisRep.polyKillsAt_trivial_of_valuation_eq_one`,
  `TauCeti.GaloisRep.polyKillsAt_trivial`,
  `TauCeti.GaloisRep.isSphericalAbove_trivial_of_notMem`: witnesses on the trivial representation.

## Provenance

Adapted from `New.GaloisRep.IsGoodAt`, `New.GaloisRep.IsFiniteTypeAt`,
`New.GaloisRep.PolyKillsAt` and `New.GaloisRep.IsSphericalAbove` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
for arbitrary `ℚ_ℓᵃˡᵍ`-representations of `Gal(Ω/K)` in the style of
`TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Place/Padic/Jumps.lean`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Polynomial Topology ValuationSubring
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.GaloisRep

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
    exact hkilled.isLinearFrob.baseChange_apply (f := DistribSMul.toLinearMap ℤ_[ℓ] V a)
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

/-- Goodness at `A` passes to quotients: it is preserved along any surjective `ℤ_[ℓ]`-linear map
that is equivariant for the decomposition group `D_A`. -/
theorem IsGoodAt.of_surjective (h : IsGoodAt K ρ A) (f : V →ₗ[ℤ_[ℓ]] W)
    (hf : ∀ (g : A.decompositionSubgroup K) v, f (ρ g v) = ρ' g (f v))
    (hsurj : Function.Surjective f) : IsGoodAt K ρ' A := by
  refine ⟨fun hℓ s hs ↦ ?_, fun L ↦ ?_⟩
  · have hker := (f.intertwiningMap_of_isIntertwiningMap
      ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) ((decompRep K ρ' A).restrictScalars ℤ_[ℓ])
      (by simpa [Representation.restrictScalars_apply] using hf)).ker_le_ker_of_surjective hsurj
    obtain ⟨g, -, rfl⟩ := A.inertiaGroup_algEquiv_eq_map_inertiaSubgroup.le hs
    have hρg : ρ g = 1 := h.1 hℓ _ hs
    have hg : ((decompRep K ρ A).restrictScalars ℤ_[ℓ]) g = 1 :=
      LinearMap.ext fun v ↦ by simp [Representation.restrictScalars_apply, decompRep, hρg]
    exact LinearMap.ext fun w ↦ by
      simpa [Representation.restrictScalars_apply, decompRep] using
        LinearMap.congr_fun (hker (x := g) hg) w
  · exact (h.2 L).of_surjective f
      (by simpa [Representation.restrictScalars_apply] using hf) hsurj

/-- Finite type at `A` passes to quotients: it is preserved along any surjective `ℤ_[ℓ]`-linear
map that is equivariant for the elements of the decomposition group `D_A` near `1`. -/
theorem IsFiniteTypeAt.of_surjective (h : IsFiniteTypeAt K ρ A) (f : V →ₗ[ℤ_[ℓ]] W)
    (hf : ∀ᶠ g : A.decompositionSubgroup K in 𝓝 1, ∀ v, f (ρ g v) = ρ' g (f v))
    (hsurj : Function.Surjective f) : IsFiniteTypeAt K ρ' A := by
  refine ⟨fun hℓ ↦ ?_, fun L ↦ ?_⟩
  · rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hf
    filter_upwards [h.1 hℓ, hf] with s hs hfs hI
    obtain ⟨g, -, rfl⟩ := A.inertiaGroup_algEquiv_eq_map_inertiaSubgroup.le hI
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj w
    have hg : ρ g = 1 := hs hI
    simpa [hg] using (hfs g rfl v).symm
  · rw [L.nhds_one_eq_comap_toGal K] at hf
    exact (h.2 L).of_surjective f
      (hf.mono fun g hg v ↦ by simpa [Representation.restrictScalars_apply] using hg v) hsurj

/-- Polynomial killing of `s` at `A` is preserved by a `ℚ_ℓᵃˡᵍ`-linear equivalence that is
equivariant at `s` and for the elements of the decomposition group `D_A` near `1`. -/
theorem PolyKillsAt.of_equiv (h : PolyKillsAt K ρ A s P) (e : V ≃ₗ[PadicAlgCl ℓ] W)
    (he : ∀ᶠ g : A.decompositionSubgroup K in 𝓝 1, ∀ v, e (ρ g v) = ρ' g (e v))
    (hs : ∀ v, e (ρ s v) = ρ' s (e v)) : PolyKillsAt K ρ' A s P := by
  refine ⟨fun hℓ ↦ ?_, fun L hsA k hk ↦ ?_⟩
  · have hconj : (e.conjAlgEquiv (PadicAlgCl ℓ) : _ →ₐ[PadicAlgCl ℓ] _) (ρ s) = ρ' s := by
      ext w
      simp [hs (e.symm w)]
    rw [← hconj, Polynomial.aeval_algHom_apply, h.1 hℓ, map_zero]
  · rw [L.nhds_one_eq_comap_toGal K] at he
    exact (h.2 L hsA k hk).of_linearEquiv (e.restrictScalars ℤ_[ℓ])
      (he.mono fun g hg v ↦ by simpa [Representation.restrictScalars_apply] using hg v)
      (by simpa [Representation.restrictScalars_apply] using hs) (fun a v ↦ e.map_smul a v)

end Functoriality

/-! ### Witnesses on the trivial representation -/

omit [Normal K Ω] [IsAlgClosed Ω] in
private theorem restrictScalars_decompRep_trivial :
    (decompRep K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A).restrictScalars ℤ_[ℓ] =
      Representation.trivial ℤ_[ℓ] (A.decompositionSubgroup K) V := by
  ext g v
  simp [decompRep, Representation.restrictScalars_apply]

/-- The trivial representation is good at every place `A`. -/
@[simp]
theorem isGoodAt_trivial :
    IsGoodAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A :=
  ⟨fun _ _ _ ↦ rfl, fun L ↦ by
    rw [restrictScalars_decompRep_trivial]
    exact isMaxAdmissible_trivial (L.toGal K)⟩

/-- The trivial representation is of finite type at every place `A`. -/
@[simp]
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

/-- For a number field `K`, every polynomial vanishing at `1` kills every `s ∈ Gal(Ω/K)` on the
trivial representation at every place `A` (both away from `ℓ` and above `ℓ`). -/
theorem polyKillsAt_trivial [NumberField K] (hP : P.eval 1 = 0) :
    PolyKillsAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A s P := by
  refine ⟨fun hℓ ↦ (polyKillsAt_trivial_of_valuation_eq_one hℓ hP).aeval_eq_zero hℓ,
    fun L hs k hk ↦ ?_⟩
  rw [restrictScalars_decompRep_trivial]
  let : Module ℚ_[ℓ] V := Module.compHom V (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  have : IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V := IsScalarTower.of_algebraMap_smul fun r v ↦ by
    rw [← algebraMap_smul (PadicAlgCl ℓ),
      ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), algebraMap_smul]
  exact isKilledBy_trivial
    ((L.isOpenEmbedding_toGal K).isOpen_range.mem_nhds ⟨1, map_one _⟩) hk hP

/-- For a finite place `w` of `K` not dividing `ℓ`, the trivial representation is spherical above
`w` for any polynomial vanishing at `1` and any prescribed jumps, since the condition on jumps is
vacuous away from `ℓ`. -/
theorem isSphericalAbove_trivial_of_notMem {w : HeightOneSpectrum (𝓞 K)}
    (hw : (ℓ : 𝓞 K) ∉ w.asIdeal) (ι : ℂ ≃+* PadicAlgCl ℓ) (R : ℕ → ℕ → Prop)
    (J : (K →+* ℂ) → Multiset ℤ) (hP : P.eval 1 = 0) :
    IsSphericalAbove K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) w ι R J P := by
  intro A hA
  have hℓ : A.valuation (ℓ : Ω) = 1 := (hA.valuation_natCast_eq_one_iff ℓ).mpr hw
  have := PadicPlaceEmbedding.isEmpty_of_valuation_natCast_eq_one hℓ
  exact ⟨isGoodAt_trivial, jumpsRelAt_of_isEmpty,
    fun _ _ ↦ polyKillsAt_trivial_of_valuation_eq_one hℓ hP⟩

end TauCeti.GaloisRep
