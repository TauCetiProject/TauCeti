/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.Height.FamilyOverPairs.IntegralScalars
public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.Analysis.Normed.Ring.IntegralScalars

/-!
# The integral ramified source forms of an admissible datum

The ramified source forms carry the source space of the spanning setup, and each pair `ι`
(a prime `ℓ` with a ring isomorphism `ℂ ≃+* PadicAlgCl ℓ`) reads an `ℓ`-adic integrality off a
source form through the valuation ring `ι.integers`. The **integral ramified source forms** are
the ramified source forms that are integral at *every* pair, i.e. that lie in the integral source
forms for the embedding of each pair.

Integrality at every pair is closed under subtraction and integer multiples, and the ramified
condition is `ℂ`-linear, so these forms form a `ℤ`-submodule of the source forms. They are intended
as the source of the normalised Poincaré translates in the short-form argument; the integrality of
their images and the spanning statement are separate results, not proved here.

For a single embedding `j : ℂ → F` into an ultrametric normed field over `ℚ_[p]`, the ramified
source forms that are integral at `j` form a full lattice in the ramified source forms over the
valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`. This **ramified source lattice** is free and finitely
generated, with rank equal to the complex dimension of the ramified source forms. Any `𝒪`-basis
gives a complex basis via `Module.Basis.extendOfIsFullLattice`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.integralRamifiedSourceForms`: the `ℤ`-submodule of the
  ramified source forms that are integral at every pair.
* `TauCeti.OneSidedBound.AdmissibleData.ramifiedSourceLattice`: the `𝒪`-submodule of the ramified
  source forms that are integral at one embedding `j`.
* `TauCeti.OneSidedBound.AdmissibleData.ramifiedSourceLatticeAt`: the ramified source lattice at the
  embedding of a pair `ι`, as a submodule over `ι.integers`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralRamifiedSourceForms_iff`: membership is
  ramification together with integrality at every pair.
* `TauCeti.OneSidedBound.AdmissibleData.mem_ramifiedSourceForms_of_mem_integralRamifiedSourceForms`,
  `TauCeti.OneSidedBound.AdmissibleData.mem_integralSourceForms_of_mem_integralRamifiedSourceForms`:
  the two consequences of membership.
* `TauCeti.OneSidedBound.AdmissibleData.integralRamifiedSourceForms_le_ramifiedSourceForms`:
  they are contained in the ramified source forms.
* `TauCeti.OneSidedBound.AdmissibleData.mem_ramifiedSourceLattice_iff`: a ramified source form is in
  the ramified source lattice exactly when it is integral at `j`.
* `TauCeti.OneSidedBound.AdmissibleData.mem_ramifiedSourceLatticeAt_iff`: the same at the embedding
  of a pair.
* `TauCeti.OneSidedBound.AdmissibleData.finrank_ramifiedSourceLattice`: the rank of the ramified
  source lattice is the complex dimension of the ramified source forms.
* `TauCeti.OneSidedBound.AdmissibleData.isFullLattice_ramifiedSourceLatticeAt`,
  `TauCeti.OneSidedBound.AdmissibleData.finrank_ramifiedSourceLatticeAt`: the ramified source
  lattice at a pair is a full lattice, with the same rank.

## Provenance

This follows `New.Data.integralRamified` of `grh/src/New/Reduction/ShortAndEnough.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The **integral ramified source forms** `𝒮_int`: the ramified source forms that are integral at
every pair `ι`, that is, that lie in the integral source forms for the prime-adic embedding
`ι.iso.toRingHom : ℂ →+* PadicAlgCl ι.prime` of each pair. Integrality at every pair is a
`ℤ`-linear condition and the ramified forms are a `ℂ`-subspace, so these form a `ℤ`-submodule of
the source forms. -/
noncomputable def integralRamifiedSourceForms : Submodule ℤ D.sourceForms :=
  D.ramifiedSourceForms.restrictScalars ℤ ⊓
    ⨅ ι : PrimePadicIso, (D.integralSourceForms ι.prime ι.iso.toRingHom).restrictScalars ℤ

/-- A source form is an integral ramified form exactly when it is ramified and integral at every
pair. -/
@[simp]
theorem mem_integralRamifiedSourceForms_iff {φ : D.sourceForms} :
    φ ∈ D.integralRamifiedSourceForms ↔
      φ ∈ D.ramifiedSourceForms ∧
        ∀ ι : PrimePadicIso, φ ∈ D.integralSourceForms ι.prime ι.iso.toRingHom :=
  Submodule.mem_inf.trans
    (and_congr (Submodule.restrictScalars_mem ℤ _ _)
      ((Submodule.mem_iInf _).trans
        (forall_congr' fun _ ↦ Submodule.restrictScalars_mem ℤ _ _)))

/-- An integral ramified form is ramified. -/
theorem mem_ramifiedSourceForms_of_mem_integralRamifiedSourceForms {φ : D.sourceForms}
    (hφ : φ ∈ D.integralRamifiedSourceForms) : φ ∈ D.ramifiedSourceForms :=
  ((D.mem_integralRamifiedSourceForms_iff).mp hφ).1

/-- An integral ramified form is integral at every pair. -/
theorem mem_integralSourceForms_of_mem_integralRamifiedSourceForms {φ : D.sourceForms}
    (hφ : φ ∈ D.integralRamifiedSourceForms) (ι : PrimePadicIso) :
    φ ∈ D.integralSourceForms ι.prime ι.iso.toRingHom :=
  ((D.mem_integralRamifiedSourceForms_iff).mp hφ).2 ι

/-- A ramified form that is integral at every pair is an integral ramified form. -/
theorem mem_integralRamifiedSourceForms_of_forall {φ : D.sourceForms}
    (hram : φ ∈ D.ramifiedSourceForms)
    (hint : ∀ ι : PrimePadicIso, φ ∈ D.integralSourceForms ι.prime ι.iso.toRingHom) :
    φ ∈ D.integralRamifiedSourceForms :=
  (D.mem_integralRamifiedSourceForms_iff).mpr ⟨hram, hint⟩

/-- The integral ramified source forms are contained in the ramified source forms. -/
theorem integralRamifiedSourceForms_le_ramifiedSourceForms :
    D.integralRamifiedSourceForms ≤ D.ramifiedSourceForms.restrictScalars ℤ :=
  inf_le_left

section FixedEmbedding

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j

/-- The submodule of ramified source forms integral at the embedding `j`. -/
noncomputable abbrev ramifiedSourceLattice : Submodule 𝒪 D.ramifiedSourceForms :=
  (D.integralSourceForms p j).comap (D.ramifiedSourceForms.subtype.restrictScalars 𝒪)

/-- A ramified source form is in the ramified source lattice exactly when it is integral at the
embedding `j`. -/
theorem mem_ramifiedSourceLattice_iff {φ : D.ramifiedSourceForms} :
    φ ∈ D.ramifiedSourceLattice p j ↔ (φ : D.sourceForms) ∈ D.integralSourceForms p j :=
  Submodule.mem_comap

/-- The ramified source lattice is finitely generated over `𝒪`. -/
instance finite_ramifiedSourceLattice : Module.Finite 𝒪 (D.ramifiedSourceLattice p j) :=
  Submodule.IsLattice.finite (V := D.ramifiedSourceForms) ℂ _

/-- The ramified source lattice is free over `𝒪`. -/
instance free_ramifiedSourceLattice : Module.Free 𝒪 (D.ramifiedSourceLattice p j) :=
  Submodule.IsLattice.free_of_valuationRing (V := D.ramifiedSourceForms) ℂ _

/-- The rank of the ramified source lattice over `𝒪` is the complex dimension of ramified forms. -/
theorem finrank_ramifiedSourceLattice :
    Module.finrank 𝒪 (D.ramifiedSourceLattice p j) = Module.finrank ℂ D.ramifiedSourceForms :=
  Submodule.IsFullLattice.finrank_eq (V := D.ramifiedSourceForms) ℂ _

end FixedEmbedding

/-- The ramified source lattice at the embedding of a pair `ι`, as a submodule over the local
integers `ι.integers`. -/
noncomputable def ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    Submodule ι.integers D.ramifiedSourceForms :=
  ι.restrictIntegers (D.ramifiedSourceLattice ι.prime ι.iso.toRingHom)

/-- A ramified source form belongs to `D.ramifiedSourceLatticeAt ι` exactly when it is integral at
the prime-adic embedding of `ι`. -/
@[simp]
theorem mem_ramifiedSourceLatticeAt_iff (ι : PrimePadicIso) {φ : D.ramifiedSourceForms} :
    φ ∈ D.ramifiedSourceLatticeAt ι ↔
      (φ : D.sourceForms) ∈ D.integralSourceForms ι.prime ι.iso.toRingHom :=
  PrimePadicIso.mem_restrictIntegers.trans (D.mem_ramifiedSourceLattice_iff ι.prime _)

/-- The ramified source lattice at a pair is a full lattice in the ramified source forms. -/
instance isFullLattice_ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    (D.ramifiedSourceLatticeAt ι).IsFullLattice ℂ :=
  ι.isFullLattice_restrictIntegers _

/-- The ramified source lattice at a pair is finitely generated over the local integers. -/
instance finite_ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    Module.Finite ι.integers (D.ramifiedSourceLatticeAt ι) :=
  Submodule.IsLattice.finite ℂ _

/-- The ramified source lattice at a pair is free over the local integers. -/
instance free_ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    Module.Free ι.integers (D.ramifiedSourceLatticeAt ι) :=
  Submodule.IsLattice.free_of_valuationRing ℂ _

/-- The rank of the ramified source lattice at a pair over the local integers is the complex
dimension of the ramified source forms. -/
theorem finrank_ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    Module.finrank ι.integers (D.ramifiedSourceLatticeAt ι) =
      Module.finrank ℂ D.ramifiedSourceForms :=
  Submodule.IsFullLattice.finrank_eq ℂ _

end TauCeti.OneSidedBound.AdmissibleData
