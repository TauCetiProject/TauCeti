/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Tame.GeneratorFamily
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Auxiliary twists

Let `E` be a CM number field, `G_E = Field.absoluteGaloisGroup E`, and `ℓ` a prime.

An **auxiliary twist** `(S, Q, ψ, ram)` (`TauCeti.GaloisRep.IsAuxTwist`) consists of an auxiliary
set `Q` for `S` (`TauCeti.GaloisRep.IsAuxiliarySet`) containing no place above `ℓ`, a Galois
character `ψ : G_E →* PadicAlgCl ℓ` that comes from `U(1)` with modulus `Q` off `ℓ`
(`TauCeti.GaloisRep.IsFromU1`), and a tame generator family `σ` at `Q` for which the normalized
`ℓ`-adic valuations of `ψ (σ k) - 1` add up to at most `ram`.

In a Selmer-group twisting argument, allowing ramification of `ψ` at auxiliary places `Q` relaxes
the local conditions at `Q`, while the bound `ram` limits how `ℓ`-adically close `ψ` is to being
trivial at the tame generators at `Q` (a large valuation of `ψ (σ k) - 1` means `ψ (σ k)` is close
to `1`), and thus controls the `ℓ`-adic congruence loss introduced by the twist.

## Main definitions

* `TauCeti.GaloisRep.IsAuxTwist`: an auxiliary twist `(S, Q, ψ, ram)`.

## Main results

* `TauCeti.GaloisRep.isAuxTwist_empty_one`: the trivial character with empty modulus is an
  auxiliary twist with bound `0`.
* `TauCeti.GaloisRep.IsAuxTwist.natCast_notMem`: no place in `Q` lies above `ℓ`.
* `TauCeti.GaloisRep.IsAuxTwist.mono_ram`, `TauCeti.GaloisRep.IsAuxTwist.anti_left`: monotonicity
  in the ramification bound and antitonicity in the avoided set.

## Provenance

Adapted from `New.Selmer.IsAuxTwist` (`src/New/Congruences/FirstOrder/EvenClasses.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), with
normalized valuations in `WithTop ℝ` via `AddValuation.ofNorm`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- An **auxiliary twist** `(S, Q, ψ, ram)` for a prime `ℓ`: `Q` is an auxiliary set for `S`
(`TauCeti.GaloisRep.IsAuxiliarySet`) containing no place above `ℓ`, `ψ : G_E →* PadicAlgCl ℓ`
comes from `U(1)` with modulus `Q` off `ℓ` (`TauCeti.GaloisRep.IsFromU1`), and some tame generator
family `σ` at `Q` off `ℓ` has total normalized `ℓ`-adic valuation of `ψ (σ k) - 1` at most `ram`. -/
@[mk_iff]
structure IsAuxTwist (ℓ : ℕ) [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E)))
    (Q : Finset (HeightOneSpectrum (𝓞 E)))
    (ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ) (ram : WithTop ℝ) : Prop where
  /-- `Q` is an auxiliary set for `S`. -/
  isAuxiliarySet : IsAuxiliarySet S Q
  /-- `ψ` comes from `U(1)` with modulus `Q` off the places above `ℓ`. -/
  isFromU1 : IsFromU1 {v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} (Q : Set _) ψ
  /-- Some tame generator family at `Q` has total valuation of `ψ (σ k) - 1` at most `ram`. -/
  exists_tameGeneratorFamily : ∃ σ : Q → Field.absoluteGaloisGroup E,
    IsTameGeneratorFamily ℓ 0 Subtype.val σ 1 ∧
      ∑ k : Q, AddValuation.ofNorm (ℓ : ℝ) TauCeti.one_lt_natCast_p (ψ (σ k) - 1) ≤ ram

namespace IsAuxTwist

variable {ℓ : ℕ} [Fact ℓ.Prime] {S S' : Set (HeightOneSpectrum (𝓞 E))}
  {Q : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ} {ram ram' : WithTop ℝ}

/-- No place in the modulus `Q` of an auxiliary twist lies above `ℓ`. -/
theorem natCast_notMem (h : IsAuxTwist ℓ S Q ψ ram) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ Q) :
    (ℓ : 𝓞 E) ∉ v.asIdeal :=
  let ⟨_, hσ, _⟩ := h.exists_tameGeneratorFamily
  hσ.natCast_notMem ⟨v, hv⟩

/-- Increasing the ramification bound preserves `IsAuxTwist`. -/
theorem mono_ram (h : IsAuxTwist ℓ S Q ψ ram) (hram : ram ≤ ram') :
    IsAuxTwist ℓ S Q ψ ram' where
  isAuxiliarySet := h.isAuxiliarySet
  isFromU1 := h.isFromU1
  exists_tameGeneratorFamily :=
    let ⟨σ, hσ, hsum⟩ := h.exists_tameGeneratorFamily
    ⟨σ, hσ, hsum.trans hram⟩

/-- Shrinking the avoided set `S` preserves `IsAuxTwist`. -/
theorem anti_left (h : IsAuxTwist ℓ S Q ψ ram) (hS : S' ⊆ S) :
    IsAuxTwist ℓ S' Q ψ ram where
  isAuxiliarySet := h.isAuxiliarySet.anti_left hS
  isFromU1 := h.isFromU1
  exists_tameGeneratorFamily := h.exists_tameGeneratorFamily

end IsAuxTwist

/-- The trivial character with empty modulus is an auxiliary twist with ramification bound `0`. -/
@[simp]
theorem isAuxTwist_empty_one (ℓ : ℕ) [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E))) :
    IsAuxTwist ℓ S ∅ (1 : Field.absoluteGaloisGroup E →* PadicAlgCl ℓ) 0 where
  isAuxiliarySet := IsAuxiliarySet.empty S
  isFromU1 := IsFromU1.one _ _
  exists_tameGeneratorFamily :=
    ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩, by simp⟩

end TauCeti.GaloisRep
