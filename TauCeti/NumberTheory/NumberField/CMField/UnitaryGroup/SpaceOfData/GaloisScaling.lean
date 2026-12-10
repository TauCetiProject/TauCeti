/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Semilinear maps of the space of data that scale the finite translations

Let `E` be a CM field with Weil data `W`, self-dual character `ψ₀` of the finite adeles `𝔸_f`
(`TauCeti.WeilData.selfDualAddChar`), and space of data `𝒮(V)` of signs `s`, with finite part
`𝒮_f(V)` and Heisenberg operators `ϱ(finVec x)` for `x ∈ 𝔸_fⁿ`. Let `σ` be a ring endomorphism of
`ℂ`, `b ∈ 𝔸_f`, and `L` a `σ`-semilinear map of `𝒮(V)`. The map `L` **scales the finite
translations by `b`** when

* `σ(ψ₀(z)) = ψ₀(b * star b * z)` for every `z ∈ 𝔸_f`;
* `L` maps `𝒮_f(V)` into itself;
* `L(ϱ(finVec x) f) = ϱ(finVec (b x)) L(f)` for `f ∈ 𝒮_f(V)` and `x ∈ 𝔸_fⁿ`.

These are the hypotheses of the Galois law of the finite Weil representation. The first of them
alone forces `b` to be a unit: since `σ` is injective, the characters `ψ₀` and
`z ↦ ψ₀(b * star b * z)` have the same kernel. In general, if `z ↦ ψ₀(c z)` has the same kernel
as `ψ₀`, the self-duality of `Ô` for `ψ₀` gives `c z ∈ Ô ↔ z ∈ Ô`, and then `c` is a unit
(`IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_mul_mem_integralAdeles_iff`); for
`c = b * star b` this makes `b` a unit.

## Main definitions

* `TauCeti.WeilData.ScalesTranslations`: the hypotheses above on `σ`, `b` and `L`.

## Main results

* `TauCeti.WeilData.isUnit_of_forall_selfDualAddChar_mul_eq_one_iff`: if `ψ₀(c z) = 1` exactly
  when `ψ₀(z) = 1`, then `c` is a unit.
* `TauCeti.WeilData.isUnit_of_forall_map_selfDualAddChar_eq`: if `σ(ψ₀(z)) = ψ₀(b * star b * z)` for
  every `z`, then `b` is a unit.
* `TauCeti.WeilData.ScalesTranslations.isUnit`: a map scaling the finite translations by `b`
  forces `b` to be a unit.

## Attribution

Adapts `New.Space.ScalesTranslations` and `New.Space.ScalesTranslations.isUnit` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
The proofs here were written independently.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A `σ`-semilinear map `L` of the space of data **scales the finite translations by `b`**:
`σ(ψ₀(z)) = ψ₀(b * star b * z)` for every finite adele `z`, `L` maps the finite part `𝒮_f(V)` into
itself, and `L(ϱ(finVec x) f) = ϱ(finVec (b x)) L(f)` for `f ∈ 𝒮_f(V)` and `x ∈ 𝔸_fⁿ`.

These three conditions are also the conclusion of ThetaLiftChainsAndTheSeesawIdentity §1.3 (a)
(Galois conjugation of jets), which is why all three fields are part of the package. -/
structure ScalesTranslations (s : n → ℤˣ) (σ : ℂ →+* ℂ) (b : 𝔸ᶠ[E])
    (L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s) : Prop where
  /-- `σ(ψ₀(z)) = ψ₀(b * star b * z)`. -/
  map_selfDualAddChar (z : 𝔸ᶠ[E]) :
    σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z)
  /-- `L` maps the finite part into itself. -/
  mapsTo_finitePart : Set.MapsTo L (W.finitePart s) (W.finitePart s)
  /-- `L(ϱ(finVec x) f) = ϱ(finVec (b x)) L(f)` on the finite part. -/
  map_dataHeisenbergRep_finVec {f : W.spaceOfData s} (hf : f ∈ W.finitePart s)
    (x : n → 𝔸ᶠ[E]) :
    L (W.dataHeisenbergRep s (W.finVec x) f) = W.dataHeisenbergRep s (W.finVec (b • x)) (L f)

/-- **A finite adele preserving the kernel of `ψ₀` is a unit**: if `ψ₀(c z) = 1` exactly when
`ψ₀(z) = 1`, for every finite adele `z`, then `c` is a unit. -/
theorem isUnit_of_forall_selfDualAddChar_mul_eq_one_iff {c : 𝔸ᶠ[E]}
    (h : ∀ z, W.selfDualAddChar (c * z) = 1 ↔ W.selfDualAddChar z = 1) : IsUnit c := by
  refine isUnit_of_forall_mul_mem_integralAdeles_iff fun z ↦ ?_
  rw [← W.forall_selfDualAddChar_mul_eq_one_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
  simp_rw [mul_assoc c, h]

/-- **The scaling of `ψ₀` forces a unit**: if a ring endomorphism `σ` of `ℂ` satisfies
`σ(ψ₀(z)) = ψ₀(b * star b * z)` for every finite adele `z`, then `b` is a unit. -/
theorem isUnit_of_forall_map_selfDualAddChar_eq {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    (h : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z)) : IsUnit b :=
  -- `ψ₀` and `z ↦ ψ₀(b * star b * z)` have the same kernel, as `σ` is injective
  isUnit_of_mul_isUnit_left (y := star b) <| W.isUnit_of_forall_selfDualAddChar_mul_eq_one_iff
    fun z ↦ by
      rw [← Circle.coe_inj, ← h, Circle.coe_one, map_eq_one_iff σ σ.injective,
        Circle.coe_eq_one]

/-- **A map scaling the finite translations by `b` forces `b` to be a unit.** Only the scaling
`σ(ψ₀(z)) = ψ₀(b * star b * z)` of the self-dual character is used. -/
theorem ScalesTranslations.isUnit {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s} (hL : W.ScalesTranslations s σ b L) :
    IsUnit b :=
  W.isUnit_of_forall_map_selfDualAddChar_eq hL.map_selfDualAddChar

end TauCeti.WeilData
