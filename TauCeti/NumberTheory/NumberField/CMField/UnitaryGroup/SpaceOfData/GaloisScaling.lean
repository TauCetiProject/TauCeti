/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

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
`c = b * star b` this makes `b` a unit (`TauCeti.WeilData.isUnit_of_forall_map_selfDualAddChar_eq`).

## Main definitions

* `TauCeti.WeilData.ScalesTranslations`: the hypotheses above on `σ`, `b` and `L`.

## Main results

* `TauCeti.WeilData.ScalesTranslations.isUnit`: a map scaling the finite translations by `b`
  forces `b` to be a unit.
* `TauCeti.WeilData.ScalesTranslations.map_finHeisenbergOp` extends the scaling law to the
  semicharacter-normalized Heisenberg operators.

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

These are the conditions satisfied by the Galois conjugation of data, and the hypotheses of the
Galois law of the finite Weil representation. -/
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

/-- **A map scaling the finite translations by `b` forces `b` to be a unit.** Only the scaling
`σ(ψ₀(z)) = ψ₀(b * star b * z)` of the self-dual character is used. -/
theorem ScalesTranslations.isUnit {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
    {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s} (hL : W.ScalesTranslations s σ b L) :
    IsUnit b :=
  W.isUnit_of_forall_map_selfDualAddChar_eq hL.map_selfDualAddChar

namespace ScalesTranslations

variable {W} {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

/-- The normalization by the semicharacter respects the same scaling as the translations. -/
theorem map_finHeisenbergOp (hL : W.ScalesTranslations s σ b L)
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) (x : n → 𝔸ᶠ[E]) :
    L (W.finHeisenbergOp s x f) = W.finHeisenbergOp s (b • x) (L f) := by
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smulₛₗ,
    hL.map_dataHeisenbergRep_finVec hf, semichar_apply, hL.map_selfDualAddChar, semichar_apply]
  congr 3
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end ScalesTranslations

end TauCeti.WeilData
