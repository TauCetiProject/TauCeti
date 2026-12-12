/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination

/-!
# Translations of the integral vacuum along a chain of spaces

Let `E` be a CM field with finite adeles `𝔸_f`, let `X : ℕ → Type*` be a chain of finite index
types (the bases of the spaces `X_0, X_1, …` of a chain of theta lifts), and let `W` be Weil data.
A *translation* is a family `x = (x_j)_{j ≥ 0}` of finite adelic matrices `x_j` of shape
`X_{j+1} × X_j`, that is, of finite adelic vectors on `Hom(X_j, X_{j+1})`
(`TauCeti.WeilData.ChainTranslation`). For a scale `c` and signatures `s_j` of
`Hom(X_j, X_{j+1})`, the translate of the integral vacuum by `x` in position `j` is
`v_j(x) = ϱ_f(x_j) vac°` (`TauCeti.WeilData.chainTranslate`), a vacuum combination of size `1`
(`TauCeti.WeilData.isVacuumCombination_chainTranslate`).

A translation is *admissible for* a set of finite places `S` and a finite adele `a` if every entry
of every `a * x_j` is integral at every place outside `S`
(`TauCeti.WeilData.ChainTranslation.IsAdmissible`), and it is *supported on* `S` if every `x_j`
vanishes at every place outside `S` (`TauCeti.WeilData.ChainTranslation.IsSupportedOn`).
In the application, `a` is the image in `𝔸_f` of a fixed integer of `E`, and `S` is the set of
places dividing a level `q`.

## Main definitions

* `TauCeti.WeilData.ChainTranslation`: the translations of a chain.
* `TauCeti.WeilData.chainTranslate`: the translate `v_j(x) = ϱ_f(x_j) vac°`.
* `TauCeti.WeilData.ChainTranslation.IsAdmissible`,
  `TauCeti.WeilData.ChainTranslation.IsSupportedOn`: admissibility and support.

## Main results

* `TauCeti.WeilData.isVacuumCombination_chainTranslate`: each `v_j(x)` is a vacuum combination of
  size `1`.
* `TauCeti.WeilData.ChainTranslation.IsAdmissible.mono`,
  `TauCeti.WeilData.ChainTranslation.IsSupportedOn.mono`: both conditions pass to larger sets of
  places.
* `TauCeti.WeilData.ChainTranslation.IsSupportedOn.isAdmissible`: a translation supported on `S`
  is admissible for `S` and every `a`.

## Provenance

Adapted from `New.Data.Translations`, `New.Data.translateDatum`,
`New.Data.admissibleTranslations` and `New.Data.supportedTranslations` in
`src/New/UpperBound/Objects/Columns.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
chain, the scale and the levels are fields of a fixed datum; here they are parameters, and the
levels `q`, `q′` are replaced by arbitrary sets of finite places.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

namespace WeilData

variable (E) in
/-- The **translations** of a chain `X_0, X_1, …` of finite index types: families
`x = (x_j)_{j ≥ 0}` of finite adelic matrices of shape `X_{j+1} × X_j`, read as finite adelic
vectors on `Hom(X_j, X_{j+1})`. -/
abbrev ChainTranslation (X : ℕ → Type*) : Type _ :=
  ∀ j : ℕ, X (j + 1) × X j → 𝔸ᶠ[E]

variable {X : ℕ → Type*}

namespace ChainTranslation

/-- A translation `x` is **admissible** for a finite adele `a` and a set `S` of finite places if
every entry of every `a * x_j` is integral at every finite place outside `S`. -/
def IsAdmissible (a : 𝔸ᶠ[E]) (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) :
    Prop :=
  ∀ j k, ∀ v ∉ S, (a * x j k) v ∈ v.adicCompletionIntegers E

/-- A translation `x` is **supported on** a set `S` of finite places if every `x_j` vanishes at
every finite place outside `S`. -/
def IsSupportedOn (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) : Prop :=
  ∀ j k, ∀ v ∉ S, x j k v = 0

variable {a : 𝔸ᶠ[E]} {S S' : Set (HeightOneSpectrum (𝓞 E))} {x : ChainTranslation E X}

/-- Admissibility passes to a larger set of places. -/
theorem IsAdmissible.mono (hx : IsAdmissible a S x) (hS : S ⊆ S') : IsAdmissible a S' x :=
  fun j k v hv ↦ hx j k v fun h ↦ hv (hS h)

/-- Support passes to a larger set of places. -/
theorem IsSupportedOn.mono (hx : IsSupportedOn S x) (hS : S ⊆ S') : IsSupportedOn S' x :=
  fun j k v hv ↦ hx j k v fun h ↦ hv (hS h)

/-- A translation supported on `S` is admissible for `S` and every finite adele `a`: outside `S`
every entry of `a * x_j` is `0`. -/
theorem IsSupportedOn.isAdmissible (hx : IsSupportedOn S x) (a : 𝔸ᶠ[E]) : IsAdmissible a S x := by
  intro j k v hv
  rw [FiniteAdeleRing.mul_apply, hx j k v hv, mul_zero]
  exact zero_mem _

/-- The zero translation is supported on every set of places. -/
theorem isSupportedOn_zero : IsSupportedOn S (0 : ChainTranslation E X) :=
  fun _ _ _ _ ↦ rfl

end ChainTranslation

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- The **translate of the integral vacuum** in position `j`: `v_j(x) = ϱ_f(x_j) vac°`, for the
integral vacuum `vac°` of scale `c` on `Hom(X_j, X_{j+1})` with signature `s j`. -/
noncomputable def chainTranslate (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (x : ChainTranslation E X) (j : ℕ) : W.spaceOfData (s j) :=
  W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j))

/-- The translate `v_j(x)` is `ϱ_f(x_j) vac°`. -/
theorem chainTranslate_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (x : ChainTranslation E X)
    (j : ℕ) :
    W.chainTranslate c s x j = W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j)) :=
  (rfl)

/-- Each translate `v_j(x) = ϱ_f(x_j) vac°` is a vacuum combination of size `1`. -/
theorem isVacuumCombination_chainTranslate (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (x : ChainTranslation E X) (j : ℕ) :
    W.IsVacuumCombination c (s j) 1 (W.chainTranslate c s x j) :=
  IsVacuumCombination.finHeisenbergOp_integralVacuum (x j)

end WeilData

end TauCeti
