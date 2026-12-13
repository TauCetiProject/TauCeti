/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralAfter
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FinitePointIntegrality

/-!
# Standard data and their stability

Let `W` be Weil data of a CM field `E`, let `𝒮(V)` be the space of data of signs `s`, let
`v` be a valuation of `ℂ`, let `δ ∈ 𝒪_E`, let `S` be a set of finite places of `E` and let
`c ∈ ℂ`. The *standard data* `𝒟(V, δ)` are the span, over the valuation ring of `v`, of the
finite Heisenberg translates `ϱ_f(x) (c · vac)` of the scaled vacuum by the vectors `x` that are
`δ`-integral outside `S`. When `v` is the pull-back of the `p`-adic valuation along an embedding
`ℂ → ℂ_p`, `S` is the set of places not above `p` and `c · vac` is the integral vacuum, these are
the standard data of level `δ` at `p`.

The scalar relating `ϱ_f(x) ϱ_f(y)` and `ϱ_f(x + y)` is a root of unity, so it is a unit of
the valuation ring (`TauCeti.WeilData.valuation_finHeisenbergOp_scalar`), and the standard data
are stable under `ϱ_f(x)` for every `x` that is `δ`-integral outside `S`, in particular for every
`x ∈ Ôⁿ`.

## Main definitions

* `TauCeti.WeilData.standardData`: the standard data `𝒟(V, δ)`.

## Main results

* `TauCeti.WeilData.standardData_le_iff`, `TauCeti.WeilData.standardData_induction`: the
  standard data lie in a submodule, or satisfy a property, as soon as the generating translates
  do.
* `TauCeti.WeilData.smul_mem_standardData`: `𝒟(V, δ)` is stable under multiplication by the
  complex numbers of valuation at most one.
* `TauCeti.WeilData.finHeisenbergOp_mem_standardData`: `𝒟(V, δ)` is stable under `ϱ_f(x)` for
  every `x` that is `δ`-integral outside `S`, and in particular
  (`TauCeti.WeilData.finHeisenbergOp_mem_standardData_of_mem_piIntegralAdeles`) for `x ∈ Ôⁿ`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` (`New.Parameters.standardData`) and
`grh/src/New/Derivatives/Vacuum/JetIntegrality.lean`
(`New.Parameters.smul_mem_standardData_of_norm_le_one`,
`New.Parameters.finHeisenbergOp_intVacuum_mem_standardData`,
`New.Parameters.finHeisenbergOp_mem_standardData`), generalized from the `p`-adic embedding to any
valuation of `ℂ`, from the places above `p` to any set of places, from `δ ∈ 𝒪_K` to `δ ∈ 𝒪_E`,
and from the integral vacuum to any multiple of the vacuum.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)

/-- The **standard data** `𝒟(V, δ)`: the span, over the valuation ring of `v`, of the finite
Heisenberg translates `ϱ_f(x) (c · vac)` of the vacuum scaled by `c`, for the vectors `x` that
are `δ`-integral outside `S`. -/
def standardData (s : n → ℤˣ) (δ : 𝓞 E) (S : Set (HeightOneSpectrum (𝓞 E))) (c : ℂ) :
    Submodule v.valuationSubring (W.spaceOfData s) :=
  Submodule.span v.valuationSubring
    ((fun x ↦ W.finHeisenbergOp s x (c • W.dataVacuum s)) '' integralAfter (𝓞 E) E n δ S)

/-- The standard data are the span of the translates `ϱ_f(x) (c · vac)` for the vectors `x` that
are `δ`-integral outside `S`. -/
theorem standardData_def (s : n → ℤˣ) (δ : 𝓞 E) (S : Set (HeightOneSpectrum (𝓞 E))) (c : ℂ) :
    W.standardData v s δ S c = Submodule.span v.valuationSubring
      ((fun x ↦ W.finHeisenbergOp s x (c • W.dataVacuum s)) '' integralAfter (𝓞 E) E n δ S) :=
  (rfl)

variable {v} {s : n → ℤˣ} {δ : 𝓞 E} {S : Set (HeightOneSpectrum (𝓞 E))} {c : ℂ}

/-- The translate `ϱ_f(x) (c · vac)` of the scaled vacuum by a vector `x` that is `δ`-integral
outside `S` lies in the standard data. -/
theorem finHeisenbergOp_smul_dataVacuum_mem_standardData {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ integralAfter (𝓞 E) E n δ S) :
    W.finHeisenbergOp s x (c • W.dataVacuum s) ∈ W.standardData v s δ S c :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The standard data lie in a submodule `N` if and only if every translate `ϱ_f(x) (c · vac)`
by a vector `x` that is `δ`-integral outside `S` lies in `N`. -/
theorem standardData_le_iff {N : Submodule v.valuationSubring (W.spaceOfData s)} :
    W.standardData v s δ S c ≤ N ↔
      ∀ x ∈ integralAfter (𝓞 E) E n δ S, W.finHeisenbergOp s x (c • W.dataVacuum s) ∈ N := by
  rw [standardData_def, Submodule.span_le, Set.image_subset_iff]
  rfl

/-- **Induction principle for the standard data**: a property of the elements of the standard
data holds for all of them if it holds for the translates `ϱ_f(x) (c · vac)` by the vectors `x`
that are `δ`-integral outside `S` and is preserved by `0`, by sums and by scalars of valuation at
most one. -/
@[elab_as_elim]
theorem standardData_induction {p : (f : W.spaceOfData s) → f ∈ W.standardData v s δ S c → Prop}
    (mem : ∀ x (hx : x ∈ integralAfter (𝓞 E) E n δ S),
      p (W.finHeisenbergOp s x (c • W.dataVacuum s))
        (W.finHeisenbergOp_smul_dataVacuum_mem_standardData hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ f g hf hg, p f hf → p g hg → p (f + g) (add_mem hf hg))
    (smul : ∀ (a : v.valuationSubring) f hf, p f hf → p (a • f) (Submodule.smul_mem _ a hf))
    {f : W.spaceOfData s} (hf : f ∈ W.standardData v s δ S c) : p f hf := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact mem y hy
  | zero => exact zero
  | add f g _ _ hf hg => exact add _ _ _ _ hf hg
  | smul a f _ hf => exact smul a _ _ hf

/-- **The standard data are stable under the complex numbers of valuation at most one.** -/
theorem smul_mem_standardData {a : ℂ} (ha : v a ≤ 1) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) : a • f ∈ W.standardData v s δ S c :=
  Submodule.smul_mem _ (⟨a, ha⟩ : v.valuationSubring) hf

/-- **The standard data are stable under the finite Heisenberg operators** `ϱ_f(x)` of the
vectors `x` that are `δ`-integral outside `S`. -/
theorem finHeisenbergOp_mem_standardData {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ integralAfter (𝓞 E) E n δ S) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) :
    W.finHeisenbergOp s x f ∈ W.standardData v s δ S c := by
  induction hf using W.standardData_induction with
  | mem y hy =>
    rw [finHeisenbergOp_finHeisenbergOp]
    exact W.smul_mem_standardData (W.valuation_finHeisenbergOp_scalar v x y).le
      (W.finHeisenbergOp_smul_dataVacuum_mem_standardData (add_mem hx hy))
  | zero => simpa only [map_zero] using zero_mem _
  | add f g _ _ hf hg => simpa only [map_add] using add_mem hf hg
  | smul a f _ hf =>
    simpa only [ContinuousLinearMap.map_smul_of_tower] using Submodule.smul_mem _ a hf

/-- **The standard data are stable under the integral finite Heisenberg operators**: `ϱ_f(x)`
for `x ∈ Ôⁿ`. -/
theorem finHeisenbergOp_mem_standardData_of_mem_piIntegralAdeles {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ piIntegralAdeles (𝓞 E) E n) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) :
    W.finHeisenbergOp s x f ∈ W.standardData v s δ S c :=
  W.finHeisenbergOp_mem_standardData (piIntegralAdeles_le_integralAfter _ _ _ δ S hx) hf

end WeilData

end TauCeti
