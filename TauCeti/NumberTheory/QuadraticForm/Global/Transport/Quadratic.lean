/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic

/-!
# Hilbert symbols above a place in a quadratic extension

Let `L / K` be a quadratic extension of number fields with conjugation `τ`, and `v` a place of `L`.
The places with the same contraction to `K` as `v` are `v` and `τ • v`, and `τ` carries the Hilbert
symbol at `v` to the one at `τ • v`. So a product of Hilbert symbols over these places can be
computed at `v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finprod_hilbertSymbol_eq_ite`: the product of the symbols
  `(β, γ)` over the places with the same contraction as `v` is `(β, γ)_v` if `τ • v = v`, and
  `(β, γ)_v (β', γ')_v` for the conjugates `β'`, `γ'` otherwise.
* `IsDedekindDomain.HeightOneSpectrum.finprod_hilbertSymbol_rat_eq_ite`: the case `K = ℚ`, for the
  places above a prime `p`.
-/

public section

open NumberField TauCeti
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {L : Type*} [Field L] [NumberField L]

open Classical in
/-- **The product of the Hilbert symbols above a place in a quadratic extension.** Let `L / K` be a
quadratic extension with conjugation `τ`, and `R` the ring of invariants of `𝓞 L`, for instance `ℤ`
for `K = ℚ`. The product over the places of `L` with the same contraction to `R` as `v` is
`(β, γ)_v` when `v` is stable under `τ`, and `(β, γ)_v (β', γ')_v` otherwise, where `β'` and `γ'`
are the conjugates. -/
theorem finprod_hilbertSymbol_eq_ite {K : Type*} [Field K] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] {τ : L ≃ₐ[K] L} (R : Type*) [CommRing R] [Algebra R (𝓞 L)]
    [IsGaloisGroup (L ≃ₐ[K] L) R (𝓞 L)] (v : HeightOneSpectrum (𝓞 L)) (hτ : τ ≠ 1)
    {β β' γ γ' : Lˣ} (hβ : τ β' = β) (hγ : τ γ' = γ) :
    (∏ᶠ (v' : HeightOneSpectrum (𝓞 L)) (_ : v'.asIdeal.under R = v.asIdeal.under R),
        hilbertSymbol (v'.unitAtFinitePlace β) (v'.unitAtFinitePlace γ)) =
      if τ • v = v then hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) else
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
          hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') := by
  have hset : ∀ v' : HeightOneSpectrum (𝓞 L), v'.asIdeal.under R = v.asIdeal.under R ↔
      v' ∈ ({v, τ • v} : Set (HeightOneSpectrum (𝓞 L))) := fun v' ↦
    under_asIdeal_eq_iff_eq_or_eq_smul R v hτ
  simp only [hset]
  split_ifs with h
  · rw [h, Set.pair_eq_singleton, finprod_mem_singleton]
  · rw [finprod_mem_pair (Ne.symm h)]
    congr 1
    have hβ' : Units.map (τ.toRingEquiv : L →* L) β' = β := Units.ext (by simpa using hβ)
    have hγ' : Units.map (τ.toRingEquiv : L →* L) γ' = γ := Units.ext (by simpa using hγ)
    rw [← equivOfRingEquiv_mapRingEquiv_toRingEquiv, ← hβ', ← hγ',
      hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv]

open Classical in
/-- **The product of the Hilbert symbols above `p` in a quadratic field.** In terms of one place `v`
above `p`, it is `(β, γ)_v` when `v` is stable under the conjugation `τ`, and `(β, γ)_v (β', γ')_v`
otherwise, where `β'` and `γ'` are the conjugates. -/
theorem finprod_hilbertSymbol_rat_eq_ite {τ : L ≃ₐ[ℚ] L} {p : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 L)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1) {β β' γ γ' : Lˣ} (hβ : τ β' = β) (hγ : τ γ' = γ) :
    (∏ᶠ (v' : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v'.asIdeal),
        hilbertSymbol (v'.unitAtFinitePlace β) (v'.unitAtFinitePlace γ)) =
      if τ • v = v then hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) else
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
          hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') := by
  have : Algebra.IsQuadraticExtension ℚ L := ⟨hL⟩
  simpa only [natCast_mem_asIdeal_iff_eq_or_eq_smul v hL hτ,
    under_asIdeal_eq_iff_eq_or_eq_smul ℤ v hτ] using finprod_hilbertSymbol_eq_ite ℤ v hτ hβ hγ

end IsDedekindDomain.HeightOneSpectrum
