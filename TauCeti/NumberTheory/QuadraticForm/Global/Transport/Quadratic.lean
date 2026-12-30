/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.FinitePlace
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic

/-!
# Hilbert symbols above a prime in a quadratic field

Let `L` be a quadratic number field with conjugation `τ`, and `v` a place of `L` above the prime
`p`. The places above `p` are `v` and `τ • v`, and `τ` carries the Hilbert symbol at `v` to the one
at `τ • v`. So a product of Hilbert symbols over the places above `p` can be computed at `v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finprod_hilbertSymbol_eq_ite`: the product of the symbols
  `(β, γ)` over the places above `p` is `(β, γ)_v` if `τ • v = v`, and `(β, γ)_v (β', γ')_v` for the
  conjugates `β'`, `γ'` otherwise.
-/

public section

open NumberField TauCeti
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {L : Type*} [Field L] [NumberField L] {τ : L ≃ₐ[ℚ] L} {p : ℕ} [Fact p.Prime]

open Classical in
/-- **The product of the Hilbert symbols above `p` in a quadratic field.** In terms of one place `v`
above `p`, it is `(β, γ)_v` when `v` is stable under the conjugation `τ`, and `(β, γ)_v (β', γ')_v`
otherwise, where `β'` and `γ'` are the conjugates. -/
theorem finprod_hilbertSymbol_eq_ite (v : HeightOneSpectrum (𝓞 L))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hL : Module.finrank ℚ L = 2) (hτ : τ ≠ 1)
    {β β' γ γ' : Lˣ} (hβ : τ β' = β) (hγ : τ γ' = γ) :
    (∏ᶠ (v' : HeightOneSpectrum (𝓞 L)) (_ : (p : 𝓞 L) ∈ v'.asIdeal),
        hilbertSymbol (v'.unitAtFinitePlace β) (v'.unitAtFinitePlace γ)) =
      if τ • v = v then hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) else
        hilbertSymbol (v.unitAtFinitePlace β) (v.unitAtFinitePlace γ) *
          hilbertSymbol (v.unitAtFinitePlace β') (v.unitAtFinitePlace γ') := by
  have hset : ∀ v' : HeightOneSpectrum (𝓞 L),
      (p : 𝓞 L) ∈ v'.asIdeal ↔ v' ∈ ({v, τ • v} : Set (HeightOneSpectrum (𝓞 L))) := fun v' ↦
    natCast_mem_asIdeal_iff_eq_or_eq_smul v hL hτ
  simp only [hset]
  split_ifs with h
  · rw [h, Set.pair_eq_singleton, finprod_mem_singleton]
  · rw [finprod_mem_pair (Ne.symm h)]
    congr 1
    have hβ' : Units.map (τ.toRingEquiv : L →* L) β' = β := Units.ext (by simpa using hβ)
    have hγ' : Units.map (τ.toRingEquiv : L →* L) γ' = γ := Units.ext (by simpa using hγ)
    rw [← equivOfRingEquiv_mapRingEquiv_toRingEquiv, ← hβ', ← hγ',
      hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv]

end IsDedekindDomain.HeightOneSpectrum
