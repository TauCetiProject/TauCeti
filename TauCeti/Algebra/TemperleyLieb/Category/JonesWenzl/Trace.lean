/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Spherical
import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
import TauCeti.Algebra.TemperleyLieb.QuantumDimension

/-!
# The trace of the Jones–Wenzl projections

The Temperley–Lieb category with loop value `δ` is spherical, for the pivotal structure given by the
identities. When `[1], …, [n]` are units, the trace of the Jones–Wenzl projection `f_n` is the
quantum integer `[n + 1]`, normalized by `[2] = δ`. This is the value of the Markov trace on `f_n`.

## Main results

* `TauCeti.TLCat.trace_jonesWenzlHom`: the trace of the Jones–Wenzl projection.

## References

* H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5–9.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- **The trace of the Jones–Wenzl projection `f_n` is `[n + 1]`**, when `[1], …, [n]` are units. -/
@[simp]
theorem trace_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    trace (jonesWenzlHom δ n) = qInt R δ (n + 1) • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← asHom_toTLAlg_jonesWenzl, trace_asHom]
  exact congrArg (· • _) (isMarkovTrace_trace_comp_toTLAlg.map_jonesWenzl n h)

end TauCeti.TLCat
