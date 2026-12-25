/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Polynomials vanishing along a submersion

Over a complete nontrivially normed field `𝕜`, a polynomial in finitely many variables with
coefficients in a subring, mapped by an injective `u : R →+* 𝕜`, vanishes as soon as it vanishes
along a map `Z` from a complete normed space near a point `b` where `Z` is a submersion
(`MvPolynomial.eq_zero_of_eventually_eval_map_comp_eq_zero`): a submersion maps neighbourhoods onto
neighbourhoods, and a polynomial vanishing near a point is zero
(`MvPolynomial.eq_C_of_eventually_eval_eq`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/SmoothnessCriterion.lean`
(`New.Variety.eq_zero_of_eventually_eval_eq_zero`) and
`src/Lib/General/Analysis/HolomorphicIntegrals.lean` (`New.eq_zero_of_submersion`).
-/

public section

open Filter Topology

namespace MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {σ : Type*}

/-- Let `𝕜` be complete, `σ` finite, `u : R →+* 𝕜` injective and `Z : E → σ → 𝕜`, on a complete
normed space `E`, strictly differentiable at `b` with surjective derivative. A polynomial `Q` over
`R` whose image under `u` vanishes at `Z w` for all `w` near `b` is zero. -/
theorem eq_zero_of_eventually_eval_map_comp_eq_zero [Finite σ] {R E : Type*} [CommRing R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [CompleteSpace 𝕜]
    {Z : E → σ → 𝕜} {Z' : E →L[𝕜] σ → 𝕜} {b : E} {u : R →+* 𝕜} (hu : Function.Injective u)
    (hZ : HasStrictFDerivAt Z Z' b) (hZ' : Z'.range = ⊤) {Q : MvPolynomial σ R}
    (hQ : ∀ᶠ w in 𝓝 b, eval (Z w) (Q.map u) = 0) : Q = 0 := by
  -- `Z` maps neighbourhoods of `b` onto neighbourhoods of `Z b`.
  let := Fintype.ofFinite σ
  have h_open : ∀ᶠ y in 𝓝 (Z b), eval y (Q.map u) = 0 := by
    rw [← HasStrictFDerivAt.map_nhds_eq_of_surj (f := Z) (f' := Z') (a := b) hZ hZ']
    exact hQ
  exact map_injective u hu (by simpa using eq_C_of_eventually_eval_eq h_open)

end MvPolynomial
