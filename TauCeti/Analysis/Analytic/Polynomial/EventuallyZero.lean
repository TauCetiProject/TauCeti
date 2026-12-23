/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Polynomials vanishing near a point, or along a submersion

Over a nontrivially normed field `𝕜`, a polynomial in finitely many variables whose values vanish
near some point of `σ → 𝕜` is zero (`MvPolynomial.eq_zero_of_eventually_eval_eq_zero`). Hence a
polynomial with coefficients in a subring, mapped by an injective `u : R →+* 𝕜`, vanishes as soon
as it vanishes along a map `Z` near a point `b` where `Z` is a submersion
(`MvPolynomial.eq_zero_of_eventually_eval_map_comp_eq_zero`).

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

/-- A polynomial over a nontrivially normed field whose values vanish near some point is zero. -/
theorem eq_zero_of_eventually_eval_eq_zero [Finite σ] {p : MvPolynomial σ 𝕜} {y : σ → 𝕜}
    (h : ∀ᶠ x in 𝓝 y, eval x p = 0) : p = 0 := by
  -- The values vanish on a box of balls around `y`, and balls in `𝕜` are infinite.
  let := Fintype.ofFinite σ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine funext_set (fun i ↦ Metric.ball (y i) r)
    (fun i ↦ infinite_of_mem_nhds (y i) (Metric.ball_mem_nhds _ hr)) fun x hx ↦ ?_
  rw [map_zero, hball x (by simpa [ball_pi y hr] using hx)]

/-- Let `u : R →+* 𝕜` be injective and `Z : E → σ → 𝕜` strictly differentiable at `b` with
surjective derivative. A polynomial `Q` over `R` whose image under `u` vanishes at `Z w` for all
`w` near `b` is zero. -/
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
  exact map_injective u hu (by simpa using eq_zero_of_eventually_eval_eq_zero h_open)

end MvPolynomial
