/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# Gauge bound for a combination of glued theta-lift chains

On ramified input, the gauge bound for a combination of glued chains follows from a bound on
the corresponding combination of direct chains after a power of `Up` and a bound on the common
scalar. In the level-prime application, the direct bound comes from the jointly invariant class
sum, not from operator bounds on the individual lifts. A coefficient map permits the scalar
bound to use a prime-adic norm even when the lifts are defined over a different field.

This step follows `New.Data.gaugeLe_compositeLift_at_N` and uses the scalar from
`New.Data.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/ValuationAtLevel.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Finset Matrix
open scoped NNReal

namespace TauCeti.ThetaLift

/-- On ramified input, a bound `B` on the gauge of a weighted sum of direct chains after `Up ^ p`
gives a bound `C * B` on the analogous sum of glued chains. The chains share a scalar whose norm
after `ι` is bounded by `C`. The terminal gauge must grow under multiplication by `c` by at most
`‖ι c‖₊`. Only the sum of direct chains needs to satisfy the gauge bound. -/
theorem gauge_sum_gluedChain_le
    {k A F K P 𝔽 X : Type*} [CommRing k] [CommRing A] [CommRing F] [Algebra A F]
    [SeminormedRing K] [Field 𝔽] [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (ι : k →+* K) {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F} {l : ∀ j, m j}
    {L : X → ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
    {γ : ℕ → k} (s : Finset X) (a : X → k) (p : ℕ)
    (hL : ∀ x ∈ s, ∀ j < 2 * p,
      LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L x j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g)
    {v : V 0} (hv : IsRamified red (π 0) v) (ψ : (P → 𝔽) → k) (d : ℕ → k)
    (gauge : V (2 * p) → ℝ≥0) {B C : ℝ≥0}
    (hsmul : ∀ c w, gauge (c • w) ≤ ‖ι c‖₊ * gauge w)
    (hscalar : ‖ι (∏ i ∈ range p, (d i * #(piNonzeroVectors (m (2 * i + 1)) P 𝔽) *
      ∏ j ∈ range (2 * i + 2), γ j))‖₊ ≤ C)
    (hdirect : gauge (∑ x ∈ s, a x • directChain (L x) l (2 * p)
      ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) v)) ≤ B) :
    gauge (∑ x ∈ s, a x • gluedChain π D (L x) l ψ d p v) ≤ C * B := by
  have hterm (x : X) (hx : x ∈ s) := gluedChain_eq_smul_directChain hred p (hL x hx) hg hv ψ d
  simp +contextual only [hterm, smul_comm (a _)]
  rw [← Finset.smul_sum]
  exact (hsmul _ _).trans (mul_le_mul' hscalar hdirect)

end TauCeti.ThetaLift
