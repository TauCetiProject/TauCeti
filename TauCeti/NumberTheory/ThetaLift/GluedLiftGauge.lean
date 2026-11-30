/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# Gauge bounds for glued chains of theta lifts

On ramified vectors a glued chain is a scalar times the direct chain applied after a power
of `Up`. This turns a gauge bound on the glued chain into separate bounds on the input after
`Up`, the direct steps, and the scalars. A coefficient map permits the gauges to use
a prime-adic norm even when the lifts are defined over a different field.

The separation of these bounds follows `New.Data.gaugeLe_compositeLift_at_N` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/ValuationAtLevel.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Finset Matrix
open scoped NNReal

namespace TauCeti.ThetaLift

variable {k : Type*} [CommRing k] {m : ℕ → Type*}
  [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]

/-- A direct chain raises gauges by at most the product of the bounds for its successive
steps. The gauges may be different at each stage. -/
theorem gauge_directChain_le {R : Type*} [Zero R] [One R] [DecidableEq R]
    (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
    (l : ∀ j, m j) (gauge : ∀ j, V j → ℝ≥0) (B : ℕ → ℝ≥0) (n : ℕ)
    (hstep : ∀ j < n, ∀ v, gauge (j + 1) (L j (directDatum k (l j) (l (j + 1))) v) ≤
      B j * gauge j v) (v : V 0) :
    gauge n (directChain L l n v) ≤ (∏ j ∈ range n, B j) * gauge 0 v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [directChain_succ, LinearMap.comp_apply, prod_range_succ, mul_comm _ (B n), mul_assoc]
    exact (hstep n (Nat.lt_succ_self _) _).trans <|
      mul_le_mul_right (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) _

/-- On a ramified vector, the gauge of the glued chain is bounded by the post-`Up` gauge
multiplied by the direct-step bounds and the norms of the gluing and commutation factors.
The counts of primitive residue vectors introduce no loss at the ultrametric norm. -/
theorem gauge_gluedChain_le
    {A F K P 𝔽 : Type*} [CommRing A] [CommRing F] [Algebra A F]
    [NormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    [Field 𝔽] [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    (ι : k →+* K) {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
    {l : ∀ j, m j}
    {L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
    {γ : ℕ → k}
    (hL : ∀ j, LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g)
    {v : V 0} (hv : IsRamified red (π 0) v) (ψ : (P → 𝔽) → k) (d : ℕ → k) (p : ℕ)
    (gauge : ∀ j, V j → ℝ≥0) (B : ℕ → ℝ≥0)
    (hsmul : ∀ c w, gauge (2 * p) (c • w) ≤ ‖ι c‖₊ * gauge (2 * p) w)
    (hstep : ∀ j < 2 * p, ∀ w, gauge (j + 1) (L j (directDatum k (l j) (l (j + 1))) w) ≤
      B j * gauge j w) :
    gauge (2 * p) (gluedChain π D L l ψ d p v) ≤
      (∏ i ∈ range p, ‖ι (d i)‖₊ * ∏ j ∈ range (2 * i + 2), ‖ι (γ j)‖₊) *
        (∏ j ∈ range (2 * p), B j) *
        gauge 0 ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) v) := by
  rw [gluedChain_eq_smul_directChain hred hL hg hv]
  refine (hsmul _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' ?_ (gauge_directChain_le L l gauge B (2 * p) hstep _)
  rw [map_prod]
  refine (Finset.nnNorm_prod_le _ _).trans (Finset.prod_le_prod fun i _ ↦ ?_)
  rw [map_mul, map_mul, map_natCast, map_prod]
  apply nnNorm_mul_le_of_le _ (Finset.nnNorm_prod_le _ _)
  -- Counting the primitive vectors gives a natural scalar, hence costs no valuation.
  exact (nnNorm_mul_le _ _).trans (mul_le_of_le_one_right'
    (IsUltrametricDist.nnNorm_natCast_le_one K _))

end TauCeti.ThetaLift
