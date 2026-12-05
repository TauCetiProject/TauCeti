/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ThetaLift.UpOperator
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# The ultrametric cost of replacing glued theta lifts by direct lifts

On ramified vectors a chain of glued double lifts becomes a chain of direct lifts evaluated
on a power of `Up`, up to a scalar. The counts of primitive residue columns contribute no
loss in an ultrametric norm. Nor do the triangularly repeated commutation factors when
those are integral. Thus only the factors from the double lifts themselves contribute to the
norm budget.

This is the scalar estimate in `New.Data.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain`
in `New/UpperBound/Divisibility/ValuationAtLevel.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Finset Matrix

namespace TauCeti.ThetaLift

/-- Rewrite a chain of `p` glued double lifts on every ramified input as `2 * p` direct lifts
after `Up ^ p`, with one scalar independent of the input. If the double-lift factors have
norm budgets `B i` after mapping by `σ`, and the mapped commutation factors at indices
`j < 2 * p` have norm at most one, the scalar has norm at most the product of the budgets. -/
theorem exists_norm_map_le_and_gluedChain_eq_smul_directChain {k A F P 𝔽 K : Type*}
    [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
    [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
    {l : ∀ j, m j} {L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
    {γ d : ℕ → k} {p : ℕ}
    (hL : ∀ j < 2 * p,
      LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g) (ψ : (P → 𝔽) → k)
    (σ : k →+* K) {B : ℕ → ℝ} (hd : ∀ i < p, ‖σ (d i)‖ ≤ B i)
    (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ∃ c : k, ‖σ c‖ ≤ ∏ i ∈ range p, B i ∧ ∀ φ : V 0, IsRamified red (π 0) φ →
      gluedChain π D L l ψ d p φ = c • directChain L l (2 * p)
        ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) φ) := by
  refine ⟨_, ?_, fun φ hφ ↦ gluedChain_eq_smul_directChain hred p hL hg hφ ψ d⟩
  refine σ.norm_map_prod_mul_natCast_mul_prod_le (range p) (fun i ↦ range (2 * i + 2))
    (fun i ↦ #(piNonzeroVectors (m (2 * i + 1)) P 𝔽)) (fun i hi ↦ hd i (mem_range.mp hi)) ?_
  intro i hi j hj
  exact hγ j (by have := mem_range.mp hi; have := mem_range.mp hj; omega)

/-- The level-prime power budget for the glued-to-direct identity. If each mapped double-lift
factor has norm at most `N^(2*f*b)` and the mapped `Up` commutation factors at indices
`j < 2 * p` have norm at most one, the scalar has norm at most `N^((2*p)*f*b)`.
In the level-prime application, `f` counts the infinite places of the number field `E`,
and `b` is the weight. -/
theorem exists_norm_map_le_and_gluedChain_eq_smul_directChain_rpow {k A F P 𝔽 K : Type*}
    [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
    [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
    {l : ∀ j, m j} {L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
    {γ d : ℕ → k} {p : ℕ}
    (hL : ∀ j < 2 * p,
      LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g) (ψ : (P → 𝔽) → k)
    (σ : k →+* K) (N : ℕ) (f b : ℝ)
    (hd : ∀ i < p, ‖σ (d i)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ∃ c : k, ‖σ c‖ ≤ (N : ℝ) ^ (2 * (p : ℝ) * f * b) ∧ ∀ φ : V 0, IsRamified red (π 0) φ →
      gluedChain π D L l ψ d p φ = c • directChain L l (2 * p)
        ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) φ) := by
  obtain ⟨c, hc, heq⟩ := exists_norm_map_le_and_gluedChain_eq_smul_directChain hred hL hg ψ σ hd hγ
  refine ⟨c, ?_, heq⟩
  rw [prod_const, card_range, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)] at hc
  convert hc using 2
  ring

end TauCeti.ThetaLift
