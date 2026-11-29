/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ThetaLift.UpOperator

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

/-- An ultrametric norm of the scalar in the glued-to-direct chain identity is bounded by
multiplying only the budgets for the double-lift factors. The primitive-vector counts and
all commutation factors have norm at most one. The statement permits a different loss at
each double lift. -/
theorem norm_map_gluedChain_scalar_le {k K : Type*} [CommSemiring k] [NormedField K]
    [IsUltrametricDist K] (σ : k →+* K) {p : ℕ} {d γ : ℕ → k} (count : ℕ → ℕ)
    {B : ℕ → ℝ} (hd : ∀ i < p, ‖σ (d i)‖ ≤ B i)
    (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ‖σ (∏ i ∈ range p, (d i * (count i : k) * ∏ j ∈ range (2 * i + 2), γ j))‖ ≤
      ∏ i ∈ range p, B i := by
  simp only [map_prod, map_mul, map_natCast, norm_prod, norm_mul]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hcomm : (∏ j ∈ range (2 * i + 2), ‖σ (γ j)‖) ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hγ j (by
      have := mem_range.mp hj
      omega)
  calc
    _ ≤ ‖σ (d i)‖ * 1 * 1 := by
      gcongr
      exact IsUltrametricDist.norm_natCast_le_one K (count i)
    _ ≤ B i := by simpa using hd i hi'

/-- Rewrite a chain of `p` glued double lifts on every ramified input as `2 * p` direct lifts
after `Up ^ p`, with one scalar independent of the input. If each double-lift factor costs at
most `N^(2*f*b)` and the `Up` commutation factors are integral, the scalar costs at most
`N^((2*p)*f*b)`. Here `f` is the number of places and `b` the weight in the level-prime
application. -/
theorem exists_gluedChain_scalar_norm_le {k A F P 𝔽 K : Type*}
    [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
    [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽] [NormedField K] [IsUltrametricDist K]
    {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
    {l : ∀ j, m j} {L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)}
    {γ d : ℕ → k} {p : ℕ}
    (hL : ∀ j, LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j))
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g) (ψ : (P → 𝔽) → k)
    (σ : k →+* K) (N : ℕ) (f b : ℝ)
    (hd : ∀ i < p, ‖σ (d i)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ∃ c : k, ‖σ c‖ ≤ (N : ℝ) ^ (2 * (p : ℝ) * f * b) ∧ ∀ φ : V 0, IsRamified red (π 0) φ →
      gluedChain π D L l ψ d p φ = c • directChain L l (2 * p)
        ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) φ) := by
  refine ⟨_, ?_, fun φ hφ ↦ gluedChain_eq_smul_directChain hred hL hg hφ ψ d p⟩
  have h := norm_map_gluedChain_scalar_le σ
    (fun i ↦ #(piNonzeroVectors (m (2 * i + 1)) P 𝔽)) hd hγ
  rw [prod_const, card_range, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)] at h
  convert h using 2
  ring

end TauCeti.ThetaLift
