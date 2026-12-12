/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ThetaLift.UpOperator
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The ultrametric cost of replacing glued theta lifts by direct lifts

On ramified vectors a chain of glued double lifts becomes a chain of direct lifts evaluated
on a power of `Up`, up to a scalar. After mapping to an ultrametric seminormed ring with
`‖1‖ = 1`, the counts of primitive residue columns have norm at most one. If the mapped
commutation factors also lie in the closed unit ball, only the double-lift factors contribute
to the norm budget.

This is the scalar estimate in `New.Data.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain`
in `New/UpperBound/Divisibility/ValuationAtLevel.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ValuationAtLevel.lean
-/

public section

open Finset Matrix

namespace TauCeti.ThetaLift

/-- The explicit scalar `c` in `gluedChain_eq_smul_directChain` and `gauge_sum_gluedChain_le`
satisfies `‖σ c‖ ≤ ∏ i ∈ range p, B i`. Here `B i` bounds the norm of the mapped double-lift
factor, and the mapped commutation factors at indices `j < 2 * p` must have norm at most one. -/
theorem norm_map_gluedChain_scalar_le {k P 𝔽 K : Type*}
    [CommSemiring k] [Zero 𝔽] [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    (m : ℕ → Type*) [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {γ d : ℕ → k} {p : ℕ} (σ : k →+* K) {B : ℕ → ℝ}
    (hd : ∀ i < p, ‖σ (d i)‖ ≤ B i) (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ‖σ (∏ i ∈ range p, (d i * #(piNonzeroVectors (m (2 * i + 1)) P 𝔽) *
      ∏ j ∈ range (2 * i + 2), γ j))‖ ≤ ∏ i ∈ range p, B i := by
  simp only [map_prod, map_mul, map_natCast, mul_assoc]
  refine (range p).norm_prod_mul_le_prod_of_norm_le_one (fun i hi ↦ hd i (mem_range.mp hi)) ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hcomm : ‖∏ j ∈ range (2 * i + 2), σ (γ j)‖ ≤ 1 :=
    norm_prod_le_one fun j hj ↦ hγ j ((mem_range.mp hj).trans_le (by omega))
  exact (norm_mul_le_of_norm_le_one_right hcomm _).trans (IsUltrametricDist.norm_natCast_le_one K _)

/-- The level-prime power budget for the glued-to-direct identity. If each mapped double-lift
factor has norm at most `N^(2*f*b)` and the mapped `Up` commutation factors at indices
`j < 2 * p` have norm at most one, the common scalar `c` satisfies `‖σ c‖ ≤ N^((2*p)*f*b)`.
It works for every lift family obeying the prefix lift laws and every ramified input.
In the level-prime application, `f` counts the infinite places of the number field `E`,
and `b` is the value of the base weight at the `b`-places. -/
theorem exists_norm_map_le_rpow_and_gluedChain_eq_smul_directChain {k A F P 𝔽 K : Type*}
    [CommRing k] [CommRing A] [CommRing F] [Algebra A F] [Field 𝔽]
    [Fintype P] [DecidableEq P] [Fintype 𝔽] [DecidableEq 𝔽]
    [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    {red : A →+* (P → 𝔽)} [IsLocalHom red] (hred : Function.Surjective red)
    {π : ∀ j, Representation k (GL (m j) F) (V j)} {D : ∀ j, GL (m j) F}
    {l : ∀ j, m j} {γ d : ℕ → k} {p : ℕ}
    {g : (m 0 → P → 𝔽) → GL (m 0) A} (hg : IsUpFamily red (l 0) g) (ψ : (P → 𝔽) → k)
    (σ : k →+* K) (N : ℕ) (f b : ℝ)
    (hd : ∀ i < p, ‖σ (d i)‖ ≤ (N : ℝ) ^ (2 * f * b))
    (hγ : ∀ j < 2 * p, ‖σ (γ j)‖ ≤ 1) :
    ∃ c : k, ‖σ c‖ ≤ (N : ℝ) ^ (2 * (p : ℝ) * f * b) ∧
      ∀ (L : ∀ j, (Matrix (m (j + 1)) (m j) (P → 𝔽) → k) →ₗ[k] V j →ₗ[k] V (j + 1)),
        (∀ j < 2 * p,
          LiftLaw red (π j) (π (j + 1)) (D j) (D (j + 1)) (l j) (l (j + 1)) (L j) (γ j)) →
        ∀ φ : V 0, IsRamified red (π 0) φ →
          gluedChain π D L l ψ d p φ = c • directChain L l (2 * p)
            ((upOperator (π 0) (D 0) (l 0) g ψ ^ p) φ) := by
  refine ⟨_, ?_, fun _ hL φ hφ ↦ gluedChain_eq_smul_directChain hred p hL hg hφ ψ d⟩
  have hc := norm_map_gluedChain_scalar_le (P := P) (𝔽 := 𝔽) m σ hd hγ
  rw [prod_const, card_range, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)] at hc
  convert hc using 2
  ring

end TauCeti.ThetaLift
