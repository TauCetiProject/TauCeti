/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.UpOperator

/-!
# Expanding a chain of glued theta lifts

Choose one residue vector in the middle space of each double lift. With the choices fixed,
the chain is a composition of single-datum lifts and translations, with no residue sums left.
Summing over the tuples of choices recovers the glued chain, with its common scalar factored out.
This expansion allows bounds on individual chains to be combined, with multiplicity controlled
by the ranks of the middle spaces rather than the ranks of the spaces of matrices.

The expansion and its count are the finite residue calculation in
`New/UpperBound/Divisibility/ChainDatumExpansion.lean` of lsernau/grh-lean (`72fead1`),
`New.Data.IsChainDatum.gluedTensor_eq_sum_translates` and `New.Data.card_gluingClasses_le`.
-/

public section

open Finset
open scoped Matrix

namespace TauCeti.ThetaLift

variable {k F R : Type*} [CommRing F] [Mul R] [AddCommMonoid R] [DecidableEq R]
  {m : ℕ → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] {V : ℕ → Type*}

section Summand

variable [CommSemiring k] [∀ j, AddCommMonoid (V j)] [∀ j, Module k (V j)]
  (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
  (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
  (l : ∀ j, m j) (ψ : R → k)

/-- The summand of a glued chain with a specified residue vector at each middle space.
The scalar factors of the double lifts are not included. -/
def gluedChainSummand : (p : ℕ) → (∀ i : Fin p, m (2 * i + 1) → R) → (V 0 →ₗ[k] V (2 * p))
  | 0, _ => LinearMap.id
  | p + 1, y =>
      π (2 * p + 2) (D (2 * p + 2)) ∘ₗ
        L (2 * p + 1) (charDatum ψ (l (2 * p + 2)) (y (Fin.last p))) ∘ₗ
        L (2 * p) (lastColDatum k (l (2 * p)) (y (Fin.last p))) ∘ₗ
        gluedChainSummand p (Fin.init y)

/-- The chain summand with no double lifts is the identity. -/
@[simp]
theorem gluedChainSummand_zero (y : ∀ i : Fin 0, m (2 * i + 1) → R) :
    gluedChainSummand π D L l ψ 0 y = LinearMap.id := (rfl)

/-- Appending a residue vector appends the corresponding pair of single lifts and the
translation on the final space. -/
@[simp]
theorem gluedChainSummand_succ (p : ℕ) (y : ∀ i : Fin (p + 1), m (2 * i + 1) → R) :
    gluedChainSummand π D L l ψ (p + 1) y =
      π (2 * p + 2) (D (2 * p + 2)) ∘ₗ
        L (2 * p + 1) (charDatum ψ (l (2 * p + 2)) (y (Fin.last p))) ∘ₗ
        L (2 * p) (lastColDatum k (l (2 * p)) (y (Fin.last p))) ∘ₗ
        gluedChainSummand π D L l ψ p (Fin.init y) := (rfl)

end Summand

section Expansion

variable [CommRing k] [Fintype R] [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  (π : ∀ j, Representation k (GL (m j) F) (V j)) (D : ∀ j, GL (m j) F)
  (L : ∀ j, (Matrix (m (j + 1)) (m j) R → k) →ₗ[k] V j →ₗ[k] V (j + 1))
  (l : ∀ j, m j) (ψ : R → k)

/-- Expanding the residue sum in each glued double lift gives one term per tuple of middle
residue vectors, with the product of the double-lift scalars common to all terms. -/
theorem gluedChain_eq_sum_summand (d : ℕ → k) (p : ℕ) :
    gluedChain π D L l ψ d p =
      (∏ i ∈ range p, d i) • ∑ y, gluedChainSummand π D L l ψ p y := by
  classical
  induction p with
  | zero => simp
  | succ p ih =>
    ext v
    -- Separate the last residue vector from the choices in the earlier double lifts.
    rw [gluedChain_succ, prod_range_succ, ih, ← (Fin.snocEquiv _).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, gluedChainSummand_succ,
      Fin.snoc_last, Fin.init_snoc, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      gluedLift_apply, map_smul, map_sum, smul_smul, Finset.smul_sum, mul_comm (∏ i ∈ range p, d i)]
    rw [Finset.sum_comm]
    -- The endpoint `2 * p + 1 + 1` in `gluedChain_succ` is definitionally `2 * p + 2`.
    rfl

end Expansion

/-- The exact number of terms in the residue expansion is the residue cardinality raised to
the sum of the middle ranks. -/
theorem card_gluingChoices {R : Type*} [Fintype R] (m : ℕ → Type*) [∀ j, Fintype (m j)] (p : ℕ) :
    Nat.card (∀ i : Fin p, m (2 * i + 1) → R) =
      Fintype.card R ^ (∑ i : Fin p, Fintype.card (m (2 * i + 1))) := by
  rw [Nat.card_pi]
  simp only [Nat.card_fun, Nat.card_eq_fintype_card, Finset.prod_pow_eq_pow_sum]

/-- For a product of residue rings of the same cardinality, a uniform bound `n` on the middle
ranks gives at most `#𝔽 ^ (#P * p * n)` gluing choices for `p` double lifts. -/
theorem card_gluingChoices_pi_le {P 𝔽 : Type*} [Fintype P] [Fintype 𝔽] [Nonempty 𝔽]
    (m : ℕ → Type*) [∀ j, Fintype (m j)] {p n : ℕ}
    (hm : ∀ i : Fin p, Fintype.card (m (2 * i + 1)) ≤ n) :
    Nat.card (∀ i : Fin p, m (2 * i + 1) → P → 𝔽) ≤
      Fintype.card 𝔽 ^ (Fintype.card P * p * n) := by
  classical
  rw [card_gluingChoices, Fintype.card_fun, ← pow_mul, mul_assoc]
  have hsum : (∑ i : Fin p, Fintype.card (m (2 * i + 1))) ≤ p * n := by
    simpa using (Finset.sum_le_sum (fun i _ ↦ hm i) :
      (∑ i : Fin p, Fintype.card (m (2 * i + 1))) ≤ ∑ _i : Fin p, n)
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ hsum)

end TauCeti.ThetaLift
