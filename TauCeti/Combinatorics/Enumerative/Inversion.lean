/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Finset.Basic

/-!
# Subset inversion and binomial inversion

Inversion on the Boolean lattice of finite subsets of a type, in its subset form and, on a finite
type, its superset form, and binomial inversion for sequences, all with values in an additive
commutative group and signs acting as integer scalars.

The proofs substitute one side into the other and exchange the sums; the inner alternating sum
over an interval `[V, T]` of finite sets is `1` if `V = T` and `0` otherwise
(`Finset.sum_Icc_neg_one_pow_card_sub_card_left`, `Finset.sum_Icc_neg_one_pow_card_sub_card_right`
in `TauCeti.Data.Finset.Basic`). The superset form is the subset form for the
complementary sets, and binomial inversion is the subset form for functions of the cardinality.

## Main results

* `Finset.sum_subset_eq_iff`: `g T = ∑_{U ⊆ T} f U` for all `T` if and only if
  `f T = ∑_{U ⊆ T} (-1) ^ |T \ U| g U` for all `T`.
* `Finset.sum_superset_eq_iff`: on a finite type, `g T = ∑_{U ⊇ T} f U` for all `T` if and only if
  `f T = ∑_{U ⊇ T} (-1) ^ |U \ T| g U` for all `T`.
* `Finset.sum_powerset_neg_one_pow_card_sdiff_smul`: the signed sum of subset inversion for a
  function of the cardinality is the signed sum of binomial inversion.
* `TauCeti.sum_choose_eq_iff`: `b n = ∑ₖ (n choose k) a k` for all `n` if and only if
  `a n = ∑ₖ (-1) ^ (n - k) (n choose k) b k` for all `n`.

The exponential form of binomial inversion, `egf b = egf a * exp`, is
`TauCeti.egf_eq_egf_mul_exp_iff` in `TauCeti.Combinatorics.Enumerative.ExponentialFormula`.

The subset inversions and the binomial inversion are adapted from B. Braams, `lean-COMB`,
`COMB/GeneratingFunctions/Inversion.lean` (<https://github.com/bjbraams/lean-COMB>), where they
are stated over a ring; here they are proved directly over an additive commutative group.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Theorem 2.1.1, p. 195, equation (2.8), p. 197, and equations (2.9)–(2.10), p. 198.
* M. Aigner, *A Course in Enumeration*, Springer GTM 238, 2007, Theorem 5.1, p. 184,
  Theorem 5.3, p. 185, and equation (12), p. 64.
-/

public section

open Finset

namespace Finset

variable {α M : Type*} [DecidableEq α] [AddCommGroup M]

/-- **Subset inversion.** For functions `f, g` on the finite subsets of a type with values in an
additive commutative group, `g T = ∑_{U ⊆ T} f U` for all `T` if and only if
`f T = ∑_{U ⊆ T} (-1) ^ |T \ U| g U` for all `T`. -/
theorem sum_subset_eq_iff (f g : Finset α → M) :
    (∀ T, g T = ∑ U ∈ T.powerset, f U) ↔
      ∀ T, f T = ∑ U ∈ T.powerset, ((-1 : ℤ) ^ #(T \ U)) • g U := by
  have hc (T : Finset α) : ∑ U ∈ T.powerset, ((-1 : ℤ) ^ #(T \ U)) • g U =
      ∑ U ∈ T.powerset, ((-1 : ℤ) ^ (#T - #U)) • g U :=
    sum_congr rfl fun U hU => by rw [card_sdiff_of_subset (mem_powerset.1 hU)]
  simp_rw [hc]
  refine ⟨fun h T => ?_, fun h T => ?_⟩
  · simp_rw [h, smul_sum]
    rw [sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc]
    simp_rw [← sum_smul, sum_Icc_neg_one_pow_card_sub_card_right]
    simp
  · simp_rw [h]
    rw [sum_powerset_sum_powerset_eq_sum_powerset_sum_Icc]
    simp_rw [← sum_smul, sum_Icc_neg_one_pow_card_sub_card_left]
    simp

/-- **Subset inversion, superset form.** For functions `f, g` on the subsets of a finite type
with values in an additive commutative group, `g T = ∑_{U ⊇ T} f U` for all `T` if and only if
`f T = ∑_{U ⊇ T} (-1) ^ |U \ T| g U` for all `T`. -/
theorem sum_superset_eq_iff [Fintype α] (f g : Finset α → M) :
    (∀ T, g T = ∑ U with T ⊆ U, f U) ↔
      ∀ T, f T = ∑ U with T ⊆ U, ((-1 : ℤ) ^ #(U \ T)) • g U := by
  -- The sets containing `T` are the complements of the subsets of `Tᶜ`.
  have hc (T : Finset α) (φ : Finset α → M) : ∑ U with T ⊆ U, φ U = ∑ W ∈ Tᶜ.powerset, φ Wᶜ :=
    sum_nbij' (· ᶜ) (· ᶜ) (by simp) (fun _ h => by simpa [subset_compl_comm] using h)
      (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (fun _ _ => by rw [compl_compl])
  calc (∀ T, g T = ∑ U with T ⊆ U, f U) ↔ ∀ S, g Sᶜ = ∑ W ∈ S.powerset, f Wᶜ := by
        rw [compl_involutive.surjective.forall]
        simp only [hc, compl_compl]
    _ ↔ ∀ S, f Sᶜ = ∑ W ∈ S.powerset, ((-1 : ℤ) ^ #(S \ W)) • g Wᶜ :=
        sum_subset_eq_iff (fun W => f Wᶜ) (fun W => g Wᶜ)
    _ ↔ ∀ T, f T = ∑ U with T ⊆ U, ((-1 : ℤ) ^ #(U \ T)) • g U := by
        rw [compl_involutive.surjective.forall (p := fun T => f T = _)]
        simp only [hc, compl_compl, compl_sdiff_compl]

/-- A signed sum over the subsets of `T` whose terms depend only on the size of the subset, grouped
by that size: `∑_{U ⊆ T} (-1) ^ |T \ U| b |U| = ∑ₖ (-1) ^ (|T| - k) (|T| choose k) b k`. -/
theorem sum_powerset_neg_one_pow_card_sdiff_smul (T : Finset α) (b : ℕ → M) :
    ∑ U ∈ T.powerset, ((-1 : ℤ) ^ #(T \ U)) • b #U =
      ∑ k ∈ range (#T + 1), ((-1 : ℤ) ^ (#T - k) * (#T).choose k) • b k := by
  rw [sum_congr rfl fun U hU => by rw [card_sdiff_of_subset (mem_powerset.1 hU)],
    sum_powerset_apply_card (fun k => ((-1 : ℤ) ^ (#T - k)) • b k)]
  exact sum_congr rfl fun k _ => by rw [mul_smul, natCast_zsmul, smul_comm]

end Finset

namespace TauCeti

variable {M : Type*} [AddCommGroup M]

/-- **Binomial inversion.** For sequences `a, b` in an additive commutative group,
`b n = ∑ₖ (n choose k) a k` for all `n` if and only if
`a n = ∑ₖ (-1) ^ (n - k) (n choose k) b k` for all `n`. -/
theorem sum_choose_eq_iff (a b : ℕ → M) :
    (∀ n, b n = ∑ k ∈ range (n + 1), n.choose k • a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * n.choose k) • b k := by
  -- Subset inversion for functions of the cardinality, with both sums grouped by cardinality.
  have key := Finset.sum_subset_eq_iff (fun U : Finset ℕ => a #U) (fun U => b #U)
  simp only [sum_powerset_apply_card, sum_powerset_neg_one_pow_card_sdiff_smul] at key
  have hcard (P : ℕ → Prop) : (∀ T : Finset ℕ, P #T) ↔ ∀ n, P n :=
    ⟨fun h n => by simpa using h (range n), fun h T => h _⟩
  exact (hcard fun n => b n = ∑ k ∈ range (n + 1), n.choose k • a k).symm.trans (key.trans
    (hcard fun n => a n = ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * n.choose k) • b k))

end TauCeti
