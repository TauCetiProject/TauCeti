/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
import TauCeti.Algebra.Ring.QPochhammer.Order
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.GroupTheory.FiniteAbelian.InverseAutSum

/-!
# The Cohen–Lenstra distribution

Fix a prime `p` and an integer `u ≥ 0`, and put `c_{p,u} = ∏_{j ≥ u + 1} (1 - p ^ (-j))`. The
**Cohen–Lenstra distribution** `μ_{p,u}` is the probability law on the isomorphism classes of
finite abelian `p`-groups that gives the class of `A` the mass

`μ_{p,u}(A) = c_{p,u} / (|A| ^ u |Aut A|)`.

For odd `p`, the law `μ_{p,0}` is the conjectural distribution of the `p`-parts of the class
groups of imaginary quadratic fields, and `μ_{p,1}` that of real quadratic fields; as probability
laws they are defined at every prime, `2` included. The isomorphism classes are the partition
classes `TauCeti.FinAbPGroupClass`, represented by `TauCeti.FinAbPGroupClass.toGroup p A`.

That the masses add up to one is the **Cohen–Lenstra mass formula**, a restatement of the
weighted inverse automorphism sum `∑_A 1 / (|A| ^ u |Aut A|) = c_{p,u}⁻¹`. Grouping the classes
by their order `p ^ n`, Hall's identity
(`TauCeti.FinAbPGroupClass.sum_inv_natCard_addEquiv_toGroup`) evaluates the inner sums, and the
outer sum is Euler's expansion `1 / (z; q)_∞ = ∑_n z ^ n / (q; q)_n`
(`TauCeti.hasSum_inv_tprod_one_sub_mul_pow`) at `q = p⁻¹`, `z = p ^ (-(u + 1))`:

`∑_A 1 / (|A| ^ u |Aut A|) = ∑_n p ^ (-u n) p ^ (-n) / (p⁻¹; p⁻¹)_n = c_{p,u}⁻¹`.

The same expansion of `c_{p,u}⁻¹` gives `0 < c_{p,u} < 1`.

## Main definitions

* `TauCeti.Probability.cohenLenstraConstant p u`: the constant `c_{p,u}`.
* `TauCeti.Probability.cohenLenstraWeight p u A`: the mass `c_{p,u} / (|A| ^ u |Aut A|)` in
  `ℝ≥0∞`.
* `TauCeti.Probability.cohenLenstraPMF hp u`: the Cohen–Lenstra distribution `μ_{p,u}`, as a
  probability mass function on `TauCeti.FinAbPGroupClass`.

## Main results

* `TauCeti.Probability.hasSum_inv_cohenLenstraConstant`: the expansion
  `c_{p,u}⁻¹ = ∑_n p ^ (-(u + 1) n) / (p⁻¹; p⁻¹)_n`.
* `TauCeti.Probability.cohenLenstraConstant_pos`, `TauCeti.Probability.cohenLenstraConstant_lt_one`:
  `0 < c_{p,u} < 1`.
* `TauCeti.Probability.cohenLenstraConstant_eq_mul`: `c_{p,u} = (1 - p ^ (-(u + 1))) c_{p,u+1}`.
* `TauCeti.Probability.cohenLenstraConstant_eq_qPochhammer_mul`:
  `c_{p,u} = ∏_{j = u + 1}^{u + k} (1 - p ^ (-j)) c_{p,u+k}`.
* `TauCeti.Probability.hasSum_inv_natCard_pow_mul_natCard_addEquiv_toGroup`: the weighted inverse
  automorphism sum `∑_A 1 / (|A| ^ u |Aut A|) = c_{p,u}⁻¹`.
* `TauCeti.Probability.hasSum_cohenLenstraWeight`: the Cohen–Lenstra mass formula.
* `TauCeti.Probability.cohenLenstraWeight_zero`: the trivial group has mass `c_{p,u}`.
* `TauCeti.Probability.cohenLenstraWeight_mul_natCard`: `μ_{p,u}(A) |A| ^ u |Aut A| = c_{p,u}`.

## References

* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984.
* M. M. Wood, *Random integral matrices and the Cohen–Lenstra heuristics*, Amer. J. Math. 141
  (2019); arXiv:1504.04391, Lemma 3.2 and Theorem 1.3.
* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §8.1.
-/

public section

noncomputable section

open scoped ENNReal

open TauCeti.FinAbPGroupClass

namespace TauCeti.Probability

/-! ### The constant `c_{p,u}` -/

/-- The Cohen–Lenstra constant `c_{p,u} = ∏_{j ≥ u + 1} (1 - p ^ (-j))`, written as the product
`∏_{j ≥ 0} (1 - p⁻¹ ^ (j + u + 1))`. -/
def cohenLenstraConstant (p u : ℕ) : ℝ :=
  ∏' j : ℕ, (1 - (p : ℝ)⁻¹ ^ (j + u + 1))

theorem cohenLenstraConstant_def (p u : ℕ) :
    cohenLenstraConstant p u = ∏' j : ℕ, (1 - (p : ℝ)⁻¹ ^ (j + u + 1)) :=
  (rfl)

section Constant

variable {p : ℕ}

/-- For `p = 1` the first factor `1 - 1⁻¹ ^ (u + 1)` vanishes, so `c_{1,u} = 0`. -/
private theorem cohenLenstraConstant_one (u : ℕ) : cohenLenstraConstant 1 u = 0 :=
  tprod_of_exists_eq_zero ⟨0, by simp⟩

/-- For `p ≠ 1`, `c_{p,u}⁻¹ = ∑_n (p⁻¹ ^ (u + 1)) ^ n / (p⁻¹; p⁻¹)_n`: this is Euler's expansion
`1 / (z; q)_∞ = ∑_n z ^ n / (q; q)_n` at `z = p⁻¹ ^ (u + 1)` and `q = p⁻¹`. -/
theorem hasSum_inv_cohenLenstraConstant (hp : p ≠ 1) (u : ℕ) :
    HasSum (fun n ↦ ((p : ℝ)⁻¹ ^ (u + 1)) ^ n / qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ n)
      (cohenLenstraConstant p u)⁻¹ := by
  have hq := RCLike.norm_natCast_inv_lt_one_of_ne_one (K := ℝ) hp
  have hz : ‖(p : ℝ)⁻¹ ^ (u + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq u.succ_ne_zero
  have h := hasSum_inv_tprod_one_sub_mul_pow hq hz
  rwa [show (fun j : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (u + 1) * (p : ℝ)⁻¹ ^ j) =
    fun j ↦ 1 - (p : ℝ)⁻¹ ^ (j + u + 1) from funext fun j ↦ by ring,
    ← cohenLenstraConstant_def] at h

/-- The terms `(p⁻¹ ^ (u + 1)) ^ n / (p⁻¹; p⁻¹)_n` of the expansion of `c_{p,u}⁻¹` are
nonnegative. -/
private theorem pow_div_qPochhammer_nonneg (p u n : ℕ) :
    0 ≤ ((p : ℝ)⁻¹ ^ (u + 1)) ^ n / qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ n :=
  div_nonneg (by positivity)
    (qPochhammer_nonneg (Nat.cast_inv_le_one p) (by positivity) (Nat.cast_inv_le_one p) n)

/-- For `p ≠ 1` the Cohen–Lenstra constant is positive. (For `p = 1` it vanishes.) -/
theorem cohenLenstraConstant_pos (hp : p ≠ 1) (u : ℕ) : 0 < cohenLenstraConstant p u := by
  -- The expansion of `c_{p,u}⁻¹` has nonnegative terms and first term `1`.
  have h := le_hasSum (hasSum_inv_cohenLenstraConstant hp u) 0 fun n _ ↦
    pow_div_qPochhammer_nonneg p u n
  simp only [pow_zero, qPochhammer_zero, div_one] at h
  exact inv_pos.1 (one_pos.trans_le h)

/-- The Cohen–Lenstra constant is nonnegative. -/
theorem cohenLenstraConstant_nonneg (p u : ℕ) : 0 ≤ cohenLenstraConstant p u := by
  rcases eq_or_ne p 1 with rfl | hp
  · rw [cohenLenstraConstant_one]
  · exact (cohenLenstraConstant_pos hp u).le

/-- For `p ≠ 0` the Cohen–Lenstra constant is less than one. (For `p = 0` every factor is `1`.) -/
theorem cohenLenstraConstant_lt_one (hp : p ≠ 0) (u : ℕ) : cohenLenstraConstant p u < 1 := by
  rcases eq_or_ne p 1 with rfl | hp₁
  · rw [cohenLenstraConstant_one]
    exact one_pos
  -- The first two terms `1 + p⁻¹ ^ (u + 1) / (1 - p⁻¹)` of the expansion of `c_{p,u}⁻¹`
  -- already exceed `1`.
  have h := sum_le_hasSum (Finset.range 2) (fun n _ ↦ pow_div_qPochhammer_nonneg p u n)
    (hasSum_inv_cohenLenstraConstant hp₁ u)
  have hq : (p : ℝ)⁻¹ < 1 := by
    simpa using RCLike.norm_natCast_inv_lt_one_of_ne_one (K := ℝ) hp₁
  have hpos : 0 < (p : ℝ)⁻¹ ^ (u + 1) / (1 - (p : ℝ)⁻¹) :=
    div_pos (by positivity) (sub_pos.2 hq)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, qPochhammer_zero,
    qPochhammer_one, pow_one, div_one, zero_add] at h
  exact (one_lt_inv₀ (cohenLenstraConstant_pos hp₁ u)).1 (by linarith)

/-- Splitting off the first factor: `c_{p,u} = (1 - p ^ (-(u + 1))) c_{p,u+1}`. -/
theorem cohenLenstraConstant_eq_mul (p u : ℕ) :
    cohenLenstraConstant p u = (1 - (p : ℝ)⁻¹ ^ (u + 1)) * cohenLenstraConstant p (u + 1) := by
  have hm : Multipliable fun j : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ (j + 1 + u + 1) := by
    rcases eq_or_ne p 1 with rfl | hp
    · exact multipliable_of_exists_eq_zero ⟨0, by simp⟩
    · exact (multipliable_one_sub_mul_pow (RCLike.norm_natCast_inv_lt_one_of_ne_one hp)
        ((p : ℝ)⁻¹ ^ (u + 2))).congr fun j ↦ by ring
  rw [cohenLenstraConstant_def, tprod_eq_zero_mul' hm, cohenLenstraConstant_def]
  congr 1
  · simp
  · exact tprod_congr fun j ↦ by ring_nf

/-- Splitting off the first `k` factors:
`c_{p,u} = ∏_{j = u + 1}^{u + k} (1 - p ^ (-j)) c_{p,u+k}`. -/
theorem cohenLenstraConstant_eq_qPochhammer_mul (p u k : ℕ) :
    cohenLenstraConstant p u =
      qPochhammer ((p : ℝ)⁻¹ ^ (u + 1)) (p : ℝ)⁻¹ k * cohenLenstraConstant p (u + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, cohenLenstraConstant_eq_mul p (u + k), qPochhammer_succ, ← pow_add, ← mul_assoc,
      Nat.add_right_comm u 1 k, Nat.add_assoc u k 1]

end Constant

/-! ### The Cohen–Lenstra weights -/

/-- The Cohen–Lenstra weight `c_{p,u} / (|A| ^ u |Aut A|)` of the class `A` of finite abelian
`p`-groups, with `|A|` and `|Aut A|` computed on the representative
`TauCeti.FinAbPGroupClass.toGroup p A`. -/
def cohenLenstraWeight (p u : ℕ) (A : FinAbPGroupClass) : ℝ≥0∞ :=
  ENNReal.ofReal (cohenLenstraConstant p u /
    ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A)))

theorem cohenLenstraWeight_def (p u : ℕ) (A : FinAbPGroupClass) :
    cohenLenstraWeight p u A = ENNReal.ofReal (cohenLenstraConstant p u /
      ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))) :=
  (rfl)

/-- The real value of the Cohen–Lenstra weight is `c_{p,u} / (|A| ^ u |Aut A|)`. -/
theorem toReal_cohenLenstraWeight (p u : ℕ) (A : FinAbPGroupClass) :
    (cohenLenstraWeight p u A).toReal = cohenLenstraConstant p u /
      ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A)) :=
  ENNReal.toReal_ofReal (by have := cohenLenstraConstant_nonneg p u; positivity)

/-- The trivial group has Cohen–Lenstra weight `c_{p,u}`. -/
@[simp]
theorem cohenLenstraWeight_zero (p u : ℕ) :
    cohenLenstraWeight p u 0 = ENNReal.ofReal (cohenLenstraConstant p u) := by
  have : Subsingleton (toGroup p 0 ≃+ toGroup p 0) :=
    ⟨fun _ _ ↦ AddEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
  simp [cohenLenstraWeight_def]

/-- The Cohen–Lenstra weight is proportional to `1 / (|A| ^ u |Aut A|)`:
`μ_{p,u}(A) |A| ^ u |Aut A| = c_{p,u}`. -/
theorem cohenLenstraWeight_mul_natCard {p : ℕ} [NeZero p] (u : ℕ) (A : FinAbPGroupClass) :
    cohenLenstraWeight p u A *
        ((Nat.card (toGroup p A) : ℝ≥0∞) ^ u * Nat.card (toGroup p A ≃+ toGroup p A)) =
      ENNReal.ofReal (cohenLenstraConstant p u) := by
  have hA :
      (0 : ℝ) < (Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A) := by
    have := natCard_addEquiv_pos (p := p) A
    have : 0 < p := Nat.pos_of_neZero p
    simp only [card_toGroup, Nat.cast_pow]
    positivity
  rw [cohenLenstraWeight_def, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg (cohenLenstraConstant_nonneg p u) hA.le),
    div_mul_cancel₀ _ hA.ne']

/-! ### The mass formula -/

/-- **The weighted inverse automorphism sum.** For a prime `p` and `u ≥ 0`, the sum of
`1 / (|A| ^ u |Aut A|)` over the isomorphism classes of finite abelian `p`-groups `A` is
`c_{p,u}⁻¹ = ∏_{j ≥ u + 1} (1 - p ^ (-j))⁻¹`. For `u = 0` this is Hall's formula
`∑_A 1 / |Aut A| = ∏_{j ≥ 1} (1 - p ^ (-j))⁻¹`. -/
theorem hasSum_inv_natCard_pow_mul_natCard_addEquiv_toGroup {p : ℕ} (hp : p.Prime) (u : ℕ) :
    HasSum (fun A : FinAbPGroupClass ↦
        ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹)
      (cohenLenstraConstant p u)⁻¹ := by
  set f : FinAbPGroupClass → ℝ := fun A ↦
    ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹
  -- By Hall's identity the classes of order `p ^ n` contribute
  -- `(p⁻¹ ^ (u + 1)) ^ n / (p⁻¹; p⁻¹)_n`, the `n`-th term of the expansion of `c_{p,u}⁻¹`.
  have hn (n : ℕ) : ∑ μ : n.Partition, f ⟨n, μ⟩ =
      ((p : ℝ)⁻¹ ^ (u + 1)) ^ n / qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ n := by
    simp only [f, card_toGroup, mul_inv, Nat.cast_pow, ← Finset.mul_sum,
      sum_inv_natCard_addEquiv_toGroup hp]
    ring
  have hsum : HasSum (fun n ↦ ∑ μ : n.Partition, f ⟨n, μ⟩) (cohenLenstraConstant p u)⁻¹ := by
    simpa only [hn] using hasSum_inv_cohenLenstraConstant hp.one_lt.ne' u
  have hf : Summable f := by
    refine (summable_sigma_of_nonneg fun _ ↦ by positivity).2 ⟨fun _ ↦ .of_finite, ?_⟩
    simpa only [tsum_fintype] using hsum.summable
  exact (hf.hasSum.sigma fun n ↦ hasSum_fintype _).unique hsum ▸ hf.hasSum

/-- **The Cohen–Lenstra mass formula.** For a prime `p` and `u ≥ 0`, the Cohen–Lenstra weights
`c_{p,u} / (|A| ^ u |Aut A|)` of the isomorphism classes of finite abelian `p`-groups add up to
one. -/
theorem hasSum_cohenLenstraWeight {p : ℕ} (hp : p.Prime) (u : ℕ) :
    HasSum (cohenLenstraWeight p u) 1 := by
  have h := (hasSum_inv_natCard_pow_mul_natCard_addEquiv_toGroup hp u).mul_left
    (cohenLenstraConstant p u)
  rw [mul_inv_cancel₀ (cohenLenstraConstant_pos hp.one_lt.ne' u).ne'] at h
  have h0 (A : FinAbPGroupClass) : 0 ≤ cohenLenstraConstant p u *
      ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹ := by
    have := cohenLenstraConstant_nonneg p u
    positivity
  have e : cohenLenstraWeight p u = fun A ↦ ENNReal.ofReal (cohenLenstraConstant p u *
      ((Nat.card (toGroup p A) : ℝ) ^ u * Nat.card (toGroup p A ≃+ toGroup p A))⁻¹) :=
    funext fun A ↦ by rw [cohenLenstraWeight_def, div_eq_mul_inv]
  rw [e, CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg h0 h.summable,
    h.tsum_eq, ENNReal.ofReal_one]

/-! ### The Cohen–Lenstra distribution -/

/-- The **Cohen–Lenstra distribution** `μ_{p,u}` for a prime `p` and `u ≥ 0`: the probability
mass function on the isomorphism classes of finite abelian `p`-groups with mass
`c_{p,u} / (|A| ^ u |Aut A|)` at the class of `A`. -/
def cohenLenstraPMF {p : ℕ} (hp : p.Prime) (u : ℕ) : PMF FinAbPGroupClass :=
  ⟨cohenLenstraWeight p u, hasSum_cohenLenstraWeight hp u⟩

@[simp]
theorem cohenLenstraPMF_apply {p : ℕ} (hp : p.Prime) (u : ℕ) (A : FinAbPGroupClass) :
    cohenLenstraPMF hp u A = cohenLenstraWeight p u A :=
  (rfl)

end TauCeti.Probability
