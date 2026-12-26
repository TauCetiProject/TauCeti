/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.LinearRecurrence.NatShift
public import TauCeti.Algebra.Polynomial.FieldDivision
public import TauCeti.Analysis.Polynomial.L1Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Bounded remainders of powers of the indeterminate

If a polynomial splits, its roots lie in the closed unit disc and its roots on the
unit circle are simple, the remainders of all powers of `X` have uniformly bounded
coefficient ℓ¹-norm. If its roots lie in the open unit disc, these ℓ¹-norms are even
summable. The remainders give the weights expressing any term of a homogeneous linear
recurrence in terms of its initial values, so these are the bounds that make the solutions
of such a recurrence bounded, respectively summable.

Adjoining a factor `X - C z` to the divisor gives a contractive recurrence for the new
remainders when `‖z‖ < 1`. On the boundary, simplicity lets us recover the correction
to the old remainder by evaluating at `z`. In the open disc, the same recurrence
`‖X ^ (n + 1) % ((X - C z) q)‖₁ ≤ (1 + ‖z‖) ‖X ^ n % q‖₁ + ‖z‖ ‖X ^ n % ((X - C z) q)‖₁`
passes summability from `q` to `(X - C z) q` (`TauCeti.summable_of_le_mul_add`).

## Main results

* `Polynomial.Splits.exists_l1Norm_X_pow_mod_le`: roots in the closed unit disc, simple on
  the unit circle, give uniformly bounded remainders.
* `Polynomial.Splits.summable_l1Norm_X_pow_mod`: roots in the open unit disc give remainders
  with summable ℓ¹-norms.
* `Polynomial.Splits.summable_norm_of_aeval_funLeft_succ_eq_zero`: if the roots of a split
  polynomial `p` lie in the open unit disc, every sequence in a normed space killed by `p`
  evaluated at the shift is absolutely summable.
-/

public section

namespace Polynomial

variable {K : Type*} [NormedField K] {q : K[X]} {z : K} {B : ℝ}

/-- Adjoining a root `z` to the divisor gives the recurrence
`‖X ^ (n + 1) % ((X - C z) q)‖₁ ≤ (1 + ‖z‖) ‖X ^ n % q‖₁ + ‖z‖ ‖X ^ n % ((X - C z) q)‖₁`. -/
private theorem l1Norm_X_pow_succ_mod_le (n : ℕ) :
    (X ^ (n + 1) % ((X - C z) * q)).l1Norm ≤
      (1 + ‖z‖) * (X ^ n % q).l1Norm + ‖z‖ * (X ^ n % ((X - C z) * q)).l1Norm := by
  have hstep : X ^ (n + 1) % ((X - C z) * q) =
      (X - C z) * (X ^ n % q) + C z * (X ^ n % ((X - C z) * q)) := by
    have hx : (X : K[X]) ^ (n + 1) = (X - C z) * X ^ n + C z * X ^ n := by ring
    rw [hx, add_mod, C_mul_mod, mul_mod_mul_left]
  rw [hstep, ← l1Norm_X_sub_C, ← l1Norm_C z]
  exact (l1Norm_add_le _ _).trans (add_le_add (l1Norm_mul_le _ _) (l1Norm_mul_le _ _))

private theorem exists_l1Norm_X_pow_mod_le_of_norm_lt_one (hz : ‖z‖ < 1)
    (hb : ∀ n : ℕ, (X ^ n % q).l1Norm ≤ B) :
    ∃ M : ℝ, ∀ n : ℕ, (X ^ n % ((X - C z) * q)).l1Norm ≤ M := by
  let M := max (1 % ((X - C z) * q)).l1Norm ((1 + ‖z‖) * B / (1 - ‖z‖))
  have hM : (1 + ‖z‖) * B ≤ M * (1 - ‖z‖) :=
    (div_le_iff₀ (sub_pos.mpr hz)).mp (le_max_right _ _)
  refine ⟨M, fun n ↦ ?_⟩
  induction n with
  | zero => rw [pow_zero]; exact le_max_left _ _
  | succ n ih =>
    refine (l1Norm_X_pow_succ_mod_le n).trans ?_
    have := mul_le_mul_of_nonneg_left (hb n) (by positivity : (0 : ℝ) ≤ 1 + ‖z‖)
    have := mul_le_mul_of_nonneg_left ih (norm_nonneg z)
    linarith

private theorem summable_l1Norm_X_pow_mod_of_norm_lt_one (hz : ‖z‖ < 1)
    (hb : Summable fun n : ℕ ↦ (X ^ n % q).l1Norm) :
    Summable fun n : ℕ ↦ (X ^ n % ((X - C z) * q)).l1Norm :=
  TauCeti.summable_of_le_mul_add (fun _ ↦ l1Norm_nonneg _) (hb.mul_left (1 + ‖z‖)) hz fun n ↦
    (l1Norm_X_pow_succ_mod_le n).trans_eq (add_comm _ _)

private theorem exists_l1Norm_X_pow_mod_le_of_eval_ne_zero
    (hz : ‖z‖ ≤ 1) (hne : q.eval z ≠ 0)
    (hb : ∀ n : ℕ, (X ^ n % q).l1Norm ≤ B) :
    ∃ M : ℝ, ∀ n : ℕ, (X ^ n % ((X - C z) * q)).l1Norm ≤ M := by
  have hq : q ≠ 0 := by rintro rfl; simp at hne
  refine ⟨q.l1Norm * ((1 + B) / ‖q.eval z‖) + B, fun n ↦ ?_⟩
  have heval : ‖(X ^ n % q).eval z‖ ≤ B := by
    refine le_trans ?_ (hb n)
    have hv := (X ^ n % q).norm_eval_le_l1Norm_mul z
    rwa [max_eq_left hz, one_pow, mul_one] at hv
  have hdiv : ‖(X ^ n / q).eval z‖ ≤ (1 + B) / ‖q.eval z‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr hne), mul_comm, ← norm_mul, ← eval_mul,
      eq_sub_of_add_eq (EuclideanDomain.div_add_mod (X ^ n) q), eval_sub, eval_pow, eval_X]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz) heval)
  have hdeg : q.degree < (q * (X - C z)).degree := by
    rw [degree_mul, degree_X_sub_C, degree_eq_natDegree hq]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hrem : X ^ n % ((X - C z) * q) = q * C ((X ^ n / q).eval z) + X ^ n % q := by
    rw [mul_comm (X - C z)]
    conv_lhs => lhs; rw [← EuclideanDomain.div_add_mod (X ^ n) q]
    rw [add_mod, mul_mod_mul_left, mod_X_sub_C_eq_C_eval,
      (mod_eq_self_iff (ne_zero_of_degree_gt hdeg)).mpr ((degree_mod_lt _ hq).trans hdeg)]
  rw [hrem]
  refine (l1Norm_add_le _ _).trans (add_le_add ((l1Norm_mul_le _ _).trans ?_) (hb n))
  rw [l1Norm_C]
  exact mul_le_mul_of_nonneg_left hdiv q.l1Norm_nonneg

/-- If the roots of a split polynomial lie in the closed unit disc and those on the
unit circle are simple, the remainders of `X ^ n` modulo the polynomial have uniformly
bounded coefficient ℓ¹-norm. The divisor need not be monic. -/
theorem Splits.exists_l1Norm_X_pow_mod_le {p : K[X]} (hs : p.Splits)
    (hr : ∀ z : K, p.IsRoot z → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → p.rootMultiplicity z = 1)) :
    ∃ M : ℝ, ∀ n : ℕ, (X ^ n % p).l1Norm ≤ M := by
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using (hr 1 (by simp)).2 norm_one
  revert hr
  refine hs.induction_on_X_sub_C_mul hp (motive := fun p ↦ (∀ z : K, p.IsRoot z → ‖z‖ ≤ 1 ∧
    (‖z‖ = 1 → p.rootMultiplicity z = 1)) → ∃ M : ℝ, ∀ n : ℕ, (X ^ n % p).l1Norm ≤ M)
    (fun c hc _ ↦ ⟨0, fun n ↦ by rw [mod_C hc, l1Norm_zero]⟩) (fun z q hq _ ih hr ↦ ?_)
  have hp : (X - C z) * q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero z) hq
  have hdvd := dvd_mul_left q (X - C z)
  have hroots (w : K) (hw : q.IsRoot w) :
      ‖w‖ ≤ 1 ∧ (‖w‖ = 1 → q.rootMultiplicity w = 1) := by
    obtain ⟨hw₁, hmult⟩ := hr w (by simp [IsRoot.def, hw.eq_zero])
    refine ⟨hw₁, fun heq ↦ ?_⟩
    exact le_antisymm ((rootMultiplicity_le_rootMultiplicity_of_dvd hp hdvd w).trans_eq
      (hmult heq)) ((rootMultiplicity_pos hq).mpr hw)
  obtain ⟨B, hb⟩ := ih hroots
  obtain ⟨hz₁, hmult⟩ := hr z (by simp)
  rcases hz₁.lt_or_eq with h | h
  · exact exists_l1Norm_X_pow_mod_le_of_norm_lt_one h hb
  · refine exists_l1Norm_X_pow_mod_le_of_eval_ne_zero hz₁ (fun he ↦ ?_) hb
    have hm := hmult h
    rw [rootMultiplicity_mul hp, rootMultiplicity_X_sub_C_self] at hm
    have := (rootMultiplicity_pos hq).mpr he
    omega

/-- If the roots of a split polynomial lie in the open unit disc, the coefficient ℓ¹-norms of the
remainders of `X ^ n` modulo the polynomial form a summable sequence; in particular they tend to
zero. The divisor need not be monic. -/
theorem Splits.summable_l1Norm_X_pow_mod {p : K[X]} (hs : p.Splits)
    (hr : ∀ z : K, p.IsRoot z → ‖z‖ < 1) : Summable fun n : ℕ ↦ (X ^ n % p).l1Norm := by
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using hr 1 (by simp)
  revert hr
  refine hs.induction_on_X_sub_C_mul hp (motive := fun p ↦ (∀ z : K, p.IsRoot z → ‖z‖ < 1) →
    Summable fun n : ℕ ↦ (X ^ n % p).l1Norm)
    (fun c hc _ ↦ by simp [mod_C hc, l1Norm_zero]) (fun z q _ _ ih hr ↦ ?_)
  exact summable_l1Norm_X_pow_mod_of_norm_lt_one (hr z (by simp))
    (ih fun w hw ↦ hr w (by simp [IsRoot.def, hw.eq_zero]))

/-- If the roots of a split polynomial `p` lie in the open unit disc, every solution of the linear
recurrence with characteristic polynomial `p`, that is every sequence killed by `p` evaluated at
the shift of sequences, is absolutely summable. Its terms are combinations of the first terms
weighted by the coefficients of the remainders of `X ^ n` modulo `p`
(`TauCeti.eq_sum_coeff_X_pow_mod_smul_of_aeval_funLeft_succ_eq_zero`), whose ℓ¹-norms are
summable by `Polynomial.Splits.summable_l1Norm_X_pow_mod`. -/
theorem Splits.summable_norm_of_aeval_funLeft_succ_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace K E] {p : K[X]} (hs : p.Splits) (hr : ∀ z : K, p.IsRoot z → ‖z‖ < 1)
    {f : ℕ → E} (h : aeval (LinearMap.funLeft K E Nat.succ) p f = 0) :
    Summable fun n ↦ ‖f n‖ := by
  have hp : p ≠ 0 := by
    rintro rfl
    simpa using hr 1 (by simp)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hs.summable_l1Norm_X_pow_mod hr).mul_right (∑ i ∈ Finset.range p.natDegree, ‖f i‖))
  rw [TauCeti.eq_sum_coeff_X_pow_mod_smul_of_aeval_funLeft_succ_eq_zero hp le_rfl h n,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_coeff_le_l1Norm _ i) (norm_nonneg _)

end Polynomial
