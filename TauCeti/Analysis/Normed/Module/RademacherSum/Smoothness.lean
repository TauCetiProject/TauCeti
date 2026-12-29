/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Rademacher sums in smooth spaces

A smoothness property of the norm that involves only two vectors at a time controls signed sums of
any finite length. We record two such criteria for the Rademacher moments
`K_p(y) = (𝔼_ε ‖∑ i, εᵢ yᵢ‖ ^ p) ^ (1 / p)`.

* **Two-point smoothness.** Let `0 < p`. If
  `(‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2 ≤ ‖x‖ ^ p + C ‖y‖ ^ p` for all `x` and `y`, then
  `K_p(y) ^ p ≤ C ∑ᵢ ‖yᵢ‖ ^ p`
  (`TauCeti.rademacherMoment_rpow_le_mul_sum_of_forall_two_point`): averaging over the sign `εᵢ`
  alone adds one term `C ‖yᵢ‖ ^ p` at a time.
* **One-sided directional estimate.** Let `2 ≤ q` and `0 ≤ K`. Suppose the additive functionals
  `Λ x` satisfy `‖x‖ ^ q ≤ Λ x x` and
  `Λ x (x - y) - Λ y (x - y) ≤ K ‖x - y‖ ^ 2 (‖x‖ ^ (q - 2) + ‖y‖ ^ (q - 2))`.
  Then `K_q(y) ^ 2 ≤ 2 K ∑ᵢ ‖yᵢ‖ ^ 2` (`TauCeti.sq_rademacherMoment_le_of_directional_estimate`).

For the second criterion write `S` for the signed sum and `S⁽ᵏ⁾` for the sum with the sign of the
`k`-th term reversed. The two sums have the same distribution and `S - S⁽ᵏ⁾ = 2 εₖ yₖ`, so
`𝔼 Λ_S(εₖ yₖ) = 𝔼 (Λ_S - Λ_{S⁽ᵏ⁾})(S - S⁽ᵏ⁾) / 4 ≤ 2 K ‖yₖ‖ ^ 2 𝔼 ‖S‖ ^ (q - 2)`. Summing over `k`
gives `𝔼 ‖S‖ ^ q ≤ 2 K ∑ₖ ‖yₖ‖ ^ 2 𝔼 ‖S‖ ^ (q - 2)`, and Jensen's inequality absorbs the last
factor. This is the method of exchangeable pairs; no differentiability of the norm is used.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1.
* L. Mackey, M. I. Jordan, R. Y. Chen, B. Farrell and J. A. Tropp, *Matrix concentration
  inequalities via the method of exchangeable pairs*, Ann. Probab. **42** (2014), 906–945.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]

omit [Fintype ι] in
/-- Reversing the sign of one term of a signed sum subtracts this term twice. -/
private theorem sum_smul_sub_sum_mulSingle_mul_smul {s : Finset ι} {k : ι} (hk : k ∈ s)
    (ε : ι → ℤˣ) (y : ι → E) :
    ∑ i ∈ s, ε i • y i - ∑ i ∈ s, (Pi.mulSingle k (-1) * ε : ι → ℤˣ) i • y i =
      ε k • y k + ε k • y k := by
  rw [← sum_sub_distrib, sum_eq_single_of_mem k hk fun i _ hi ↦ by simp [hi]]
  simp

/-- **Rademacher sums under a two-point inequality.** Let `0 < p`. If
`(‖x + y‖ ^ p + ‖x - y‖ ^ p) / 2 ≤ ‖x‖ ^ p + C ‖y‖ ^ p` for all `x` and `y`, then the Rademacher
`p`-th moment of every finite family satisfies `K_p(y) ^ p ≤ C ∑ᵢ ‖yᵢ‖ ^ p`. -/
theorem rademacherMoment_rpow_le_mul_sum_of_forall_two_point {p : ℝ} (hp : 0 < p) {C : ℝ}
    (h : ∀ x y : E, ‖x + y‖ ^ p + ‖x - y‖ ^ p ≤ 2 * (‖x‖ ^ p + C * ‖y‖ ^ p)) (y : ι → E) :
    rademacherMoment p y ^ p ≤ C * ∑ i, ‖y i‖ ^ p := by
  rw [rademacherMoment_rpow]
  suffices hs : ∀ s : Finset ι,
      𝔼 ε : ι → ℤˣ, ‖∑ i ∈ s, ε i • y i‖ ^ p ≤ C * ∑ i ∈ s, ‖y i‖ ^ p from hs univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hp.ne']
  | insert k s hk ih =>
    -- Average the two-point inequality over the sign of the new term.
    have hflip (ε : ι → ℤˣ) :
        ∑ i ∈ insert k s, (Pi.mulSingle k (-1) * ε : ι → ℤˣ) i • y i =
          ∑ i ∈ s, ε i • y i - ε k • y k := by
      rw [← sub_sub_self (∑ i ∈ insert k s, ε i • y i) (∑ i ∈ insert k s, _),
        sum_smul_sub_sum_mulSingle_mul_smul (mem_insert_self k s), sum_insert hk]
      abel
    have h₁ : 𝔼 ε : ι → ℤˣ, ‖∑ i ∈ s, ε i • y i - ε k • y k‖ ^ p =
        𝔼 ε : ι → ℤˣ, ‖∑ i ∈ insert k s, ε i • y i‖ ^ p :=
      Fintype.expect_equiv (Equiv.mulLeft (Pi.mulSingle k (-1))) _ _ fun ε ↦ by
        rw [Equiv.coe_mulLeft, hflip]
    have h₂ : 𝔼 ε : ι → ℤˣ, (‖∑ i ∈ insert k s, ε i • y i‖ ^ p +
        ‖∑ i ∈ s, ε i • y i - ε k • y k‖ ^ p) ≤
          𝔼 ε : ι → ℤˣ, 2 * (‖∑ i ∈ s, ε i • y i‖ ^ p + C * ‖y k‖ ^ p) :=
      expect_le_expect fun ε _ ↦ by
        rw [sum_insert hk, add_comm (ε k • y k)]
        simpa using h (∑ i ∈ s, ε i • y i) (ε k • y k)
    rw [expect_add_distrib, h₁, ← mul_expect, expect_add_distrib,
      expect_const univ_nonempty] at h₂
    rw [sum_insert hk, mul_add]
    linarith

/-- The moment of order `q - 2` of a Rademacher sum is at most the `q - 2`-nd power of its moment
of order `q`. -/
private theorem expect_norm_rpow_sub_two_le {q : ℝ} (hq : 2 ≤ q) (y : ι → E) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ (q - 2) ≤ rademacherMoment q y ^ (q - 2) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rw [← rademacherMoment_rpow]
  exact Real.rpow_le_rpow (rademacherMoment_nonneg _ _)
    (rademacherMoment_mono_exponent (by linarith) (by linarith) y) (by linarith)

/-- **Rademacher sums under a one-sided directional estimate.** Let `2 ≤ q` and `0 ≤ K`.
Suppose the additive functionals `Λ x` satisfy `‖x‖ ^ q ≤ Λ x x` and
`Λ x (x - y) - Λ y (x - y) ≤ K ‖x - y‖ ^ 2 (‖x‖ ^ (q - 2) + ‖y‖ ^ (q - 2))`. Then the Rademacher
`q`-th moment of every finite family satisfies `K_q(y) ^ 2 ≤ 2 K ∑ᵢ ‖yᵢ‖ ^ 2`. -/
theorem sq_rademacherMoment_le_of_directional_estimate {q K : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K)
    (Λ : E → E →+ ℝ) (h₁ : ∀ x, ‖x‖ ^ q ≤ Λ x x)
    (h₂ : ∀ x y, Λ x (x - y) - Λ y (x - y) ≤
      K * ‖x - y‖ ^ 2 * (‖x‖ ^ (q - 2) + ‖y‖ ^ (q - 2))) (y : ι → E) :
    rademacherMoment q y ^ 2 ≤ 2 * K * ∑ i, ‖y i‖ ^ 2 := by
  set S : (ι → ℤˣ) → E := fun ε ↦ ∑ i, ε i • y i
  set m := 𝔼 ε : ι → ℤˣ, ‖S ε‖ ^ (q - 2)
  -- Reversing the sign of the `k`-th term subtracts it twice.
  have hflip (k : ι) (ε : ι → ℤˣ) :
      S ε - S (Pi.mulSingle k (-1) * ε) = ε k • y k + ε k • y k :=
    sum_smul_sub_sum_mulSingle_mul_smul (mem_univ k) ε y
  -- The contribution of the `k`-th term.
  have hterm (k : ι) : 𝔼 ε : ι → ℤˣ, Λ (S ε) (ε k • y k) ≤ 2 * K * ‖y k‖ ^ 2 * m := by
    let σ := Equiv.mulLeft (Pi.mulSingle k (-1) : ι → ℤˣ)
    have hneg : 𝔼 ε : ι → ℤˣ, -Λ (S (Pi.mulSingle k (-1) * ε)) (ε k • y k) =
        𝔼 ε : ι → ℤˣ, Λ (S ε) (ε k • y k) :=
      Fintype.expect_equiv σ _ _ fun ε ↦ by simp [σ]
    rw [expect_neg_distrib] at hneg
    have hnorm : 𝔼 ε : ι → ℤˣ, ‖S (Pi.mulSingle k (-1) * ε)‖ ^ (q - 2) =
        𝔼 ε : ι → ℤˣ, ‖S ε‖ ^ (q - 2) :=
      Fintype.expect_equiv σ _ _ fun _ ↦ rfl
    have hle : 𝔼 ε : ι → ℤˣ, (2 * Λ (S ε) (ε k • y k) -
        2 * Λ (S (Pi.mulSingle k (-1) * ε)) (ε k • y k)) ≤
        𝔼 ε : ι → ℤˣ, 4 * K * ‖y k‖ ^ 2 *
          (‖S ε‖ ^ (q - 2) + ‖S (Pi.mulSingle k (-1) * ε)‖ ^ (q - 2)) := by
      refine expect_le_expect fun ε _ ↦ ?_
      have h := h₂ (S ε) (S (Pi.mulSingle k (-1) * ε))
      have hn : ‖ε k • y k + ε k • y k‖ ≤ 2 * ‖y k‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_units_zsmul, two_mul])
      rw [hflip, map_add, map_add] at h
      calc _ = _ := by ring
        _ ≤ _ := h
        _ ≤ K * (2 * ‖y k‖) ^ 2 * _ := by gcongr
        _ = _ := by ring
    rw [expect_sub_distrib, ← mul_expect, ← mul_expect, ← mul_expect, expect_add_distrib,
      hnorm] at hle
    linarith
  have hsum : 0 ≤ 2 * K * ∑ i, ‖y i‖ ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
  have hM : rademacherMoment q y ^ q ≤ 2 * K * (∑ i, ‖y i‖ ^ 2) * rademacherMoment q y ^ (q - 2) :=
    calc rademacherMoment q y ^ q = 𝔼 ε : ι → ℤˣ, ‖S ε‖ ^ q := rademacherMoment_rpow q y
      _ ≤ 𝔼 ε : ι → ℤˣ, Λ (S ε) (S ε) := expect_le_expect fun ε _ ↦ h₁ _
      _ = ∑ k, 𝔼 ε : ι → ℤˣ, Λ (S ε) (ε k • y k) := by
        rw [← expect_sum_comm]
        exact expect_congr rfl fun ε _ ↦ map_sum (Λ (S ε)) _ _
      _ ≤ ∑ k, 2 * K * ‖y k‖ ^ 2 * m := sum_le_sum fun k _ ↦ hterm k
      _ = 2 * K * (∑ i, ‖y i‖ ^ 2) * m := by rw [← sum_mul, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (expect_norm_rpow_sub_two_le hq y) hsum
  -- Cancel the common factor `K_q(y) ^ (q - 2)`.
  rcases (rademacherMoment_nonneg q y).eq_or_lt with h0 | hpos
  · rwa [← h0, sq, zero_mul]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hpos (q - 2))
  rwa [← Real.rpow_natCast, ← Real.rpow_add hpos, Nat.cast_ofNat, add_sub_cancel]

end TauCeti
