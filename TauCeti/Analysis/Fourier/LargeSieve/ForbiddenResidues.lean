/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.Nat.Totient
import TauCeti.Data.ZMod.ChineseRemainder

/-!
# Exponential sums of sequences that avoid residue classes

Let `S(u) = ∑_{m ∈ s} a_m e(u m / q)` be the exponential sum of finitely many complex coefficients
`a_m` indexed by integers, evaluated at the residues `u` modulo `q` through the standard additive
character of `ZMod q`. If the sequence vanishes on `ω(p)` residue classes modulo each prime `p`
dividing a squarefree `q`, then its values at the reduced fractions `u / q` are large on average:

`h(q) |S(0)| ^ 2 ≤ ∑_{u ∈ (ZMod q)ˣ} |S(u)| ^ 2`, where `h(q) = ∏_{p ∣ q} ω(p) / (p - ω(p))`.

This is Montgomery's local inequality, which turns the additive large sieve into the arithmetic
large sieve: summed over `q ≤ Q` and compared with the additive large sieve at the reduced
fractions, it bounds the number of integers of an interval that avoid the forbidden classes. With
one forbidden class modulo each prime the factor is `h(q) = 1 / φ(q)`, which is the form used to
count the primes of an arithmetic progression in an interval (the Brun–Titchmarsh inequality).

## Main results

* `TauCeti.sum_norm_sum_mul_stdAddChar_sq`: Parseval's identity
  `∑_{u ∈ ZMod N} |S(u)| ^ 2 = N ∑_{h ∈ ZMod N} |Z(h)| ^ 2`.
* `TauCeti.card_div_mul_norm_sum_sq_le_sum_ne_zero`: the bound
  `ω / (N - ω) |S(0)| ^ 2 ≤ ∑_{u ≠ 0} |S(u)| ^ 2` for a sequence vanishing on a set of `ω`
  residue classes modulo `N`.
* `TauCeti.sum_units_norm_sum_mul_stdAddChar_sq_of_coprime`: the factorisation over coprime moduli.
* `TauCeti.prod_card_div_mul_norm_sum_sq_le_sum_units`: **Montgomery's inequality** for a
  squarefree modulus, displayed above.
* `TauCeti.norm_sum_sq_div_totient_le_sum_units`: its case of one forbidden class modulo each
  prime, `|S(0)| ^ 2 / φ(q) ≤ ∑_{u ∈ (ZMod q)ˣ} |S(u)| ^ 2`.

* `TauCeti.sum_mul_prod_card_div_mul_norm_sum_sq_le_sum_range`: the weighted lower bound
  over reduced fractions for arbitrary forbidden sets.

## Implementation notes

For a single modulus `N`, grouping the sequence into its residue classes
`Z(h) = ∑_{m ≡ h} a_m` makes `S` the discrete Fourier transform of `Z`, so Parseval's identity gives
`∑_u |S(u)| ^ 2 = N ∑_h |Z(h)| ^ 2`, while Cauchy–Schwarz over the at most `N - ω` classes not
forbidden gives `|S(0)| ^ 2 ≤ (N - ω) ∑_h |Z(h)| ^ 2`; subtracting the term `u = 0` leaves the
bound with `ω / (N - ω)`. For coprime moduli `q₁`, `q₂`, the Chinese remainder theorem writes each
reduced fraction modulo `q₁ q₂` as a sum `u / q₁ + v / q₂` of reduced fractions, so the sum over
the units modulo `q₁ q₂` is a sum over `v` of the sums modulo `q₁` of the twisted sequences
`a_m e(v m / q₂)`, which vanish on the same classes.

## References

* H. L. Montgomery, *A note on the large sieve*, J. London Math. Soc. **43** (1968), 93–98.
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc. **84**
  (1978), 547–567, §8.
-/

public section

open Finset ZMod
open scoped Nat

namespace TauCeti

section OneModulus

variable {N : ℕ} [NeZero N]

/-- **Parseval's identity for an exponential sum by residue classes.** For finitely many integer
frequencies `m ∈ s` with complex coefficients `a m`,
`∑_{u ∈ ZMod N} |∑_{m ∈ s} a_m e(u m / N)| ^ 2 = N ∑_{h ∈ ZMod N} |∑_{m ∈ s, m ≡ h} a_m| ^ 2`. -/
theorem sum_norm_sum_mul_stdAddChar_sq (a : ℤ → ℂ) (s : Finset ℤ) :
    ∑ u : ZMod N, ‖∑ m ∈ s, a m * stdAddChar (u * (m : ZMod N))‖ ^ 2 =
      N * ∑ h : ZMod N, ‖∑ m ∈ s with ((m : ℤ) : ZMod N) = h, a m‖ ^ 2 := by
  set Z : ZMod N → ℂ := fun h ↦ ∑ m ∈ s with ((m : ℤ) : ZMod N) = h, a m
  -- the exponential sum is the discrete Fourier transform of the class sums `Z`, at `-u`
  have hS (u : ZMod N) : ∑ m ∈ s, a m * stdAddChar (u * (m : ZMod N)) = 𝓕 Z (-u) := by
    rw [dft_apply, ← sum_fiberwise s (fun m : ℤ ↦ (m : ZMod N))]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    simp [(mem_filter.mp hm).2, mul_comm]
  simp_rw [hS]
  rw [← sum_norm_sq_dft Z]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ ↦ rfl

/-- **The local inequality of the arithmetic large sieve for one modulus.** If the coefficients
`a m` vanish whenever the residue of `m` modulo `N` lies in a set `Ω` of `ω` classes, then
`ω / (N - ω) |∑_m a_m| ^ 2 ≤ ∑_{u ≠ 0} |∑_m a_m e(u m / N)| ^ 2`. (When every class is forbidden
the factor is the junk value `ω / 0 = 0`.) -/
theorem card_div_mul_norm_sum_sq_le_sum_ne_zero (a : ℤ → ℂ) (s : Finset ℤ)
    (Ω : Finset (ZMod N)) (ha : ∀ m ∈ s, (m : ZMod N) ∈ Ω → a m = 0) :
    (#Ω : ℝ) / (N - #Ω) * ‖∑ m ∈ s, a m‖ ^ 2 ≤
      ∑ u : ZMod N with u ≠ 0, ‖∑ m ∈ s, a m * stdAddChar (u * (m : ZMod N))‖ ^ 2 := by
  set Z : ZMod N → ℂ := fun h ↦ ∑ m ∈ s with ((m : ℤ) : ZMod N) = h, a m
  set T := ∑ h, ‖Z h‖ ^ 2
  have hΩN : #Ω ≤ N := (card_le_univ Ω).trans_eq (ZMod.card N)
  -- the class sums vanish on the forbidden classes
  have hZ (h : ZMod N) (hh : h ∈ Ω) : Z h = 0 :=
    sum_eq_zero fun m hm ↦ ha m (mem_filter.mp hm).1 ((mem_filter.mp hm).2 ▸ hh)
  -- Cauchy–Schwarz over the classes outside `Ω`
  have hCS : ‖∑ m ∈ s, a m‖ ^ 2 ≤ (N - #Ω) * T := by
    have hsplit : ∑ m ∈ s, a m = ∑ h ∈ Ωᶜ, Z h := by
      rw [← sum_fiberwise s (fun m : ℤ ↦ (m : ZMod N)), ← sum_compl_add_sum Ω, sum_eq_zero hZ,
        add_zero]
    have hcard : (#Ωᶜ : ℝ) = N - #Ω := by
      rw [card_compl, ZMod.card, Nat.cast_sub hΩN]
    calc ‖∑ m ∈ s, a m‖ ^ 2 ≤ (∑ h ∈ Ωᶜ, ‖Z h‖) ^ 2 := by
          rw [hsplit]; gcongr; exact norm_sum_le _ _
      _ ≤ #Ωᶜ * ∑ h ∈ Ωᶜ, ‖Z h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (N - #Ω) * T := by
          rw [hcard]
          gcongr
          · rw [← hcard]; positivity
          · exact sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  -- Parseval, with the frequency `0` removed
  have hP : ∑ u : ZMod N with u ≠ 0, ‖∑ m ∈ s, a m * stdAddChar (u * (m : ZMod N))‖ ^ 2 =
      N * T - ‖∑ m ∈ s, a m‖ ^ 2 := by
    rw [← sum_norm_sum_mul_stdAddChar_sq a s, ← sum_filter_add_sum_filter_not univ (· ≠ 0)]
    simp [filter_eq']
  rw [hP]
  rcases (sub_nonneg.mpr (show (#Ω : ℝ) ≤ N by exact_mod_cast hΩN)).eq_or_lt with h0 | hpos
  · -- every class is forbidden, so `S(0) = 0` by `hCS`
    rw [← h0, zero_mul] at hCS
    rw [← h0, div_zero, zero_mul, sub_nonneg]
    linarith [show (0 : ℝ) ≤ N * T by positivity]
  · -- multiply `hCS` by `N`
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hCS (Nat.cast_nonneg N)]

end OneModulus

section CoprimeModuli

variable {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]

/-- A unit modulo `q₁ q₂` as a pair of units modulo `q₁` and `q₂`: its two Chinese remainder
components, multiplied by `q₂⁻¹` modulo `q₁` and by `q₁⁻¹` modulo `q₂`. This normalisation makes
the standard character of the unit the product of the standard characters of the two components
(`ZMod.stdAddChar_eq_mul_of_coprime`). -/
private def crtUnits (h : q₁.Coprime q₂) : (ZMod (q₁ * q₂))ˣ ≃ (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
  ((Units.mapEquiv (chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits).toEquiv.trans
    ((Equiv.mulLeft (unitOfCoprime q₂ h.symm)⁻¹).prodCongr
      (Equiv.mulLeft (unitOfCoprime q₁ h)⁻¹))

omit [NeZero q₁] [NeZero q₂] in
/-- The first component of `crtUnits h w` is `q₂⁻¹` times the reduction of `w` modulo `q₁`. -/
private theorem coe_crtUnits_fst (h : q₁.Coprime q₂) (w : (ZMod (q₁ * q₂))ˣ) :
    ((crtUnits h w).1 : ZMod q₁) =
      (q₂ : ZMod q₁)⁻¹ * castHom (Nat.dvd_mul_right q₁ q₂) (ZMod q₁) w := by
  simp [crtUnits, MulEquiv.prodUnits, ← inv_coe_unit, chineseRemainder_apply_eq_castHom]

omit [NeZero q₁] [NeZero q₂] in
/-- The second component of `crtUnits h w` is `q₁⁻¹` times the reduction of `w` modulo `q₂`. -/
private theorem coe_crtUnits_snd (h : q₁.Coprime q₂) (w : (ZMod (q₁ * q₂))ˣ) :
    ((crtUnits h w).2 : ZMod q₂) =
      (q₁ : ZMod q₂)⁻¹ * castHom (Nat.dvd_mul_left q₂ q₁) (ZMod q₂) w := by
  simp [crtUnits, MulEquiv.prodUnits, ← inv_coe_unit, chineseRemainder_apply_eq_castHom]

/-- `e(w m / (q₁ q₂)) = e(u m / q₁) e(v m / q₂)` for `(u, v) = crtUnits h w`. -/
private theorem stdAddChar_mul_eq_mul_crtUnits (h : q₁.Coprime q₂) (w : (ZMod (q₁ * q₂))ˣ)
    (m : ℤ) : stdAddChar ((w : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂))) =
      stdAddChar (((crtUnits h w).1 : ZMod q₁) * (m : ZMod q₁)) *
        stdAddChar (((crtUnits h w).2 : ZMod q₂) * (m : ZMod q₂)) := by
  rw [coe_crtUnits_fst, coe_crtUnits_snd]
  simp [stdAddChar_eq_mul_of_coprime h, mul_assoc]

/-- **The Chinese remainder factorisation over coprime moduli.** For coprime `q₁` and `q₂`, the
reduced fractions modulo `q₁ q₂` are the sums `u / q₁ + v / q₂` of reduced fractions, so the sum
of `|S(w)| ^ 2` over the units `w` modulo `q₁ q₂` is the sum over the units `v` modulo `q₂` of the
corresponding sums over the units modulo `q₁` for the twisted coefficients `a_m e(v m / q₂)`. -/
theorem sum_units_norm_sum_mul_stdAddChar_sq_of_coprime (a : ℤ → ℂ) (s : Finset ℤ)
    (h : q₁.Coprime q₂) :
    ∑ w : (ZMod (q₁ * q₂))ˣ,
        ‖∑ m ∈ s, a m * stdAddChar ((w : ZMod (q₁ * q₂)) * (m : ZMod (q₁ * q₂)))‖ ^ 2 =
      ∑ v : (ZMod q₂)ˣ, ∑ u : (ZMod q₁)ˣ,
        ‖∑ m ∈ s, a m * stdAddChar ((v : ZMod q₂) * (m : ZMod q₂)) *
          stdAddChar ((u : ZMod q₁) * (m : ZMod q₁))‖ ^ 2 := by
  rw [Fintype.sum_equiv (crtUnits h) _
    (fun x ↦ ‖∑ m ∈ s, a m * stdAddChar ((x.2 : ZMod q₂) * (m : ZMod q₂)) *
      stdAddChar ((x.1 : ZMod q₁) * (m : ZMod q₁))‖ ^ 2) fun w ↦ ?_, Fintype.sum_prod_type,
    sum_comm]
  refine congrArg (‖·‖ ^ 2) (sum_congr rfl fun m _ ↦ ?_)
  rw [stdAddChar_mul_eq_mul_crtUnits h, mul_assoc, mul_comm (stdAddChar _)]

end CoprimeModuli

section Squarefree

/-- Over a prime modulus the units are the nonzero residues, so the local inequality reads
`ω / (p - ω) |∑_m a_m| ^ 2 ≤ ∑_{u ∈ (ZMod p)ˣ} |∑_m a_m e(u m / p)| ^ 2`. -/
private theorem card_div_mul_norm_sum_sq_le_sum_units_of_prime {p : ℕ} [NeZero p]
    (a : ℤ → ℂ) (s : Finset ℤ) (hp : p.Prime) (Ω : Finset (ZMod p))
    (ha : ∀ m ∈ s, (m : ZMod p) ∈ Ω → a m = 0) :
    (#Ω : ℝ) / (p - #Ω) * ‖∑ m ∈ s, a m‖ ^ 2 ≤
      ∑ u : (ZMod p)ˣ, ‖∑ m ∈ s, a m * stdAddChar ((u : ZMod p) * (m : ZMod p))‖ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  refine (card_div_mul_norm_sum_sq_le_sum_ne_zero a s Ω ha).trans_eq ?_
  exact (sum_subtype _ (by simp) _).trans
    (Fintype.sum_equiv unitsEquivNeZero.symm _ _ fun _ ↦ by simp [unitsEquivNeZero])

/-- **Montgomery's inequality for a squarefree modulus.** Let the coefficients `a m` vanish
whenever, for some prime `p ∣ q`, the residue of `m` modulo `p` lies in a set `Ω p` of forbidden
classes. Then, with `h(q) = ∏_{p ∣ q} |Ω p| / (p - |Ω p|)`,
`h(q) |∑_m a_m| ^ 2 ≤ ∑_{u ∈ (ZMod q)ˣ} |∑_m a_m e(u m / q)| ^ 2`. -/
theorem prod_card_div_mul_norm_sum_sq_le_sum_units {q : ℕ} [NeZero q] (a : ℤ → ℂ)
    (s : Finset ℤ) (hq : Squarefree q) (Ω : (p : ℕ) → Finset (ZMod p))
    (ha : ∀ p ∈ q.primeFactors, ∀ m ∈ s, (m : ZMod p) ∈ Ω p → a m = 0) :
    (∏ p ∈ q.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * ‖∑ m ∈ s, a m‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ m ∈ s, a m * stdAddChar ((u : ZMod q) * (m : ZMod q))‖ ^ 2 := by
  suffices H : ∀ n, Squarefree n → ∀ [NeZero n],
      (∀ p ∈ n.primeFactors, ∀ m ∈ s, (m : ZMod p) ∈ Ω p → a m = 0) →
      (∏ p ∈ n.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * ‖∑ m ∈ s, a m‖ ^ 2 ≤
        ∑ u : (ZMod n)ˣ, ‖∑ m ∈ s, a m * stdAddChar ((u : ZMod n) * (m : ZMod n))‖ ^ 2 from
    H q hq ha
  intro n
  induction n using induction_on_primes with
  | zero => exact fun h ↦ absurd h not_squarefree_zero
  | one =>
    intro _ _ _
    have h1 (x : ZMod 1) : stdAddChar x = 1 := by
      rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]
    simp [h1]
  | prime_mul p n hp ih =>
    intro hq _ ha
    have hpn : p.Coprime n := Nat.coprime_of_squarefree_mul hq
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero n := ⟨right_ne_zero_of_mul (NeZero.ne (p * n))⟩
    have hfac : (p * n).primeFactors = {p} ∪ n.primeFactors := by
      rw [hpn.primeFactors_mul, hp.primeFactors]
    have hdisj : Disjoint {p} n.primeFactors := by
      rw [← hp.primeFactors]; exact hpn.disjoint_primeFactors
    have hhp : 0 ≤ (#(Ω p) : ℝ) / (p - #(Ω p)) := by
      have : (#(Ω p) : ℝ) ≤ p := by exact_mod_cast (card_le_univ _).trans_eq (ZMod.card p)
      exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)
    -- the prime factor `p` acts on the twisted sums, and the rest `n` on the sums themselves
    rw [hfac, prod_union hdisj, prod_singleton, mul_assoc,
      sum_units_norm_sum_mul_stdAddChar_sq_of_coprime a s hpn]
    calc (#(Ω p) : ℝ) / (p - #(Ω p)) *
          ((∏ p ∈ n.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * ‖∑ m ∈ s, a m‖ ^ 2)
        ≤ (#(Ω p) : ℝ) / (p - #(Ω p)) * ∑ v : (ZMod n)ˣ,
            ‖∑ m ∈ s, a m * stdAddChar ((v : ZMod n) * (m : ZMod n))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (ih hq.of_mul_right fun r hr ↦ ha r (by simp [hfac, hr]))
            hhp
      _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun v _ ↦ card_div_mul_norm_sum_sq_le_sum_units_of_prime _ s hp _
            fun m hm hmΩ ↦ ?_
          rw [ha p (by simp [hfac]) m hm hmΩ, zero_mul]

/-- **Montgomery's inequality with one forbidden class modulo each prime.** If `q` is squarefree
and, for each prime `p ∣ q`, the coefficients `a m` vanish on the class `m ≡ r p (mod p)`, then
`|∑_m a_m| ^ 2 / φ(q) ≤ ∑_{u ∈ (ZMod q)ˣ} |∑_m a_m e(u m / q)| ^ 2`. -/
theorem norm_sum_sq_div_totient_le_sum_units {q : ℕ} [NeZero q] (a : ℤ → ℂ) (s : Finset ℤ)
    (hq : Squarefree q) (r : (p : ℕ) → ZMod p)
    (ha : ∀ p ∈ q.primeFactors, ∀ m ∈ s, (m : ZMod p) = r p → a m = 0) :
    ‖∑ m ∈ s, a m‖ ^ 2 / φ q ≤
      ∑ u : (ZMod q)ˣ, ‖∑ m ∈ s, a m * stdAddChar ((u : ZMod q) * (m : ZMod q))‖ ^ 2 := by
  refine le_of_eq_of_le ?_ (prod_card_div_mul_norm_sum_sq_le_sum_units a s hq (fun p ↦ {r p})
    fun p hp m hm hmr ↦ ha p hp m hm (mem_singleton.mp hmr))
  have hφ : (φ q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_prod_primeFactors_sub_one hq, Nat.cast_prod]
    exact prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)
  simp only [card_singleton, Nat.cast_one, prod_div_distrib, prod_const_one, hφ]
  ring

end Squarefree

/-- Montgomery's inequality summed with nonnegative weights. Only squarefree denominators
contribute on the left, while the right includes every reduced fraction up to cutoff `Q`. -/
theorem sum_mul_prod_card_div_mul_norm_sum_sq_le_sum_range {Q : ℕ} (w : ℕ → ℝ)
    (hw : ∀ q ∈ Icc 1 Q, 0 ≤ w q) (a : ℤ → ℂ) (s : Finset ℤ)
    (Ω : (p : ℕ) → Finset (ZMod p))
    (ha : ∀ p : ℕ, p.Prime → p ≤ Q → ∀ m ∈ s, (m : ZMod p) ∈ Ω p → a m = 0) :
    (∑ q ∈ Icc 1 Q with Squarefree q,
      w q * ∏ p ∈ q.primeFactors, (#(Ω p) : ℝ) / (p - #(Ω p))) * ‖∑ m ∈ s, a m‖ ^ 2 ≤
      ∑ q ∈ range Q, w (q + 1) *
        ∑ u : (ZMod (q + 1))ˣ, ‖∑ m ∈ s, a m *
          (Real.fourierChar ((m : ℝ) *
            (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 := by
  rw [sum_filter, sum_Icc_one_eq_sum_range, sum_mul]
  refine sum_le_sum fun q hq ↦ ?_
  have hQ : q + 1 ≤ Q := mem_range.mp hq
  have hwq := hw (q + 1) (mem_Icc.mpr ⟨Nat.succ_pos _, hQ⟩)
  split_ifs with hsq
  · have hlocal := prod_card_div_mul_norm_sum_sq_le_sum_units a s hsq Ω fun p hp ↦
      ha p (Nat.prime_of_mem_primeFactors hp) ((Nat.le_of_mem_primeFactors hp).trans hQ)
    simp_rw [ZMod.stdAddChar_mul_intCast] at hlocal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlocal hwq
  · rw [zero_mul]
    positivity

end TauCeti
