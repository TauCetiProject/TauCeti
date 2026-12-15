/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Lame.Zeros
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Stieltjes' electrostatic interpretation of the zeros of Lamé polynomials

Let `0 < k < 1`, `K = k⁻²`, and let `sn^s cn^c dn^d P(sn²)` be a Lamé polynomial whose polynomial
part `P` has degree `N`, with zeros `ξ₁ < ⋯ < ξ_N` of which `m` lie in `(0, 1)` and the others in
`(1, K)` (`TauCeti.lamePolynomial_zeros`). Place positive charges `ρ + ¼`, `σ + ¼`, `τ + ¼`, with
`ρ = s/2`, `σ = c/2`, `τ = d/2`, at `0`, `1` and `K`, and unit charges at `t₁, …, t_N`. The
function (DLMF 29.12.11)

`g(t) = ∏_p t_p^{ρ+¼} |t_p − 1|^{σ+¼} (K − t_p)^{τ+¼} ∏_{q<r} (t_r − t_q)`

is the exponential of minus the electrostatic energy of this configuration. On the region
(DLMF 29.12.12)

`0 ≤ t₁ ≤ ⋯ ≤ t_m ≤ 1 ≤ t_{m+1} ≤ ⋯ ≤ t_N ≤ K`

it attains its maximum exactly at `t = ξ` (DLMF 29.12.10–29.12.12).

## Main definitions

* `TauCeti.lameStieltjesProduct k s c d t`: the function `g` of DLMF 29.12.11.
* `TauCeti.lameStieltjesRegion k m`: the region of DLMF 29.12.12.

## Main results

* `TauCeti.lameStieltjesProduct_nonneg` and `TauCeti.lameStieltjesProduct_pos_iff`: the sign of
  `g` on the region and the criterion for strict positivity.
* `TauCeti.lamePolynomial_zeros_maximize`: the increasing enumeration of the zeros of `P` lies in
  the region and is the unique maximiser of `g` there.

## Implementation notes

The power `|t_p − 1|^{σ+¼}` and the others are real powers (`Real.rpow`) with positive exponent,
so `g` vanishes on the faces of the region where a factor vanishes, and in the interior of the
region `log g` is a sum of logarithms of positive affine functions with positive weights. The
tangent inequality `log y − log x ≤ (y − x)/x` (strict for `y ≠ x`) bounds `log g(t) − log g(ξ)` by
the derivative of `log g` at `ξ` in the direction `t − ξ`, which vanishes by Stieltjes' equations
(DLMF 29.12.13, `TauCeti.lamePolynomial_zeros`).

## References

* NIST *Digital Library of Mathematical Functions*, §29.12(iii), 29.12.9–29.12.13.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §23.46, pp. 560–562.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §5.5, Theorem 5.7,
  pp. 104–106.

The proof is adapted from `DLMF.Lame.lamePolynomialE_zeros_maximize` (section `ZeroEnergy`, file
`DLMF/Lame/Polynomials/ZeroExtremal.lean`) of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

/-- The fixed charge associated with a Lamé type parameter. -/
private def lameCharge (b : Bool) : ℝ := (b.toNat : ℝ) / 2 + 1 / 4

private theorem lameCharge_pos (b : Bool) : 0 < lameCharge b := by
  unfold lameCharge
  positivity

/-- The function `g` of DLMF 29.12.11 for the Lamé type `(s, c, d)`:
`g(t) = ∏_p t_p^{s/2+¼} |t_p − 1|^{c/2+¼} (k⁻² − t_p)^{d/2+¼} ∏_{q<r} (t_r − t_q)`, with real
powers. -/
def lameStieltjesProduct (k : ℝ) (s c d : Bool) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (∏ p, t p ^ lameCharge s * |t p - 1| ^ lameCharge c *
    ((k ^ 2)⁻¹ - t p) ^ lameCharge d) * ∏ q, ∏ r ∈ Ioi q, (t r - t q)

/-- The defining formula of `TauCeti.lameStieltjesProduct`. -/
theorem lameStieltjesProduct_def (k : ℝ) (s c d : Bool) {n : ℕ} (t : Fin n → ℝ) :
    lameStieltjesProduct k s c d t =
      (∏ p, t p ^ ((s.toNat : ℝ) / 2 + 1 / 4) * |t p - 1| ^ ((c.toNat : ℝ) / 2 + 1 / 4) *
        ((k ^ 2)⁻¹ - t p) ^ ((d.toNat : ℝ) / 2 + 1 / 4)) * ∏ q, ∏ r ∈ Ioi q, (t r - t q) :=
  (rfl)

/-- The region of DLMF 29.12.12: the monotone `t` with `t_j ∈ [0, 1]` for the first `m` indices
and `t_j ∈ [1, k⁻²]` for the others. -/
def lameStieltjesRegion (k : ℝ) {n : ℕ} (m : ℕ) : Set (Fin n → ℝ) :=
  {t | Monotone t ∧ ∀ j : Fin n,
    ((j : ℕ) < m → t j ∈ Set.Icc 0 1) ∧ (m ≤ (j : ℕ) → t j ∈ Set.Icc 1 (k ^ 2)⁻¹)}

/-- Membership in `TauCeti.lameStieltjesRegion`. -/
@[simp] theorem mem_lameStieltjesRegion {k : ℝ} {n m : ℕ} {t : Fin n → ℝ} :
    t ∈ lameStieltjesRegion k m ↔ Monotone t ∧ ∀ j : Fin n,
      ((j : ℕ) < m → t j ∈ Set.Icc 0 1) ∧ (m ≤ (j : ℕ) → t j ∈ Set.Icc 1 (k ^ 2)⁻¹) :=
  Iff.rfl

/-- The one-variable part `c₀ log x + c₁ log |x − 1| + c₂ log (K − x)` of `log g`. -/
private def lameLogTerm (k : ℝ) (s c d : Bool) (x : ℝ) : ℝ :=
  lameCharge s * Real.log x + lameCharge c * Real.log |x - 1| +
    lameCharge d * Real.log ((k ^ 2)⁻¹ - x)

/-- The slope of the one-variable log term away from the fixed charges. -/
private def lameLogSlope (k : ℝ) (s c d : Bool) (x : ℝ) : ℝ :=
  lameCharge s / x + lameCharge c / (x - 1) + lameCharge d / (x - (k ^ 2)⁻¹)

/-- Stieltjes' equations (DLMF 29.12.13) for an indexed configuration. -/
private def IsLameStieltjesEquilibrium (k : ℝ) (s c d : Bool) {n : ℕ} (ξ : Fin n → ℝ) : Prop :=
  ∀ p, lameLogSlope k s c d (ξ p) + ∑ q ∈ univ.erase p, 1 / (ξ p - ξ q) = 0

/-- The concavity estimate for the one-variable part of `log g`, on `(0, 1)` and on `(1, K)`. -/
private theorem lameLogTerm_sub_le {k : ℝ} (s c d : Bool) {x y : ℝ}
    (hxy : (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ x < (k ^ 2)⁻¹ ∧ y < (k ^ 2)⁻¹) ∨
      (1 < x ∧ x < (k ^ 2)⁻¹ ∧ 1 < y ∧ y < (k ^ 2)⁻¹)) :
    lameLogTerm k s c d y - lameLogTerm k s c d x ≤
      (y - x) * lameLogSlope k s c d x ∧
    (y ≠ x → lameLogTerm k s c d y - lameLogTerm k s c d x <
      (y - x) * lameLogSlope k s c d x) := by
  set K := (k ^ 2)⁻¹
  have hx0 : 0 < x := by rcases hxy with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hy0 : 0 < y := by rcases hxy with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> linarith
  have hxK : 0 < K - x := by rcases hxy with ⟨-, -, -, -, h, -⟩ | ⟨-, h, -⟩ <;> linarith
  have hyK : 0 < K - y := by rcases hxy with ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, h⟩ <;> linarith
  have hx1 : 0 < |x - 1| := abs_pos.2 (by rcases hxy with ⟨-, h, -⟩ | ⟨h, -⟩ <;> linarith)
  have hy1 : 0 < |y - 1| :=
    abs_pos.2 (by rcases hxy with ⟨-, -, -, h, -⟩ | ⟨-, -, h, -⟩ <;> linarith)
  -- The quotients `(y' − x')/x'` for the three affine factors.
  have e1 : (|y - 1| - |x - 1|) / |x - 1| = (y - x) / (x - 1) := by
    rcases hxy with h | h
    · rw [abs_of_neg (by linarith [h.2.2.2.1]), abs_of_neg (by linarith [h.2.1]),
        show x - 1 = -(-(x - 1)) by ring, div_neg (y - x)]
      ring
    · rw [abs_of_pos (by linarith [h.2.2.1]), abs_of_pos (by linarith [h.1])]
      ring
  have e2 : ((K - y) - (K - x)) / (K - x) = (y - x) / (x - K) := by
    rw [show x - K = -(K - x) by ring, div_neg]
    ring
  have b0 := Real.log_sub_log_le_sub_div hx0 hy0
  have b1 := Real.log_sub_log_le_sub_div hx1 hy1
  have b2 := Real.log_sub_log_le_sub_div hxK hyK
  rw [e1] at b1
  rw [e2] at b2
  have h0 := lameCharge_pos s
  have h1 := lameCharge_pos c
  have h2 := lameCharge_pos d
  have hexp : (y - x) * lameLogSlope k s c d x =
      lameCharge s * ((y - x) / x) +
        lameCharge c * ((y - x) / (x - 1)) +
        lameCharge d * ((y - x) / (x - K)) := by
    unfold lameLogSlope
    ring
  rw [hexp, lameLogTerm, lameLogTerm]
  refine ⟨?_, fun hne ↦ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left b0 h0.le, mul_le_mul_of_nonneg_left b1 h1.le,
      mul_le_mul_of_nonneg_left b2 h2.le]
  · nlinarith [mul_lt_mul_of_pos_left (Real.log_sub_log_lt_sub_div hx0 hy0 hne) h0,
      mul_le_mul_of_nonneg_left b1 h1.le, mul_le_mul_of_nonneg_left b2 h2.le]

/-- The interior of the region of DLMF 29.12.12 (all coordinates also below `k⁻²`). -/
private def IsLameStieltjesInterior (k : ℝ) {n : ℕ} (m : ℕ) (t : Fin n → ℝ) : Prop :=
  StrictMono t ∧ ∀ j : Fin n, ((j : ℕ) < m → 0 < t j ∧ t j < 1 ∧ t j < (k ^ 2)⁻¹) ∧
    (m ≤ (j : ℕ) → 1 < t j ∧ t j < (k ^ 2)⁻¹)

/-- The factors of `g` are positive in the interior. -/
private theorem IsLameStieltjesInterior.pos {k : ℝ} {n m : ℕ}
    {t : Fin n → ℝ} (ht : IsLameStieltjesInterior k m t) (p : Fin n) :
    0 < t p ∧ 0 < |t p - 1| ∧ 0 < (k ^ 2)⁻¹ - t p := by
  rcases lt_or_ge (p : ℕ) m with h | h
  · obtain ⟨h1, h2, h3⟩ := (ht.2 p).1 h
    exact ⟨h1, abs_pos.2 (by linarith), by linarith⟩
  · obtain ⟨h1, h2⟩ := (ht.2 p).2 h
    exact ⟨by linarith, abs_pos.2 (by linarith), by linarith⟩

/-- `g` is positive in the interior, and `log g` is the sum of the one-variable terms and the
logarithms of the gaps. -/
private theorem IsLameStieltjesInterior.log_lameStieltjesProduct {k : ℝ} (s c d : Bool) {n m : ℕ}
    {t : Fin n → ℝ} (ht : IsLameStieltjesInterior k m t) :
    0 < lameStieltjesProduct k s c d t ∧ Real.log (lameStieltjesProduct k s c d t) =
      ∑ p, lameLogTerm k s c d (t p) + ∑ q, ∑ r ∈ Ioi q, Real.log (t r - t q) := by
  have hv : ∀ q, ∀ r ∈ Ioi q, 0 < t r - t q := fun q r hr ↦ sub_pos.2 (ht.1 (mem_Ioi.1 hr))
  have hf : ∀ p, 0 < t p ^ lameCharge s * |t p - 1| ^ lameCharge c *
      ((k ^ 2)⁻¹ - t p) ^ lameCharge d := fun p ↦ by
    obtain ⟨h1, h2, h3⟩ := ht.pos p
    positivity
  have hV : ∀ q, 0 < ∏ r ∈ Ioi q, (t r - t q) := fun q ↦ prod_pos (hv q)
  refine ⟨mul_pos (prod_pos fun p _ ↦ hf p) (prod_pos fun q _ ↦ hV q), ?_⟩
  rw [lameStieltjesProduct, Real.log_mul (prod_pos fun p _ ↦ hf p).ne'
    (prod_pos fun q _ ↦ hV q).ne', Real.log_prod fun p _ ↦ (hf p).ne',
    Real.log_prod fun q _ ↦ (hV q).ne']
  congr 1
  · refine sum_congr rfl fun p _ ↦ ?_
    obtain ⟨h1, h2, h3⟩ := ht.pos p
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow h1, Real.log_rpow h2, Real.log_rpow h3, lameLogTerm]
  · exact sum_congr rfl fun q _ ↦ Real.log_prod fun r hr ↦ (hv q r hr).ne'

/-- A point of the region of DLMF 29.12.12 where `g` does not vanish lies in the interior. -/
private theorem isLameStieltjesInterior_of_ne_zero {k : ℝ} (hK : 1 ≤ (k ^ 2)⁻¹) {s c d : Bool}
    {n m : ℕ}
    {t : Fin n → ℝ} (ht : t ∈ lameStieltjesRegion k m) (hne : lameStieltjesProduct k s c d t ≠ 0) :
    IsLameStieltjesInterior k m t := by
  obtain ⟨hmono, hs⟩ := ht
  obtain ⟨hne1, hne2⟩ := mul_ne_zero_iff.1 hne
  refine ⟨fun q r hqr ↦ lt_of_le_of_ne (hmono hqr.le) fun he ↦ ?_, fun j ↦ ?_⟩
  · exact prod_ne_zero_iff.1 (prod_ne_zero_iff.1 hne2 q (mem_univ _)) r (mem_Ioi.2 hqr)
      (by rw [he, sub_self])
  have h := prod_ne_zero_iff.1 hne1 j (mem_univ _)
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have e0 : t j ≠ 0 := fun he ↦ h0 (by rw [he, Real.zero_rpow (lameCharge_pos s).ne'])
  have e1 : t j ≠ 1 := fun he ↦
    h1 (by rw [he, sub_self, abs_zero, Real.zero_rpow (lameCharge_pos c).ne'])
  have e2 : t j ≠ (k ^ 2)⁻¹ := fun he ↦
    h2 (by rw [he, sub_self, Real.zero_rpow (lameCharge_pos d).ne'])
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨a, b⟩ := (hs j).1 hj
    have hlt := lt_of_le_of_ne b e1
    exact ⟨lt_of_le_of_ne a (Ne.symm e0), hlt, hlt.trans_le hK⟩
  · obtain ⟨a, b⟩ := (hs j).2 hj
    exact ⟨lt_of_le_of_ne a (Ne.symm e1), lt_of_le_of_ne b e2⟩

/-- The Lamé Stieltjes product is nonnegative throughout the region of DLMF 29.12.12. -/
theorem lameStieltjesProduct_nonneg {k : ℝ} (s c d : Bool) {n m : ℕ} {t : Fin n → ℝ}
    (hK : 1 ≤ (k ^ 2)⁻¹) (ht : t ∈ lameStieltjesRegion k m) :
    0 ≤ lameStieltjesProduct k s c d t := by
  by_cases h : lameStieltjesProduct k s c d t = 0
  · exact h.ge
  have hi := isLameStieltjesInterior_of_ne_zero hK ht h
  exact (hi.log_lameStieltjesProduct s c d).1.le

/-- On the region, the product is positive exactly when the coordinates are strictly increasing
and lie in the open intervals between the fixed charges. -/
theorem lameStieltjesProduct_pos_iff {k : ℝ} (s c d : Bool) {n m : ℕ} {t : Fin n → ℝ}
    (hK : 1 ≤ (k ^ 2)⁻¹) (ht : t ∈ lameStieltjesRegion k m) :
    0 < lameStieltjesProduct k s c d t ↔ StrictMono t ∧ ∀ j : Fin n,
      ((j : ℕ) < m → t j ∈ Set.Ioo 0 1) ∧ (m ≤ (j : ℕ) → t j ∈ Set.Ioo 1 (k ^ 2)⁻¹) := by
  constructor
  · intro h
    have hi := isLameStieltjesInterior_of_ne_zero hK ht h.ne'
    exact ⟨hi.1, fun j ↦ ⟨fun hj ↦ ⟨((hi.2 j).1 hj).1, ((hi.2 j).1 hj).2.1⟩, (hi.2 j).2⟩⟩
  · rintro ⟨hmono, hs⟩
    have hi : IsLameStieltjesInterior k m t := by
      refine ⟨hmono, fun j ↦ ⟨fun hj ↦ ?_, (hs j).2⟩⟩
      obtain ⟨a, b⟩ := (hs j).1 hj
      exact ⟨a, b, b.trans_le hK⟩
    exact (hi.log_lameStieltjesProduct s c d).1

/-- An interior point satisfying Stieltjes' equations is the strict maximum of `g` on the interior.
-/
private theorem lameStieltjesProduct_lt_of_equilibrium {k : ℝ} (s c d : Bool) {n m : ℕ}
    {ξ t : Fin n → ℝ} (hξ : IsLameStieltjesInterior k m ξ)
    (ht : IsLameStieltjesInterior k m t)
    (heq : IsLameStieltjesEquilibrium k s c d ξ)
    (hne : t ≠ ξ) :
    lameStieltjesProduct k s c d t < lameStieltjesProduct k s c d ξ := by
  have hside : ∀ p, (0 < ξ p ∧ ξ p < 1 ∧ 0 < t p ∧ t p < 1 ∧ ξ p < (k ^ 2)⁻¹ ∧ t p < (k ^ 2)⁻¹) ∨
      (1 < ξ p ∧ ξ p < (k ^ 2)⁻¹ ∧ 1 < t p ∧ t p < (k ^ 2)⁻¹) := fun p ↦ by
    rcases lt_or_ge (p : ℕ) m with h | h
    · obtain ⟨a, b, c⟩ := (hξ.2 p).1 h
      obtain ⟨a', b', c'⟩ := (ht.2 p).1 h
      exact Or.inl ⟨a, b, a', b', c, c'⟩
    · exact Or.inr ⟨((hξ.2 p).2 h).1, ((hξ.2 p).2 h).2, ((ht.2 p).2 h).1, ((ht.2 p).2 h).2⟩
  -- The gaps: `log` of each gap is bounded by its tangent at `ξ`.
  have hV : ∑ q, ∑ r ∈ Ioi q, (Real.log (t r - t q) - Real.log (ξ r - ξ q)) ≤
      ∑ q, ∑ r ∈ Ioi q, ((t r - ξ r) - (t q - ξ q)) / (ξ r - ξ q) :=
    sum_le_sum fun q _ ↦ sum_le_sum fun r hr ↦ by
      have := Real.log_sub_log_le_sub_div (sub_pos.2 (hξ.1 (mem_Ioi.1 hr)))
        (sub_pos.2 (ht.1 (mem_Ioi.1 hr)))
      convert this using 2
      ring
  -- The tangent terms add up to zero by Stieltjes' equations.
  have hsum : ∑ p, (t p - ξ p) * lameLogSlope k s c d (ξ p) +
      ∑ q, ∑ r ∈ Ioi q, ((t r - ξ r) - (t q - ξ q)) / (ξ r - ξ q) = 0 := by
    rw [sum_sum_Ioi_sub_div_sub (fun p ↦ t p - ξ p) ξ, ← sum_add_distrib]
    exact sum_eq_zero fun p _ ↦ by rw [← mul_add, heq p, mul_zero]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  have hT := sum_lt_sum (fun p _ ↦ (lameLogTerm_sub_le (k := k) s c d (hside p)).1)
    ⟨p, mem_univ _, (lameLogTerm_sub_le (k := k) s c d (hside p)).2 hp⟩
  obtain ⟨htpos, htlog⟩ := ht.log_lameStieltjesProduct s c d
  obtain ⟨hξpos, hξlog⟩ := hξ.log_lameStieltjesProduct s c d
  rw [← Real.log_lt_log_iff htpos hξpos, ← sub_neg, htlog, hξlog]
  simp only [sum_sub_distrib] at hT hV
  linarith

/-- An interior point `ξ` satisfying Stieltjes' equations is the unique maximiser of `g` among the
points `t` that lie in the interior wherever `g(t) ≠ 0`. -/
private theorem lameStieltjesProduct_le_of_equilibrium {k : ℝ} (s c d : Bool) {n m : ℕ}
    {ξ t : Fin n → ℝ} (hξ : IsLameStieltjesInterior k m ξ)
    (ht : lameStieltjesProduct k s c d t ≠ 0 → IsLameStieltjesInterior k m t)
    (heq : IsLameStieltjesEquilibrium k s c d ξ) :
    lameStieltjesProduct k s c d t ≤ lameStieltjesProduct k s c d ξ ∧
      (lameStieltjesProduct k s c d t = lameStieltjesProduct k s c d ξ → t = ξ) := by
  have hξpos := (hξ.log_lameStieltjesProduct s c d).1
  by_cases h0 : lameStieltjesProduct k s c d t = 0
  · rw [h0]
    exact ⟨hξpos.le, fun h ↦ absurd h.symm hξpos.ne'⟩
  · have hlt := fun hne ↦ lameStieltjesProduct_lt_of_equilibrium s c d hξ (ht h0) heq hne
    refine ⟨?_, fun he ↦ by_contra fun hne ↦ (hlt hne).ne he⟩
    by_cases he : t = ξ
    · rw [he]
    · exact (hlt he).le

/-- **Stieltjes' electrostatic interpretation of the zeros** (DLMF 29.12.10–29.12.12). Let
`0 < k < 1` and let `sn^s cn^c dn^d P(sn²)` be a Lamé polynomial, and let `m` be the number of
zeros of `P` in `(0, 1)`. The increasing enumeration `ξ` of the zeros of `P` lies in the region
`0 ≤ t₁ ≤ ⋯ ≤ t_m ≤ 1 ≤ t_{m+1} ≤ ⋯ ≤ k⁻²` of DLMF 29.12.12, and on that region the function
`g(t) = ∏_p t_p^{s/2+¼} |t_p − 1|^{c/2+¼} (k⁻² − t_p)^{d/2+¼} ∏_{q<r} (t_r − t_q)` of
DLMF 29.12.11 attains its maximum at `ξ` and nowhere else. -/
theorem lamePolynomial_zeros_maximize {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} {h : ℝ}
    {s c d : Bool} {P : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) :
    ∃ ξ : Fin P.natDegree → ℝ, StrictMono ξ ∧ Set.range ξ = {x | P.IsRoot x} ∧
      ξ ∈ lameStieltjesRegion k (P.roots.filter (· < 1)).card ∧
      ∀ t ∈ lameStieltjesRegion k (P.roots.filter (· < 1)).card,
        lameStieltjesProduct k s c d t ≤ lameStieltjesProduct k s c d ξ ∧
          (lameStieltjesProduct k s c d t = lameStieltjesProduct k s c d ξ → t = ξ) := by
  have hK : 1 < (k ^ 2)⁻¹ := one_lt_inv₀ (by have := hk.1; positivity) |>.2
    (by nlinarith [hk.1, hk.2])
  obtain ⟨hnd, hcard, hloc, -, hst⟩ := lamePolynomial_zeros hk hP
  have hcardF : P.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  set e := P.roots.toFinset.orderEmbOfFin hcardF
  have hmem (j) : e j ∈ P.roots := Multiset.mem_toFinset.1 (orderEmbOfFin_mem _ hcardF j)
  have hrange : Set.range e = {x | P.IsRoot x} := by
    rw [range_orderEmbOfFin]
    ext x
    simp [mem_roots hP.ne_zero]
  -- The first `m` zeros are those in `(0, 1)`.
  have hm : #{j | e j < 1} = (P.roots.filter (· < 1)).card := by
    rw [← card_image_of_injective _ e.injective, ← Multiset.toFinset_card_of_nodup (hnd.filter _),
      Multiset.toFinset_filter]
    congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Multiset.mem_toFinset]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ ⟨hmem j, hj⟩, fun ⟨hx, hx1⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range e := by rw [hrange]; exact (mem_roots hP.ne_zero).1 hx
    exact ⟨j, hx1, rfl⟩
  have hlt (j : Fin P.natDegree) : (j : ℕ) < (P.roots.filter (· < 1)).card ↔ e j < 1 := by
    rw [← hm]
    exact Tuple.lt_card_lt_iff_apply_lt_of_monotone e.strictMono.monotone
  have hint : IsLameStieltjesInterior k (P.roots.filter (· < 1)).card e := by
    refine ⟨e.strictMono, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
    · rcases hloc _ (hmem j) with h | h
      exacts [⟨h.1, h.2, h.2.trans hK⟩, absurd ((hlt j).1 hj) (not_lt.2 h.1.le)]
    · rcases hloc _ (hmem j) with h | h
      exacts [absurd ((hlt j).2 h.2) (not_lt.2 hj), h]
  -- Stieltjes' equations, with the sum over the other zeros indexed by `Fin P.natDegree`.
  have heq : IsLameStieltjesEquilibrium k s c d e := by
    intro p
    have hmap := sum_map (univ.erase p) e.toEmbedding fun η ↦ 1 / (e p - η)
    rw [map_erase, map_orderEmbOfFin_univ] at hmap
    unfold lameLogSlope lameCharge
    rw [← hst _ (hmem p)]
    congr 1
    refine hmap.symm.trans ?_
    rw [sum_eq_multiset_sum, erase_val, Multiset.toFinset_val, hnd.dedup,
      RelEmbedding.coe_toEmbedding]
  refine ⟨e, e.strictMono, hrange, ⟨e.strictMono.monotone, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩,
    fun t ht ↦ lameStieltjesProduct_le_of_equilibrium s c d hint
      (isLameStieltjesInterior_of_ne_zero hK.le ht) heq⟩
  · exact ⟨((hint.2 j).1 hj).1.le, ((hint.2 j).1 hj).2.1.le⟩
  · exact ⟨((hint.2 j).2 hj).1.le, ((hint.2 j).2 hj).2.le⟩

end TauCeti
