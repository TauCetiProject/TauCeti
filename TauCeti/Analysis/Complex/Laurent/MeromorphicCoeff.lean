/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Taylor coefficients of meromorphic functions

Let `f` be holomorphic on the disc `|z - c| < r` except for finitely many poles `s ≠ c`. The `n`-th
Taylor coefficient of `f` at `c` is `∑_s Π_s(n) (s - c)^(-n)` up to an error `O(r'^(-n))` for every
`0 < r' < r`, where `Π_s` has degree one less than the order of the pole `s`. The sum is
the Taylor coefficient of the sum of the principal parts of `f`, and the error is the coefficient of
the rest, which is holomorphic on the whole disc, so Cauchy's estimate on `|z - c| = r'` applies.
This is Darboux's method (`TauCeti.Analysis.Complex.Laurent.Darboux`) for poles inside the disc,
with the sum of the principal parts as comparison function.

## Main definitions

* `TauCeti.Contour.PolarPartDecomposition.taylorCoeffPolynomial`: the polynomial `Π_s`, in terms of
  the Laurent coefficients at `s`.

## Main results

* `DifferentiableOn.exists_polynomial_norm_iteratedDeriv_sub_le`: the Taylor coefficients
  `f^(n)(c) / n!`.
* `DifferentiableOn.exists_polynomial_norm_circleLaurentCoeff_sub_le`: the same for the
  coefficients as integrals over circles.
* `TauCeti.Contour.PolarPartDecomposition.circleLaurentCoeff_polarPart`,
  `TauCeti.Contour.PolarPartDecomposition.circleLaurentCoeff_sum_polarPart`: the coefficients of the
  polar parts.
* `TauCeti.Contour.PolarPartDecomposition.circleLaurentCoeff_sub_sum`: the exact error term.
* `TauCeti.Contour.PolarPartDecomposition.eval_natCast_taylorCoeffPolynomial`,
  `TauCeti.Contour.PolarPartDecomposition.degree_taylorCoeffPolynomial`: the values at natural
  numbers and the degree of `Π_s`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem IV.10, p. 258.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace TauCeti

namespace Contour

namespace PolarPartDecomposition

open Polynomial

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}

/-- The polynomial `Π_s` that gives the Taylor coefficients at `c` of the polar part
`∑ k, c_k / (z - s)^(k + 1)` at `s ≠ c`: the coefficient of `(z - c) ^ n` is `Π_s(n) (s - c)^(-n)`
(`circleLaurentCoeff_polarPart`). It is `∑ k, c_k (c - s)^(-(k + 1)) C(X + k, k)`. -/
noncomputable def taylorCoeffPolynomial (decomp : PolarPartDecomposition f S U)
    (c : ℂ) (s : S) : ℂ[X] :=
  ∑ k : Fin (decomp.order s),
    C (decomp.coeff s k * ((c - s) ^ (k.val + 1))⁻¹) * preHilbertPoly ℂ k 0

/-- The defining formula of the polynomial `taylorCoeffPolynomial`. -/
theorem taylorCoeffPolynomial_def (decomp : PolarPartDecomposition f S U) (c : ℂ) (s : S) :
    decomp.taylorCoeffPolynomial c s = ∑ k : Fin (decomp.order s),
      C (decomp.coeff s k * ((c - s) ^ (k.val + 1))⁻¹) * preHilbertPoly ℂ k 0 :=
  (rfl)

/-- The value at `n : ℕ` is `∑ k, c_k (c - s)^(-(k + 1)) C(n + k, k)`. -/
theorem eval_natCast_taylorCoeffPolynomial (decomp : PolarPartDecomposition f S U)
    (c : ℂ) (s : S) (n : ℕ) :
    (decomp.taylorCoeffPolynomial c s).eval (n : ℂ) = ∑ k : Fin (decomp.order s),
      decomp.coeff s k * ((c - s) ^ (k.val + 1))⁻¹ * ((n + k).choose k : ℂ) := by
  rw [taylorCoeffPolynomial_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, preHilbertPoly_eq_choose_add_sub ℂ k (Nat.zero_le _), Nat.sub_zero]

/-- At a point `s ≠ c` where the polar part has the order `m + 1`, with nonzero top coefficient, the
polynomial has the degree `m`. -/
theorem degree_taylorCoeffPolynomial (decomp : PolarPartDecomposition f S U) {c : ℂ} {s : S}
    (hs : (s : ℂ) ≠ c) {m : ℕ} (hm : decomp.order s = m + 1)
    (hc : decomp.coeff s ⟨m, hm ▸ m.lt_succ_self⟩ ≠ 0) :
    (decomp.taylorCoeffPolynomial c s).degree = m := by
  have hne (k : ℕ) : preHilbertPoly ℂ k 0 ≠ 0 := fun h ↦ by
    simpa [h, Nat.factorial_ne_zero] using (coeff_preHilbertPoly_self ℂ k 0).symm
  have hdeg (k : Fin (decomp.order s)) (hk : decomp.coeff s k ≠ 0) :
      (C (decomp.coeff s k * ((c - s) ^ (k.val + 1))⁻¹) * preHilbertPoly ℂ k 0).degree =
        ((k.val : ℕ) : WithBot ℕ) := by
    rw [degree_C_mul (mul_ne_zero hk (inv_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hs.symm)))),
      degree_eq_natDegree (hne k), natDegree_preHilbertPoly]
  set l : Fin (decomp.order s) := ⟨m, hm ▸ m.lt_succ_self⟩
  rw [taylorCoeffPolynomial_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    degree_add_eq_left_of_degree_lt, hdeg l hc]
  rw [hdeg l hc]
  refine (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (a := (m : WithBot ℕ)) (WithBot.bot_lt_coe m)).2 fun k hk ↦ ?_)
  have hkm : k.val < m := by
    have := k.isLt
    have : k.val ≠ m := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    omega
  by_cases hk0 : decomp.coeff s k = 0
  · simp [hk0]
  · rw [hdeg k hk0]
    exact Nat.cast_lt.2 hkm

private theorem circleIntegrable_polarPart (decomp : PolarPartDecomposition f S U)
    {c : ℂ} {s : S} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρs : ρ < ‖(s : ℂ) - c‖) : CircleIntegrable (decomp.polarPart s) c ρ :=
  ((decomp.continuousOn_polarPart s).mono fun z hz h ↦ by
    rw [mem_singleton_iff.1 h, mem_sphere_iff_norm] at hz
    exact hρs.ne' hz).circleIntegrable hρ

/-- The coefficients of the polar part at `s` on a circle about `c` with `s` outside: for `n ≥ 0`
the coefficient of `(z - c) ^ n` is `Π_s(n) (s - c)^(-n)`. -/
theorem circleLaurentCoeff_polarPart (decomp : PolarPartDecomposition f S U) {c : ℂ} {s : S} {ρ : ℝ}
    (hρ : 0 < ρ) (hρs : ρ < ‖(s : ℂ) - c‖) (n : ℕ) :
    circleLaurentCoeff (decomp.polarPart s) c ρ n =
      (decomp.taylorCoeffPolynomial c s).eval (n : ℂ) * (((s : ℂ) - c) ^ n)⁻¹ := by
  have hsign (z : ℂ) (j : ℕ) :
      ((z - s) ^ j)⁻¹ = (-1) ^ j * (((s : ℂ) - z) ^ j)⁻¹ := by
    rw [← neg_sub (s : ℂ) z, ← inv_pow, inv_neg, neg_pow, inv_pow]
  have hterm (k : Fin (decomp.order s)) (z : ℂ) :
      decomp.coeff s k / (z - s) ^ (k.val + 1) =
        (decomp.coeff s k * (-1) ^ (k.val + 1)) • (((s : ℂ) - z) ^ (k.val + 1))⁻¹ := by
    rw [div_eq_mul_inv, hsign, smul_eq_mul, mul_assoc]
  have hint (k : Fin (decomp.order s)) : CircleIntegrable (fun z ↦
      (decomp.coeff s k * (-1) ^ (k.val + 1)) • (((s : ℂ) - z) ^ (k.val + 1))⁻¹) c ρ := by
    have hc : ContinuousOn (fun z ↦ ((s : ℂ) - z) ^ (k.val + 1)) (sphere c ρ) := by fun_prop
    refine ((hc.fun_inv₀ fun z hz ↦ pow_ne_zero _ (sub_ne_zero.2 fun h ↦ ?_)).const_smul
      (decomp.coeff s k * (-1) ^ (k.val + 1))).circleIntegrable hρ.le
    rw [mem_sphere_iff_norm, ← h] at hz
    exact hρs.ne' hz
  simp only [funext (decomp.polarPart_eq s), hterm]
  rw [circleLaurentCoeff_finsetSum fun k _ ↦ hint k, eval_natCast_taylorCoeffPolynomial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (-1 : ℂ) ^ (k.val + 1) * ((s : ℂ) - c) ^ (-(n : ℤ) - k.val - 1) =
      ((c - s) ^ (k.val + 1))⁻¹ * (((s : ℂ) - c) ^ n)⁻¹ := by
    have hexp : -(n : ℤ) - k.val - 1 = -((k.val + 1 + n : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, pow_add ((s : ℂ) - c), mul_inv, hsign c, mul_assoc]
  rw [circleLaurentCoeff_smul, circleLaurentCoeff_inv_sub_pow_of_lt_norm hρ hρs,
    ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, smul_eq_mul]
  linear_combination decomp.coeff s k * ((n + k.val).choose k.val : ℂ) * hpow

/-- The coefficients of the total polar part on a circle about `c` with all poles outside. -/
theorem circleLaurentCoeff_sum_polarPart (decomp : PolarPartDecomposition f S U) {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρS : ∀ s ∈ S, ρ < ‖s - c‖) (n : ℕ) :
    circleLaurentCoeff (fun z ↦ ∑ s ∈ S.attach, decomp.polarPart s z) c ρ n =
      ∑ s ∈ S.attach, (decomp.taylorCoeffPolynomial c s).eval (n : ℂ) * (((s : ℂ) - c) ^ n)⁻¹ := by
  rw [circleLaurentCoeff_finsetSum fun s _ ↦
    decomp.circleIntegrable_polarPart hρ.le (hρS s.val s.property)]
  exact Finset.sum_congr rfl fun s _ ↦
    decomp.circleLaurentCoeff_polarPart hρ (hρS s.val s.property) n

/-- **Coefficients of a function with finitely many poles.** On a circle about `c` bounding
a closed disc in `U` with all points of `S` outside, subtracting the coefficient of the total polar
part from that of `f` gives the coefficient of the analytic remainder. This can be computed on any
circle about `c` bounding a closed disc in `U`, even one enclosing poles. -/
theorem circleLaurentCoeff_sub_sum (decomp : PolarPartDecomposition f S U) {c : ℂ} {ρ r : ℝ}
    (hρ : 0 < ρ) (hρS : ∀ s ∈ S, ρ < ‖s - c‖) (hρU : closedBall c ρ ⊆ U) (hr : 0 < r)
    (hrU : closedBall c r ⊆ U) (n : ℕ) :
    circleLaurentCoeff f c ρ n -
        ∑ s ∈ S.attach, (decomp.taylorCoeffPolynomial c s).eval (n : ℂ) * (((s : ℂ) - c) ^ n)⁻¹ =
      circleLaurentCoeff decomp.analyticRemainder c r n := by
  have hrem := decomp.analyticRemainder_differentiableOn
  have hf : EqOn f (fun z ↦ decomp.analyticRemainder z + ∑ s ∈ S.attach, decomp.polarPart s z)
      (sphere c ρ) := fun z hz ↦ decomp.f_eq z ⟨hρU (sphere_subset_closedBall hz), fun hzS ↦
    (hρS z (Finset.mem_coe.1 hzS)).ne' (mem_sphere_iff_norm.1 hz)⟩
  rw [circleLaurentCoeff_congr hρ.le hf, circleLaurentCoeff_add
      ((hrem.continuousOn.mono (sphere_subset_closedBall.trans hρU)).circleIntegrable hρ.le)
      (CircleIntegrable.fun_sum _ fun s _ ↦
        decomp.circleIntegrable_polarPart hρ.le (hρS s.val s.property)),
    decomp.circleLaurentCoeff_sum_polarPart hρ hρS, add_sub_cancel_right,
    (hrem.mono hρU).circleLaurentCoeff_natCast_eq_iteratedDeriv hρ,
    (hrem.mono hrU).circleLaurentCoeff_natCast_eq_iteratedDeriv hr]

end PolarPartDecomposition

end Contour

open Contour Polynomial in
/-- **Coefficients of meromorphic functions**, for circle coefficients (Flajolet and Sedgewick,
Theorem IV.10). Let `f` be holomorphic on `|z - c| < r` except at a finite set `S`, where
it is meromorphic. There are polynomials `Π_s`, `s ∈ S`, such that

* `Π_s` has the degree `m` if `s` is a pole of order `m + 1`;
* `∑_{s ∈ S} Π_s(n) (s - c)^(-n)` is the `n`-th coefficient of the total polar part of `f` at
  the points of `S`;
* for every `r' ∈ (0, r)` there is an `M` with `|f_n - ∑_{s ∈ S} Π_s(n) (s - c)^(-n)| ≤ M r'^(-n)`
  for all `n ≥ 0`.

The coefficients `f_n` are those on any circle about `c` of radius `0 < ρ < r` with all points of
`S` outside. The bound `M` is independent of the circle. If `c ∈ S`, only the degrees matter. -/
theorem _root_.DifferentiableOn.exists_polynomial_norm_circleLaurentCoeff_sub_le
    {f : ℂ → ℂ} {S : Finset ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r \ S)) (hMero : ∀ s ∈ S, MeromorphicAt f s) :
    ∃ P : ℂ → ℂ[X],
      (∀ s ∈ S, ∀ m : ℕ, meromorphicOrderAt f s = (-(↑(m + 1) : ℤ) : WithTop ℤ) →
        (P s).degree = m) ∧
      (∀ ρ, 0 < ρ → (∀ s ∈ S, ρ < ‖s - c‖) → ∀ n : ℕ,
        circleLaurentCoeff (meromorphicPolarPartTotal hMero) c ρ n =
          ∑ s ∈ S, (P s).eval (n : ℂ) * ((s - c) ^ n)⁻¹) ∧
      ∀ r' ∈ Ioo 0 r, ∃ M : ℝ, ∀ ρ ∈ Ioo 0 r, (∀ s ∈ S, ρ < ‖s - c‖) → ∀ n : ℕ,
        ‖circleLaurentCoeff f c ρ n - ∑ s ∈ S, (P s).eval (n : ℂ) * ((s - c) ^ n)⁻¹‖ ≤
          M * (r' ^ n)⁻¹ := by
  by_cases h0 : c ∈ S
  · -- no circle about `c` has the point `c` outside; only the degrees matter
    have hρ0 {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ s ∈ S, ρ < ‖s - c‖) : False :=
      hρ.not_gt (by simpa using h c h0)
    refine ⟨fun s ↦ X ^ (meromorphicPolarOrderAt f s - 1), fun s _ m hm ↦ ?_,
      fun ρ hρ hρS ↦ (hρ0 hρ hρS).elim, fun r' _ ↦ ⟨0, fun ρ hρ hρS ↦ (hρ0 hρ.1 hρS).elim⟩⟩
    simp [meromorphicPolarOrderAt_eq_of_order_eq hm]
  set d := PolarPartDecomposition.ofMeromorphic hf hMero
  have hsum (n : ℕ) : ∑ s ∈ S,
      (if h : s ∈ S then d.taylorCoeffPolynomial c ⟨s, h⟩ else 0).eval (n : ℂ) * ((s - c) ^ n)⁻¹ =
        ∑ s ∈ S.attach, (d.taylorCoeffPolynomial c s).eval (n : ℂ) * (((s : ℂ) - c) ^ n)⁻¹ := by
    rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [dite_eq_left s.property]
  refine ⟨fun s ↦ if h : s ∈ S then d.taylorCoeffPolynomial c ⟨s, h⟩ else 0,
    fun s hs m hm ↦ ?_, fun ρ hρ hρS n ↦ ?_, fun r' hr' ↦ ?_⟩
  · have hord : d.order ⟨s, hs⟩ = m + 1 := by
      rw [PolarPartDecomposition.ofMeromorphic_order, meromorphicPolarOrderAt_eq_of_order_eq hm]
      simp
    simp only [dite_eq_left hs]
    rw [d.degree_taylorCoeffPolynomial (ne_of_mem_of_not_mem hs h0) hord]
    -- the top coefficient at `s` is the trailing coefficient of `f`
    rw [PolarPartDecomposition.ofMeromorphic_coeff, Fin.cast_mk,
      meromorphicPolarCoeffAt_eq_meromorphicTrailingCoeffAt (hMero s hs) hm]
    exact (hMero s hs).meromorphicTrailingCoeffAt_ne_zero (by rw [hm]; exact WithTop.coe_ne_top)
  · rw [hsum, ← d.circleLaurentCoeff_sum_polarPart hρ hρS]
    refine circleLaurentCoeff_congr hρ.le (fun z _ ↦ ?_) n
    simp only [meromorphicPolarPartTotal_eq_sum, d, PolarPartDecomposition.ofMeromorphic_polarPart]
  · have hr'U : closedBall c r' ⊆ ball c r := closedBall_subset_ball hr'.2
    obtain ⟨M, hM⟩ := (isCompact_sphere c r').exists_bound_of_continuousOn
      (d.analyticRemainder_differentiableOn.continuousOn.mono
        (sphere_subset_closedBall.trans hr'U))
    refine ⟨M, fun ρ hρ hρS n ↦ ?_⟩
    rw [hsum, d.circleLaurentCoeff_sub_sum hρ.1 hρS (closedBall_subset_ball hρ.2) hr'.1 hr'U]
    simpa only [zpow_neg, zpow_natCast] using norm_circleLaurentCoeff_le hr'.1.le hM n

open Contour Polynomial in
/-- **Taylor coefficients of meromorphic functions** (Flajolet and Sedgewick, Theorem IV.10). Let
`f` be holomorphic on `|z - c| < r` except at a finite set `S` with `c ∉ S`, where it is
meromorphic. There are polynomials `Π_s`, `s ∈ S`, of degree `m` if `s` is a pole of order `m + 1`,
such that the Taylor coefficients `f_n = f^(n)(c) / n!` satisfy, for every `r' ∈ (0, r)`,
`|f_n - ∑_{s ∈ S} Π_s(n) (s - c)^(-n)| ≤ M r'^(-n)` for all `n ≥ 0`, with `M` depending on `r'`.
The sum is the `n`-th Taylor coefficient at `c` of the total polar part of `f` at `S`. -/
theorem _root_.DifferentiableOn.exists_polynomial_norm_iteratedDeriv_sub_le
    {f : ℂ → ℂ} {S : Finset ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r \ S)) (hS : c ∉ S)
    (hMero : ∀ s ∈ S, MeromorphicAt f s) :
    ∃ P : ℂ → ℂ[X],
      (∀ s ∈ S, ∀ m : ℕ, meromorphicOrderAt f s = (-(↑(m + 1) : ℤ) : WithTop ℤ) →
        (P s).degree = m) ∧
      (∀ n : ℕ, (n ! : ℂ)⁻¹ * iteratedDeriv n (meromorphicPolarPartTotal hMero) c =
          ∑ s ∈ S, (P s).eval (n : ℂ) * ((s - c) ^ n)⁻¹) ∧
      ∀ r' ∈ Ioo 0 r, ∃ M : ℝ, ∀ n : ℕ,
        ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f c - ∑ s ∈ S, (P s).eval (n : ℂ) * ((s - c) ^ n)⁻¹‖ ≤
          M * (r' ^ n)⁻¹ := by
  obtain ⟨P, hdeg, hmain, hbound⟩ := hf.exists_polynomial_norm_circleLaurentCoeff_sub_le hMero
  -- a radius smaller than every `‖s - c‖`
  obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ s ∈ S, ε < ‖s - c‖ := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 S.finite_toSet.isClosed.isOpen_compl c
      (by simpa using hS)
    refine ⟨ε / 2, half_pos hε, fun s hs ↦ (half_lt_self hε).trans_le (not_lt.1 fun hlt ↦ ?_)⟩
    exact h (mem_ball_iff_norm.2 hlt) (Finset.mem_coe.2 hs)
  refine ⟨P, hdeg, fun n ↦ ?_, fun r' hr' ↦ ?_⟩
  · rw [← hmain ε hε hεS n, DifferentiableOn.circleLaurentCoeff_natCast_eq_iteratedDeriv _ hε,
      smul_eq_mul]
    refine DifferentiableOn.congr (f := fun z ↦ ∑ s ∈ S.attach,
      meromorphicPolarPartAt (hMero s.val s.property) z) (fun z hz ↦ ?_)
      fun z _ ↦ meromorphicPolarPartTotal_eq_sum hMero z
    refine (DifferentiableAt.fun_sum fun s _ ↦ (meromorphicPolarPartAt_analyticAt_of_ne
      (hMero s.val s.property) fun h ↦ ?_).differentiableAt).differentiableWithinAt
    exact (hεS s.val s.property).not_ge (h ▸ mem_closedBall_iff_norm.1 hz)
  · obtain ⟨M, hM⟩ := hbound r' hr'
    refine ⟨M, fun n ↦ ?_⟩
    have hρ : 0 < min ε r' := lt_min hε hr'.1
    have hρr : min ε r' < r := (min_le_right _ _).trans_lt hr'.2
    have hρS : ∀ s ∈ S, min ε r' < ‖s - c‖ := fun s hs ↦ (min_le_left _ _).trans_lt (hεS s hs)
    have h := hM _ ⟨hρ, hρr⟩ hρS n
    rwa [DifferentiableOn.circleLaurentCoeff_natCast_eq_iteratedDeriv (hf.mono fun z hz ↦
      ⟨closedBall_subset_ball hρr hz, fun hzS ↦ (hρS z (Finset.mem_coe.1 hzS)).not_ge
        (mem_closedBall_iff_norm.1 hz)⟩) hρ, smul_eq_mul] at h

end TauCeti
