/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.LogFactor
public import TauCeti.Analysis.Complex.SingularityAnalysis.Transfer
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Complex.SingularityAnalysis.Differentiation
import TauCeti.Analysis.Complex.SingularityAnalysis.DiscTransfer

/-!
# Singularity analysis at several dominant singularities

Let `f z = ∑ zⁿ • aₙ` have finitely many singularities `ζ` on its circle of convergence
`‖z‖ = ρ`, and suppose that `f` extends holomorphically to the intersection of the Δ-domains at
these points. If at each `ζ` the function `f` has a finite expansion in the standard functions
`(1 - z/ζ) ^ (-α) * L(z/ζ) ^ β`, with an error `O(|1 - z/ζ| ^ (-A) * log (1/|1 - z/ζ|) ^ B)`, then
the coefficient `aₙ` is the sum of the contributions of all these expansions, up to an error
`O(ρ ^ (-n) * n ^ (A - 1) * log n ^ B)`. The same holds with `o` in place of `O`.

The underlying transfer theorem is stated for an error scale `U` that is measurable and regularly
varying at `∞`, of any real index, as in `TauCeti.Analysis.Complex.SingularityAnalysis.Transfer`: if
near each `ζ` the function `f` differs by `O(U(1/|1 - z/ζ|))` from a function analytic at `ζ`, then
`aₙ = O(ρ ^ (-n) * U(n) / n)`. The analytic functions are needed even if they are not visible in the
expansions: after subtraction of all the expansions, what remains near `ζ` is the error at `ζ` minus
the expansions at the other points, which are analytic at `ζ` but need not be small there.

## Proof

No contour beyond the circle of convergence is used. Take `ρ = 1`. Differentiate `m` times, so that
`α + m > 1` for the index `α` of `U`. By Cauchy's estimate in a Δ-domain, the `m`-th derivative of
the error at `ζ` is `O(|1 - z/ζ| ^ (-m) * U(1/|1 - z/ζ|))`. This scale tends to `∞`, so that it
absorbs the `m`-th derivative of the analytic function, which is bounded near `ζ`.

It remains to bound the coefficients of a function `h` on the unit disc that is bounded away from
the points `ζ` and is `O(U(1/|1 - z/ζ|))` near each of them, for a scale `U` of index greater than
`1` (`TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset`). For one
point this is `TauCeti.exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball`. For
several, take polynomials `p_ζ` with sum `1` such that `p_ζ` vanishes to high order at the points
other than `ζ`. Then `p_ζ * h` is bounded away from `ζ`, and the theorem for one point applies to
it.

## Main results

* `TauCeti.exists_pos_eventually_norm_coeff_le_of_forall_mem_finset`: the quantitative transfer
  theorem at finitely many points, with a constant independent of the function.
* `TauCeti.coeff_isBigO_of_forall_mem_finset`, `TauCeti.coeff_isLittleO_of_forall_mem_finset`: its
  forms with `O` and `o`.
* `TauCeti.coeff_sub_isBigO_of_singularExpansions`,
  `TauCeti.coeff_sub_isLittleO_of_singularExpansions`: transfer of singular expansions.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.4, p. 393, and Theorem VI.5, p. 398. The proof there integrates over a composite
  Hankel contour.
-/

public section

open Asymptotics Filter Metric Polynomial Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ R : ℝ} {f : ℂ → E} {a : ℕ → E}

/-! ### Several points on the unit circle, from the disc alone -/

/-- Multiplication by a polynomial preserves the existence of a power series expansion. -/
private theorem exists_hasSum_pow_smul_eval_smul (p : ℂ[X]) {s : Set ℂ}
    (ha : ∀ z ∈ s, HasSum (fun n ↦ z ^ n • a n) (f z)) :
    ∃ b : ℕ → E, ∀ z ∈ s, HasSum (fun n ↦ z ^ n • b n) (p.eval z • f z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨b + c, fun z hz ↦ by
      simpa only [eval_add, add_smul, Pi.add_apply, smul_add] using (hb z hz).add (hc z hz)⟩
  | monomial k c =>
    refine ⟨fun n ↦ if k ≤ n then c • a (n - k) else 0, fun z hz ↦ ?_⟩
    rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero fun i hi ↦ by
      simp only [not_le.2 (Finset.mem_range.1 hi), ite_false, smul_zero], sub_zero, eval_monomial]
    convert (ha z hz).const_smul (c * z ^ k) using 2 with n
    simp only [Nat.le_add_left k n, ite_true, Nat.add_sub_cancel, smul_smul, pow_add]
    ring_nf

/-- A polynomial is bounded on the unit disc. -/
private theorem exists_pos_forall_norm_eval_le (p : ℂ[X]) :
    ∃ M > 0, ∀ z ∈ ball (0 : ℂ) 1, ‖p.eval z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (Polynomial.continuous p).continuousOn
  exact ⟨max M 1, by positivity, fun z hz ↦
    (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)⟩

/-- Polynomials with sum `1`, one for each point of a finite set, each vanishing to order `N` at the
other points. -/
private theorem exists_sum_eq_one_forall_pow_dvd {Z : Finset ℂ} (hZ : Z.Nonempty) (N : ℕ) :
    ∃ p : ℂ → ℂ[X], ∑ ζ ∈ Z, p ζ = 1 ∧ ∀ ζ, ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ p ζ := by
  classical
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime
    (s := fun ζ : ℂ ↦ (X - C ζ) ^ N) hZ).2 fun i j hij ↦
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Subtype.coe_injective.ne hij)).isUnit).pow
  exact ⟨_, hμ, fun ζ ζ' hζ' hne ↦ (Finset.dvd_prod_of_mem _ (by simp [hζ', hne])).mul_left _⟩

private theorem norm_one_sub_div_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) : ‖1 - z / ζ‖ = ‖z - ζ‖ := by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  rw [one_sub_div h0, norm_div, hζ, div_one, norm_sub_rev]

/-- As `z → ζ` with `z ≠ ζ`, `1 / |1 - z/ζ|` tends to `∞`. -/
private theorem tendsto_inv_norm_one_sub_div_atTop {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun z : ℂ ↦ ‖1 - z / ζ‖⁻¹) (𝓝[≠] ζ) atTop := by
  simp only [norm_one_sub_div_eq hζ]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE ζ)

private theorem ball_subset_compl_singleton {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ball (0 : ℂ) 1 ⊆ {ζ}ᶜ := fun z hz h ↦ by
  rw [mem_singleton_iff.1 h, mem_ball_zero_iff, hζ] at hz
  exact lt_irrefl _ hz

/-- A zero of order `N` of `q` at `ζ` compensates for the growth of `f` there, if `N` exceeds the
index of the scale. -/
private theorem exists_eventually_norm_eval_smul_le {α B : ℝ} {U : ℝ → ℝ} {N : ℕ} {ζ : ℂ}
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hN : α < N) (hζ : ‖ζ‖ = 1)
    {q : ℂ[X]} (hq : (X - C ζ) ^ N ∣ q)
    (hbound : ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∃ K, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖q.eval z • f z‖ ≤ K := by
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨M, hM, hr⟩ := exists_pos_forall_norm_eval_le r
  have hsub := ball_subset_compl_singleton hζ
  refine ⟨M * B, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin, ((tendsto_inv_norm_one_sub_div_atTop hζ).mono_left
    (nhdsWithin_mono _ hsub)).eventually
      ((hU.eventually_rpow_le_and_le_rpow hUm (sub_pos.2 hN)).and hU.eventually_pos)]
    with z hz hzb ⟨hzU, hzU0⟩
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) hzU0
  rw [add_sub_cancel, Real.rpow_natCast, norm_one_sub_div_eq hζ] at hzU
  rw [norm_one_sub_div_eq hζ] at hz
  have hz0 : 0 < ‖z - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 (hsub hzb))
  rw [norm_smul, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
  calc ‖z - ζ‖ ^ N * ‖r.eval z‖ * ‖f z‖ ≤ ‖z - ζ‖ ^ N * M * (B * ‖z - ζ‖⁻¹ ^ N) := by
        gcongr
        · exact hr z hzb
        · exact hz.trans (mul_le_mul_of_nonneg_left hzU.2 hB)
    _ = M * B := by
        rw [inv_pow]
        field_simp

/-- If `q` vanishes to high order at the points of `Z` other than `ζ`, then `q * f` is bounded on
the unit disc away from `ζ`. -/
private theorem exists_forall_norm_eval_smul_le {α B : ℝ} {U : ℝ → ℝ} {N : ℕ} {Z : Finset ℂ}
    {ζ : ℂ} (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hN : α < N)
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) {q : ℂ[X]}
    (hq : ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ q)
    (hbdd : ∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K)
    (hbound : ∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) {η : ℝ}
    (hη : 0 < η) :
    ∃ K, ∀ z ∈ ball (0 : ℂ) 1, η ≤ ‖1 - z / ζ‖ → ‖q.eval z • f z‖ ≤ K := by
  have h (ζ' : ℂ) : ∃ K, ζ' ∈ Z → ζ' ≠ ζ →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖1 - z / ζ'‖ < δ → ‖q.eval z • f z‖ ≤ K := by
    by_cases h' : ζ' ∈ Z ∧ ζ' ≠ ζ
    · obtain ⟨K, hK⟩ := exists_eventually_norm_eval_smul_le hU hUm hN (hZ ζ' h'.1)
        (hq ζ' h'.1 h'.2) (hbound ζ' h'.1)
      obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhdsWithin_iff.1 hK
      refine ⟨K, fun _ _ ↦ ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ z hz hzδ
      rw [norm_one_sub_div_eq (hZ ζ' h'.1), ← dist_eq_norm] at hzδ
      exact hεK ⟨hzδ.trans hδ.2, hz⟩
    · exact ⟨0, fun h₁ h₂ ↦ (h' ⟨h₁, h₂⟩).elim⟩
  choose K hK using h
  obtain ⟨δ, hδK, hδ0, hδη⟩ := (((Finset.eventually_all Z).2 fun ζ' hζ' ↦
    eventually_imp_distrib_left.2 (hK ζ' hζ')).and (Ioo_mem_nhdsGT hη)).exists
  obtain ⟨M, hM, hqM⟩ := exists_pos_forall_norm_eval_le q
  obtain ⟨K₀, hK₀⟩ := hbdd δ hδ0
  refine ⟨M * |K₀| + ∑ ζ' ∈ Z, |K ζ'|, fun z hz hzη ↦ ?_⟩
  by_cases hfar : ∀ ζ' ∈ Z, δ ≤ ‖1 - z / ζ'‖
  · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [norm_smul]
    gcongr
    · exact hqM z hz
    · exact (hK₀ z hz hfar).trans (le_abs_self _)
  · push Not at hfar
    obtain ⟨ζ', hζ', hzδ⟩ := hfar
    have hne : ζ' ≠ ζ := by
      rintro rfl
      exact (hzδ.trans hδη).not_ge hzη
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact ((hδK ζ' hζ' hne z hz hzδ).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun ζ' ↦ |K ζ'|) (fun _ _ ↦ abs_nonneg _) hζ')

/-- A power series with sum zero near a point of the closed unit disc is zero. -/
private theorem coeff_eq_zero_of_eventuallyEq_zero {x : ℂ} (hx : x ∈ closure (ball (0 : ℂ) 1))
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hf : f =ᶠ[𝓝[ball 0 1] x] 0) : a = 0 := by
  rw [← eball_ofReal] at hx ha hf
  exact eq_zero_of_hasSum_pow_smul_of_eventuallyEq_zero (𝕜 := ℂ)
    (by simpa only [zero_add] using ha) hx hf

/-- In a bound `‖f z‖ ≤ B U(1/|1 - z/ζ|)` the constant `B` is nonnegative, and `B = 0` only if all
coefficients vanish. -/
private theorem coeff_eq_zero_of_nonpos {α B : ℝ} {U : ℝ → ℝ} {ζ : ℂ}
    (hU : IsRegularlyVarying α U) (hζ : ‖ζ‖ = 1) (hB : B ≤ 0)
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hbound : ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) : a = 0 ∧ B = 0 := by
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by simp [closure_ball, hζ]
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨z, hz, hzU⟩ := (hbound.and (((tendsto_inv_norm_one_sub_div_atTop hζ).mono_left
    (nhdsWithin_mono _ (ball_subset_compl_singleton hζ))).eventually hU.eventually_pos)).exists
  have hB0 : B = 0 := hB.antisymm (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) hzU)
  exact ⟨coeff_eq_zero_of_eventuallyEq_zero hcl ha (hbound.mono fun z hz ↦ by simpa [hB0] using hz),
    hB0⟩

/-- The theorem for one point, with constant `C₀`, applied to the product of `f` with a polynomial
`q` that vanishes to high order at the points of `Z` other than `ζ`. -/
private theorem eventually_norm_coeff_eval_smul_le {α B C₀ M : ℝ} {U : ℝ → ℝ} {N : ℕ}
    {Z : Finset ℂ} {ζ : ℂ} {q : ℂ[X]} {b : ℕ → E} (hU : IsRegularlyVarying α U)
    (hUm : Measurable U) (hN : α < N) (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hζ : ζ ∈ Z) (hM0 : 0 < M)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖q.eval z‖ ≤ M)
    (hq : ∀ ζ' ∈ Z, ζ' ≠ ζ → (X - C ζ') ^ N ∣ q) (hB : 0 < B)
    (h₀ : ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, η ≤ ‖1 - z‖ → ‖f z‖ ≤ K) →
      (∀ᶠ z in 𝓝[ball 0 1] (1 : ℂ), ‖f z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C₀ * B * (U n / n))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • b n) (q.eval z • f z))
    (hbdd : ∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K)
    (hbound : ∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∀ᶠ n : ℕ in atTop, ‖b n‖ ≤ C₀ * (M * B) * (U n / n) := by
  have hζ1 := hZ ζ hζ
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ1]; exact one_ne_zero)
  have hmem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ζ * w ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_mul, hζ1, one_mul, ← mem_ball_zero_iff]
  have hlim : Tendsto (ζ * ·) (𝓝[ball 0 1] 1) (𝓝[ball 0 1] ζ) := by
    have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin hmem
    rwa [mul_one] at h
  have h := h₀ (fun w ↦ q.eval (ζ * w) • f (ζ * w)) (fun n ↦ ζ ^ n • b n) (M * B)
    (mul_pos (hM0) hB)
    (fun w hw ↦ by
      simpa only [mul_pow, mul_comm (ζ ^ _), mul_smul] using hb _ (hmem w hw))
    (fun η hη ↦ by
      obtain ⟨K, hK⟩ :=
        exists_forall_norm_eval_smul_le hU hUm hN hZ hq hbdd hbound hη
      exact ⟨K, fun w hw hwη ↦ hK _ (hmem w hw) (by rwa [mul_div_cancel_left₀ _ hζ0])⟩)
    (by
      filter_upwards [hlim.eventually (hbound ζ hζ), self_mem_nhdsWithin] with w hw hwb
      rw [mul_div_cancel_left₀ _ hζ0] at hw
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hM _ (hmem w hwb)) hw (norm_nonneg _) (hM0).le)
  simpa only [norm_smul, norm_pow, hζ1, one_pow, one_mul] using h

/-- **Transfer for large exponents at several points, without continuation.** Let `U` be measurable
and regularly varying at `∞` with index `α > 1`, and let `Z` be a finite nonempty set of points of
the unit circle. There is `C > 0` such that, if `f z = ∑ zⁿ • aₙ` on the open unit disc, `f` is
bounded there away from `Z`, and `‖f z‖ ≤ B U(1/|1 - z/ζ|)` as `z → ζ` in the disc, for some `B`
and every `ζ ∈ Z`, then `‖aₙ‖ ≤ C B U(n) / n` for all large `n`. -/
theorem exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset {α : ℝ}
    {U : ℝ → ℝ} (hα : 1 < α) (hU : IsRegularlyVarying α U) (hUm : Measurable U) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hZ0 : Z.Nonempty) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ),
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ η > 0, ∃ K, ∀ z ∈ ball (0 : ℂ) 1, (∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖) → ‖f z‖ ≤ K) →
      (∀ ζ ∈ Z, ∀ᶠ z in 𝓝[ball 0 1] ζ, ‖f z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball (E := E) hα hU hUm
  obtain ⟨N, hN⟩ := exists_nat_gt α
  obtain ⟨p, hp1, hpdvd⟩ := exists_sum_eq_one_forall_pow_dvd hZ0 N
  choose M hM0 hM using fun ζ ↦ exists_pos_forall_norm_eval_le (p ζ)
  refine ⟨C₀ * ∑ ζ ∈ Z, M ζ, mul_pos hC₀ (Finset.sum_pos (fun ζ _ ↦ hM0 ζ) hZ0),
    fun f a B ha hbdd hbound ↦ ?_⟩
  rcases le_or_gt B 0 with hB | hB
  · obtain ⟨ζ, hζ⟩ := hZ0
    obtain ⟨ha0, rfl⟩ := coeff_eq_zero_of_nonpos hU (hZ ζ hζ) hB ha (hbound ζ hζ)
    simp [ha0]
  choose b hb using fun ζ ↦ exists_hasSum_pow_smul_eval_smul (p ζ) ha
  -- The coefficients of `f` are the sums of those of the products `p ζ * f`.
  have hab : (fun n ↦ ∑ ζ ∈ Z, b ζ n - a n) = 0 := by
    refine coeff_eq_zero_of_eventuallyEq_zero (f := fun _ ↦ 0)
      (subset_closure (mem_ball_self one_pos)) (fun z hz ↦ ?_) EventuallyEq.rfl
    have h := (hasSum_sum (s := Z) fun ζ _ ↦ hb ζ z hz).sub (ha z hz)
    rw [← Finset.sum_smul, ← Polynomial.eval_finsetSum, hp1, eval_one, one_smul, sub_self] at h
    simpa only [smul_sub, Finset.smul_sum] using h
  have key (ζ : ℂ) (hζ : ζ ∈ Z) : ∀ᶠ n : ℕ in atTop, ‖b ζ n‖ ≤ C₀ * (M ζ * B) * (U n / n) :=
    eventually_norm_coeff_eval_smul_le hU hUm hN hZ hζ (hM0 ζ) (hM ζ) (hpdvd ζ) hB h₀ (hb ζ) hbdd
      hbound
  filter_upwards [(Finset.eventually_all Z).2 key] with n hn
  rw [← sub_eq_zero.1 (congrFun hab n)]
  refine (norm_sum_le_of_le Z hn).trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ζ _ ↦ by ring

/-! ### Differentiation of the error term -/

/-- Near a point `ζ` on the circle, the intersection of the Δ-domains agrees with the one at
`ζ`. -/
private theorem nhdsWithin_iInter_deltaDomainAt {Z : Finset ℂ} (hφ : φ ≤ π / 2) (hR : 1 < R)
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) {ζ : ℂ} (hζ : ζ ∈ Z) :
    𝓝[⋂ ζ' ∈ Z, deltaDomainAt ζ' φ R] ζ = 𝓝[deltaDomainAt ζ φ R] ζ := by
  refine le_antisymm (nhdsWithin_mono _ (biInter_subset_of_mem hζ)) ?_
  rw [nhdsWithin_le_iff, biInter_finset_mem]
  intro ζ' hζ'
  rcases eq_or_ne ζ' ζ with rfl | hne
  · exact self_mem_nhdsWithin
  refine mem_nhdsWithin_of_mem_nhds ((isOpen_deltaDomainAt ζ' φ R).mem_nhds
    (mem_deltaDomainAt.2 (closedBall_sdiff_singleton_subset_deltaDomain hφ hR ⟨?_, ?_⟩)))
  · rw [mem_closedBall_zero_iff, norm_div, hZ ζ hζ, hZ ζ' hζ', div_one]
  · have h0 : ζ' ≠ 0 := norm_ne_zero_iff.1 (by rw [hZ ζ' hζ']; exact one_ne_zero)
    rw [mem_singleton_iff, div_eq_one_iff_eq h0]
    exact hne.symm

private theorem tendsto_div_nhdsWithin_deltaDomainAt (φ R : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (· / ζ) (𝓝[deltaDomainAt ζ φ R] ζ) (𝓝[deltaDomain φ R] 1) := by
  have h := ((continuous_id.div_const ζ).continuousWithinAt (x := ζ)).tendsto_nhdsWithin
    fun z (hz : z ∈ deltaDomainAt ζ φ R) ↦ mem_deltaDomainAt.1 hz
  rwa [id, div_self hζ] at h

/-- A regularly varying scale is eventually positive at `1 / |1 - z/ζ|` as `z → ζ` in the
Δ-domains. -/
private theorem eventually_pos_iInter_deltaDomainAt {α : ℝ} {U : ℝ → ℝ}
    (hU : IsRegularlyVarying α U) {Z : Finset ℂ} {ζ : ℂ} (hζ : ζ ∈ Z) (hζ0 : ζ ≠ 0) :
    ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, 0 < U ‖1 - z / ζ‖⁻¹ :=
  have h := ((tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop φ R).comp
    (tendsto_div_nhdsWithin_deltaDomainAt φ R hζ0)).eventually hU.eventually_pos
  h.filter_mono (nhdsWithin_mono _ (iInter₂_subset ζ hζ))

private theorem continuousAt_iteratedDeriv [CompleteSpace E] {z : ℂ} (hf : AnalyticAt ℂ f z)
    (m : ℕ) : ContinuousAt (iteratedDeriv m f) z := by
  rw [iteratedDeriv_eq_iterate]
  exact (hf.iterated_deriv m).continuousAt

/-- If `f - w` is bounded by the scale `U` near `ζ`, with `w` analytic at `ζ`, then the `m`-th
derivative of `f` is bounded by the scale `x ^ m * U x`, provided that this has positive index. -/
private theorem eventually_norm_iteratedDeriv_le [CompleteSpace E] {α B K φ' : ℝ} {U : ℝ → ℝ}
    {ζ : ℂ} {w : ℂ → E} {m : ℕ} (hφφ' : φ ≤ φ')
    (hU : IsRegularlyVarying (m + α) fun x ↦ x ^ m * U x) (hUm : Measurable U) (hα : 0 < m + α)
    (hζ : ‖ζ‖ = 1) (hB : 0 < B)
    (hK : ∀ (g : ℂ → E) (B : ℝ), (∀ᶠ z in 𝓝[deltaDomain φ R] 1, DifferentiableAt ℂ g z) →
      (∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖g z‖ ≤ B * U ‖1 - z‖⁻¹) →
      ∀ᶠ z in 𝓝[deltaDomain φ' R] 1,
        ‖iteratedDeriv m g z‖ ≤ K * B * (‖1 - z‖⁻¹ ^ m * U ‖1 - z‖⁻¹))
    (hf : ∀ᶠ z in 𝓝[deltaDomainAt ζ φ R] ζ, AnalyticAt ℂ f z) (hw : AnalyticAt ℂ w ζ)
    (hbound : ∀ᶠ z in 𝓝[deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) :
    ∀ᶠ z in 𝓝[deltaDomainAt ζ φ' R] ζ,
      ‖iteratedDeriv m f z‖ ≤ (K + 1) * B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have hsub := deltaDomainAt_subset_deltaDomainAt (ζ := ζ) hφφ' (le_refl R)
  have hlim : Tendsto (ζ * ·) (𝓝[deltaDomain φ R] 1) (𝓝[deltaDomainAt ζ φ R] ζ) := by
    have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin
      fun z (hz : z ∈ deltaDomain φ R) ↦ (mul_mem_deltaDomainAt_iff hζ0).2 hz
    rwa [mul_one] at h
  have hlim' := tendsto_div_nhdsWithin_deltaDomainAt φ' R hζ0
  have hwan := nhdsWithin_le_nhds (s := deltaDomainAt ζ φ R) hw.eventually_analyticAt
  have h := hlim'.eventually (hK (fun u ↦ (f - w) (ζ * u)) B
    (by
      filter_upwards [hlim.eventually (hf.and hwan)] with u hu
      exact (hu.1.sub hu.2).differentiableAt.comp u (by fun_prop))
    (by simpa only [Pi.sub_apply, mul_div_cancel_left₀ _ hζ0] using hlim.eventually hbound))
  -- The derivative of `w` is bounded near `ζ`, and the scale tends to infinity.
  have hwb : ∀ᶠ z in 𝓝 ζ, ‖iteratedDeriv m w z‖ < ‖iteratedDeriv m w ζ‖ + 1 :=
    (continuousAt_iteratedDeriv hw m).norm.eventually_lt_const (lt_add_one _)
  have htop := ((hU.tendsto_atTop (by fun_prop) hα).comp
    ((tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop φ' R).comp hlim')).eventually_ge_atTop
    ((‖iteratedDeriv m w ζ‖ + 1) / B)
  filter_upwards [h, nhdsWithin_le_nhds hwb, htop,
    nhdsWithin_mono _ hsub (hf.and hwan)] with z hz hzw hzU hzan
  rw [iteratedDeriv_comp_mul_left, norm_smul, norm_pow, hζ, one_pow, one_mul,
    mul_div_cancel₀ _ hζ0, iteratedDeriv_sub hzan.1.contDiffAt hzan.2.contDiffAt] at hz
  simp only [Function.comp_apply] at hzU
  rw [div_le_iff₀' hB] at hzU
  calc ‖iteratedDeriv m f z‖
      ≤ ‖iteratedDeriv m f z - iteratedDeriv m w z‖ + ‖iteratedDeriv m w z‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ K * B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) +
          B * (‖1 - z / ζ‖⁻¹ ^ m * U ‖1 - z / ζ‖⁻¹) := add_le_add hz (hzw.le.trans hzU)
    _ = _ := by ring

/-- The power series of the `m`-th derivative. -/
private theorem hasSum_iteratedDeriv_of_hasSum_pow_smul [CompleteSpace E]
    (ha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) (m : ℕ) :
    ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n ↦ z ^ n • ((n + m).descFactorial m : ℂ) • a (n + m)) (iteratedDeriv m f z) := by
  induction m with
  | zero => simpa using ha
  | succ m ih =>
    intro z hz
    rw [← eball_ofReal] at ih hz
    have h := hasSum_deriv_of_hasSum_pow_smul (𝕜 := ℂ) (f := iteratedDeriv m f) (x := 0)
      (by simpa only [zero_add] using ih) hz
    rw [zero_add, ← iteratedDeriv_succ] at h
    refine h.congr_fun fun n ↦ ?_
    rw [smul_smul ((n : ℂ) + 1), show n + (m + 1) = n + 1 + m by omega, Nat.descFactorial_succ,
      Nat.add_sub_cancel]
    push_cast
    rfl

/-! ### The transfer theorem -/

/-- A bound for the coefficients `(n + m)! / n! • a (n + m)` of the `m`-th derivative in the scale
`x ^ m * U x` gives a bound for `a` in the scale `U`. -/
private theorem eventually_norm_le_of_descFactorial {α C D : ℝ} {U : ℝ → ℝ} {m : ℕ}
    (hU : IsRegularlyVarying α U)
    (hUD : ∀ᶠ x in atTop, ∀ y ∈ Icc (1 / 2 : ℝ) 1, U (x * y) ≤ D * U x)
    (h : ∀ᶠ n : ℕ in atTop,
      ‖((n + m).descFactorial m : ℂ) • a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n)) :
    ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * D * 2 * (U n / n) := by
  rw [← map_add_atTop_eq_nat m, eventually_map]
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat m)
  filter_upwards [h, hlim.eventually hUD, hlim.eventually hU.eventually_pos,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos, eventually_ge_atTop (m + 1)]
    with n hn hnD hU1 hU0 hnm
  simp only [Function.comp_apply] at hnD hU1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm' : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have hN : ((n + m : ℕ) : ℝ) = n + m := by push_cast; rfl
  have hUn : U n ≤ D * U (n + m : ℕ) := by
    have h := hnD (n / (n + m)) ⟨(div_le_div_iff₀ two_pos (by positivity)).2 (by linarith),
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
    rwa [hN, mul_div_cancel₀ _ (by positivity : (n : ℝ) + m ≠ 0), ← hN] at h
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hU0.le.trans hUn) hU1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (by positivity)
  have hfac : (n : ℝ) ^ m ≤ ‖((n + m).descFactorial m : ℂ)‖ := by
    rw [Complex.norm_natCast]
    have h := Nat.pow_sub_le_descFactorial (n + m) m
    exact_mod_cast (Nat.pow_le_pow_left (by omega) m).trans h
  have hp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [norm_smul] at hn
  refine le_of_mul_le_mul_left ?_ hp
  calc (n : ℝ) ^ m * ‖a (n + m)‖ ≤ C * ((n : ℝ) ^ m * U n / n) := by
        refine le_trans ?_ hn
        gcongr
    _ = (n : ℝ) ^ m * (C * (U n * (1 / n))) := by ring
    _ ≤ (n : ℝ) ^ m * (C * (D * U (n + m : ℕ) * (2 / (n + m : ℕ)))) := by
        have h2 : 1 / (n : ℝ) ≤ 2 / (n + m : ℕ) := by
          rw [hN, div_le_div_iff₀ hn0 (by positivity)]
          linarith
        gcongr
    _ = (n : ℝ) ^ m * (C * D * 2 * (U (n + m : ℕ) / (n + m : ℕ))) := by ring

/-- The transfer theorem for a nonempty set of points on the unit circle and values in a complete
space. -/
private theorem exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty [CompleteSpace E] {α : ℝ}
    {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) (hZ0 : Z.Nonempty) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - α)
  have hφ₁ : φ < (φ + π / 2) / 2 := by linarith
  have hV : IsRegularlyVarying (m + α) fun x ↦ x ^ m * U x := by
    simpa only [Real.rpow_natCast] using (isRegularlyVarying_rpow (m : ℝ)).mul hU
  obtain ⟨K, hK, hKd⟩ :=
    exists_pos_eventually_norm_iteratedDeriv_le_deltaDomain_of_isRegularlyVarying (E := E)
      hU hUm hφ₁ hR m
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_of_isRegularlyVarying_on_ball_finset
    (E := E) (by linarith) hV (by fun_prop) hZ hZ0
  obtain ⟨D, hD, hUD⟩ :=
    hU.exists_pos_eventually_forall_mem_Icc_le_mul hUm (b := 1) (half_pos one_pos)
  refine ⟨C * (K + 1) * D * 2, by positivity, fun f a B hB hf ha hbound ↦ ?_⟩
  set O : Set ℂ := ⋂ ζ ∈ Z, deltaDomainAt ζ φ R with hO
  have hOo : IsOpen O := Z.finite_toSet.isOpen_biInter fun ζ _ ↦ isOpen_deltaDomainAt ζ φ R
  have hfan : AnalyticOnNhd ℂ f O := hf.analyticOnNhd hOo
  have hb := h (iteratedDeriv m f) _ ((K + 1) * B)
    (hasSum_iteratedDeriv_of_hasSum_pow_smul ha m) (fun η hη ↦ ?_) (fun ζ hζ ↦ ?_)
  · refine (eventually_norm_le_of_descFactorial (C := C * ((K + 1) * B)) hU hUD
      hb).mono fun n hn ↦ hn.trans_eq (by ring)
  · -- Away from `Z` the derivative is bounded by compactness.
    have hcl : IsClosed {z : ℂ | ∀ ζ ∈ Z, η ≤ ‖1 - z / ζ‖} := by
      simp only [ofPred_forall]
      exact isClosed_biInter fun ζ _ ↦ isClosed_le continuous_const (by fun_prop)
    obtain ⟨K', hK'⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
      hcl).exists_bound_of_continuousOn (f := iteratedDeriv m f) fun z hz ↦ by
        refine (continuousAt_iteratedDeriv (hfan z (mem_iInter₂.2 fun ζ hζ ↦ ?_))
          m).continuousWithinAt
        refine mem_deltaDomainAt.2
          (closedBall_sdiff_singleton_subset_deltaDomain hφ.le hR ⟨?_, fun h1 ↦ ?_⟩)
        · rw [mem_closedBall_zero_iff, norm_div, hZ ζ hζ, div_one]
          exact mem_closedBall_zero_iff.1 hz.1
        · have := hz.2 ζ hζ
          rw [mem_singleton_iff.1 h1, sub_self, norm_zero] at this
          exact this.not_gt hη
    exact ⟨K', fun z hz hzη ↦ hK' z ⟨ball_subset_closedBall hz, hzη⟩⟩
  · obtain ⟨w, hw, hfw⟩ := hbound ζ hζ
    have hnhds := nhdsWithin_iInter_deltaDomainAt hφ.le hR hZ hζ
    rw [hO, hnhds] at hfw
    refine (eventually_norm_iteratedDeriv_le hφ₁.le hV hUm (by linarith) (hZ ζ hζ) hB hKd ?_ hw
      hfw).filter_mono (nhdsWithin_mono _ ?_)
    · rw [← hnhds]
      exact eventually_mem_nhdsWithin.mono hfan
    · simpa only [hZ ζ hζ] using
        ball_subset_deltaDomainAt (ζ := ζ) (by linarith : (φ + π / 2) / 2 ≤ π / 2) hR.le

/-- The transfer theorem for points on the unit circle and values in a complete space. -/
private theorem exists_pos_eventually_norm_coeff_le_unitCircle [CompleteSpace E] {α : ℝ}
    {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = 1) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (U n / n) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ0
  · -- Without singular points `f` is entire, and any point of the circle can be used.
    obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty (E := E)
      (Z := {1}) hφ hR hU hUm (by simp) (Finset.singleton_nonempty _)
    refine ⟨C, hC, fun f a B hB hf ha _ ↦ ?_⟩
    have hf' : Differentiable ℂ f := by simpa [differentiableOn_univ] using hf
    refine h f a B hB hf'.differentiableOn ha fun ζ hζ ↦ ⟨f, hf'.analyticAt ζ, ?_⟩
    have hζ0 : ζ ≠ 0 := by simp [Finset.mem_singleton.1 hζ]
    filter_upwards [eventually_pos_iInter_deltaDomainAt hU hζ hζ0] with z hz
    rw [sub_self, norm_zero]
    positivity
  · exact exists_pos_eventually_norm_coeff_le_unitCircle_of_nonempty hφ hR hU hUm hZ hZ0

/-- **The transfer theorem at finitely many points**, quantitatively and for a regularly varying
scale. Let `φ < π / 2`, `1 < R`, let `U` be measurable and regularly varying at `∞`, of any index,
and let `Z` be a finite set of points of the circle `‖z‖ = ρ`. There is `C > 0` such that, if `f` is
holomorphic on the intersection of the Δ-domains at the points of `Z`, `f z = ∑ zⁿ • aₙ` for
`‖z‖ < ρ`, and for every `ζ ∈ Z` there is a function `w` analytic at `ζ` with
`‖f z - w z‖ ≤ B U(1/|1 - z/ζ|)` as `z → ζ` in the domain, for some `B > 0`, then
`‖aₙ‖ ≤ C B ρ ^ (-n) U(n) / n` for all large `n`. The constant does not depend on `f` or `B`. -/
theorem exists_pos_eventually_norm_coeff_le_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ}
    (hφ : φ < π / 2) (hR : 1 < R) (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ)
    {Z : Finset ℂ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) :
    ∃ C > 0, ∀ (f : ℂ → E) (a : ℕ → E) (B : ℝ), 0 < B →
      DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) →
      (∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z)) →
      (∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
        ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹) →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ C * B * (ρ⁻¹ ^ n * (U n / n)) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  -- Rescale to the unit circle, and pass to the completion of `E`.
  obtain ⟨C, hC, h⟩ := exists_pos_eventually_norm_coeff_le_unitCircle
    (E := UniformSpace.Completion E) (Z := Z.image (· / (ρ : ℂ))) hφ hR hU hUm
    (by
      simp only [Finset.forall_mem_image]
      intro ζ hζ
      rw [norm_div, hZ ζ hζ, Complex.norm_of_nonneg hρ.le, div_self hρ.ne'])
  let J := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)
  refine ⟨C, hC, fun f a B hB hf ha hbound ↦ ?_⟩
  have hdiv (z ζ : ℂ) : z / (ζ / ρ) = ρ * z / ζ := by rw [div_div_eq_mul_div, mul_comm]
  have hmaps : MapsTo ((ρ : ℂ) * ·) (⋂ ζ ∈ Z.image (· / (ρ : ℂ)), deltaDomainAt ζ φ R)
      (⋂ ζ ∈ Z, deltaDomainAt ζ φ R) := fun z hz ↦ by
    simp only [Finset.mem_image, iInter_exists, biInter_and', iInter_iInter_eq_right, mem_iInter,
      mem_deltaDomainAt, hdiv] at hz ⊢
    exact hz
  have hb := h (fun z ↦ J (f (ρ * z))) (fun n ↦ (ρ : ℂ) ^ n • J (a n)) B hB
    (J.toContinuousLinearMap.differentiable.comp_differentiableOn (hf.comp (by fun_prop) hmaps))
    (fun z hz ↦ by
      have hz' : ρ * z ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_of_nonneg hρ.le]
        exact mul_lt_of_lt_one_right hρ hz
      simpa only [Function.comp_def, map_smul, mul_pow, mul_comm ((ρ : ℂ) ^ _), mul_smul] using
        (ha _ hz').map J J.continuous)
    (by
      simp only [Finset.forall_mem_image]
      intro ζ hζ
      obtain ⟨w, hw, hfw⟩ := hbound ζ hζ
      have hζρ : (ρ : ℂ) * (ζ / ρ) = ζ := mul_div_cancel₀ _ hρ0
      have hlim := ((continuous_const_mul (ρ : ℂ)).continuousWithinAt
        (x := ζ / ρ)).tendsto_nhdsWithin hmaps
      rw [hζρ] at hlim
      refine ⟨fun z ↦ J (w (ρ * z)), ?_, ?_⟩
      · refine (J.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp ?_ (by fun_prop))
        rwa [hζρ]
      · filter_upwards [hlim.eventually hfw] with z hz
        rwa [← map_sub, J.norm_map, hdiv])
  filter_upwards [hb] with n hn
  rw [norm_smul, J.norm_map, norm_pow, Complex.norm_of_nonneg hρ.le] at hn
  rw [inv_pow, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv, mul_div_right_comm,
    ← mul_div_right_comm, le_div_iff₀ (by positivity), mul_comm]
  exact hn

/-- **Big-O transfer at finitely many points**, for a regularly varying scale: let `f` be
holomorphic on the intersection of the Δ-domains at finitely many points `ζ` with `‖ζ‖ = ρ`, with
coefficients `aₙ` on the disc `‖z‖ < ρ`. If `f` differs near each `ζ` by `O(U(1/|1 - z/ζ|))` from a
function analytic at `ζ`, then `aₙ = O(ρ ^ (-n) U(n) / n)`. -/
theorem coeff_isBigO_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) (hf : DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hO : ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      (fun z ↦ f z - w z) =O[𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ] fun z ↦ U ‖1 - z / ζ‖⁻¹) :
    a =O[atTop] fun n ↦ ρ⁻¹ ^ n * (U n / n) := by
  obtain ⟨C, -, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_forall_mem_finset (E := E) hφ hR hU hUm hρ hZ
  have hB : ∀ᶠ B : ℝ in atTop, ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      ∀ᶠ z in 𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ, ‖f z - w z‖ ≤ B * U ‖1 - z / ζ‖⁻¹ := by
    refine (Finset.eventually_all Z).2 fun ζ hζ ↦ ?_
    obtain ⟨w, hw, hfw⟩ := hO ζ hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hZ ζ hζ]; exact hρ.ne')
    obtain ⟨K, hK⟩ := hfw.bound
    filter_upwards [eventually_ge_atTop K] with B hB
    refine ⟨w, hw, ?_⟩
    filter_upwards [hK, eventually_pos_iInter_deltaDomainAt hU hζ hζ0] with z hz hzU
    rw [Real.norm_of_nonneg hzU.le] at hz
    exact hz.trans (by gcongr)
  obtain ⟨B, hBf, hB0⟩ := (hB.and (eventually_gt_atTop 0)).exists
  refine IsBigO.of_bound (C * B) ?_
  filter_upwards [h f a B hB0 hf ha hBf,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [Real.norm_of_nonneg (by positivity)]

/-- **Little-o transfer at finitely many points**, for a regularly varying scale: let `f` be
holomorphic on the intersection of the Δ-domains at finitely many points `ζ` with `‖ζ‖ = ρ`, with
coefficients `aₙ` on the disc `‖z‖ < ρ`. If `f` differs near each `ζ` by `o(U(1/|1 - z/ζ|))` from a
function analytic at `ζ`, then `aₙ = o(ρ ^ (-n) U(n) / n)`. -/
theorem coeff_isLittleO_of_forall_mem_finset {α ρ : ℝ} {U : ℝ → ℝ} (hφ : φ < π / 2) (hR : 1 < R)
    (hU : IsRegularlyVarying α U) (hUm : Measurable U) (hρ : 0 < ρ) {Z : Finset ℂ}
    (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) (hf : DifferentiableOn ℂ f (⋂ ζ ∈ Z, deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (ho : ∀ ζ ∈ Z, ∃ w : ℂ → E, AnalyticAt ℂ w ζ ∧
      (fun z ↦ f z - w z) =o[𝓝[⋂ ζ ∈ Z, deltaDomainAt ζ φ R] ζ] fun z ↦ U ‖1 - z / ζ‖⁻¹) :
    a =o[atTop] fun n ↦ ρ⁻¹ ^ n * (U n / n) := by
  obtain ⟨C, hC, h⟩ :=
    exists_pos_eventually_norm_coeff_le_of_forall_mem_finset (E := E) hφ hR hU hUm hρ hZ
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [h f a (ε / C) (by positivity) hf ha fun ζ hζ ↦ by
      obtain ⟨w, hw, hfw⟩ := ho ζ hζ
      have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hZ ζ hζ]; exact hρ.ne')
      refine ⟨w, hw, ?_⟩
      filter_upwards [hfw.bound (div_pos hε hC), eventually_pos_iInter_deltaDomainAt hU hζ hζ0]
        with z hz hzU
      rwa [Real.norm_of_nonneg hzU.le] at hz,
    tendsto_natCast_atTop_atTop.eventually hU.eventually_pos] with n hn hUn
  rwa [mul_div_cancel₀ _ hC.ne', ← Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ n * (U n / n))]
    at hn

/-! ### Singular expansions -/

section Expansions

variable {κ ι : Type*} [Fintype κ] {ρ A B : ℝ} {ζ : κ → ℂ} (s : Finset ι) (c : κ → ι → E)
  (α β : κ → ι → ℂ)

/-- After subtraction of all the expansions, the remainder is holomorphic on the intersection of
smaller Δ-domains, has the expected coefficients, and differs near each `ζ i` from the error term
there by a function analytic at `ζ i`. -/
private theorem exists_singularExpansions_remainder (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z)) :
    ∃ r > 1, ∃ g : ℂ → E, (⋂ i, deltaDomainAt (ζ i) (max φ 0) r) ⊆ ⋂ i, deltaDomainAt (ζ i) φ R ∧
      DifferentiableOn ℂ g (⋂ i, deltaDomainAt (ζ i) (max φ 0) r) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n •
        (a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)) (g z)) ∧
      ∀ i, ∃ w : ℂ → E, AnalyticAt ℂ w (ζ i) ∧ ∀ z,
        g z - w z = f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k := by
  classical
  obtain ⟨S, hS, hd⟩ := exists_one_lt_differentiableOn_standardFn_deltaDomain
  let σ (i : κ) (z : ℂ) : E := ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k
  have hσ (i : κ) : DifferentiableOn ℂ (σ i) (deltaDomainAt (ζ i) (max φ 0) S) :=
    DifferentiableOn.fun_sum fun k _ ↦ ((hd (α i k) (β i k) (le_max_right φ 0)).comp
      (by fun_prop) fun _ hz ↦ mem_deltaDomainAt.1 hz).smul_const (c i k)
  have hsub : (⋂ i, deltaDomainAt (ζ i) (max φ 0) (min R S)) ⊆ ⋂ i, deltaDomainAt (ζ i) φ R :=
    iInter_mono fun i ↦ deltaDomainAt_subset_deltaDomainAt (le_max_left _ _) (min_le_left _ _)
  have h0 (i : κ) : ζ i ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ i]; exact hρ.ne')
  refine ⟨min R S, lt_min hR hS, fun z ↦ f z - ∑ i, σ i z, hsub, (hf.mono hsub).sub
    (DifferentiableOn.fun_sum fun i _ ↦ (hσ i).mono ((iInter_subset _ i).trans
      (deltaDomainAt_subset_deltaDomainAt le_rfl (min_le_right _ _)))), fun z hz ↦ ?_,
    fun i ↦ ⟨fun z ↦ -∑ j ∈ Finset.univ.erase i, σ j z, ?_, fun z ↦ ?_⟩⟩
  · have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := s) fun k _ ↦
      (hasSum_standardFn (α i k) (β i k) (z := z / ζ i) (by
        rwa [norm_div, hζ i, div_lt_one hρ, ← mem_ball_zero_iff])).smul_const (c i k)
    simpa only [σ, smul_sub, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_pow, mul_comm,
      mul_left_comm, mul_assoc] using (ha z hz).sub hsum
  · -- The expansions at the other points are analytic at `ζ i`.
    refine (Finset.analyticAt_fun_sum _ fun j hj ↦ ?_).neg
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ AnalyticAt.smul ?_ analyticAt_const
    refine (((hd (α j k) (β j k) (le_max_right φ 0)).analyticAt
      ((isOpen_deltaDomain _ _).mem_nhds ?_)).comp (g := standardFn (α j k) (β j k))
        (f := fun z ↦ z / ζ j) (by fun_prop))
    refine closedBall_sdiff_singleton_subset_deltaDomain (max_le hφ.le Real.pi_div_two_pos.le) hS
      ⟨?_, fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_div, hζ, hζ, div_self hρ.ne']
    · rwa [mem_singleton_iff, div_eq_one_iff_eq (h0 j)] at h
  · beta_reduce
    rw [sub_neg_eq_add, ← Finset.add_sum_erase _ (fun j ↦ σ j z) (Finset.mem_univ i)]
    abel

/-- `n ^ A * log n ^ B / n = n ^ (A - 1) * log n ^ B` for large `n`. -/
private theorem pow_mul_rpow_mul_log_div_eventuallyEq (ρ A B : ℝ) :
    (fun n : ℕ ↦ ρ⁻¹ ^ n * ((n : ℝ) ^ A * Real.log n ^ B / n)) =ᶠ[atTop]
      fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.rpow_sub_one (by exact_mod_cast hn)]
  ring

/-- **Singularity analysis at several dominant singularities** (Flajolet–Sedgewick, Theorem VI.5).
Let `f` be holomorphic on the intersection of the Δ-domains at finitely many distinct points `ζ i`
of the circle `‖z‖ = ρ`, with coefficients `aₙ` on the disc. If `f` has at each `ζ i` a finite
expansion in standard functions with error `O(|1 - z/ζ i|^(-A) log^B(1/|1 - z/ζ i|))`, then `aₙ` is
the sum of the corresponding coefficient expansions, with error `O(ρ^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isBigO_of_singularExpansions (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : ∀ i, (fun z ↦ f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k)
      =O[𝓝[⋂ j, deltaDomainAt (ζ j) φ R] (ζ i)]
        fun z ↦ ‖1 - z / ζ i‖ ^ (-A) * Real.log ‖1 - z / ζ i‖⁻¹ ^ B) :
    (fun n ↦ a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)
      =O[atTop] fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  classical
  obtain ⟨r, hr, g, hsub, hg, hgs, hw⟩ :=
    exists_singularExpansions_remainder s c α β hφ hR hρ hζ hinj hf ha
  have hZ : (⋂ ζ' ∈ Finset.univ.image ζ, deltaDomainAt ζ' (max φ 0) r) =
      ⋂ i, deltaDomainAt (ζ i) (max φ 0) r := by simp
  refine (coeff_isBigO_of_forall_mem_finset (U := fun x ↦ x ^ A * Real.log x ^ B)
    (Z := Finset.univ.image ζ) (max_lt hφ Real.pi_div_two_pos) hr
    (isRegularlyVarying_rpow_mul_log_rpow A B) (by fun_prop) hρ (by simpa using hζ)
    (by rwa [hZ]) hgs ?_).trans_eventuallyEq (pow_mul_rpow_mul_log_div_eventuallyEq ρ A B)
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, hZ]
  intro i
  obtain ⟨w, hwan, hwe⟩ := hw i
  refine ⟨w, hwan, ?_⟩
  simpa only [hwe, Real.rpow_neg_eq_inv_rpow] using (hexp i).mono (nhdsWithin_mono _ hsub)

/-- **Singularity analysis at several dominant singularities with a little-o remainder.** If the
expansions of `f` at the points `ζ i` have error `o(|1 - z/ζ i|^(-A) log^B(1/|1 - z/ζ i|))`, then
the sum of the corresponding coefficient expansions has error `o(ρ^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isLittleO_of_singularExpansions (hφ : φ < π / 2) (hR : 1 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ)
    (hf : DifferentiableOn ℂ f (⋂ i, deltaDomainAt (ζ i) φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : ∀ i, (fun z ↦ f z - ∑ k ∈ s, standardFn (α i k) (β i k) (z / ζ i) • c i k)
      =o[𝓝[⋂ j, deltaDomainAt (ζ j) φ R] (ζ i)]
        fun z ↦ ‖1 - z / ζ i‖ ^ (-A) * Real.log ‖1 - z / ζ i‖⁻¹ ^ B) :
    (fun n ↦ a n - ∑ i, (ζ i)⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α i k) (β i k) n • c i k)
      =o[atTop] fun n ↦ ρ⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  classical
  obtain ⟨r, hr, g, hsub, hg, hgs, hw⟩ :=
    exists_singularExpansions_remainder s c α β hφ hR hρ hζ hinj hf ha
  have hZ : (⋂ ζ' ∈ Finset.univ.image ζ, deltaDomainAt ζ' (max φ 0) r) =
      ⋂ i, deltaDomainAt (ζ i) (max φ 0) r := by simp
  refine (coeff_isLittleO_of_forall_mem_finset (U := fun x ↦ x ^ A * Real.log x ^ B)
    (Z := Finset.univ.image ζ) (max_lt hφ Real.pi_div_two_pos) hr
    (isRegularlyVarying_rpow_mul_log_rpow A B) (by fun_prop) hρ (by simpa using hζ)
    (by rwa [hZ]) hgs ?_).trans_eventuallyEq (pow_mul_rpow_mul_log_div_eventuallyEq ρ A B)
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, hZ]
  intro i
  obtain ⟨w, hwan, hwe⟩ := hw i
  refine ⟨w, hwan, ?_⟩
  simpa only [hwe, Real.rpow_neg_eq_inv_rpow] using (hexp i).mono (nhdsWithin_mono _ hsub)

end Expansions

end TauCeti
