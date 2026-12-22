/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Weighted
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PerronHeight

/-!
# Relative bounds for the high-real-part zero contribution in Linnik's range

At the Perron height `q² exp (√(log x))`, a log-free density estimate and the two zero-free
bounds give an upper bound for a nonnegative weighted sum over retained zeros: a decaying factor
times the exceptional-zero-corrected Chebyshev main term. This relative upper bound persists even
when the exceptional term nearly cancels `x`. The sum is taken before dividing by the totient of
the modulus. To bound the magnitude of a signed or complex zero contribution, take each weight
to be the absolute value or norm of its term and check the kernel estimate for it.

See Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18, for the use of zero density and
repulsion in Linnik's argument, and Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339, after (29), for the exceptional-zero saving.
-/

public section

open _root_.Real

namespace TauCeti

/-- In Linnik's power range there is a cutoff exponent `L` above which the weighted sum over
the retained zeros with real part at least `1/2` has a relative upper bound: a decaying factor
times the corrected Chebyshev main term. The index set can include zeros from several
characters; `m` counts multiplicities, and each weight `w i` is at most
`4 * x ^ (Re (ρ i))`. For a signed or complex kernel contribution, take `w i` to be its
absolute value or norm; the theorem then bounds the magnitude of the contribution.
An exceptional zero `β` is omitted from the list and enters the main term with coefficient
`a ≤ 1`; use `none` if there is no exceptional zero, and then `a` is irrelevant. The input
density and gap estimates refer to the *remaining* zeros only. The cutoff exponent depends only
on the density exponent `A` and the repulsion constant `κ`: it is uniform in the density
prefactor `C`, the zero-free constant `c`, the modulus, the cutoff, and the zero data. -/
theorem exists_pos_sum_mul_le_linnik_relative_of_cumulative_le {A κ : ℝ} (hκ : 0 < κ) :
    ∃ L > (0 : ℝ), ∀ {C c q x : ℝ}, 0 ≤ c → 2 ≤ q → q ^ L ≤ x →
      ∀ {ι : Type*} {s : Finset ι} (ρ : ι → ℂ) (m : ι → ℕ) (w : ι → ℝ)
        (β : Option ℝ) {a : ℝ}, (β.isSome → a ≤ 1) →
        (∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) →
      let ℒ := log (q * (q ^ 2 * exp (√(log x)) + 2))
      let D := β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)
      (∀ i ∈ s, 1 / 2 ≤ (ρ i).re ∧ w i ≤ 4 * x ^ (ρ i).re) →
      (∀ i ∈ s, max (c / ℒ) (κ / ℒ * log D⁻¹) ≤ 1 - (ρ i).re) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
        (∑ i ∈ s.filter (fun i ↦ σ ≤ (ρ i).re), (m i : ℝ)) ≤ C * exp (A * ℒ * (1 - σ))) →
      (∑ i ∈ s, (m i : ℝ) * w i) ≤
        32 * C * max 1 κ⁻¹ *
          (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) *
          (x - β.elim 0 (fun b ↦ a * (x ^ b / b))) := by
  let B := max 1 (max (2 * A) (4 / κ))
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨16 * B ^ 2, by positivity, ?_⟩
  intro C c q x hc hq hx ι s ρ m w β a ha hβ ℒ D hρ hgap hcount
  have hQℒ : log q ≤ ℒ := log_le_log_mul_sq_mul_exp_sqrt_log_add_two x (by linarith)
  have hℒscale : ℒ ≤ 4 * log q + √(log x) := log_mul_sq_mul_exp_sqrt_log_add_two_le x hq
  obtain ⟨hscale, hV₄⟩ := mul_four_mul_log_add_sqrt_log_le_log_of_rpow_le hq hB hx
  have hQ : 0 < log q := log_pos (by linarith)
  have hℒ : 0 < ℒ := hQ.trans_le hQℒ
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBℒ := (mul_le_mul_of_nonneg_left hℒscale hB₀).trans hscale
  have hLV : ℒ ≤ log x := (le_mul_of_one_le_left hℒ.le hB).trans hBℒ
  have hD : 0 < D := by
    cases β with
    | none => simp [D]
    | some b =>
      have hb : b < 1 := (hβ b (by simp)).2
      simpa only [D, Option.elim] using div_pos (mul_pos (sub_pos.mpr hb) hℒ) hκ
  have hx₀ : 0 < x := (rpow_pos_of_pos (by linarith) _).trans_le hx
  have hexp : exp (max (2 * A) (4 / κ) * ℒ) ≤ x := (le_log_iff_exp_le hx₀).mp
    ((mul_le_mul_of_nonneg_right (le_max_right 1 _) hℒ.le).trans hBℒ)
  have hsum := sum_rpow_re_sub_one_le_of_cumulative_le ρ m hℒ hc hκ hD hexp
    (fun i hi ↦ (hρ i hi).1) hgap hcount
  have hdepletion := mul_min_one_gap_div_le_mul_sub_mul_rpow_div hx₀ hV₄ hLV hκ β ha hβ
  have hdecay := exp_neg_mul_log_div_le_exp_add_exp (by linarith) hℒ hℒscale hc
  have hC : 0 ≤ C := by
    simpa using (Finset.sum_nonneg (fun i _ ↦ Nat.cast_nonneg (m i))).trans (hcount 1 (by norm_num))
  calc
    _ ≤ 4 * x * ∑ i ∈ s, (m i : ℝ) * x ^ ((ρ i).re - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      calc
        (m i : ℝ) * w i ≤ (m i : ℝ) * (4 * x ^ (ρ i).re) :=
          mul_le_mul_of_nonneg_left (hρ i hi).2 (Nat.cast_nonneg _)
        _ = 4 * x * ((m i : ℝ) * x ^ ((ρ i).re - 1)) := by
          rw [rpow_sub_one hx₀.ne']
          field_simp
    _ ≤ 8 * C * (x * min 1 D) * exp (-(c / 4) * log x / ℒ) := by
      calc
        _ ≤ 4 * x * (2 * C * min 1 D * exp (-(c / 4) * log x / ℒ)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      calc
        _ ≤ 8 * C * (4 * max 1 κ⁻¹ * (x - β.elim 0 (fun b ↦ a * (x ^ b / b)))) *
            (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) := by
          have h := mul_le_mul_of_nonneg_left hdepletion (by positivity : 0 ≤ 8 * C)
          exact mul_le_mul h hdecay (exp_pos _).le
            ((by positivity : 0 ≤ 8 * C * (x * min 1 D)).trans h)
        _ = _ := by ring

end TauCeti
