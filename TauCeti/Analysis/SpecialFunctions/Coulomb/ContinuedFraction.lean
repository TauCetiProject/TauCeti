/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Coulomb.Ladder
import TauCeti.Analysis.SpecialFunctions.Coulomb.LargeAngularMomentum
import TauCeti.Analysis.SpecificLimits.ConsecutiveRatio

/-!
# The continued fraction for `F'_ℓ/F_ℓ`

Put `R_L = (1 + η²/L²)^{1/2}`, `S_L = L/ρ + η/L` and `T_L = S_L + S_{L+1}`. The regular Coulomb
waves `F_ℓ(η, ρ)`, `ℓ = 0, 1, 2, …`, solve the three-term recurrence
`R_{ℓ+1} X_ℓ - T_{ℓ+1} X_{ℓ+1} + R_{ℓ+2} X_{ℓ+2} = 0` (DLMF 33.4.2), and for `ρ ≠ 0` they form a
minimal solution, because `F_{ℓ+1}/F_ℓ → 0`. By Pincherle's theorem and the ladder relation
`F'_ℓ = S_{ℓ+1} F_ℓ - R_{ℓ+1} F_{ℓ+1}` (DLMF 33.4.4), wherever `F_ℓ(η, ρ) ≠ 0`,

`F'_ℓ/F_ℓ = S_{ℓ+1} - R²_{ℓ+1}/(T_{ℓ+1} - R²_{ℓ+2}/(T_{ℓ+2} - ⋯))` (DLMF 33.8.1).

The wave `TauCeti.coulombF` has complex values; it is real for real arguments
(`TauCeti.conj_coulombF`), and the statements here are about its real part.

## Main results

* `TauCeti.isMinimalSolution_coulombF`: for `ρ ≠ 0`, `n ↦ F_{ℓ+n}(η, ρ)` is a minimal solution of
  the recurrence.
* `TauCeti.tendsto_convs_coulombF`: the continued fraction for `F'_ℓ/F_ℓ`, wherever
  `F_ℓ(η, ρ) ≠ 0`.

## References

* *NIST Digital Library of Mathematical Functions*, [§33.8](https://dlmf.nist.gov/33.8),
  equation 33.8.1.
* N. M. Temme, *Special Functions*, Wiley, 1996, §13.3, Example 4, pp. 339–340.

The route, minimality from the decay in `ℓ` and then Pincherle's theorem, is that of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Coulomb/RhoEtaRepresentations.lean`, `coulombF_logDeriv_contFrac`.
-/

public section

open Complex Filter Finset
open scoped Topology

namespace TauCeti

/-! ### Decay in `ℓ` -/

/-- `R_L → 1` as `L → ∞` through the positive integers. -/
private theorem tendsto_sqrt_one_add_sq_div_sq (η : ℝ) :
    Tendsto (fun m : ℕ => √(1 + η ^ 2 / ((m : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => η ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  simpa using (h.const_add 1).sqrt

private theorem ofReal_re_coulombF (ℓ : ℕ) (η ρ : ℝ) :
    ((coulombF ℓ η ρ).re : ℂ) = coulombF ℓ η ρ :=
  conj_eq_iff_re.1 (conj_coulombF ℓ η ρ)

/-- `F_{ℓ+1}/F_ℓ → 0` as `ℓ → ∞`. -/
private theorem tendsto_re_coulombF_succ_div (η ρ : ℝ) :
    Tendsto (fun m : ℕ => (coulombF (m + 1) η ρ).re / (coulombF m η ρ).re) atTop (𝓝 0) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  have hC : Tendsto (fun m : ℕ => coulombC (m + 1) η / coulombC m η) atTop (𝓝 0) := by
    refine ((tendsto_sqrt_one_add_sq_div_sq η).div_atTop (tendsto_atTop_add_const_right _ 3
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))).congr fun m => ?_
    rw [coulombC_succ, mul_div_cancel_right₀ _ (coulombC_ne_zero m η),
      Real.sqrt_sq_add_eq_mul_sqrt (Nat.cast_add_one_ne_zero m), abs_of_pos (by positivity),
      mul_div_mul_left _ _ (Nat.cast_add_one_ne_zero m)]
  have hφ := tendsto_coulombFReduced_atTop η ρ
  have h := (((continuous_ofReal.tendsto 0).comp hC).mul_const (ρ : ℂ)).mul
    ((hφ.comp (tendsto_add_atTop_nat 1)).div hφ one_ne_zero)
  simp only [ofReal_zero, zero_mul] at h
  refine ((continuous_re.tendsto 0).comp h).congr fun m => ?_
  have hm : (ρ : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hρ)
  rw [← ofReal_re (_ / _), ofReal_div, ofReal_re_coulombF, ofReal_re_coulombF]
  simp only [← coulombFComplex_ofReal, coulombFComplex_eq_mul_coulombFReduced, Function.comp_apply,
    Pi.div_apply, ofReal_div]
  rw [pow_succ _ (m + 1), div_mul_eq_mul_div, div_mul_div_comm, ← mul_div_mul_right _ _ hm]
  ring_nf

/-- `F_ℓ(η, ρ) ≠ 0` for large `ℓ`. -/
private theorem eventually_re_coulombF_ne_zero (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∀ᶠ m : ℕ in atTop, (coulombF m η ρ).re ≠ 0 := by
  filter_upwards [(tendsto_coulombFReduced_atTop η ρ).eventually_ne one_ne_zero] with m hm
  rw [← ofReal_ne_zero, ofReal_re_coulombF, ← coulombFComplex_ofReal,
    coulombFComplex_eq_mul_coulombFReduced]
  exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (coulombC_ne_zero m η))
    (pow_ne_zero _ (ofReal_ne_zero.2 hρ))) hm

/-! ### Minimality -/

private theorem sqrt_one_add_sq_div_sq_pos (η L : ℝ) : 0 < √(1 + η ^ 2 / L ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The regular waves, multiplied by nonzero factors `s n`, solve the recurrence rescaled by
`s`. -/
private theorem isRecurrenceSolution_mul_re_coulombF (ℓ : ℕ) (η ρ : ℝ) {s : ℕ → ℝ}
    (hs : ∀ n, s n ≠ 0) :
    IsRecurrenceSolution
      (fun n => -(√(1 + η ^ 2 / ((ℓ : ℝ) + n) ^ 2) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2) *
        (s (n + 1) / s (n - 1))))
      (fun n => (((ℓ : ℝ) + n) / ρ + η / ((ℓ : ℝ) + n) +
        (((ℓ : ℝ) + n + 1) / ρ + η / ((ℓ : ℝ) + n + 1))) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2) *
          (s (n + 1) / s n))
      (fun n => s n * (coulombF (ℓ + n) η ρ).re) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : √(1 + η ^ 2 / (((ℓ + m : ℕ) : ℝ) + 1) ^ 2) * (coulombF (ℓ + m) η ρ).re -
      ((((ℓ + m : ℕ) : ℝ) + 1) / ρ + η / (((ℓ + m : ℕ) : ℝ) + 1) +
        ((((ℓ + m : ℕ) : ℝ) + 2) / ρ + η / (((ℓ + m : ℕ) : ℝ) + 2))) *
          (coulombF (ℓ + (m + 1)) η ρ).re +
      √(1 + η ^ 2 / (((ℓ + m : ℕ) : ℝ) + 2) ^ 2) * (coulombF (ℓ + (m + 1 + 1)) η ρ).re = 0 := by
    have h := congrArg re (coulomb_recurrence (X := coulombF) (by simp) (ℓ + m) η ρ)
    simp only [add_re, sub_re, re_ofReal_mul, zero_re] at h
    rw [← add_assoc (_ + _)]
    exact h
  have hR := (sqrt_one_add_sq_div_sq_pos η (((ℓ + m : ℕ) : ℝ) + 2)).ne'
  have e₁ : (ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) = ((ℓ + m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e₂ : ((ℓ + m : ℕ) : ℝ) + 1 + 1 = ((ℓ + m : ℕ) : ℝ) + 2 := by ring
  simp only [add_tsub_cancel_right, e₁, e₂]
  have h₀ := hs m
  have h₁ := hs (m + 1)
  generalize √(1 + η ^ 2 / (((ℓ + m : ℕ) : ℝ) + 1) ^ 2) = r₁ at *
  generalize √(1 + η ^ 2 / (((ℓ + m : ℕ) : ℝ) + 2) ^ 2) = r₂ at *
  generalize (_ / ρ + _ + (_ / ρ + _) : ℝ) = t at h ⊢
  field_simp
  linear_combination s (m + 1 + 1) * h

/-- The regular waves, multiplied by nonzero factors `s n`, form a minimal solution of the
recurrence rescaled by `s`. -/
private theorem isMinimalSolution_mul_re_coulombF (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    {s : ℕ → ℝ} (hs : ∀ n, s n ≠ 0) :
    IsMinimalSolution
      (fun n => -(√(1 + η ^ 2 / ((ℓ : ℝ) + n) ^ 2) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2) *
        (s (n + 1) / s (n - 1))))
      (fun n => (((ℓ : ℝ) + n) / ρ + η / ((ℓ : ℝ) + n) +
        (((ℓ : ℝ) + n + 1) / ρ + η / ((ℓ : ℝ) + n + 1))) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2) *
          (s (n + 1) / s n))
      (fun n => s n * (coulombF (ℓ + n) η ρ).re) := by
  have hR (L : ℝ) := (sqrt_one_add_sq_div_sq_pos η L).ne'
  refine (isRecurrenceSolution_mul_re_coulombF ℓ η ρ hs).isMinimalSolution_of_tendsto_div
    (fun n _ => neg_ne_zero.2
      (mul_ne_zero (div_ne_zero (hR _) (hR _)) (div_ne_zero (hs _) (hs _)))) ?_ ?_
  · exact ((tendsto_add_atTop_nat ℓ).eventually (eventually_re_coulombF_ne_zero η hρ)).mono
      fun n hn => mul_ne_zero (hs n) (by rwa [add_comm])
  · have h2 := (tendsto_re_coulombF_succ_div η ρ).apply_add_div_apply
      (eventually_re_coulombF_ne_zero η hρ) 2
    have hq := ((tendsto_sqrt_one_add_sq_div_sq η).comp (tendsto_add_atTop_nat 1)).div
      (tendsto_sqrt_one_add_sq_div_sq η) one_ne_zero
    have h := ((hq.mul h2).neg).comp (tendsto_add_atTop_nat ℓ)
    simp only [zero_pow two_ne_zero, mul_zero, neg_zero] at h
    refine h.congr fun n => ?_
    have e₁ : ((n + ℓ : ℕ) : ℝ) + 1 = (ℓ : ℝ) + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have e₂ : ((n + ℓ + 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) + ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [Function.comp_apply, Pi.div_apply, add_tsub_cancel_right, e₁, e₂]
    rw [show n + ℓ + 2 = ℓ + (n + 2) by omega, add_comm n ℓ]
    have h₁ := hR ((ℓ : ℝ) + ((n + 1 : ℕ) : ℝ))
    have h₂ := hR ((ℓ : ℝ) + ((n + 1 : ℕ) : ℝ) + 1)
    generalize √(1 + η ^ 2 / ((ℓ : ℝ) + ((n + 1 : ℕ) : ℝ)) ^ 2) = r₁ at *
    generalize √(1 + η ^ 2 / ((ℓ : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 2) = r₂ at *
    have h₃ := hs n
    have h₄ := hs (n + 2)
    field_simp

/-- **The regular Coulomb waves are a minimal solution** of the recurrence in `ℓ`
(DLMF 33.4.2) for `ρ ≠ 0`. With `R_L = (1 + η²/L²)^{1/2}` and `S_L = L/ρ + η/L`, the recurrence is
`X_{L+1} = (S_L + S_{L+1})/R_{L+1} X_L - R_L/R_{L+1} X_{L-1}`, and the solution is
`n ↦ F_{ℓ+n}(η, ρ)`. -/
theorem isMinimalSolution_coulombF (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsMinimalSolution
      (fun n => -(√(1 + η ^ 2 / ((ℓ : ℝ) + n) ^ 2) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2)))
      (fun n => (((ℓ : ℝ) + n) / ρ + η / ((ℓ : ℝ) + n) +
        (((ℓ : ℝ) + n + 1) / ρ + η / ((ℓ : ℝ) + n + 1))) / √(1 + η ^ 2 / ((ℓ : ℝ) + n + 1) ^ 2))
      (fun n => (coulombF (ℓ + n) η ρ).re) := by
  simpa using isMinimalSolution_mul_re_coulombF ℓ η hρ (s := fun _ => 1) fun _ => one_ne_zero

/-! ### The continued fraction -/

/-- The continuants of a continued fraction with head `h` and those with head `0`. -/
private theorem contsAux_mk_contFrac {K : Type*} [Field K] (h : K) (a b : ℕ → K) (n : ℕ) :
    (GenContFract.mk h (contFrac a b).s).contsAux n =
      ⟨((contFrac a b).contsAux n).a + ((contFrac a b).contsAux n).b * h,
        ((contFrac a b).contsAux n).b⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [GenContFract.contsAux_recurrence (g := .mk h (contFrac a b).s) (contFrac_s_get? a b n)
        h₀ h₁, GenContFract.contsAux_recurrence (contFrac_s_get? a b n) rfl rfl]
    simp only [GenContFract.Pair.mk.injEq, and_true]
    ring

/-- A head `h` is added to the convergents whose denominator does not vanish. -/
private theorem convs_mk_contFrac {K : Type*} [Field K] (h : K) (a b : ℕ → K) {n : ℕ}
    (hn : (contFrac a b).dens n ≠ 0) :
    (GenContFract.mk h (contFrac a b).s).convs n = h + (contFrac a b).convs n := by
  rw [contFrac_dens_eq] at hn
  rw [contFrac_convs_eq, GenContFract.conv_eq_conts_a_div_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux, contsAux_mk_contFrac, add_div,
    mul_div_cancel_left₀ _ hn, add_comm]

/-- **The continued fraction for `F'_ℓ/F_ℓ`** (DLMF 33.8.1), wherever `F_ℓ(η, ρ) ≠ 0`:
`F'_ℓ/F_ℓ = S_{ℓ+1} - R²_{ℓ+1}/(T_{ℓ+1} - R²_{ℓ+2}/(T_{ℓ+2} - ⋯))`, as the limit of the convergents
of the generalized continued fraction with head `S_{ℓ+1}`, partial numerators `-R²_{ℓ+n+1}` and
partial denominators `T_{ℓ+n+1} = S_{ℓ+n+1} + S_{ℓ+n+2}`. -/
theorem tendsto_convs_coulombF (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hF : coulombF ℓ η ρ ≠ 0) :
    let R : ℝ → ℝ := fun L => √(1 + η ^ 2 / L ^ 2)
    let S : ℝ → ℝ := fun L => L / ρ + η / L
    let g : GenContFract ℝ := ⟨S ((ℓ : ℝ) + 1), Stream'.Seq.ofStream fun n : ℕ =>
      ⟨-R ((ℓ : ℝ) + n + 1) ^ 2, S ((ℓ : ℝ) + n + 1) + S ((ℓ : ℝ) + n + 2)⟩⟩
    Tendsto g.convs atTop
      (𝓝 (deriv (fun x => (coulombF ℓ η x).re) ρ / (coulombF ℓ η ρ).re)) := by
  intro R S g
  have hρ : ρ ≠ 0 := by
    rintro rfl
    simp at hF
  have hF' : (coulombF ℓ η ρ).re ≠ 0 := by rwa [← ofReal_ne_zero, ofReal_re_coulombF]
  have hR (L : ℝ) : R L ≠ 0 := (sqrt_one_add_sq_div_sq_pos η L).ne'
  -- rescaling by `s n = R_{ℓ+1} ⋯ R_{ℓ+n}` clears the denominators of the recurrence
  let s : ℕ → ℝ := fun n => ∏ j ∈ range n, R (ℓ + j + 1)
  have hs (n : ℕ) : s n ≠ 0 := prod_ne_zero_iff.2 fun _ _ => hR _
  have hsucc (n : ℕ) : s (n + 1) = s n * R (ℓ + n + 1) := prod_range_succ _ _
  have hmin : IsMinimalSolution
      (fun n => -(R (ℓ + n) / R (ℓ + n + 1) * (s (n + 1) / s (n - 1))))
      (fun n => (S (ℓ + n) + S (ℓ + n + 1)) / R (ℓ + n + 1) * (s (n + 1) / s n))
      (fun n => s n * (coulombF (ℓ + n) η ρ).re) := isMinimalSolution_mul_re_coulombF ℓ η hρ hs
  have hlim := tendsto_convs_of_isMinimalSolution hmin (mul_ne_zero (hs 0) hF')
  let a : ℕ → ℝ := fun n => -R (ℓ + n) ^ 2
  let b : ℕ → ℝ := fun n => S (ℓ + n) + S (ℓ + n + 1)
  rw [contFrac_congr (a' := a) (b' := b) (fun n hn => ?_) (fun n _ => ?_)] at hlim
  · have hg : g = .mk (S (ℓ + 1)) (contFrac a b).s := by
      have e₁ (n : ℕ) : (ℓ : ℝ) + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by push_cast; ring
      have e₂ (n : ℕ) : (ℓ : ℝ) + n + 1 + 1 = ℓ + n + 2 := by ring
      simp only [g, contFrac_def, a, b, e₁, e₂]
    have hd : deriv (fun x => (coulombF ℓ η x).re) ρ =
        S (ℓ + 1) * (coulombF ℓ η ρ).re - R (ℓ + 1) * (coulombF (ℓ + 1) η ρ).re := by
      have h := reCLM.hasFDerivAt.comp_hasDerivAt ρ
        (hasDerivAt_coulomb_ladder (X := coulombF) (by simp) ℓ η hρ).2
      simpa only [reCLM_apply, sub_re, re_ofReal_mul, Function.comp_def] using h.deriv
    rw [hg]
    refine ((hlim.2.const_add (S (ℓ + 1))).congr' ?_).trans_eq ?_
    · filter_upwards [hlim.1] with n hn using (convs_mk_contFrac _ _ _ hn).symm
    · rw [hd, sub_div, mul_div_cancel_right₀ _ hF', ← sub_eq_add_neg]
      simp [s]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e : (ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) = ℓ + m + 1 := by push_cast; ring
    have h₀ := hs m
    have h₁ := hR (ℓ + m + 1)
    have h₂ := hR (ℓ + m + 1 + 1)
    simp only [a, add_tsub_cancel_right, hsucc, e]
    field_simp
  · have h₀ := hs n
    have h₁ := hR (ℓ + n + 1)
    simp only [b, hsucc]
    field_simp

end TauCeti
