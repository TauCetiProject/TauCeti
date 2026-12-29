/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
public import TauCeti.Analysis.SpecialFunctions.Heun.Function
import TauCeti.Analysis.Asymptotics.DifferenceEquation.MinimalSolution
import TauCeti.Analysis.SpecialFunctions.Heun.CoefficientRatio

/-!
# The continued fraction for the eigenvalues of Heun's equation

The Maclaurin coefficients of the local Heun function `Hl(a, q; α, β, γ, δ; ·)` solve the three-term
recurrence `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁` for `j ≥ 1`, with `Pⱼ = heunP α β j`,
`Qⱼ = heunQ a α β γ δ j` and `Rⱼ = heunR a γ j`. For `1 < ‖a‖`, `γ ∉ {-1, -2, …}` and
`α, β ∉ {0, -1, -2, …}` no solution terminates, the characteristic roots of the limiting recurrence
are `1/a` and `1`, and the minimal solutions are those with `cⱼ₊₁/cⱼ → 1/a`. The accessory
parameter `q` is an eigenvalue relative to the singular points `0` and `1`
(`TauCeti.IsHeunEigenvalue01`) exactly when the coefficients of `Hl` form a minimal solution. By
Pincherle's theorem, when also `γ ≠ 0`, this says that `q` is the value of a continued fraction
(DLMF 31.4.2):

`q = aγP₁/(Q₁ + q - R₁P₂/(Q₂ + q - R₂P₃/(Q₃ + q - ⋯)))`.

## Main definitions

* `TauCeti.heunContFrac a q α β γ δ`: the continued fraction on the right-hand side.

## Main results

* `TauCeti.isRecurrenceSolution_heunLocalCoeff`: the coefficients of `Hl` solve the recurrence.
* `TauCeti.isMinimalSolution_heun_iff`: a solution `c` of the recurrence is minimal exactly
  when `cⱼ₊₁/cⱼ → 1/a`.
* `TauCeti.exists_isMinimalSolution_heun`: a minimal solution exists, and its ratios tend to `1/a`.
* `TauCeti.isHeunEigenvalue01_iff_isMinimalSolution`: `q` is an eigenvalue exactly when the
  coefficients of `Hl` form a minimal solution.
* `TauCeti.isHeunEigenvalue01_iff_tendsto_convs`: `q` is an eigenvalue exactly when the convergents
  of `heunContFrac a q α β γ δ` tend to `q`.

## References

* *NIST Digital Library of Mathematical Functions*, §31.4, 31.4.2.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.5, p. 40, and Appendix B, (B.22), p. 79.

That an eigenvalue has the ratio limit `1/a` and is the limit of the continued fraction is adapted
from `DLMF/Heun/HeunFunctions.lean` (`heunLocalCoeff_ratio_of_eigenvalue`,
`tendsto_heunContinuedFractionApprox`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter FormalMultilinearSeries Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-! ### The recurrence and its minimal solutions -/

/-- The coefficients of `Hl` solve the recurrence `cⱼ₊₁ = ((Qⱼ + q)/Rⱼ) cⱼ + (-Pⱼ/Rⱼ) cⱼ₋₁` for
`j ≥ 1`. When some `Rⱼ` vanishes, both sides use `x / 0 = 0`. -/
theorem isRecurrenceSolution_heunLocalCoeff : IsRecurrenceSolution
    (fun n => -heunP α β n / heunR a γ n) (fun n => (heunQ a α β γ δ n + q) / heunR a γ n)
    (heunLocalCoeff a q α β γ δ) := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [heunLocalCoeff_add_two, Nat.add_sub_cancel]
  ring

/-- The sequence of coefficients of `Hl` is not zero, since `c₀ = 1`. -/
private theorem heunLocalCoeff_ne_zero : heunLocalCoeff a q α β γ δ ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- For `a ≠ 0`, `γ ∉ {-1, -2, …}` and `α, β ∉ {0, -1, -2, …}` the coefficients `-Pₙ/Rₙ` with
`n ≥ 1` are nonzero. -/
private theorem neg_heunP_div_heunR_ne_zero (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -(n + 1))
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) ⦃n : ℕ⦄ (hn : 1 ≤ n) :
    -heunP α β n / heunR a γ n ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine div_ne_zero (neg_ne_zero.2 ?_) (heunR_ne_zero ha (by exact_mod_cast hγ n))
  simp [hα n, hβ n]

/-- The limit of the coefficients `(Qₙ + q)/Rₙ`, as the sum of the characteristic roots. -/
private theorem tendsto_heunQ_add_div_heunR' (ha : a ≠ 0) :
    Tendsto (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) atTop (𝓝 (a⁻¹ + 1)) :=
  add_comm (1 : ℂ) a⁻¹ ▸ tendsto_heunQ_add_div_heunR ha q α β γ δ

/-- The limit of the coefficients `-Pₙ/Rₙ`, as minus the product of the characteristic roots. -/
private theorem tendsto_neg_heunP_div_heunR :
    Tendsto (fun n => -heunP α β n / heunR a γ n) atTop (𝓝 (-(a⁻¹ * 1))) := by
  simpa only [neg_div, mul_one] using (tendsto_heunP_div_heunR a α β γ).neg

/-- For `1 < ‖a‖` the characteristic root `1/a` has smaller modulus than the root `1`. -/
private theorem norm_inv_lt_norm_one (ha : 1 < ‖a‖) : ‖a⁻¹‖ < ‖(1 : ℂ)‖ := by
  rw [norm_inv, norm_one]
  exact inv_lt_one_of_one_lt₀ ha

/-- **The minimal solutions of Heun's recurrence.** Let `1 < ‖a‖`, `γ ∉ {-1, -2, …}` and
`α, β ∉ {0, -1, -2, …}`. A solution `c` of `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁` (`j ≥ 1`) is
minimal if and only if `cⱼ₊₁/cⱼ → 1/a`. -/
theorem isMinimalSolution_heun_iff (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -(n + 1))
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) {c : ℕ → ℂ}
    (hc : IsRecurrenceSolution (fun n => -heunP α β n / heunR a γ n)
      (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) c) :
    IsMinimalSolution (fun n => -heunP α β n / heunR a γ n)
        (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) c ↔
      Tendsto (fun n => c (n + 1) / c n) atTop (𝓝 a⁻¹) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  rcases eq_or_ne c 0 with rfl | hc0
  · -- the ratios of the zero sequence are `0`, and `1/a ≠ 0`
    simpa [tendsto_const_nhds_iff, eq_comm] using ha0
  exact hc.isMinimalSolution_iff_tendsto_succ_div (neg_heunP_div_heunR_ne_zero ha0 hγ hα hβ)
    (norm_inv_lt_norm_one ha) (tendsto_heunQ_add_div_heunR' ha0) tendsto_neg_heunP_div_heunR hc0

/-- **Existence of a minimal solution of Heun's recurrence.** For `1 < ‖a‖`, `γ ∉ {-1, -2, …}` and
`α, β ∉ {0, -1, -2, …}` the recurrence `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ - Pⱼ cⱼ₋₁` (`j ≥ 1`) has a minimal
solution `c`, with `cⱼ₊₁/cⱼ → 1/a`. It is unique up to a factor by
`TauCeti.IsMinimalSolution.exists_eq_smul`. -/
theorem exists_isMinimalSolution_heun (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -(n + 1))
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) (q δ : ℂ) :
    ∃ c, IsMinimalSolution (fun n => -heunP α β n / heunR a γ n)
        (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) c ∧
      Tendsto (fun n => c (n + 1) / c n) atTop (𝓝 a⁻¹) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  obtain ⟨c, hc⟩ := exists_isMinimalSolution_of_tendsto
    (neg_heunP_div_heunR_ne_zero ha0 hγ hα hβ) (norm_inv_lt_norm_one ha).ne
    (tendsto_heunQ_add_div_heunR' (q := q) (δ := δ) ha0) tendsto_neg_heunP_div_heunR
  exact ⟨c, hc, (isMinimalSolution_heun_iff ha hγ hα hβ hc.isRecurrenceSolution).1 hc⟩

/-! ### Eigenvalues -/

/-- **Eigenvalues by minimal solutions.** Let `1 < ‖a‖`, `γ ∉ {-1, -2, …}` and
`α, β ∉ {0, -1, -2, …}`. Then `q` is an eigenvalue relative to `{0, 1}` if and only if the
sequence `heunLocalCoeff a q α β γ δ` is a minimal solution of its recurrence. -/
theorem isHeunEigenvalue01_iff_isMinimalSolution (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -(n + 1))
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) :
    IsHeunEigenvalue01 a α β γ δ q ↔
      IsMinimalSolution (fun n => -heunP α β n / heunR a γ n)
        (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) (heunLocalCoeff a q α β γ δ) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  have hc := isRecurrenceSolution_heunLocalCoeff (a := a) (q := q) (α := α) (β := β) (γ := γ)
    (δ := δ)
  rw [isMinimalSolution_heun_iff ha hγ hα hβ hc,
    isHeunEigenvalue01_iff_le_radius]
  constructor
  · intro h
    refine (tendsto_heunLocalCoeff_succ_div ha.ne' (hc.frequently_ne_zero
      (neg_heunP_div_heunR_ne_zero ha0 hγ hα hβ) heunLocalCoeff_ne_zero)).resolve_left fun h1 => ?_
    -- with the ratio limit `1` the radius of convergence is `1 < ‖a‖`
    have hrad : (ofScalars ℂ (heunLocalCoeff a q α β γ δ)).radius = 1 := by
      simpa using ofScalars_radius_eq_inv_of_tendsto ℂ _ one_ne_zero
        (by simpa only [norm_div, norm_one, NNReal.coe_one] using h1.norm)
    rw [hrad] at h
    exact ha.not_ge (by exact_mod_cast h)
  · intro h
    have hrad := ofScalars_radius_eq_inv_of_tendsto ℂ _ (inv_ne_zero (nnNorm_ne_zero_iff.2 ha0))
      (by simpa only [norm_div, norm_inv, NNReal.coe_inv, coe_nnNorm] using h.norm)
    rw [hrad, inv_inv]

/-! ### The continued fraction -/

/-- The continued fraction `aγP₁/(Q₁ + q - R₁P₂/(Q₂ + q - R₂P₃/(Q₃ + q - ⋯)))` of DLMF 31.4.2, with
`Pⱼ = heunP α β j`, `Qⱼ = heunQ a α β γ δ j` and `Rⱼ = heunR a γ j`. -/
def heunContFrac (a q α β γ δ : ℂ) : GenContFract ℂ :=
  contFrac (fun n => if n = 1 then a * γ * heunP α β 1 else -(heunR a γ (n - 1) * heunP α β n))
    fun n => heunQ a α β γ δ n + q

/-- The defining formula of `heunContFrac`. -/
theorem heunContFrac_def (a q α β γ δ : ℂ) : heunContFrac a q α β γ δ =
    contFrac (fun n => if n = 1 then a * γ * heunP α β 1 else -(heunR a γ (n - 1) * heunP α β n))
      fun n => heunQ a α β γ δ n + q :=
  (rfl)

/-- The head of `heunContFrac` is `0`. -/
@[simp]
theorem heunContFrac_h : (heunContFrac a q α β γ δ).h = 0 := by
  rw [heunContFrac_def, contFrac_h]

/-- The first partial numerator and denominator of `heunContFrac` are `aγP₁` and `Q₁ + q`. -/
@[simp]
theorem heunContFrac_s_get?_zero : (heunContFrac a q α β γ δ).s.get? 0 =
    some ⟨a * γ * heunP α β 1, heunQ a α β γ δ 1 + q⟩ := by
  simp [heunContFrac_def]

/-- The partial numerator and denominator of `heunContFrac` of index `n + 2` are `-Rₙ₊₁Pₙ₊₂` and
`Qₙ₊₂ + q`. -/
@[simp]
theorem heunContFrac_s_get?_add_one (n : ℕ) : (heunContFrac a q α β γ δ).s.get? (n + 1) =
    some ⟨-(heunR a γ (n + 1) * heunP α β (n + 2)), heunQ a α β γ δ (n + 2) + q⟩ := by
  simp [heunContFrac_def]

/-- The factors that turn a solution of the recurrence for `cⱼ` into one of the recurrence of the
continuants of `heunContFrac`. -/
private noncomputable def heunScale (a γ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then -1 else ∏ j ∈ Finset.range n, heunR a γ j

private theorem heunScale_zero : heunScale a γ 0 = -1 := by simp [heunScale]

private theorem heunScale_one : heunScale a γ 1 = a * γ := by
  simp [heunScale, heunR_def]

private theorem heunScale_add_two (n : ℕ) :
    heunScale a γ (n + 2) = heunScale a γ (n + 1) * heunR a γ (n + 1) := by
  simp [heunScale, Finset.prod_range_succ]

private theorem heunScale_ne_zero (hR : ∀ n, heunR a γ n ≠ 0) (n : ℕ) : heunScale a γ n ≠ 0 := by
  rw [heunScale]
  split_ifs
  exacts [neg_ne_zero.2 one_ne_zero, Finset.prod_ne_zero_iff.2 fun j _ => hR j]

/-- The relation between the partial numerators of `heunContFrac` and the coefficients of `cⱼ₋₁`. -/
private theorem heunScale_mul_partNum (hR : ∀ n, heunR a γ n ≠ 0) ⦃n : ℕ⦄ (hn : 1 ≤ n) :
    (if n = 1 then a * γ * heunP α β 1 else -(heunR a γ (n - 1) * heunP α β n)) *
        heunScale a γ (n - 1) =
      heunScale a γ (n + 1) * (-heunP α β n / heunR a γ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [heunScale_add_two, mul_assoc (heunScale a γ _), mul_div_cancel₀ _ (hR _), Nat.add_sub_cancel]
  rcases n with _ | n
  · simp [heunScale_zero, heunScale_one]
  · rw [ite_eq_right (by omega), heunScale_add_two]
    ring

/-- The relation between the partial denominators of `heunContFrac` and the coefficients of `cⱼ`. -/
private theorem heunScale_mul_partDen (hR : ∀ n, heunR a γ n ≠ 0) ⦃n : ℕ⦄ (hn : 1 ≤ n) :
    (heunQ a α β γ δ n + q) * heunScale a γ n =
      heunScale a γ (n + 1) * ((heunQ a α β γ δ n + q) / heunR a γ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [heunScale_add_two, mul_assoc, mul_div_cancel₀ _ (hR _), mul_comm]

/-- The factors `heunScale` carry the minimal solutions of the recurrence for `cⱼ` to those of the
recurrence of the continuants of `heunContFrac`. -/
private theorem isMinimalSolution_heunScale_mul_iff (hR : ∀ n, heunR a γ n ≠ 0) {c : ℕ → ℂ} :
    IsMinimalSolution
        (fun n => if n = 1 then a * γ * heunP α β 1 else -(heunR a γ (n - 1) * heunP α β n))
        (fun n => heunQ a α β γ δ n + q) (heunScale a γ * c) ↔
      IsMinimalSolution (fun n => -heunP α β n / heunR a γ n)
        (fun n => (heunQ a α β γ δ n + q) / heunR a γ n) c :=
  isMinimalSolution_mul_left_iff (heunScale_ne_zero hR) (heunScale_mul_partNum hR)
    (heunScale_mul_partDen hR)

/-- **The continued-fraction equation for the eigenvalues** (DLMF 31.4.2). Let `1 < ‖a‖` and
`α, β, γ ∉ {0, -1, -2, …}`. Then `q` is an eigenvalue relative to `{0, 1}` if and only if
`q = aγP₁/(Q₁ + q - R₁P₂/(Q₂ + q - R₂P₃/(Q₃ + q - ⋯)))`, in the sense that the convergents of
`heunContFrac a q α β γ δ` tend to `q`. -/
theorem isHeunEigenvalue01_iff_tendsto_convs (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -n)
    (hα : ∀ n : ℕ, α ≠ -n) (hβ : ∀ n : ℕ, β ≠ -n) :
    IsHeunEigenvalue01 a α β γ δ q ↔
      Tendsto (heunContFrac a q α β γ δ).convs atTop (𝓝 q) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  have hγ' (n : ℕ) : γ ≠ -(n + 1) := by exact_mod_cast hγ (n + 1)
  have hR (n : ℕ) : heunR a γ n ≠ 0 := heunR_ne_zero ha0 (hγ n)
  have h0 : (heunScale a γ * heunLocalCoeff a q α β γ δ) 0 = -1 := by simp [heunScale_zero]
  have h1 : (heunScale a γ * heunLocalCoeff a q α β γ δ) 1 = q := by
    rw [Pi.mul_apply, heunScale_one, heunLocalCoeff_one, mul_div_cancel₀ _ (mul_ne_zero ha0 hγ0)]
  have h0' : (heunScale a γ * heunLocalCoeff a q α β γ δ) 0 ≠ 0 := by simp [h0]
  rw [isHeunEigenvalue01_iff_isMinimalSolution ha hγ' hα hβ,
    ← isMinimalSolution_heunScale_mul_iff hR, heunContFrac_def]
  constructor
  · intro h
    simpa [h0, h1, div_neg] using (tendsto_convs_of_isMinimalSolution h h0').2
  · intro h
    -- the denominators are eventually nonzero, since a minimal solution is
    obtain ⟨c, hc, -⟩ := exists_isMinimalSolution_heun ha hγ' hα hβ q δ
    have hcne : ∀ᶠ n in atTop, c n ≠ 0 := hc.isRecurrenceSolution.eventually_ne_zero
      (neg_heunP_div_heunR_ne_zero ha0 hγ' hα hβ) (norm_inv_lt_norm_one ha).ne
      (tendsto_heunQ_add_div_heunR' ha0) tendsto_neg_heunP_div_heunR hc.ne_zero
    refine IsRecurrenceSolution.isMinimalSolution_of_tendsto_convs ?_ h0'
      (((isMinimalSolution_heunScale_mul_iff hR).2 hc).eventually_dens_ne_zero
        (hcne.mono fun n hn => mul_ne_zero (heunScale_ne_zero hR n) hn))
      (by simpa [h0, h1, neg_div_neg_eq] using h)
    exact isRecurrenceSolution_heunLocalCoeff.mul_left_of_rescaling
      (heunScale_mul_partNum hR) (heunScale_mul_partDen hR)

end TauCeti
