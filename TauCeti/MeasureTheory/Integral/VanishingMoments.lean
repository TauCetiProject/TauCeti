/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vanishing moments of combinations of translates

Let `φ` be a function on the real line whose moments of order at most `q` exist. A finite
combination `∑ᵢ c i • φ (x - b i)` of its translates has a zero `q`-th moment if the discrete
moments `∑ᵢ c i * b i ^ l` of its weights vanish for `l ≤ q`, whatever the values of the moments of
`φ` are: the `q`-th moment of a translate `φ (· - b)` is a polynomial of degree at most `q` in `b`.
The same holds for the dilates `∑ᵢ c i • φ (a x - b i)`.
Finite differences of `φ` and wavelets given by a finite mask are combinations of this kind.

## Main results

* `MeasureTheory.Integrable.pow_smul_of_le`: if the `q`-th moment of `φ` exists and `φ` is
  integrable near `0`, then the moments of `φ` of order `l ≤ q` exist.
* `TauCeti.integral_pow_smul_sum_smul_comp_mul_sub_eq_zero`: the `q`-th moment of
  `∑ᵢ c i • φ (a x - b i)` is zero if `x ^ l • φ x` is integrable and `∑ᵢ c i * b i ^ l = 0` for all
  `l ≤ q`.
-/

public section

open MeasureTheory Metric
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Existence of lower moments.** If `x ^ q • φ x` is integrable and `φ` is integrable near `0`,
then `x ^ l • φ x` is integrable for every `l ≤ q`.

Integrability near `0` cannot be omitted: if `φ x = x⁻¹` on `[-1, 1]` and `φ x = 0` elsewhere, then
`x * φ x` is integrable for Lebesgue measure and `φ` is not. -/
theorem _root_.MeasureTheory.Integrable.pow_smul_of_le {μ : Measure ℝ} {φ : ℝ → E} {q l : ℕ}
    (hφ : Integrable (fun x : ℝ ↦ x ^ q • φ x) μ) (h0 : IntegrableAtFilter φ (𝓝 0) μ)
    (hl : l ≤ q) : Integrable (fun x : ℝ ↦ x ^ l • φ x) μ := by
  obtain ⟨s, hs, hφs⟩ := h0
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : ℝ) ε)]
  refine IntegrableOn.union ?_ ?_
  · -- near `0`, the factor `x ^ l` is bounded
    refine (hφs.mono_set hεs).bdd_smul (ε ^ l) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg x) (mem_ball_zero_iff.1 hx).le l
  · -- away from `0`, `x ^ l = (x ^ (q - l))⁻¹ * x ^ q` with a bounded first factor
    have h : IntegrableOn (fun x : ℝ ↦ (x ^ (q - l))⁻¹ • x ^ q • φ x) (ball 0 ε)ᶜ μ := by
      refine hφ.integrableOn.bdd_smul (ε ^ (q - l))⁻¹ (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      rw [norm_inv, norm_pow]
      have hx' : ε ≤ ‖x‖ := by simpa using hx
      gcongr
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_ball.compl
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (mem_ball_self hε)
    simp only [smul_smul]
    rw [← pow_sub_mul_pow x hl, inv_mul_cancel_left₀ (pow_ne_zero _ hx0)]

/-- `x ^ q • v` has integral zero over the real line, by the scaling `x ↦ 2 x`; it is not integrable
unless `v = 0`. -/
private theorem integral_pow_smul_const (q : ℕ) (v : E) : ∫ x : ℝ, x ^ q • v = 0 := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ ↦ x ^ q • v) 2
  simp only [mul_pow, mul_smul, integral_smul] at h
  rw [← sub_eq_zero, ← sub_smul] at h
  refine (smul_eq_zero.1 h).resolve_left (ne_of_gt ?_)
  have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
  rw [abs_of_pos (by norm_num)]
  linarith [show (2 : ℝ)⁻¹ < 1 by norm_num]

/-- The binomial expansion of `(y + b) ^ q • φ y` in the products `y ^ l • φ y`. -/
private theorem add_pow_smul_eq_sum (φ : ℝ → E) (b y : ℝ) (q : ℕ) :
    (y + b) ^ q • φ y = ∑ l ∈ Finset.range (q + 1), (b ^ (q - l) * q.choose l) • y ^ l • φ y := by
  rw [add_pow, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]; ring_nf

/-- **Vanishing moments of a combination of dilated translates.** Let `x ^ l • φ x` be integrable
for all `l ≤ q`, and let the weights `c i` at the points `b i` satisfy `∑ᵢ c i * b i ^ l = 0` for
all `l ≤ q`. Then the `q`-th moment of `x ↦ ∑ᵢ c i • φ (a x - b i)` is zero.

Integrability cannot be omitted: for `q = 0` and `φ` the indicator of `[0, ∞)`, the combination
`φ x - φ (x - 1)` is the indicator of `[0, 1)`. For `a = 0` the combination is constant, and the
statement holds only by the convention that the integral of a non-integrable function is `0`. -/
theorem integral_pow_smul_sum_smul_comp_mul_sub_eq_zero {ι : Type*} {s : Finset ι} {c b : ι → ℝ}
    {φ : ℝ → E} {q : ℕ} (hφ : ∀ l ≤ q, Integrable fun x : ℝ ↦ x ^ l • φ x)
    (hc : ∀ l ≤ q, ∑ i ∈ s, c i * b i ^ l = 0) (a : ℝ) :
    ∫ x : ℝ, x ^ q • ∑ i ∈ s, c i • φ (a * x - b i) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul]
    exact integral_pow_smul_const q _
  have hint (i : ι) (l : ℕ) (hl : l ∈ Finset.range (q + 1)) :
      Integrable fun y : ℝ ↦ (b i ^ (q - l) * q.choose l) • y ^ l • φ y :=
    (hφ l (Finset.mem_range_succ_iff.1 hl)).smul _
  have hshift (i : ι) : Integrable fun y : ℝ ↦ y ^ q • φ (y - b i) := by
    have h : Integrable fun y : ℝ ↦ (y + b i) ^ q • φ y := by
      simp only [add_pow_smul_eq_sum]
      exact integrable_finsetSum _ (hint i)
    simpa using h.comp_sub_right (b i)
  have hmom (i : ι) : ∫ y : ℝ, y ^ q • φ (y - b i) =
      ∑ l ∈ Finset.range (q + 1), (b i ^ (q - l) * q.choose l) • ∫ y : ℝ, y ^ l • φ y := by
    rw [← integral_add_right_eq_self (fun y : ℝ ↦ y ^ q • φ (y - b i)) (b i)]
    simp only [add_sub_cancel_right, add_pow_smul_eq_sum]
    rw [integral_finsetSum _ (hint i)]
    simp only [integral_smul]
  -- the moment for `a = 1`
  have h1 : ∫ y : ℝ, y ^ q • ∑ i ∈ s, c i • φ (y - b i) = 0 := by
    simp only [Finset.smul_sum, smul_comm (_ ^ q : ℝ) (c _)]
    rw [integral_finsetSum _ fun i _ ↦ (hshift i).fun_smul (c i)]
    simp only [integral_smul, hmom]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_smul, ← Finset.sum_mul, hc _ (Nat.sub_le q l), zero_mul, zero_smul]
  have h2 := Measure.integral_comp_mul_left (fun y : ℝ ↦ y ^ q • ∑ i ∈ s, c i • φ (y - b i)) a
  simp only [h1, smul_zero, mul_pow, mul_smul, integral_smul] at h2
  exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero q ha)

end TauCeti
