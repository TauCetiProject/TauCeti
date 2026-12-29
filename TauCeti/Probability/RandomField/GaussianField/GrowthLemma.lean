/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomField.GaussianField.SudakovMinoration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.GaussianField.BorellTIS

/-!
# Talagrand's growth lemma for Gaussian fields

Let `f : T → Ω → ℝ` be a Gaussian field with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}`. If the field has mean zero at `t₁, …, t_N`, these centres
are pairwise at canonical distance at least `a` and each `H i` is a finite nonempty set
within `a / 624` of `t i`, then the expected maximum
of `f` over the union of the `H i` exceeds the least expected maximum over a single `H i` by at
least `a √(log N) / 312`. This growth of the expected maxima, applied at successive scales, is
the key step in Fernique's characterisation of sample-bounded stationary Gaussian fields.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'_sub_sub_integral`: for any
  Gaussian field and a finite nonempty `F` within canonical distance `r` of `t₀`, the maximal
  increment `max_{s ∈ F} (f s − f t₀)` minus its mean is sub-Gaussian with variance proxy `r²`.
* `ProbabilityTheory.IsGaussianProcess.integral_sup'_add_inf'_sub_le_integral_sup'_biUnion`: for
  any Gaussian field and clusters `H i` within `r` of `t i`, `i` in a type of cardinality `N`,
  `E max_i f (t i) + min_i E max_{s ∈ H i} (f s − f (t i)) − r √(2 log (2 N))` is at most the
  expected maximum over the union of the `H i`.
* `ProbabilityTheory.IsGaussianProcess.integral_sup'_biUnion_ge`: the growth lemma with the
  explicit constants `1 / 312` and `624`, for clusters indexed by any finite nonempty type.
* `TauCeti.integral_sup'_biUnion_ge`: the version for a centred field with unspecified
  absolute constants and clusters indexed by `Fin M`.

Only the centres `t i` need mean zero. Dropping even this assumption can fail. If `f (t i) = i a` is
deterministic and each `H i` consists of many independent points `f s = i a + (a / 624) ξ_s`,
whose number is chosen so that all the expected maxima over the `H i` are close to a common large
value `K`, then the expected maximum over the union is also close to `K`.

## Implementation notes

We adapt Talagrand’s proof of Proposition 2.10.8 with explicit constants.

Write `Z i = max_{s ∈ H i} (f s − f (t i))`. This is the maximum over `H i` of the Gaussian field
`s ↦ f s − f (t i)`, whose variances are at most `r²`, so the finite Borell–TIS inequality
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sup'_sub_integral` makes each
`Z i − E Z i` sub-Gaussian with proxy `r²`. Pathwise,
`max_{⋃ H i} f ≥ max_i f (t i) + min_i E Z i − max_i |Z i − E Z i|`, and the maximal inequality
`TauCeti.integral_sup'_abs_le_of_hasSubgaussianMGF` bounds `E max_i |Z i − E Z i|` by
`r √(2 log (2 N))`. Since `E f (t i) = 0`, we have `E Z i = E max_{H i} f`. Sudakov's minoration
`ProbabilityTheory.IsGaussianProcess.sudakov_minoration` bounds `E max_i f (t i)` below by
`a √(log N) / 156`, and with `r = a / 624` the loss is at most `a √(log N) / 312` for `N ≥ 2`.

## References

* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*,
  [author’s manuscript](https://michel.talagrand.net/ULB.pdf),
  8 June 2021, Proposition 2.10.8, equations (2.119) and (2.120).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- For a Gaussian field and a finite nonempty `F ⊆ T` within canonical distance `r` of a point
`t₀`, the maximum of the increments `max_{s ∈ F} (f s − f t₀)` minus its mean is sub-Gaussian
with variance proxy `r²`. No centring is needed. -/
theorem hasSubgaussianMGF_sup'_sub_sub_integral (hf : IsGaussianProcess f P) {F : Finset T}
    (hF : F.Nonempty) {t₀ : T} {r : ℝ} (hr : ∀ s ∈ F, canonicalDist f P s t₀ ≤ r) :
    HasSubgaussianMGF (fun ω ↦ F.sup' hF (fun s ↦ f s ω - f t₀ ω) -
      ∫ ω', F.sup' hF (fun s ↦ f s ω' - f t₀ ω') ∂P) (r ^ 2).toNNReal P := by
  have := hf.isProbabilityMeasure
  refine ((hf.sub_comp (fun s ↦ s) fun _ ↦ t₀).hasSubgaussianMGF_sup'_sub_integral hF).mono
    (Real.toNNReal_le_toNNReal (sup'_le _ _ fun s hs ↦ ?_))
  -- `Var (f s − f t₀) ≤ d(s, t₀)² ≤ r²`.
  have hd := hf.isSecondOrderField.canonicalDist_sq_eq_variance_add s t₀
  rw [Pi.sub_def] at hd
  nlinarith [sq_nonneg (P[f s] - P[f t₀]), canonicalDist_nonneg f P s t₀, hr s hs]

/-- **The comparison step of the growth lemma**, for any Gaussian field. Let `H i`, for `i` in a
finite nonempty type `ι` of cardinality `N`, be finite nonempty sets within canonical distance `r`
of points `t i`, and let `Z i = max_{s ∈ H i} (f s − f (t i))`. Then
`E max_i f (t i) + min_i E Z i − r √(2 log (2 N)) ≤ E max_{⋃ H i} f`. -/
theorem integral_sup'_add_inf'_sub_le_integral_sup'_biUnion {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq T] (hf : IsGaussianProcess f P) {r : ℝ} {t : ι → T}
    {H : ι → Finset T} (hH : ∀ i, (H i).Nonempty)
    (hr : ∀ i, ∀ s ∈ H i, canonicalDist f P s (t i) ≤ r) :
    ∫ ω, univ.sup' univ_nonempty (fun i ↦ f (t i) ω) ∂P +
        univ.inf' univ_nonempty (fun i ↦ ∫ ω, (H i).sup' (hH i) (fun s ↦ f s ω - f (t i) ω) ∂P) -
        r * √(2 * Real.log (2 * Fintype.card ι)) ≤
      ∫ ω, (univ.biUnion H).sup' (univ_nonempty.biUnion fun i _ ↦ hH i) (fun s ↦ f s ω) ∂P := by
  have := hf.isProbabilityMeasure
  have hint (s : T) : Integrable (f s) P := (hf.hasGaussianLaw_eval s).integrable
  set Z : ι → Ω → ℝ := fun i ω ↦ (H i).sup' (hH i) fun s ↦ f s ω - f (t i) ω
  set W : ι → Ω → ℝ := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂P
  set m := univ.inf' univ_nonempty fun i ↦ ∫ ω, Z i ω ∂P
  set D : Ω → ℝ := fun ω ↦ univ.sup' univ_nonempty fun i ↦ |W i ω|
  set G : Ω → ℝ := fun ω ↦ univ.sup' univ_nonempty fun i ↦ f (t i) ω
  have hZ (i : ι) : Integrable (Z i) P :=
    integrable_finset_sup' (hH i) fun s _ ↦ (hint s).sub (hint _)
  -- Pathwise, the maximum over the union is at least `G + m − D`.
  have hpath (ω : Ω) : G ω + m - D ω ≤
      (univ.biUnion H).sup' (univ_nonempty.biUnion fun i _ ↦ hH i) (fun s ↦ f s ω) := by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i ↦ f (t i) ω
    obtain ⟨s, hs, hs'⟩ := exists_mem_eq_sup' (hH i) fun s ↦ f s ω - f (t i) ω
    have h1 : m ≤ ∫ ω', Z i ω' ∂P := inf'_le _ (mem_univ i)
    have h2 : |W i ω| ≤ D ω := le_sup' (fun i ↦ |W i ω|) (mem_univ i)
    have h3 := le_sup' (fun s ↦ f s ω) (mem_biUnion.2 ⟨i, mem_univ i, hs⟩)
    have h4 := neg_abs_le (W i ω)
    simp only [W, Z, hs'] at h2 h4
    simp only [G, hi]
    linarith
  have hG : Integrable G P := integrable_finset_sup' _ fun i _ ↦ hint _
  have hD : Integrable D P :=
    integrable_finset_sup' _ fun i _ ↦ ((hZ i).sub (integrable_const _)).abs
  have hGm : Integrable (fun ω ↦ G ω + m) P := hG.add (integrable_const m)
  have hmono := integral_mono (f := fun ω ↦ G ω + m - D ω) (hGm.sub hD)
    (integrable_finset_sup' _ fun s _ ↦ hint s) hpath
  rw [integral_sub hGm hD, integral_add hG (integrable_const m), integral_const, probReal_univ,
    one_smul] at hmono
  -- The maximal inequality bounds `E D` by `r √(2 log (2 N))`.
  have hED := integral_sup'_abs_le_of_hasSubgaussianMGF (μ := P) univ_nonempty fun i _ ↦
    hf.hasSubgaussianMGF_sup'_sub_sub_integral (hH i) (hr i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀, hs₀⟩ := hH i₀
  have hr0 : 0 ≤ r := (canonicalDist_nonneg f P s₀ (t i₀)).trans (hr i₀ s₀ hs₀)
  rw [card_univ, Real.coe_toNNReal _ (sq_nonneg _), mul_comm 2 (r ^ 2), mul_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0] at hED
  linarith

/-- **Talagrand's growth lemma** for a Gaussian field with mean zero at the centres `t i`,
indexed by a finite nonempty type `ι` of cardinality `N`. Assume the centres are pairwise at
canonical distance at least `a`, and let each
`H i` be a finite nonempty set of points within canonical distance `a / 624` of `t i`. Then
`a √(log N) / 312 + min_i E max_{H i} f ≤ E max_{⋃ H i} f`. -/
theorem integral_sup'_biUnion_ge {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq T]
    (hf : IsGaussianProcess f P) {t : ι → T} (h0 : ∀ i, P[f (t i)] = 0) {a : ℝ}
    {H : ι → Finset T} (hH : ∀ i, (H i).Nonempty)
    (hsep : ∀ i j, i ≠ j → a ≤ canonicalDist f P (t i) (t j))
    (hrad : ∀ i, ∀ s ∈ H i, canonicalDist f P s (t i) ≤ a / 624) :
    a * √(Real.log (Fintype.card ι)) / 312 +
        univ.inf' univ_nonempty (fun i ↦ ∫ ω, (H i).sup' (hH i) (fun s ↦ f s ω) ∂P) ≤
      ∫ ω, (univ.biUnion H).sup' (univ_nonempty.biUnion fun i _ ↦ hH i) (fun s ↦ f s ω) ∂P := by
  have := hf.isProbabilityMeasure
  have hint (s : T) : Integrable (f s) P := (hf.hasGaussianLaw_eval s).integrable
  set N := Fintype.card ι
  rcases Nat.lt_or_ge N 2 with hN | hN
  · -- For a single cluster the logarithm vanishes and monotonicity of the maximum suffices.
    have hN1 : N = 1 := by have := Fintype.card_pos (α := ι); omega
    rw [hN1, Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero, zero_div, zero_add]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine (inf'_le _ (mem_univ i₀)).trans <| integral_mono
      (integrable_finset_sup' _ fun s _ ↦ hint s) (integrable_finset_sup' _ fun s _ ↦ hint s)
      fun ω ↦ sup'_mono _ (subset_biUnion_of_mem H (mem_univ i₀)) _
  -- By centring, the mean maximal increment over `H i` is the mean maximum over `H i`.
  have hZ (i : ι) : ∫ ω, (H i).sup' (hH i) (fun s ↦ f s ω - f (t i) ω) ∂P =
      ∫ ω, (H i).sup' (hH i) (fun s ↦ f s ω) ∂P := by
    simp_rw [sub_eq_add_neg, ← sup'_add]
    rw [integral_add (g := fun ω ↦ -f (t i) ω) (integrable_finset_sup' _ fun s _ ↦ hint s)
      (hint _).neg, integral_neg, h0, neg_zero, add_zero]
  have hcmp := hf.integral_sup'_add_inf'_sub_le_integral_sup'_biUnion hH hrad
  simp only [hZ] at hcmp
  -- Sudakov's minoration for the `a`-separated points `t i`.
  have hS := (hf.comp_right t).sudakov_minoration h0 (F := univ) univ_nonempty
    (ε := a) fun i _ j _ hij ↦ by rw [Function.comp_def, canonicalDist_comp]; exact hsep i j hij
  simp only [Function.comp_apply, card_univ] at hS
  -- `(a / 624) √(2 log (2 N)) ≤ a √(log N) / 312`, using `log (2 N) ≤ 2 log N`.
  have hlog : Real.log (2 * N) ≤ 2 * Real.log N := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_le_log two_pos h2]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀, hs₀⟩ := hH i₀
  have ha : 0 ≤ a := by
    linarith [(canonicalDist_nonneg f P s₀ (t i₀)).trans (hrad i₀ s₀ hs₀)]
  have hDle : a / 624 * √(2 * Real.log (2 * N)) ≤ a * √(Real.log N) / 312 := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog zero_le_two)
    rw [show (2 : ℝ) * (2 * Real.log N) = 2 ^ 2 * Real.log N by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two] at this
    nlinarith
  linarith

end ProbabilityTheory.IsGaussianProcess

namespace TauCeti

open ProbabilityTheory

/-- **Talagrand's growth lemma**: there are absolute constants `c, C > 0` such that for every
centred Gaussian field `f`, every `a`, points `t 0, …, t (M - 1)` pairwise at canonical distance
at least `a` and finite nonempty sets `H i` within canonical distance `a / C` of `t i`,
`c a √(log M) + min_i E max_{H i} f ≤ E max_{⋃ H i} f`. One may take `c = 1 / 312` and
`C = 624` (`ProbabilityTheory.IsGaussianProcess.integral_sup'_biUnion_ge`). -/
theorem integral_sup'_biUnion_ge :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Ω T : Type*) [MeasurableSpace Ω] [DecidableEq T]
      (P : Measure Ω) (f : T → Ω → ℝ), IsGaussianProcess f P → (∀ t, P[f t] = 0) →
      ∀ (a : ℝ) (M : ℕ) (hM : 0 < M) (t : Fin M → T) (H : Fin M → Finset T)
      (hH : ∀ i, (H i).Nonempty),
      (∀ i j, i ≠ j → a ≤ canonicalDist f P (t i) (t j)) →
      (∀ i, ∀ s ∈ H i, canonicalDist f P s (t i) ≤ a / C) →
      c * a * Real.sqrt (Real.log M) +
          (Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hM⟩⟩)
            fun i ↦ ∫ ω, (H i).sup' (hH i) (fun s ↦ f s ω) ∂P) ≤
        ∫ ω, (Finset.univ.biUnion H).sup'
          (Finset.univ_nonempty_iff.2 ⟨⟨0, hM⟩⟩ |>.biUnion fun i _ ↦ hH i) (fun s ↦ f s ω) ∂P := by
  refine ⟨1 / 312, 624, by norm_num, by norm_num, ?_⟩
  intro Ω T _ _ P f hf h0 a M hM t H hH hsep hrad
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have h := hf.integral_sup'_biUnion_ge (fun i ↦ h0 (t i)) hH hsep hrad
  rw [Fintype.card_fin] at h
  calc 1 / 312 * a * √(Real.log M) + _ = a * √(Real.log M) / 312 + _ := by ring
    _ ≤ _ := h

end TauCeti
