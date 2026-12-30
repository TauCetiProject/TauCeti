/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.RandomField.MeanSquareContinuity
public import TauCeti.Probability.RandomField.MetricEntropy
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.FiniteExtrema
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.GaussianField.BorellTIS
import TauCeti.Probability.RandomField.GaussianField.Continuity
import TauCeti.Probability.RandomField.GaussianField.GrowthLemma
import TauCeti.Probability.RandomField.GaussianField.SudakovMinoration
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fernique's theorem for stationary Gaussian fields

Let `f : G → Ω → ℝ` be a centred, second-order stationary Gaussian field on an additive
commutative group `G`, with canonical pseudometric `d(s, t) = (E (f s − f t)²)^{1/2}`. Fernique's
bound says that the entropy integral `∫_0^∞ H(ε)^{1/2} dε` of `d` is at most a universal multiple
of the supremum of the expected maxima `E max_F f` over the finite sets `F ⊆ G`. Dudley's bound
(`TauCeti.dudley_entropy_bound`) goes the other way for every centred Gaussian field, so for
stationary fields the entropy integral controls the expected suprema from both sides. On a
compact group this gives Fernique's theorem: a mean-square continuous field of this kind has a
continuous modification exactly when it has a bounded one, and exactly when its entropy
integral is finite.

## Main results

* `ProbabilityTheory.IsGaussianProcess.entropyIntegral_le_mul_iSup_ofReal_integral_sup'`: the
  explicit bound `∫_0^∞ H(ε)^{1/2} dε ≤ 1557504 · sup_F E max_F f`, the supremum over finite
  nonempty `F ⊆ G`.
* `ProbabilityTheory.IsGaussianProcess.entropyIntegral_lt_top_of_iSup_ofReal_integral_sup'_ne_top`:
  for a second-order stationary Gaussian field, centred or not, bounded expected finite maxima
  give a finite entropy integral.
* `ProbabilityTheory.IsGaussianProcess.fernique_stationary_tfae`: **Fernique's theorem** on a
  compact abelian group, for fields that need not be centred.

## Implementation notes

The bound uses Talagrand's growth lemma
(`ProbabilityTheory.IsGaussianProcess.integral_sup'_biUnion_ge`) instead of the majorizing
measures of the classical proof. Let `ψ(ρ)` be the largest expected maximum over a finite set
within canonical distance `ρ` of `0`. By stationarity the same bound holds around every point,
and every finite set has translates around every point with the same expected maximum. Put
`r n = R qⁿ` with `q = 1 / 1248` and `R` above the diameter, and let `m n` be the largest number
of points of a ball of radius `r n` that are pairwise farther apart than `r (n + 1)`, which is
finite by Sudakov's minoration. Then

* a maximal such set in each ball of a minimal cover gives `N(r (n + 1)) ≤ N(r n) m n`
  (`TauCeti.canonicalCoveringNumber_le_mul`), hence
  `H(r (n + 2))^{1/2} ≤ H(r (n + 1))^{1/2} + (log m (n + 1))^{1/2}`;
* the growth lemma, applied to the translates of a set within `r (n + 1) / 624 = 2 r (n + 2)` of
  `0` around the points of a largest such set, gives
  `r (n + 1) (log m n)^{1/2} / 312 + ψ(2 r (n + 2)) ≤ ψ(2 r n)`.

Summing the second inequality along the even and the odd `n` bounds
`∑ r (n + 1) (log m n)^{1/2}` by `624 sup_F E max_F f`. The entropy integral is at most
`∑ r n H(r (n + 1))^{1/2}`, and the first inequality bounds this sum by twice
`∑ r n (log m n)^{1/2}` (`TauCeti.entropyIntegral_le_two_mul_tsum`).

The qualitative statements do not need centring: subtracting the constant mean `E f 0` of a
second-order stationary field changes neither the canonical distance nor the boundedness of the
expected finite maxima.

## References

* R. J. Adler, J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.5.4, p. 47,
  with Theorem 1.5.3, p. 45.
* X. Fernique, *Régularité des trajectoires des fonctions aléatoires gaussiennes*, École d'Été
  de Probabilités de Saint-Flour IV, Lecture Notes in Mathematics 480, Springer, 1975.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*,
  [author’s manuscript](https://michel.talagrand.net/ULB.pdf), 8 June 2021, Proposition 2.10.8
  (the growth condition).
-/

public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

/-! ### The local expected suprema of a stationary field -/

variable {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [AddCommGroup G] {f : G → Ω → ℝ}

/-- For a second-order stationary Gaussian field, translating a finite set does not change the
expected maximum. -/
private lemma integral_sup'_map_add (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) {F : Finset G} (hF : F.Nonempty) (h : G) :
    ∫ ω, (F.map (addRightEmbedding h)).sup' hF.map (fun t ↦ f t ω) ∂P =
      ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P := by
  simp only [sup'_map, Function.comp_def, addRightEmbedding_apply]
  exact ((isStrictlyStationary_iff_of_isGaussianProcess hf).2 hstat).integral_sup'_add
    hf.aemeasurable hF h

/-- The largest expected maximum `ψ(ρ)` of `f` over a finite nonempty set within canonical
distance `ρ` of `0`. -/
private def ballSup (f : G → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ (F : Finset G) (hF : F.Nonempty) (_ : ∀ s ∈ F, canonicalDist f P s 0 ≤ ρ),
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P)

private lemma ballSup_mono : Monotone (ballSup f P) := fun _ _ h ↦
  iSup₂_mono fun _ _ ↦ iSup_mono' fun hρ ↦ ⟨fun s hs ↦ (hρ s hs).trans h, le_rfl⟩

private lemma ballSup_le (ρ : ℝ) : ballSup f P ρ ≤
    ⨆ (F : Finset G) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) :=
  iSup₂_mono fun _ _ ↦ iSup_const_le

/-- By stationarity, the expected maximum over a finite set within `ρ` of any point is at most
`ψ(ρ)`. -/
private lemma ofReal_integral_sup'_le_ballSup (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) {F : Finset G} (hF : F.Nonempty) {t : G} {ρ : ℝ}
    (hFρ : ∀ s ∈ F, canonicalDist f P s t ≤ ρ) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun s ↦ f s ω) ∂P) ≤ ballSup f P ρ := by
  have := hf.isProbabilityMeasure
  refine le_iSup₂_of_le (F.map (addRightEmbedding (-t))) hF.map (le_iSup_of_le (fun s hs ↦ ?_)
    (congrArg ENNReal.ofReal (hf.integral_sup'_map_add hstat hF (-t))).ge)
  obtain ⟨s', hs', rfl⟩ := mem_map.mp hs
  calc canonicalDist f P (addRightEmbedding (-t) s') 0 =
        canonicalDist f P (s' + -t) (t + -t) := by rw [addRightEmbedding_apply, add_neg_cancel]
    _ = canonicalDist f P s' t := hstat.canonicalDist_add_add s' t (-t)
    _ ≤ ρ := hFρ s' hs'

/-- **One step of the growth argument.** If `C` is a finite nonempty set within canonical
distance `R` of a point, whose points are pairwise at canonical distance at least `a`, and
`0 ≤ ρ ≤ a / 624`, then `a √(log |C|) / 312 + ψ(ρ) ≤ ψ(R + ρ)`. -/
private lemma ofReal_add_ballSup_le (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hstat : IsSecondOrderStationary f P) {t : G} {C : Finset G} (hC : C.Nonempty) {R a ρ : ℝ}
    (hCR : ∀ c ∈ C, canonicalDist f P c t ≤ R)
    (hsep : ∀ s ∈ C, ∀ u ∈ C, s ≠ u → a ≤ canonicalDist f P s u) (hρ : 0 ≤ ρ)
    (hρa : ρ ≤ a / 624) :
    ENNReal.ofReal (a * √(Real.log C.card) / 312) + ballSup f P ρ ≤ ballSup f P (R + ρ) := by
  classical
  have := hf.isProbabilityMeasure
  have ha : 0 ≤ a := by linarith
  set x := ENNReal.ofReal (a * √(Real.log C.card) / 312)
  -- The growth lemma for the translates `F + c`, `c ∈ C`, of a set `F` within `ρ` of `0`.
  have key (F : Finset G) (hF : F.Nonempty) (hFρ : ∀ s ∈ F, canonicalDist f P s 0 ≤ ρ) :
      x + ENNReal.ofReal (∫ ω, F.sup' hF (fun s ↦ f s ω) ∂P) ≤ ballSup f P (R + ρ) := by
    have : Nonempty C := hC.to_subtype
    set H : C → Finset G := fun c ↦ F.map (addRightEmbedding (c : G))
    have hH (c : C) : (H c).Nonempty := hF.map
    have hrad (c : C) (s : G) (hs : s ∈ H c) : canonicalDist f P s c ≤ ρ := by
      obtain ⟨s', hs', rfl⟩ := mem_map.mp hs
      calc canonicalDist f P (addRightEmbedding (c : G) s') c =
            canonicalDist f P (s' + c) (0 + c) := by rw [addRightEmbedding_apply, zero_add]
        _ = canonicalDist f P s' 0 := hstat.canonicalDist_add_add s' 0 c
        _ ≤ ρ := hFρ s' hs'
    have hgrowth := hf.integral_sup'_biUnion_ge (t := fun c : C ↦ (c : G)) (fun c ↦ h0 c) hH
      (fun i j hij ↦ hsep i i.property j j.property (Subtype.coe_injective.ne hij))
      fun c s hs ↦ (hrad c s hs).trans hρa
    have hEc (c : C) : ∫ ω, (H c).sup' (hH c) (fun s ↦ f s ω) ∂P =
        ∫ ω, F.sup' hF (fun s ↦ f s ω) ∂P :=
      hf.integral_sup'_map_add hstat hF c
    simp_rw [hEc, inf'_const, Fintype.card_coe] at hgrowth
    obtain ⟨s₀, hs₀⟩ := id hF
    have hEF : 0 ≤ ∫ ω, F.sup' hF (fun s ↦ f s ω) ∂P := (h0 s₀).symm.trans_le
      (integral_le_integral_finset_sup' hF (fun s _ ↦ (hf.hasGaussianLaw_eval s).integrable) hs₀)
    rw [← ENNReal.ofReal_add (by positivity) hEF]
    refine (ENNReal.ofReal_le_ofReal hgrowth).trans
      (ofReal_integral_sup'_le_ballSup hf hstat _ (t := t) fun s hs ↦ ?_)
    obtain ⟨c, -, hs⟩ := mem_biUnion.mp hs
    calc canonicalDist f P s t ≤ canonicalDist f P s c + canonicalDist f P c t :=
          hf.isSecondOrderField.canonicalDist_triangle _ _ _
      _ ≤ ρ + R := add_le_add (hrad c s hs) (hCR c c.property)
      _ = R + ρ := add_comm _ _
  have hxle : x ≤ ballSup f P (R + ρ) :=
    le_self_add.trans (key {0} (singleton_nonempty 0) (by simpa using hρ))
  calc x + ballSup f P ρ ≤ x + (ballSup f P (R + ρ) - x) := by
        gcongr
        exact iSup₂_le fun F hF ↦ iSup_le fun hFρ ↦
          ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (key F hF hFρ)
    _ = ballSup f P (R + ρ) := add_tsub_cancel_of_le hxle

/-- **The growth step along the scales.** Let `r (n + 1) = r n / 1248` with `r n > 0`, and let
`C n` be a finite nonempty set within canonical distance `r n` of a point, whose points are
pairwise farther apart than `r (n + 1)`. Then `∑ r (n + 1) √(log |C n|) / 312` is at most twice
the supremum of the expected maxima over finite sets. -/
private lemma tsum_ofReal_le_two_mul_iSup (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (hstat : IsSecondOrderStationary f P) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hrsucc : ∀ n, r (n + 1) = r n / 1248) {t : ℕ → G} {C : ℕ → Finset G}
    (hC : ∀ n, (C n).Nonempty) (hCR : ∀ n, ∀ c ∈ C n, canonicalDist f P c (t n) ≤ r n)
    (hCsep : ∀ n, ∀ s ∈ C n, ∀ u ∈ C n, s ≠ u → r (n + 1) < canonicalDist f P s u) :
    ∑' n, ENNReal.ofReal (r (n + 1) * √(Real.log (C n).card) / 312) ≤ 2 *
      ⨆ (F : Finset G) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) := by
  -- With `ψ` as in `ballSup`, `r (n + 1) √(log |C n|) / 312 + ψ(2 r (n + 2)) ≤ ψ(2 r n)`.
  refine ENNReal.tsum_le_two_mul_of_add_le (u := fun n ↦ ballSup f P (2 * r n))
    (fun n ↦ ballSup_le (2 * r n)) fun n ↦ ?_
  have h := ofReal_add_ballSup_le hf h0 hstat (hC n) (hCR n)
    (fun s hs u hu hsu ↦ (hCsep n s hs u hu hsu).le) (ρ := 2 * r (n + 2))
    (mul_nonneg zero_le_two (hr _).le) (by rw [hrsucc (n + 1)]; linarith)
  refine h.trans (ballSup_mono ?_)
  have := hrsucc n
  have := hrsucc (n + 1)
  linarith [hr n]

/-! ### Fernique's bound -/

/-- **Fernique's bound.** For a centred, second-order stationary Gaussian field on an additive
commutative group, the entropy integral `∫_0^∞ H(ε)^{1/2} dε` of the canonical pseudometric is at
most `1557504` times the supremum of the expected maxima `E max_F f` over finite nonempty
`F ⊆ G`. -/
theorem entropyIntegral_le_mul_iSup_ofReal_integral_sup' (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) (hstat : IsSecondOrderStationary f P) :
    entropyIntegral f P ⊤ ≤ 1557504 *
      ⨆ (F : Finset G) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) := by
  classical
  have := hf.isProbabilityMeasure
  set S := ⨆ (F : Finset G) (hF : F.Nonempty),
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P)
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS, ENNReal.mul_top (by norm_num)]
    exact le_top
  set s := S.toReal
  have hES (F : Finset G) (hF : F.Nonempty) : ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P ≤ s :=
    (ENNReal.ofReal_le_iff_le_toReal hS).mp
      (le_iSup₂ (κ := fun F : Finset G ↦ F.Nonempty) (f := fun F hF ↦
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P)) F hF)
  -- The scales `r n = R qⁿ` with `q = 1 / 1248`, starting from `R` above the diameter.
  set q : ℝ := 1248⁻¹
  set R : ℝ := 156 * s / √(Real.log 2) + 1
  set r : ℕ → ℝ := fun n ↦ R * q ^ n
  have hr (n : ℕ) : 0 < r n := by positivity
  have hrsucc (n : ℕ) : r (n + 1) = r n / 1248 := by
    simp only [r, q, pow_succ]
    ring
  have hD : canonicalDiam f P ≤ ENNReal.ofReal R := canonicalDiam_le_iff.mpr fun x y ↦
    ENNReal.ofReal_le_ofReal <| (canonicalDist_le_of_integral_sup'_le hf h0 hES x y).trans
      (le_add_of_nonneg_right zero_le_one)
  -- `m n`: the largest number of points of a ball of radius `r n` pairwise farther apart than
  -- `r (n + 1)`, finite by Sudakov's minoration. It controls the covering numbers.
  choose m hm1 hmax hmle using fun n ↦ exists_card_eq_max_separated (f := f) (P := P) (hr n).le
    fun t C _ hsep ↦ card_le_of_integral_sup'_le hf h0 (hr (n + 1)) hES hsep
  have hJ := entropyIntegral_le_two_mul_tsum (f := f) (P := P) (by norm_num) hD
    fun n ↦ canonicalCoveringNumber_le_mul (hr _).le (hr _).le (hmle n)
  -- The growth step along the largest separated sets telescopes to `∑ x n ≤ 2 S`.
  set x : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (r (n + 1) * √(Real.log (m n)) / 312)
  choose t C hCR hCsep hCcard using hmax
  have hsumx : ∑' n, x n ≤ 2 * S := by
    simpa only [hCcard] using tsum_ofReal_le_two_mul_iSup hf h0 hstat hr hrsucc
      (fun n ↦ card_pos.mp ((hCcard n).symm ▸ hm1 n)) hCR hCsep
  -- `r n √(log m n) = 1248 · 312 · x n`.
  have hry (n : ℕ) : ENNReal.ofReal (r n) * ENNReal.ofReal √(Real.log (m n)) = 389376 * x n := by
    rw [← ENNReal.ofReal_mul (hr n).le, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      hrsucc]
    congr 1
    ring
  calc entropyIntegral f P ⊤
      ≤ 2 * ∑' n, ENNReal.ofReal (r n) * ENNReal.ofReal √(Real.log (m n)) := hJ
    _ = 2 * (389376 * ∑' n, x n) := by simp_rw [hry, ENNReal.tsum_mul_left]
    _ ≤ 2 * (389376 * (2 * S)) := by gcongr
    _ = 1557504 * S := by ring

/-- **Fernique's theorem**, finiteness form: a second-order stationary Gaussian field on an additive
commutative group whose expected maxima over finite sets are bounded has a finite entropy
integral. The field need not be centred. -/
theorem entropyIntegral_lt_top_of_iSup_ofReal_integral_sup'_ne_top (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P)
    (hS : ⨆ (F : Finset G) (hF : F.Nonempty),
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) ≠ ⊤) :
    entropyIntegral f P ⊤ < ⊤ := by
  have := hf.isProbabilityMeasure
  have hint (t : G) : Integrable (f t) P := (hf.hasGaussianLaw_eval t).integrable
  -- The centred field `f - c`, with `c = E f 0`, has the same entropy integral, and its expected
  -- finite maxima are those of `f` shifted by `-c`.
  set c := P[f 0]
  have hc0 (t : G) : ∫ ω, f t ω - c ∂P = 0 := by
    rw [integral_sub (hint t) (integrable_const c), integral_const, probReal_univ, one_smul,
      hstat.integral_eq t 0, sub_self]
  have hle (F : Finset G) (hF : F.Nonempty) :
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω - c) ∂P) ≤
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) + ENNReal.ofReal (-c) := by
    have hint' := integrable_finset_sup' hF fun t _ ↦ hint t
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    calc ∫ ω, F.sup' hF (fun t ↦ f t ω - c) ∂P ≤ ∫ ω, F.sup' hF (fun t ↦ f t ω) - c ∂P :=
          integral_mono (integrable_finset_sup' hF fun t _ ↦ (hint t).sub (integrable_const c))
            (hint'.sub (integrable_const c)) fun ω ↦ Finset.sup'_le _ _ fun t ht ↦
              sub_le_sub_right (le_sup' (fun t ↦ f t ω) ht) c
      _ = _ := by
          rw [integral_sub hint' (integrable_const c), integral_const, probReal_univ, one_smul,
            sub_eq_add_neg]
  rw [← entropyIntegral_sub_const (f := f) (P := P) (fun _ ↦ c)]
  refine ((hf.sub_const fun _ ↦ c).entropyIntegral_le_mul_iSup_ofReal_integral_sup' hc0
    (hstat.sub_const c)).trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
  refine (iSup₂_le fun F hF ↦ (hle F hF).trans (add_le_add_left ?_ _)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hS.lt_top, ENNReal.ofReal_lt_top⟩)
  exact le_iSup₂ (κ := fun F : Finset G ↦ F.Nonempty) (f := fun F hF ↦
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P)) F hF

/-- **Fernique's theorem** (Adler–Taylor, Theorem 1.5.4). For a mean-square continuous,
second-order stationary Gaussian field on a compact abelian group, the following are equivalent:
the field has a modification with measurable coordinates and continuous paths; it has a
modification with measurable coordinates and bounded paths; its entropy integral up to half the
diameter is finite. The field need not be centred. -/
theorem fernique_stationary_tfae [TopologicalSpace G] [CompactSpace G]
    (hf : IsGaussianProcess f P) (hms : IsMeanSquareContinuous f P)
    (hstat : IsSecondOrderStationary f P) :
    List.TFAE [∃ f' : G → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
        ∀ ω, Continuous fun t ↦ f' t ω,
      ∃ f' : G → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
        ∀ ω, ∃ M, ∀ t, |f' t ω| ≤ M,
      entropyIntegral f P (canonicalDiam f P / 2) < ⊤] := by
  -- Continuous paths on a compact space are bounded.
  tfae_have 1 → 2 := fun ⟨f', hm, hae, hc⟩ ↦ ⟨f', hm, hae, fun ω ↦
    have ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hc ω).continuousOn
    ⟨M, fun t ↦ by simpa using hM t (Set.mem_univ t)⟩⟩
  -- Bounded paths of the centred field `f - E f 0` give bounded expected maxima, hence a finite
  -- entropy integral.
  tfae_have 2 → 3 := fun ⟨f', _, hae, hb⟩ ↦ by
    have := hf.isProbabilityMeasure
    set c := P[f 0]
    have hc0 (t : G) : ∫ ω, f t ω - c ∂P = 0 := by
      rw [integral_sub (hf.hasGaussianLaw_eval t).integrable (integrable_const c), integral_const,
        probReal_univ, one_smul, hstat.integral_eq t 0, sub_self]
    have hS := (hf.sub_const fun _ ↦ c).iSup_ofReal_integral_sup'_lt_top hc0
      (f' := fun t ω ↦ f' t ω - c) (fun t ↦ (hae t).mono fun ω h ↦ congrArg (· - c) h)
      (.of_forall fun ω ↦
        have ⟨M, hM⟩ := hb ω
        ⟨M - c, by rintro _ ⟨t, rfl⟩; exact sub_le_sub_right ((le_abs_self _).trans (hM t)) c⟩)
    refine (entropyIntegral_mono le_top).trans_lt ?_
    rw [← entropyIntegral_sub_const (f := f) (P := P) (fun _ ↦ c)]
    exact ((hf.sub_const fun _ ↦ c).entropyIntegral_le_mul_iSup_ofReal_integral_sup' hc0
      (hstat.sub_const c)).trans_lt (ENNReal.mul_lt_top (by norm_num) hS)
  -- A finite entropy integral gives paths uniformly continuous for the canonical distance,
  -- which mean-square continuity makes continuous on `G`.
  tfae_have 3 → 1 := fun hH ↦ by
    obtain ⟨f', hm, hae, hf'⟩ := hf.exists_continuous_modification_of_entropyIntegral hH
    refine ⟨f', hm, hae, fun ω ↦ continuous_iff_continuousAt.mpr fun s ↦
      Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := (hf' ω).2 η hη
    filter_upwards [(isMeanSquareContinuous_iff_tendsto_canonicalDist.mp hms s).eventually
      (gt_mem_nhds hδ)] with t ht
    rw [Real.dist_eq]
    exact h t s ht
  tfae_finish

end ProbabilityTheory.IsGaussianProcess
