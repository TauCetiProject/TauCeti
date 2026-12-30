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
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.GaussianField.BorellTIS
import TauCeti.Probability.RandomField.GaussianField.Continuity
import TauCeti.Probability.RandomField.GaussianField.GrowthLemma
import TauCeti.Probability.RandomField.GaussianField.SudakovMinoration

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
  bounded expected finite maxima give a finite entropy integral.
* `ProbabilityTheory.IsGaussianProcess.iSup_ofReal_integral_sup'_lt_top`: for any centred
  Gaussian field, a modification with paths almost surely bounded above makes the expected
  finite maxima bounded.
* `ProbabilityTheory.IsGaussianProcess.fernique_stationary_tfae`: **Fernique's theorem** on a
  compact abelian group.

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
  (`TauCeti.IsSecondOrderField.canonicalCoveringNumber_le_mul`), hence
  `H(r (n + 2))^{1/2} ≤ H(r (n + 1))^{1/2} + (log m (n + 1))^{1/2}`;
* the growth lemma, applied to the translates of a set within `r (n + 1) / 624 = 2 r (n + 2)` of
  `0` around the points of a largest such set, gives
  `r (n + 1) (log m n)^{1/2} / 312 + ψ(2 r (n + 2)) ≤ ψ(2 r n)`.

Summing the second inequality along the even and the odd `n` bounds
`∑ r (n + 1) (log m n)^{1/2}` by `624 sup_F E max_F f`. The entropy integral is at most
`∑ r n H(r (n + 1))^{1/2}`, and the first inequality bounds this sum by twice
`∑ r n (log m n)^{1/2}`.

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

/-! ### Estimates along a geometric sequence of scales -/

section Scales

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- If `x n + u (n + 2) ≤ u n` and `u ≤ S` everywhere, then `∑ x n ≤ 2 S`: the even and the odd
terms each telescope. -/
private lemma tsum_le_two_mul_of_add_le {x u : ℕ → ℝ≥0∞} {S : ℝ≥0∞} (hu : ∀ n, u n ≤ S)
    (h : ∀ n, x n + u (n + 2) ≤ u n) : ∑' n, x n ≤ 2 * S := by
  have hpart (j : ℕ) : ∑' k, x (2 * k + j) ≤ S := by
    refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
    have hK : ∑ k ∈ range K, x (2 * k + j) + u (2 * K + j) ≤ u j := by
      induction K with
      | zero => simp
      | succ K ih =>
        have hstep := h (2 * K + j)
        rw [show 2 * K + j + 2 = 2 * (K + 1) + j by ring] at hstep
        rw [sum_range_succ, add_assoc]
        exact (add_le_add le_rfl hstep).trans ih
    exact (le_self_add.trans hK).trans (hu j)
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable, two_mul]
  exact add_le_add (by simpa using hpart 0) (hpart 1)

/-- If `V 0 ≤ z 0` and `V (n + 1) ≤ c V n + z (n + 1)` with `c ≤ 1 / 2`, then `∑ V n ≤ 2 ∑ z n`. -/
private lemma tsum_le_two_mul_tsum_of_le_mul_add {V z : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≤ 2⁻¹)
    (h0 : V 0 ≤ z 0) (h : ∀ n, V (n + 1) ≤ c * V n + z (n + 1)) :
    ∑' n, V n ≤ 2 * ∑' n, z n := by
  have hc2 : 1 + 2 * c ≤ 2 := calc
    1 + 2 * c ≤ 1 + 2 * 2⁻¹ := by gcongr
    _ = 2 := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_add_one_eq_two]
  -- The partial sums satisfy `∑_{n < N} V n + 2 V N ≤ 2 ∑_{n ≤ N} z n`.
  have key (N : ℕ) : ∑ n ∈ range N, V n + 2 * V N ≤ 2 * ∑ n ∈ range (N + 1), z n := by
    induction N with
    | zero =>
      simp only [range_zero, sum_empty, zero_add, sum_range_one]
      gcongr
    | succ N ih =>
      calc ∑ n ∈ range (N + 1), V n + 2 * V (N + 1)
          ≤ ∑ n ∈ range N, V n + V N + 2 * (c * V N + z (N + 1)) := by
            rw [sum_range_succ]
            gcongr
            exact h N
        _ = ∑ n ∈ range N, V n + (1 + 2 * c) * V N + 2 * z (N + 1) := by ring
        _ ≤ ∑ n ∈ range N, V n + 2 * V N + 2 * z (N + 1) := by gcongr
        _ ≤ 2 * ∑ n ∈ range (N + 1), z n + 2 * z (N + 1) := by gcongr
        _ = 2 * ∑ n ∈ range (N + 2), z n := by rw [sum_range_succ _ (N + 1)]; ring
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ (le_self_add.trans (key N)).trans ?_
  gcongr
  exact sum_le_tsum _

/-- The entropy integral is at most `∑_n R qⁿ H(R qⁿ⁺¹)^{1/2}` when `diam T ≤ R`, `R > 0` and
`0 < q < 1`: on `(R qⁿ⁺¹, R qⁿ]` the integrand is at most `H(R qⁿ⁺¹)^{1/2}`, and it vanishes
beyond `R`. -/
private lemma entropyIntegral_le_tsum {R q : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq1 : q < 1)
    (hD : canonicalDiam f P ≤ ENNReal.ofReal R) :
    entropyIntegral f P ⊤ ≤
      ∑' n : ℕ, ENNReal.ofReal (R * q ^ n) * sqrtEntropy f P (R * q ^ (n + 1)) := by
  set I : ℕ → Set ℝ := fun n ↦ Set.Ioc (R * q ^ (n + 1)) (R * q ^ n) with hI
  have hpt (ε : ℝ) (hε : 0 < ε) : sqrtEntropy f P ε ≤
      ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε := by
    rcases le_or_gt ε R with hεR | hεR
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hε hR)
        ((div_le_one hR).mpr hεR) hq0 hq1
      have hmem : ε ∈ I n :=
        ⟨by rwa [lt_div_iff₀' hR] at hn1, by rwa [div_le_iff₀' hR] at hn2⟩
      refine le_trans ?_ (le_tsum _ n)
      rw [Set.indicator_of_mem hmem]
      exact sqrtEntropy_antitone hmem.1.le
    · rw [sqrtEntropy_eq_zero_of_canonicalDiam_le hε.le
        (hD.trans (ENNReal.ofReal_le_ofReal hεR.le))]
      exact zero_le
  have hS : MeasurableSet {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤} :=
    measurableSet_Ioi.inter (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  rw [entropyIntegral_def]
  calc ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤}, sqrtEntropy f P ε
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ ⊤},
          ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε :=
        setLIntegral_mono' hS fun ε hε ↦ hpt ε hε.1
    _ ≤ ∫⁻ ε, ∑' n, (I n).indicator (fun _ ↦ sqrtEntropy f P (R * q ^ (n + 1))) ε :=
        setLIntegral_le_lintegral _ _
    _ = ∑' n, sqrtEntropy f P (R * q ^ (n + 1)) * volume (I n) := by
        rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator measurableSet_Ioc]
        simp_rw [hI, lintegral_indicator_const measurableSet_Ioc]
    _ ≤ _ := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [mul_comm, hI, Real.volume_Ioc]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have : 0 < R * q ^ (n + 1) := by positivity
        linarith

/-- `H(b)^{1/2} ≤ H(c)^{1/2} + (log m)^{1/2}` when `N(b) ≤ N(c) m`, `N(c)` is finite and
`m ≥ 1`. -/
private lemma sqrtEntropy_le_add [Nonempty T] {b c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc : canonicalCoveringNumber f P c ≠ ⊤)
    (h : canonicalCoveringNumber f P b ≤ canonicalCoveringNumber f P c * m) :
    sqrtEntropy f P b ≤ sqrtEntropy f P c + ENNReal.ofReal √(Real.log m) := by
  have hcn := (ENat.natCast_toNat hc).symm
  have hb : canonicalCoveringNumber f P b ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hcn]; exact_mod_cast ENat.natCast_ne_top (_ * m)) h
  have hbn := (ENat.natCast_toNat hb).symm
  set nc := (canonicalCoveringNumber f P c).toNat
  set nb := (canonicalCoveringNumber f P b).toNat
  have hnb : nb ≤ nc * m := by
    rw [hbn, hcn] at h
    exact_mod_cast h
  have hnb1 : 1 ≤ nb := by
    have := one_le_canonicalCoveringNumber (f := f) (P := P) b
    rw [hbn] at this
    exact_mod_cast this
  have hnc1 : 1 ≤ nc := by
    have := one_le_canonicalCoveringNumber (f := f) (P := P) c
    rw [hcn] at this
    exact_mod_cast this
  rw [sqrtEntropy_of_ne_top hb, sqrtEntropy_of_ne_top hc,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : Real.log nb ≤ Real.log nc + Real.log m := by
    rw [← Real.log_mul (by exact_mod_cast (by omega : nc ≠ 0))
      (by exact_mod_cast (by omega : m ≠ 0))]
    exact Real.log_le_log (by exact_mod_cast hnb1) (by exact_mod_cast hnb)
  have hx : 0 ≤ Real.log nc := Real.log_natCast_nonneg _
  have hy : 0 ≤ Real.log m := Real.log_natCast_nonneg _
  calc √(Real.log nb) ≤ √(Real.log nc + Real.log m) := Real.sqrt_le_sqrt hlog
    _ ≤ √(Real.log nc) + √(Real.log m) := Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg (Real.log nc),
          Real.sqrt_nonneg (Real.log m)]⟩

/-- If the subsets of balls of radius `R ≥ 0` whose points are pairwise farther apart than `a`
have at most `B` points, there is a largest such subset, with `m ≥ 1` points. -/
private lemma exists_card_eq_max_separated [Nonempty T] {R a : ℝ} (hR : 0 ≤ R) {B : ℕ}
    (hB : ∀ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) →
      (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) → C.card ≤ B) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∃ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) ∧
        (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) ∧ C.card = m) ∧
      ∀ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) →
        (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) → C.card ≤ m := by
  set A := {k : ℕ | ∃ (t : T) (C : Finset T), (∀ c ∈ C, canonicalDist f P c t ≤ R) ∧
    (∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) ∧ C.card = k}
  have hA : BddAbove A := ⟨B, by rintro _ ⟨t, C, h₁, h₂, rfl⟩; exact hB t C h₁ h₂⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have h1A : 1 ∈ A := ⟨t₀, {t₀}, by simpa using hR, by simp, rfl⟩
  exact ⟨sSup A, le_csSup hA h1A, Nat.sSup_mem ⟨1, h1A⟩ hA,
    fun t C h₁ h₂ ↦ le_csSup hA ⟨t, C, h₁, h₂, rfl⟩⟩

/-- For a centred Gaussian field whose expected finite maxima are at most `S`, a finite set whose
points are pairwise at canonical distance greater than `a > 0` has at most `exp ((156 S / a)²)`
points, by Sudakov's minoration. -/
private lemma card_le_of_integral_sup'_le (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    {S a : ℝ} (ha : 0 < a)
    (hS : ∀ (F : Finset T) (hF : F.Nonempty), ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P ≤ S)
    {C : Finset T} (hsep : ∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) :
    C.card ≤ ⌊Real.exp ((156 * S / a) ^ 2)⌋₊ := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have h := (hf.sudakov_minoration h0 hC fun s hs u hu hsu ↦ (hsep s hs u hu hsu).le).trans
    (hS C hC)
  have hsq : √(Real.log C.card) ≤ 156 * S / a := by
    rw [le_div_iff₀ ha]
    linarith
  refine Nat.le_floor ?_
  calc (C.card : ℝ) = Real.exp (Real.log C.card) :=
        (Real.exp_log (by exact_mod_cast hC.card_pos)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (Real.sqrt_le_iff.mp hsq).2

/-- **The entropy integral along a geometric scale.** Let `R > 0` bound the diameter and
`0 < q ≤ 1 / 2`. If `N(R qⁿ⁺¹) ≤ N(R qⁿ) m n` with `m n ≥ 1` for every `n`, then the entropy
integral is at most `2 ∑ R qⁿ (log m n)^{1/2}`. -/
private lemma entropyIntegral_le_two_mul_tsum [Nonempty T] {R q : ℝ} (hR : 0 < R) (hq0 : 0 < q)
    (hq : q ≤ 2⁻¹) (hD : canonicalDiam f P ≤ ENNReal.ofReal R) {m : ℕ → ℕ} (hm1 : ∀ n, 1 ≤ m n)
    (hN : ∀ n, canonicalCoveringNumber f P (R * q ^ (n + 1)) ≤
      canonicalCoveringNumber f P (R * q ^ n) * m n) :
    entropyIntegral f P ⊤ ≤
      2 * ∑' n, ENNReal.ofReal (R * q ^ n) * ENNReal.ofReal √(Real.log (m n)) := by
  have hr (n : ℕ) : 0 < R * q ^ n := by positivity
  have hD0 : canonicalDiam f P ≤ ENNReal.ofReal (R * q ^ 0) := by simpa using hD
  have hNtop (n : ℕ) : canonicalCoveringNumber f P (R * q ^ n) ≠ ⊤ := by
    induction n with
    | zero =>
      rw [canonicalCoveringNumber_eq_one (hr 0).le hD0]
      exact ENat.one_ne_top
    | succ n ih =>
      exact ne_top_of_le_ne_top (WithTop.mul_ne_top ih (ENat.natCast_ne_top _)) (hN n)
  -- `V n = R qⁿ H(R qⁿ⁺¹)^{1/2}` satisfies `V (n + 1) ≤ q V n + R qⁿ⁺¹ (log m (n + 1))^{1/2}`.
  have hV0 : ENNReal.ofReal (R * q ^ 0) * sqrtEntropy f P (R * q ^ (0 + 1)) ≤
      ENNReal.ofReal (R * q ^ 0) * ENNReal.ofReal √(Real.log (m 0)) := by
    gcongr
    simpa [sqrtEntropy_eq_zero_of_canonicalDiam_le hR.le hD] using
      sqrtEntropy_le_add (hm1 0) (hNtop 0) (hN 0)
  have hV (n : ℕ) : ENNReal.ofReal (R * q ^ (n + 1)) * sqrtEntropy f P (R * q ^ (n + 1 + 1)) ≤
      ENNReal.ofReal q * (ENNReal.ofReal (R * q ^ n) * sqrtEntropy f P (R * q ^ (n + 1))) +
        ENNReal.ofReal (R * q ^ (n + 1)) * ENNReal.ofReal √(Real.log (m (n + 1))) := by
    have hrq :
        ENNReal.ofReal (R * q ^ (n + 1)) = ENNReal.ofReal q * ENNReal.ofReal (R * q ^ n) := by
      rw [← ENNReal.ofReal_mul hq0.le, pow_succ]
      ring_nf
    calc ENNReal.ofReal (R * q ^ (n + 1)) * sqrtEntropy f P (R * q ^ (n + 1 + 1))
        ≤ ENNReal.ofReal (R * q ^ (n + 1)) *
            (sqrtEntropy f P (R * q ^ (n + 1)) + ENNReal.ofReal √(Real.log (m (n + 1)))) := by
          gcongr
          exact sqrtEntropy_le_add (hm1 _) (hNtop _) (hN _)
      _ = _ := by rw [mul_add, hrq, mul_assoc]
  have hq' : ENNReal.ofReal q ≤ 2⁻¹ := (ENNReal.ofReal_le_ofReal hq).trans_eq <| by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact (entropyIntegral_le_tsum hR hq0 (by linarith) hD).trans
    (tsum_le_two_mul_tsum_of_le_mul_add hq' hV0 hV)

/-- For a centred Gaussian field whose expected finite maxima are at most `S`, the canonical
distance is at most `156 S / √(log 2)`, by Sudakov's minoration for two points. -/
private lemma canonicalDist_le_of_integral_sup'_le (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) {S : ℝ}
    (hS : ∀ (F : Finset T) (hF : F.Nonempty), ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P ≤ S) (x y : T) :
    canonicalDist f P x y ≤ 156 * S / √(Real.log 2) := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · rw [canonicalDist_self]
    have := hS {x} (singleton_nonempty x)
    simp only [sup'_singleton, h0] at this
    positivity
  have h2 := (hf.sudakov_minoration h0 (F := {x, y}) (insert_nonempty _ _)
    (ε := canonicalDist f P x y) fun a ha b hb hab ↦ by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact le_rfl
      · exact (canonicalDist_comm f P _ _).le
      · exact absurd rfl hab).trans (hS _ _)
  rw [card_pair hxy, Nat.cast_ofNat] at h2
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))]
  linarith

/-- For a centred Gaussian field, the expected maximum over a finite nonempty set is
nonnegative. -/
private lemma integral_sup'_nonneg (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    {F : Finset T} (hF : F.Nonempty) : 0 ≤ ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P := by
  have := hf.isProbabilityMeasure
  have hint (s : T) : Integrable (f s) P := (hf.hasGaussianLaw_eval s).integrable
  obtain ⟨s, hs⟩ := hF
  calc 0 = ∫ ω, f s ω ∂P := (h0 s).symm
    _ ≤ _ := integral_mono (hint s) (integrable_finset_sup' _ fun t _ ↦ hint t)
        fun ω ↦ le_sup' (fun t ↦ f t ω) hs

end Scales

/-! ### Bounded modifications have bounded expected maxima -/

section Bounded

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- A centred Gaussian field with a modification whose paths are almost surely bounded above
has bounded expected maxima over finite sets. Otherwise finite sets `F k` with
`E max_{F k} f > k` would make the supremum of the modification over the countable set
`⋃ k, F k` non-integrable, against the integrability part of the Borell–TIS inequality
(`ProbabilityTheory.IsGaussianProcess.integrable_iSup`). -/
theorem iSup_ofReal_integral_sup'_lt_top (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    {f' : T → Ω → ℝ} (hf' : ∀ t, f' t =ᵐ[P] f t)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ f' t ω)) :
    ⨆ (F : Finset T) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) < ⊤ := by
  have := hf.isProbabilityMeasure
  have hint (t : T) : Integrable (f t) P := (hf.hasGaussianLaw_eval t).integrable
  by_contra! htop
  have hk (k : ℕ) : ∃ (F : Finset T) (hF : F.Nonempty),
      (k : ℝ≥0∞) < ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) := by
    simpa only [lt_iSup_iff] using (ENNReal.natCast_lt_top k).trans_le htop
  choose F hF hFk using hk
  -- The modification restricted to the countable set `D = ⋃ k, F k` has an integrable supremum.
  set D : Set T := ⋃ k, (F k : Set T)
  have : Countable D := (Set.countable_iUnion fun k ↦ (F k).countable_toSet).to_subtype
  set g : D → Ω → ℝ := fun t ↦ f' t
  have hg : IsGaussianProcess g P := (hf.congr fun t ↦ (hf' t).symm).comp_right Subtype.val
  have hg0 (t : D) : P[g t] = 0 := (integral_congr_ae (hf' t)).trans (h0 t)
  have hgbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ g t ω) :=
    hbdd.mono fun ω h ↦ h.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
  have hgint := hg.integrable_iSup hgbdd (hg.bddAbove_range_variance hg0 hgbdd)
  -- `E max_{F k} f = E max_{F k} f' ≤ E sup_D f'`, which is finite.
  have hle (k : ℕ) : ∫ ω, (F k).sup' (hF k) (fun t ↦ f t ω) ∂P ≤ ∫ ω, ⨆ t, g t ω ∂P := by
    have hae : ∀ᵐ ω ∂P, ∀ t ∈ F k, f' t ω = f t ω :=
      (Filter.eventually_all_finset (F k)).mpr fun t _ ↦ hf' t
    refine integral_mono_ae (integrable_finset_sup' _ fun t _ ↦ hint t) hgint ?_
    filter_upwards [hae, hgbdd] with ω hω hb
    refine sup'_le _ _ fun t ht ↦ ?_
    rw [← hω t ht]
    exact le_ciSup hb ⟨t, Set.mem_iUnion.mpr ⟨k, ht⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (∫ ω, ⨆ t, g t ω ∂P)
  have := (hFk k).trans_le (ENNReal.ofReal_le_ofReal (hle k))
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at this
  linarith [this.1]

end Bounded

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
    rw [← ENNReal.ofReal_add (by positivity) (integral_sup'_nonneg hf h0 hF)]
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
  refine tsum_le_two_mul_of_add_le (u := fun n ↦ ballSup f P (2 * r n))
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
  have hR : 0 < R := by positivity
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
  have hJ := entropyIntegral_le_two_mul_tsum (f := f) (P := P) hR (by norm_num) (by norm_num) hD
    hm1 fun n ↦ hf.isSecondOrderField.canonicalCoveringNumber_le_mul (hr _).le (hr _).le (hmle n)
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

/-- **Fernique's theorem**, finiteness form: a centred, second-order stationary Gaussian field on
an additive commutative group whose expected maxima over finite sets are bounded has a finite
entropy integral. -/
theorem entropyIntegral_lt_top_of_iSup_ofReal_integral_sup'_ne_top (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) (hstat : IsSecondOrderStationary f P)
    (hS : ⨆ (F : Finset G) (hF : F.Nonempty),
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) ≠ ⊤) :
    entropyIntegral f P ⊤ < ⊤ :=
  (hf.entropyIntegral_le_mul_iSup_ofReal_integral_sup' h0 hstat).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hS.lt_top)

/-- **Fernique's theorem** (Adler–Taylor, Theorem 1.5.4). For a centred, mean-square continuous,
second-order stationary Gaussian field on a compact abelian group, the following are equivalent:
the field has a modification with measurable coordinates and continuous paths; it has a
modification with measurable coordinates and bounded paths; its entropy integral up to half the
diameter is finite. -/
theorem fernique_stationary_tfae [TopologicalSpace G] [CompactSpace G]
    (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0) (hms : IsMeanSquareContinuous f P)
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
  -- Bounded paths give bounded expected maxima, hence a finite entropy integral.
  tfae_have 2 → 3 := fun ⟨f', _, hae, hb⟩ ↦
    (entropyIntegral_mono le_top).trans_lt <|
      hf.entropyIntegral_lt_top_of_iSup_ofReal_integral_sup'_ne_top h0 hstat <| ne_of_lt <|
        hf.iSup_ofReal_integral_sup'_lt_top h0 hae <| .of_forall fun ω ↦
          have ⟨M, hM⟩ := hb ω
          ⟨M, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hM t)⟩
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
