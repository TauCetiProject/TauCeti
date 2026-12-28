/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomField.MetricEntropy
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Dudley's entropy bound

For a centred Gaussian field `f : T → Ω → ℝ` with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}`, covering numbers `N(ε)` and entropy integral
`J(δ) = ∫_0^δ (log N(ε))^{1/2} dε`, Dudley's bound controls the expected size of the field by the
metric entropy of its index set:

* the expected maximum over every finite nonempty `F ⊆ T` satisfies
  `E max_F f ≤ 12 J(diam T / 2)`;
* the expected modulus over every finite nonempty set of pairs at canonical distance at most
  `δ` satisfies `E max |f t − f s| ≤ 30 J(δ)`.

Suprema over the uncountable index set are replaced by suprema over finite subsets, so no
separability or compactness of `T` is assumed; both bounds are vacuous when the entropy integral
is infinite. By monotone convergence, the modulus bound also holds for the supremum over every
countable set of pairs at canonical distance at most `δ`, and for the centred version `f − E f`
of every Gaussian field, whatever its mean. They are the upper bounds behind the continuity
criteria for Gaussian fields: a finite entropy integral makes the expected modulus tend to `0`
with `δ`.

## Main results

* `TauCeti.ofReal_integral_sup'_sub_le_entropyIntegral_of_hasSubgaussianMGF` and
  `TauCeti.ofReal_integral_sup'_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF`: both bounds,
  `E max_{t ∈ F} (X t − X c) ≤ 12 J(diam T / 2)` and `E max |X t − X s| ≤ 30 J(δ)`, for every
  process `X` whose increments are sub-Gaussian with variance proxy `d(s, t)²`, and
  `TauCeti.lintegral_iSup_enorm_sub_le_entropyIntegral_of_hasSubgaussianMGF`, the modulus bound
  over a countable set of pairs, as a lower integral of the pathwise supremum.
* `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sub_integral_sub`: an increment of the
  centred field `f − E f` of a Gaussian field is sub-Gaussian with variance proxy `d(s, t)²`, and
  `ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_fun_sub`, the same for `f s − f t` when
  `E f s = E f t`.
* `ProbabilityTheory.IsGaussianProcess.ofReal_integral_sup'_le_entropyIntegral`: Dudley's bound
  `E max_F f ≤ 12 J(diam T / 2)` for a centred Gaussian field, in `ℝ≥0∞`.
* `ProbabilityTheory.IsGaussianProcess.ofReal_integral_sup'_abs_sub_le_entropyIntegral`: Dudley's
  bound `E max |f t − f s| ≤ 30 J(δ)` on the modulus of continuity, for a Gaussian field with
  constant mean.
* `ProbabilityTheory.IsGaussianProcess.lintegral_iSup_enorm_sub_le_entropyIntegral`: the modulus
  bound over a countable set of pairs at canonical distance at most `δ`, as a lower integral of
  the pathwise supremum of the increments of the centred field.
* `TauCeti.dudley_entropy_bound`: both bounds with one unspecified absolute constant.

## Implementation notes

The proof is the chaining argument. Choose minimal covers of `T` at the dyadic radii
`ε / 2ᵏ` and send each point to a nearest centre at each scale. An increment `f t − f (π₀ t)` from
a starting centre is the telescoping sum of the links between consecutive scales plus a remainder
at a fine scale. At scale `k` there are at most `N(ε / 2ᵏ)²` distinct links, each sub-Gaussian
with proxy `(3 ε / 2ᵏ)²`, so the finite sub-Gaussian maximal inequality
`TauCeti.integral_sup'_le_of_hasSubgaussianMGF` bounds their expected maximum by
`6 (ε / 2ᵏ) (log N(ε / 2ᵏ))^{1/2}`, which is at most `12` times the entropy integral over
`(ε / 2ᵏ⁺¹, ε / 2ᵏ]`. The remainder is a maximum of `|F|` increments of proxy at most
`(2 ε / 2ᴷ)²` and vanishes as `K → ∞`, because `F` is finite. The only property of the field the
argument uses is that its increments are sub-Gaussian with proxy the squared canonical distance, so
all bounds are proved for any such process. The Gaussian forms follow from
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_sub_integral_sub`, for the centred field
`f − E f` in the countable modulus bound, and from its equal-means case
`ProbabilityTheory.IsGaussianProcess.hasSubgaussianMGF_fun_sub` in the finite bounds.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.3.3 and
  Corollary 1.3.4, p. 14.
* R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*, J. Funct. Anal. 1 (1967), 290–330.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Section 8.1
  (Dudley's inequality).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f X : T → Ω → ℝ}

/-! ### Chaining for a process with sub-Gaussian increments

Throughout, `X` is a process whose increments are sub-Gaussian with variance proxy the squared
canonical distance of a second-order field `f`. For a centred Gaussian field one takes `X = f`
and `X = -f`. -/

/-- A maximum of increments of `X` over pairs of indices at canonical distance at most `r`, all
lying in a set of at most `n` pairs, has expectation at most `r (2 log n)^{1/2}`. -/
private theorem integral_sup'_sub_le [IsProbabilityMeasure P]
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → T} {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ j ∈ s, canonicalDist f P (a j) (b j) ≤ r) {S : Finset (T × T)}
    (hS : ∀ j ∈ s, (a j, b j) ∈ S) {n : ℕ} (hn : S.card ≤ n) :
    ∫ ω, s.sup' hs (fun j ↦ X (a j) ω - X (b j) ω) ∂P ≤ r * √(2 * Real.log n) := by
  classical
  -- The maximum over `s` is the maximum over the set `I` of pairs it visits.
  set I := s.image fun j ↦ (a j, b j)
  have hI : I.Nonempty := hs.image _
  have hsup (ω : Ω) : s.sup' hs (fun j ↦ X (a j) ω - X (b j) ω) =
      I.sup' hI (fun p ↦ X p.1 ω - X p.2 ω) := by
    simp only [I, sup'_image, Function.comp_def]
  simp only [hsup]
  have hY (p : T × T) (hp : p ∈ I) :
      HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω) (r ^ 2).toNNReal P := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact (hX _ _).mono (Real.toNNReal_le_toNNReal
      (pow_le_pow_left₀ (canonicalDist_nonneg ..) (hab j hj) 2))
  refine (integral_sup'_le_of_hasSubgaussianMGF hI hY).trans ?_
  have hpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hcard : (I.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card (image_subset_iff.mpr hS)).trans hn
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hpos hcard) (sq_nonneg r)
  calc √(2 * ((r ^ 2).toNNReal : ℝ) * Real.log I.card) ≤ √(r ^ 2 * (2 * Real.log n)) := by
        rw [Real.coe_toNNReal _ (sq_nonneg r)]
        exact Real.sqrt_le_sqrt (by linarith)
    _ = r * √(2 * Real.log n) := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- A maximum of increments of `X` over pairs of indices at canonical distance at most `r`, all
lying in a set of at most `m ^ 2` pairs, has expectation at most `2 r (log m)^{1/2}`. -/
private theorem integral_sup'_sub_le_of_card_le_sq [IsProbabilityMeasure P]
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → T} {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ j ∈ s, canonicalDist f P (a j) (b j) ≤ r) {S : Finset (T × T)}
    (hS : ∀ j ∈ s, (a j, b j) ∈ S) {m : ℕ} (hm : S.card ≤ m ^ 2) :
    ∫ ω, s.sup' hs (fun j ↦ X (a j) ω - X (b j) ω) ∂P ≤ 2 * r * √(Real.log m) := by
  refine (integral_sup'_sub_le hX hs hr hab hS hm).trans_eq ?_
  have hlog : 2 * Real.log ((m ^ 2 : ℕ) : ℝ) = 2 ^ 2 * Real.log m := by
    push_cast
    rw [Real.log_pow]
    ring
  rw [hlog, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  ring

/-- A maximum of finitely many increments of `X` is integrable. -/
private theorem integrable_sup'_sub
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a b : ι → T) :
    Integrable (fun ω ↦ s.sup' hs (fun j ↦ X (a j) ω - X (b j) ω)) P :=
  integrable_finset_sup' hs fun j _ ↦ (hX (a j) (b j)).integrable

/-- **The chaining inequality at depth `K`.** Let `q k` send every point to a centre in `D k`
at canonical distance at most `2 ε / 2ᵏ`, with at most `m k` centres at scales `k` and `k + 1`.
Then the expected maximum of the increments `X t − X (q 0 t)` over a finite family is at most the
remainder `(2 ε / 2ᴷ) (2 log |s|)^{1/2}` plus the sum over `k < K` of the link bounds
`6 (ε / 2ᵏ) (log m k)^{1/2}`. -/
private theorem integral_sup'_sub_le_sum [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {ε : ℝ} (hε : 0 ≤ ε) {q : ℕ → T → T} {D : ℕ → Finset T} (hqD : ∀ k t, q k t ∈ D k)
    (hq : ∀ k t, canonicalDist f P t (q k t) ≤ 2 * ε / 2 ^ k) {m : ℕ → ℕ}
    (hm : ∀ k, (D (k + 1)).card ≤ m k ∧ (D k).card ≤ m k)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (τ : ι → T) (K : ℕ) :
    ∫ ω, s.sup' hs (fun j ↦ X (τ j) ω - X (q 0 (τ j)) ω) ∂P ≤
      2 * ε / 2 ^ K * √(2 * Real.log s.card) +
        ∑ k ∈ range K, 6 * (ε / 2 ^ k * √(Real.log (m k))) := by
  classical
  -- The remainder at scale `K` and the links between scales `k + 1` and `k`.
  set A : Ω → ℝ := fun ω ↦ s.sup' hs fun j ↦ X (τ j) ω - X (q K (τ j)) ω
  set B : ℕ → Ω → ℝ := fun k ω ↦ s.sup' hs fun j ↦ X (q (k + 1) (τ j)) ω - X (q k (τ j)) ω
  have hA : ∫ ω, A ω ∂P ≤ 2 * ε / 2 ^ K * √(2 * Real.log s.card) :=
    integral_sup'_sub_le hX hs (by positivity) (fun j _ ↦ hq K (τ j))
      (fun j hj ↦ mem_image_of_mem (fun j ↦ (τ j, q K (τ j))) hj) card_image_le
  have hB (k : ℕ) : ∫ ω, B k ω ∂P ≤ 6 * (ε / 2 ^ k * √(Real.log (m k))) := by
    have hlink (t : T) : canonicalDist f P (q (k + 1) t) (q k t) ≤ 3 * ε / 2 ^ k := by
      have h1 := hq (k + 1) t
      have h2 := hq k t
      rw [pow_succ] at h1
      calc _ ≤ canonicalDist f P (q (k + 1) t) t + canonicalDist f P t (q k t) :=
            hf.canonicalDist_triangle ..
        _ = canonicalDist f P t (q (k + 1) t) + canonicalDist f P t (q k t) := by
            rw [canonicalDist_comm]
        _ ≤ 2 * ε / (2 ^ k * 2) + 2 * ε / 2 ^ k := add_le_add h1 h2
        _ = 3 * ε / 2 ^ k := by field_simp; ring
    have hcard : (D (k + 1) ×ˢ D k).card ≤ m k ^ 2 := by
      rw [card_product, sq]
      exact Nat.mul_le_mul (hm k).1 (hm k).2
    exact (integral_sup'_sub_le_of_card_le_sq hX hs (by positivity) (fun j _ ↦ hlink (τ j))
      (fun j _ ↦ mem_product.mpr ⟨hqD _ _, hqD _ _⟩) hcard).trans_eq (by ring)
  -- Telescope `X t − X (q 0 t)` through the scales `0, …, K`.
  have hle (ω : Ω) : s.sup' hs (fun j ↦ X (τ j) ω - X (q 0 (τ j)) ω) ≤
      A ω + ∑ k ∈ range K, B k ω := by
    refine sup'_le _ _ fun j hj ↦ ?_
    have htel : X (τ j) ω - X (q 0 (τ j)) ω = (X (τ j) ω - X (q K (τ j)) ω) +
        ∑ k ∈ range K, (X (q (k + 1) (τ j)) ω - X (q k (τ j)) ω) := by
      rw [sum_range_sub (fun k ↦ X (q k (τ j)) ω)]
      ring
    rw [htel]
    exact add_le_add (le_sup' (fun j ↦ X (τ j) ω - X (q K (τ j)) ω) hj)
      (sum_le_sum fun k _ ↦ le_sup' (fun j ↦ X (q (k + 1) (τ j)) ω - X (q k (τ j)) ω) hj)
  have hAi : Integrable A P := integrable_sup'_sub hX hs _ _
  have hBi (k : ℕ) : Integrable (B k) P := integrable_sup'_sub hX hs _ _
  calc _ ≤ ∫ ω, (A ω + ∑ k ∈ range K, B k ω) ∂P :=
        integral_mono (integrable_sup'_sub hX hs _ _)
          (hAi.add (integrable_finsetSum _ fun k _ ↦ hBi k)) hle
    _ = ∫ ω, A ω ∂P + ∑ k ∈ range K, ∫ ω, B k ω ∂P := by
        rw [integral_add hAi (integrable_finsetSum _ fun k _ ↦ hBi k),
          integral_finsetSum _ fun k _ ↦ hBi k]
    _ ≤ _ := add_le_add hA (sum_le_sum fun k _ ↦ hB k)

/-- The link bounds of the chaining inequality, summed over the scales `k < K`, are at most twice
the entropy integral up to `ε`: `ε / 2ᵏ (log N(ε / 2ᵏ))^{1/2}` is at most twice the integral of
the antitone `H^{1/2}` over `(ε / 2ᵏ⁺¹, ε / 2ᵏ]`. -/
private theorem sum_ofReal_le_entropyIntegral
    (hN : ∀ x, 0 < x → canonicalCoveringNumber f P x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ range K, ENNReal.ofReal
        (ε / 2 ^ k * √(Real.log (canonicalCoveringNumber f P (ε / 2 ^ k)).toNat)) ≤
      2 * entropyIntegral f P (ENNReal.ofReal ε) := by
  have hscale (k : ℕ) : ENNReal.ofReal
      (ε / 2 ^ k * √(Real.log (canonicalCoveringNumber f P (ε / 2 ^ k)).toNat)) ≤
        2 * ∫⁻ x in Ioc (ε / 2 ^ (k + 1)) (ε / 2 ^ k), sqrtEntropy f P x := by
    set r := ε / 2 ^ k
    have hr : 0 < r := by positivity
    have hlow : ∫⁻ _ in Ioc (r / 2) r, sqrtEntropy f P r ≤
        ∫⁻ x in Ioc (ε / 2 ^ (k + 1)) (ε / 2 ^ k), sqrtEntropy f P x := by
      rw [show ε / 2 ^ (k + 1) = r / 2 by rw [pow_succ, div_div]]
      exact setLIntegral_mono' measurableSet_Ioc fun x hx ↦ sqrtEntropy_antitone hx.2
    calc ENNReal.ofReal (r * √(Real.log (canonicalCoveringNumber f P r).toNat))
        = 2 * ∫⁻ _ in Ioc (r / 2) r, sqrtEntropy f P r := by
          rw [setLIntegral_const, Real.volume_Ioc, sqrtEntropy_of_ne_top (hN r hr), sub_half,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ k ∈ range K, 2 * ∫⁻ x in Ioc (ε / 2 ^ (k + 1)) (ε / 2 ^ k), sqrtEntropy f P x :=
        sum_le_sum fun k _ ↦ hscale k
    _ = 2 * ∫⁻ x in Ioc (ε / 2 ^ K) ε, sqrtEntropy f P x := by
        have ha : Antitone fun k : ℕ ↦ ε / 2 ^ k := fun _ _ hkl ↦
          div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ one_le_two hkl)
        rw [← mul_sum, sum_lintegral_Ioc_of_antitone _ ha, pow_zero, div_one]
    _ ≤ _ := by
        rw [entropyIntegral_def]
        gcongr 2 * ?_
        refine lintegral_mono_set fun x hx ↦ ?_
        exact ⟨(div_pos hε (by positivity)).trans hx.1, ENNReal.ofReal_le_ofReal hx.2⟩

/-- The increments of `-X` are those of `X` with the indices swapped, so they are sub-Gaussian
with the same variance proxies. -/
private theorem hasSubgaussianMGF_neg_sub
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    (s t : T) :
    HasSubgaussianMGF (fun ω ↦ -X s ω - -X t ω) (canonicalDist f P s t ^ 2).toNNReal P := by
  rw [canonicalDist_comm]
  exact (hX t s).congr (ae_of_all _ fun ω ↦ by ring)

/-- If a finite set `G` of pairs contains each pair of `F` and its swap, the expected maximum of
`|X t − X s|` over `F` is at most the expected maximum of `X t − X s` over `G`. -/
private theorem integral_sup'_abs_sub_le
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {F G : Finset (T × T)} (hF : F.Nonempty) (hG : G.Nonempty)
    (hFG : ∀ p ∈ F, p ∈ G ∧ p.swap ∈ G) :
    ∫ ω, F.sup' hF (fun p ↦ |X p.2 ω - X p.1 ω|) ∂P ≤
      ∫ ω, G.sup' hG (fun p ↦ X p.2 ω - X p.1 ω) ∂P := by
  refine integral_mono (integrable_finset_sup' hF fun p _ ↦ (hX p.2 p.1).integrable.abs)
    (integrable_sup'_sub hX hG _ _) fun ω ↦ sup'_le _ _ fun p hp ↦ abs_le'.mpr ⟨?_, ?_⟩
  · exact le_sup'_of_le _ (hFG p hp).1 le_rfl
  · exact le_sup'_of_le _ (hFG p hp).2 (by simp)

/-- Over a finite set of pairs at canonical distance `0`, the increments of `X` vanish almost
surely, so the expected maximum of their absolute values is `0`. -/
private theorem integral_sup'_abs_sub_eq_zero
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {F : Finset (T × T)} (hF : F.Nonempty) (hd : ∀ p ∈ F, canonicalDist f P p.1 p.2 = 0) :
    ∫ ω, F.sup' hF (fun p ↦ |X p.2 ω - X p.1 ω|) ∂P = 0 := by
  have hae : ∀ᵐ ω ∂P, ∀ p ∈ F, X p.2 ω - X p.1 ω = 0 := by
    refine (Filter.eventually_all_finset F).2 fun p hp ↦ ?_
    have h := hX p.2 p.1
    rw [canonicalDist_comm, hd p hp, zero_pow two_ne_zero, Real.toNNReal_zero] at h
    exact h.ae_eq_zero_of_hasSubgaussianMGF_zero
  exact integral_eq_zero_of_ae <| hae.mono fun ω hω ↦ le_antisymm
    (sup'_le _ _ fun p hp ↦ by simp [hω p hp]) (le_sup'_of_le _ hF.choose_spec (abs_nonneg _))

/-- **Passing through centres.** For every map `π₀ : T → T` and every finite nonempty set `G` of
pairs, the expected maximum of `X t − X s` over `G` is at most the sum of the expected maxima of
`X t − X (π₀ t)`, of `X (π₀ t) − X (π₀ s)` and of `−X s − (−X (π₀ s))`. -/
private theorem integral_sup'_sub_le_add_add
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {G : Finset (T × T)} (hG : G.Nonempty) (π₀ : T → T) :
    ∫ ω, G.sup' hG (fun p ↦ X p.2 ω - X p.1 ω) ∂P ≤
      ∫ ω, G.sup' hG (fun p ↦ X p.2 ω - X (π₀ p.2) ω) ∂P +
        ∫ ω, G.sup' hG (fun p ↦ X (π₀ p.2) ω - X (π₀ p.1) ω) ∂P +
        ∫ ω, G.sup' hG (fun p ↦ -X p.1 ω - -X (π₀ p.1) ω) ∂P := by
  set A₁ : Ω → ℝ := fun ω ↦ G.sup' hG fun p ↦ X p.2 ω - X (π₀ p.2) ω
  set A₂ : Ω → ℝ := fun ω ↦ G.sup' hG fun p ↦ X (π₀ p.2) ω - X (π₀ p.1) ω
  set A₃ : Ω → ℝ := fun ω ↦ G.sup' hG fun p ↦ -X p.1 ω - -X (π₀ p.1) ω
  have hA₁ : Integrable A₁ P := integrable_sup'_sub hX hG _ _
  have hA₂ : Integrable A₂ P := integrable_sup'_sub hX hG _ _
  have hA₃ : Integrable A₃ P := integrable_sup'_sub (hasSubgaussianMGF_neg_sub hX) hG _ _
  -- `X t − X s = (X t − X (π₀ t)) + (X (π₀ t) − X (π₀ s)) + (−X s − (−X (π₀ s)))`.
  have hle (ω : Ω) : G.sup' hG (fun p ↦ X p.2 ω - X p.1 ω) ≤ A₁ ω + A₂ ω + A₃ ω := by
    refine sup'_le _ _ fun p hp ↦ ?_
    have h₁ : X p.2 ω - X (π₀ p.2) ω ≤ A₁ ω := le_sup'_of_le _ hp le_rfl
    have h₂ : X (π₀ p.2) ω - X (π₀ p.1) ω ≤ A₂ ω := le_sup'_of_le _ hp le_rfl
    have h₃ : -X p.1 ω - -X (π₀ p.1) ω ≤ A₃ ω := le_sup'_of_le _ hp le_rfl
    linarith
  calc _ ≤ ∫ ω, (A₁ ω + A₂ ω + A₃ ω) ∂P :=
        integral_mono (integrable_sup'_sub hX hG _ _) ((hA₁.add hA₂).add hA₃) hle
    _ = _ := by
        rw [integral_add (f := fun ω ↦ A₁ ω + A₂ ω) (hA₁.add hA₂) hA₃, integral_add hA₁ hA₂]

/-- **The chaining inequality.** Let `π₀` send every point of `T` to a centre in a set `C₀` of
at most `N(ε)` points, at canonical distance at most `2 ε`. If the covering numbers are finite at
every positive radius, the expected maximum over a finite family of the increments
`X t − X (π₀ t)` is at most `12 J(ε)`. -/
private theorem ofReal_integral_sup'_sub_centre_le_entropyIntegral [IsProbabilityMeasure P]
    (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    (hN : ∀ x, 0 < x → canonicalCoveringNumber f P x ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    {C₀ : Finset T} (hC₀ : (C₀.card : ℕ∞) ≤ canonicalCoveringNumber f P ε) {π₀ : T → T}
    (hπ₀C : ∀ t, π₀ t ∈ C₀) (hπ₀ : ∀ t, canonicalDist f P t (π₀ t) ≤ 2 * ε)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (τ : ι → T) :
    ENNReal.ofReal (∫ ω, s.sup' hs (fun j ↦ X (τ j) ω - X (π₀ (τ j)) ω) ∂P) ≤
      12 * entropyIntegral f P (ENNReal.ofReal ε) := by
  -- Minimal covers `C k` at the radii `ε / 2ᵏ`, with nearest-centre maps `p k`.
  have hNk (k : ℕ) : canonicalCoveringNumber f P (ε / 2 ^ k) ≠ ⊤ := hN _ (by positivity)
  choose C hCcov hCcard using fun k ↦ exists_cover_card_eq_canonicalCoveringNumber (hNk k)
  choose p hpC hpd using hCcov
  set m : ℕ → ℕ := fun k ↦ (canonicalCoveringNumber f P (ε / 2 ^ k)).toNat
  have hCm (k : ℕ) : (C k).card = m k := by simp [m, ← hCcard k]
  -- Scale `0` is `π₀` with centres `C₀`; scale `k + 1` is `p k` with centres `C k`.
  let q : ℕ → T → T := fun | 0 => π₀ | k + 1 => p k
  let D : ℕ → Finset T := fun | 0 => C₀ | k + 1 => C k
  have hqD (k : ℕ) (t : T) : q k t ∈ D k := by
    rcases k with _ | k
    exacts [hπ₀C t, hpC k t]
  have hq (k : ℕ) (t : T) : canonicalDist f P t (q k t) ≤ 2 * ε / 2 ^ k := by
    rcases k with _ | k
    · simpa using hπ₀ t
    · calc canonicalDist f P t (p k t) ≤ ε / 2 ^ k := hpd k t
        _ = 2 * ε / 2 ^ (k + 1) := by rw [pow_succ]; field_simp
  have hm (k : ℕ) : (D (k + 1)).card ≤ m k ∧ (D k).card ≤ m k := by
    refine ⟨(hCm k).le, ?_⟩
    rcases k with _ | k
    · simpa [m] using ENat.toNat_le_toNat hC₀ (by simpa using hNk 0)
    · exact (hCm k).le.trans (ENat.toNat_le_toNat (canonicalCoveringNumber_antitone
        (div_le_div_of_nonneg_left hε.le (by positivity)
          (pow_le_pow_right₀ one_le_two k.le_succ))) (hNk _))
  -- Let the depth `K` of the chain grow: the remainder vanishes since `s` is finite.
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  set c := 2 * ε * √(2 * Real.log s.card)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (c / η) one_lt_two
  have htail : 2 * ε / 2 ^ K * √(2 * Real.log s.card) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by exact_mod_cast hη)] at hK
    linarith
  calc _ ≤ ENNReal.ofReal (2 * ε / 2 ^ K * √(2 * Real.log s.card) +
        ∑ k ∈ range K, 6 * (ε / 2 ^ k * √(Real.log (m k)))) :=
        ENNReal.ofReal_le_ofReal (integral_sup'_sub_le_sum hf hX hε.le hqD hq hm hs τ K)
    _ = ENNReal.ofReal (2 * ε / 2 ^ K * √(2 * Real.log s.card)) +
        6 * ∑ k ∈ range K, ENNReal.ofReal (ε / 2 ^ k * √(Real.log (m k))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ← mul_sum,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6 by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    _ ≤ η + 6 * (2 * entropyIntegral f P (ENNReal.ofReal ε)) := by
        gcongr
        · exact (ENNReal.ofReal_le_ofReal htail).trans_eq ENNReal.ofReal_coe_nnreal
        · exact sum_ofReal_le_entropyIntegral hN hε K
    _ = _ := by rw [← mul_assoc, add_comm]; norm_num


/-- **Dudley's entropy bound** for the supremum of a process with sub-Gaussian increments: if every
increment `X s − X t` is sub-Gaussian with variance proxy `d(s, t)²` for the canonical pseudometric
`d` of a second-order field `f`, then for every point `c` and every finite nonempty `F ⊆ T`,
`E max_{t ∈ F} (X t − X c) ≤ 12 ∫_0^{diam T / 2} H(ε)^{1/2} dε`, as an inequality in `ℝ≥0∞` with
`H(ε) = log N(ε)` the metric entropy of `T` for `d`. -/
theorem ofReal_integral_sup'_sub_le_entropyIntegral_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {F : Finset T} (hF : F.Nonempty) (c : T) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X c ω) ∂P) ≤
      12 * entropyIntegral f P (canonicalDiam f P / 2) := by
  rcases eq_top_or_lt_top (entropyIntegral f P (canonicalDiam f P / 2)) with hJ | hJ
  · simp [hJ]
  have hN (x : ℝ) (hx : 0 < x) :=
    (canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top hJ hx).ne
  have hD := hf.canonicalDiam_lt_top_of_entropyIntegral_lt_top hJ
  have : Nonempty T := ⟨c⟩
  -- Chain from the single centre `c` at any radius `≥ diam T`.
  have key (ε : ℝ) (hε : 0 < ε) (hDε : canonicalDiam f P ≤ ENNReal.ofReal (2 * ε)) :
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X c ω) ∂P) ≤
        12 * entropyIntegral f P (ENNReal.ofReal ε) :=
    ofReal_integral_sup'_sub_centre_le_entropyIntegral hf hX hN hε (C₀ := {c})
      (by simpa using one_le_canonicalCoveringNumber ε) (fun _ ↦ mem_singleton_self c)
      (fun t ↦ canonicalDist_le_of_canonicalDiam_le (by positivity) hDε t c) hF id
  rcases eq_or_ne (canonicalDiam f P) 0 with hD0 | hD0
  · -- A zero diameter: every radius is at least the diameter.
    have h := key 1 one_pos (by simp [hD0])
    rwa [entropyIntegral_eq_of_canonicalDiam_le (by simp [hD0]),
      ← entropyIntegral_eq_of_canonicalDiam_le (δ := canonicalDiam f P / 2)
        (by rw [hD0, ENNReal.zero_div])] at h
  · have hpos : 0 < (canonicalDiam f P).toReal := ENNReal.toReal_pos hD0 hD.ne
    have h := key _ (half_pos hpos) (by rw [mul_div_cancel₀ _ two_ne_zero,
      ENNReal.ofReal_toReal hD.ne])
    rwa [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hD.ne,
      ENNReal.ofReal_ofNat] at h

/-- The expected maximum, over a finite set of pairs at canonical distance at most `δ`, of the
increments of `X` between nearest centres of a minimal `δ`-cover is at most `6 J(δ)`. -/
private theorem ofReal_integral_sup'_sub_cover_le [IsProbabilityMeasure P]
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    (hf : IsSecondOrderField f P) {δ : ℝ} (hδ : 0 < δ) {C₀ : Finset T}
    (hC₀ : (C₀.card : ℕ∞) = canonicalCoveringNumber f P δ) {π₀ : T → T}
    (hπ₀C : ∀ t, π₀ t ∈ C₀) (hπ₀ : ∀ t, canonicalDist f P t (π₀ t) ≤ δ)
    {G : Finset (T × T)} (hG : G.Nonempty) (hGδ : ∀ p ∈ G, canonicalDist f P p.1 p.2 ≤ δ) :
    ENNReal.ofReal (∫ ω, G.sup' hG (fun p ↦ X (π₀ p.2) ω - X (π₀ p.1) ω) ∂P) ≤
      6 * entropyIntegral f P (ENNReal.ofReal δ) := by
  have hNδ : canonicalCoveringNumber f P δ ≠ ⊤ := hC₀ ▸ ENat.natCast_ne_top _
  have hdist (p : T × T) (hp : p ∈ G) : canonicalDist f P (π₀ p.2) (π₀ p.1) ≤ 3 * δ := by
    calc _ ≤ canonicalDist f P (π₀ p.2) p.2 + canonicalDist f P p.2 (π₀ p.1) :=
          hf.canonicalDist_triangle ..
      _ ≤ canonicalDist f P (π₀ p.2) p.2 + (canonicalDist f P p.2 p.1 +
            canonicalDist f P p.1 (π₀ p.1)) := by gcongr; exact hf.canonicalDist_triangle ..
      _ ≤ δ + (δ + δ) := by
          gcongr
          · rw [canonicalDist_comm]
            exact hπ₀ _
          · rw [canonicalDist_comm]
            exact hGδ p hp
          · exact hπ₀ _
      _ = 3 * δ := by ring
  have hcard : (C₀ ×ˢ C₀).card ≤ (canonicalCoveringNumber f P δ).toNat ^ 2 := by
    rw [card_product, ← sq, ← hC₀, ENat.toNat_natCast]
  have h := integral_sup'_sub_le_of_card_le_sq hX hG (by positivity) hdist
    (fun p _ ↦ mem_product.mpr ⟨hπ₀C _, hπ₀C _⟩) hcard
  calc _ ≤ ENNReal.ofReal (6 * (√(Real.log (canonicalCoveringNumber f P δ).toNat) * δ)) :=
        ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))
    _ = 6 * (sqrtEntropy f P δ * ENNReal.ofReal δ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), sqrtEntropy_of_ne_top hNδ]
    _ ≤ _ := by
        gcongr
        exact mul_ofReal_le_entropyIntegral le_rfl fun x hx ↦ sqrtEntropy_antitone hx.2

/-- **Dudley's entropy bound** for the modulus of continuity of a process with sub-Gaussian
increments: if every increment `X s − X t` is sub-Gaussian with variance proxy `d(s, t)²` for the
canonical pseudometric `d` of a second-order field `f`, then for every `δ` and every finite
nonempty set `F` of pairs at canonical distance at most `δ`,
`E max_{(s, t) ∈ F} |X t − X s| ≤ 30 ∫_0^δ H(ε)^{1/2} dε`, as an inequality in `ℝ≥0∞` with
`H(ε) = log N(ε)` the metric entropy of `T` for `d`. -/
theorem ofReal_integral_sup'_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF
    [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {δ : ℝ} {F : Finset (T × T)} (hF : F.Nonempty)
    (hFδ : ∀ p ∈ F, canonicalDist f P p.1 p.2 ≤ δ) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun p ↦ |X p.2 ω - X p.1 ω|) ∂P) ≤
      30 * entropyIntegral f P (ENNReal.ofReal δ) := by
  classical
  rcases le_or_gt δ 0 with hδ | hδ
  · -- For `δ ≤ 0` the pairs are at canonical distance `0`.
    rw [integral_sup'_abs_sub_eq_zero hX hF fun p hp ↦ le_antisymm ((hFδ p hp).trans hδ)
      (canonicalDist_nonneg ..)]
    simp
  rcases eq_top_or_lt_top (entropyIntegral f P (ENNReal.ofReal δ)) with hJ | hJ
  · simp [hJ]
  have hN (x : ℝ) (hx : 0 < x) : canonicalCoveringNumber f P x ≠ ⊤ := fun htop ↦ hJ.ne
    (entropyIntegral_eq_top_of_canonicalCoveringNumber_eq_top (by simpa using hδ) hx htop)
  -- Symmetrize `F`, so that the absolute values become a one-sided maximum.
  set G := F ∪ F.image Prod.swap
  have hG : G.Nonempty := hF.mono subset_union_left
  have hFG (p : T × T) (hp : p ∈ F) : p ∈ G ∧ p.swap ∈ G :=
    ⟨mem_union_left _ hp, mem_union_right _ (mem_image_of_mem Prod.swap hp)⟩
  have hGδ (p : T × T) (hp : p ∈ G) : canonicalDist f P p.1 p.2 ≤ δ := by
    rcases mem_union.mp hp with hp | hp
    · exact hFδ p hp
    · obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
      rw [canonicalDist_comm]
      exact hFδ p' hp'
  -- Pass through the nearest centres of a minimal `δ`-cover.
  obtain ⟨C₀, hC₀cov, hC₀card⟩ := exists_cover_card_eq_canonicalCoveringNumber (hN δ hδ)
  choose π₀ hπ₀C hπ₀ using hC₀cov
  have hC₀' : (C₀.card : ℕ∞) ≤ canonicalCoveringNumber f P (δ / 2) :=
    hC₀card ▸ canonicalCoveringNumber_antitone (half_le_self hδ.le)
  have hπ₀' (t : T) : canonicalDist f P t (π₀ t) ≤ 2 * (δ / 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hπ₀ t
  have hJ2 : 12 * entropyIntegral f P (ENNReal.ofReal (δ / 2)) ≤
      12 * entropyIntegral f P (ENNReal.ofReal δ) := by
    gcongr
    exact entropyIntegral_mono (ENNReal.ofReal_le_ofReal (half_le_self hδ.le))
  have h₁ := (ofReal_integral_sup'_sub_centre_le_entropyIntegral hf hX hN (half_pos hδ) hC₀'
    hπ₀C hπ₀' hG Prod.snd).trans hJ2
  have h₂ := ofReal_integral_sup'_sub_cover_le hX hf hδ hC₀card hπ₀C hπ₀ hG hGδ
  have h₃ := (ofReal_integral_sup'_sub_centre_le_entropyIntegral hf (hasSubgaussianMGF_neg_sub hX)
    hN (half_pos hδ) hC₀' hπ₀C hπ₀' hG Prod.fst).trans hJ2
  calc _ ≤ ENNReal.ofReal (∫ ω, G.sup' hG (fun p ↦ X p.2 ω - X (π₀ p.2) ω) ∂P +
        ∫ ω, G.sup' hG (fun p ↦ X (π₀ p.2) ω - X (π₀ p.1) ω) ∂P +
        ∫ ω, G.sup' hG (fun p ↦ -X p.1 ω - -X (π₀ p.1) ω) ∂P) :=
        ENNReal.ofReal_le_ofReal ((integral_sup'_abs_sub_le hX hF hG hFG).trans
          (integral_sup'_sub_le_add_add hX hG π₀))
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add h₁ h₂)) h₃)
    _ = _ := by rw [← add_mul, ← add_mul]; norm_num

/-- **Dudley's modulus bound over a countable set of pairs**, for a process with sub-Gaussian
increments: if every increment `X s − X t` is sub-Gaussian with variance proxy `d(s, t)²` for the
canonical pseudometric `d` of a second-order field `f`, then for every countable set `R ⊆ T × T`
of pairs at canonical distance at most `δ`,
`E sup_{(s, t) ∈ R} |X t − X s| ≤ 30 ∫_0^δ H(ε)^{1/2} dε`, as a lower integral. -/
theorem lintegral_iSup_enorm_sub_le_entropyIntegral_of_hasSubgaussianMGF
    [IsProbabilityMeasure P] (hf : IsSecondOrderField f P)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (canonicalDist f P s t ^ 2).toNNReal P)
    {R : Set (T × T)} (hR : R.Countable) {δ : ℝ}
    (hRδ : ∀ p ∈ R, canonicalDist f P p.1 p.2 ≤ δ) :
    ∫⁻ ω, ⨆ p ∈ R, ‖X p.2 ω - X p.1 ω‖ₑ ∂P ≤ 30 * entropyIntegral f P (ENNReal.ofReal δ) := by
  have := hR.to_subtype
  set g : R → Ω → ℝ≥0∞ := fun p ω ↦ ‖X p.val.2 ω - X p.val.1 ω‖ₑ
  have hg (p : R) : AEMeasurable (g p) P := (hX _ _).integrable.aemeasurable.eNorm
  -- Monotone convergence over the finite subsets of `R`.
  have hsup (ω : Ω) : ⨆ p ∈ R, ‖X p.2 ω - X p.1 ω‖ₑ = ⨆ F : Finset R, ⨆ p ∈ F, g p ω := by
    rw [← iSup_eq_iSup_finset, iSup_subtype']
  simp only [hsup]
  have hgF (F : Finset R) : AEMeasurable (fun ω ↦ ⨆ p ∈ F, g p ω) P := by
    simpa only [Finset.mem_coe] using
      AEMeasurable.biSup (F : Set R) F.countable_toSet fun p _ ↦ hg p
  rw [lintegral_iSup_directed hgF
    (Monotone.directed_le fun F G (hFG : F ⊆ G) ω ↦ biSup_mono fun p hp ↦ hFG hp)]
  refine iSup_le fun F ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  -- On a finite nonempty `F`, this is Dudley's bound for processes with sub-Gaussian increments.
  set F' := F.map (Function.Embedding.subtype (· ∈ R))
  have hF' : F'.Nonempty := hF.map
  have hpt (ω : Ω) : ⨆ p ∈ F, g p ω =
      ENNReal.ofReal (F'.sup' hF' fun p ↦ |X p.2 ω - X p.1 ω|) := by
    refine le_antisymm (iSup₂_le fun p hp ↦ ?_) ?_
    · rw [show g p ω = ENNReal.ofReal |X p.val.2 ω - X p.val.1 ω| from Real.eNorm_eq_ofReal_abs _]
      exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun q : T × T ↦ |X q.2 ω - X q.1 ω|)
        (Finset.mem_map_of_mem (Function.Embedding.subtype (· ∈ R)) hp))
    obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup' hF' fun q : T × T ↦ |X q.2 ω - X q.1 ω|
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    rw [heq, ← Real.eNorm_eq_ofReal_abs]
    exact le_iSup₂ (f := fun p _ ↦ g p ω) p hp
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finset_sup' hF' fun p _ ↦ (hX p.2 p.1).integrable.abs)
    (ae_of_all _ fun ω ↦ (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |X p.2 ω - X p.1 ω|)
      hF'.choose_spec))]
  exact ofReal_integral_sup'_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF hf hX hF'
    fun p hp ↦ by
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
      exact hRδ q q.property

end TauCeti

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- An increment `(f s − E f s) − (f t − E f t)` of the centred version of a Gaussian field is
sub-Gaussian with variance proxy the squared canonical distance `d(s, t)²` of `f`. -/
theorem hasSubgaussianMGF_sub_integral_sub (hf : IsGaussianProcess f P) (s t : T) :
    HasSubgaussianMGF (fun ω ↦ (f s ω - P[f s]) - (f t ω - P[f t]))
      (canonicalDist f P s t ^ 2).toNNReal P := by
  have := hf.isProbabilityMeasure
  set c := P[f s] - P[f t]
  have hlaw := (hf.hasGaussianLaw_fun_sub (s := s) (t := t)).hasLaw_gaussianReal
  have hmean : P[fun ω ↦ f s ω - f t ω] = c :=
    integral_sub (hf.hasGaussianLaw_eval s).integrable (hf.hasGaussianLaw_eval t).integrable
  rw [hmean] at hlaw
  -- Subtracting the mean `c` of the increment centres its Gaussian law.
  have hcen : HasLaw (fun ω ↦ (f s ω - P[f s]) - (f t ω - P[f t]))
      (gaussianReal 0 Var[fun ω ↦ f s ω - f t ω; P].toNNReal) P := by
    simpa only [sub_self, c, sub_sub_sub_comm] using gaussianReal_sub_const hlaw c
  refine hcen.hasSubgaussianMGF.mono (Real.toNNReal_le_toNNReal ?_)
  rw [hf.isSecondOrderField.canonicalDist_sq_eq_variance_add]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- An increment `f s − f t` of a Gaussian field whose values at `s` and `t` have the same mean is
centred Gaussian with variance `d(s, t)²`, so it is sub-Gaussian with variance proxy the squared
canonical distance. -/
theorem hasSubgaussianMGF_fun_sub (hf : IsGaussianProcess f P) {s t : T}
    (hst : P[f s] = P[f t]) :
    HasSubgaussianMGF (fun ω ↦ f s ω - f t ω) (canonicalDist f P s t ^ 2).toNNReal P := by
  have h := hf.hasSubgaussianMGF_sub_integral_sub s t
  rw [hst] at h
  simpa only [sub_sub_sub_cancel_right] using h

/-- **Dudley's entropy bound** for the supremum of a centred Gaussian field: for every finite
nonempty `F ⊆ T`, `E max_F f ≤ 12 ∫_0^{diam T / 2} H(ε)^{1/2} dε`, as an inequality in `ℝ≥0∞`
with `H(ε) = log N(ε)` the metric entropy of `T` for the canonical pseudometric. -/
theorem ofReal_integral_sup'_le_entropyIntegral (hf : IsGaussianProcess f P)
    (h0 : ∀ t, P[f t] = 0) {F : Finset T} (hF : F.Nonempty) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) ≤
      12 * entropyIntegral f P (canonicalDiam f P / 2) := by
  have := hf.isProbabilityMeasure
  have hX (s t : T) := hf.hasSubgaussianMGF_fun_sub (s := s) (t := t) (by rw [h0, h0])
  obtain ⟨c, -⟩ := id hF
  -- Centre the maximum at `c`, whose value has mean `0`.
  have hsplit (ω : Ω) : F.sup' hF (fun t ↦ f t ω) =
      F.sup' hF (fun t ↦ f t ω - f c ω) + f c ω := by
    rw [Finset.sup'_add]
    simp
  simp only [hsplit]
  rw [integral_add (by exact integrable_sup'_sub hX hF id fun _ ↦ c)
    (hf.hasGaussianLaw_eval c).integrable, h0, add_zero]
  exact ofReal_integral_sup'_sub_le_entropyIntegral_of_hasSubgaussianMGF hf.isSecondOrderField hX
    hF c

/-- **Dudley's entropy bound** for the modulus of continuity of a Gaussian field with constant
mean: for every `δ` and every finite nonempty set `F` of pairs at canonical distance at most `δ`,
`E max_{(s, t) ∈ F} |f t − f s| ≤ 30 ∫_0^δ H(ε)^{1/2} dε`, as an inequality in `ℝ≥0∞` with
`H(ε) = log N(ε)` the metric entropy of `T` for the canonical pseudometric. -/
theorem ofReal_integral_sup'_abs_sub_le_entropyIntegral (hf : IsGaussianProcess f P)
    (hmean : ∀ s t, P[f s] = P[f t]) {δ : ℝ} {F : Finset (T × T)} (hF : F.Nonempty)
    (hFδ : ∀ p ∈ F, canonicalDist f P p.1 p.2 ≤ δ) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun p ↦ |f p.2 ω - f p.1 ω|) ∂P) ≤
      30 * entropyIntegral f P (ENNReal.ofReal δ) := by
  have := hf.isProbabilityMeasure
  exact ofReal_integral_sup'_abs_sub_le_entropyIntegral_of_hasSubgaussianMGF hf.isSecondOrderField
    (fun s t ↦ hf.hasSubgaussianMGF_fun_sub (hmean s t)) hF hFδ

/-- **Dudley's modulus bound over a countable set of pairs.** For a Gaussian field and a
countable set `R ⊆ T × T` of pairs at canonical distance at most `δ`, the expected supremum over
`R` of the increments of the centred field is at most `30 J(δ)`:
`E sup_{(s, t) ∈ R} |(f t − E f t) − (f s − E f s)| ≤ 30 ∫_0^δ H(ε)^{1/2} dε`. -/
theorem lintegral_iSup_enorm_sub_le_entropyIntegral (hf : IsGaussianProcess f P)
    {R : Set (T × T)} (hR : R.Countable) {δ : ℝ}
    (hRδ : ∀ p ∈ R, canonicalDist f P p.1 p.2 ≤ δ) :
    ∫⁻ ω, ⨆ p ∈ R, ‖(f p.2 ω - P[f p.2]) - (f p.1 ω - P[f p.1])‖ₑ ∂P ≤
      30 * entropyIntegral f P (ENNReal.ofReal δ) :=
  have := hf.isProbabilityMeasure
  lintegral_iSup_enorm_sub_le_entropyIntegral_of_hasSubgaussianMGF hf.isSecondOrderField
    hf.hasSubgaussianMGF_sub_integral_sub hR hRδ

end ProbabilityTheory.IsGaussianProcess

namespace TauCeti

open ProbabilityTheory

/-- **Dudley's entropy bound**: there is an absolute constant `K > 0` such that, for every
centred Gaussian field `f`, the expected maximum over every finite nonempty `F ⊆ T` is at most
`K ∫_0^{diam T / 2} H(ε)^{1/2} dε`, and for every `δ > 0` the expected maximum of `|f t − f s|`
over every finite nonempty set of pairs at canonical distance at most `δ` is at most
`K ∫_0^δ H(ε)^{1/2} dε`. One may take `K = 30`
(`ProbabilityTheory.IsGaussianProcess.ofReal_integral_sup'_le_entropyIntegral` and
`ProbabilityTheory.IsGaussianProcess.ofReal_integral_sup'_abs_sub_le_entropyIntegral`). -/
theorem dudley_entropy_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω T : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (f : T → Ω → ℝ), IsGaussianProcess f P → (∀ t, P[f t] = 0) →
      (∀ (F : Finset T) (hF : F.Nonempty),
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) ≤
          ENNReal.ofReal K * entropyIntegral f P (canonicalDiam f P / 2)) ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (F : Finset (T × T)) (hF : F.Nonempty),
        (∀ p ∈ F, canonicalDist f P p.1 p.2 ≤ δ) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun p ↦ |f p.2 ω - f p.1 ω|) ∂P) ≤
          ENNReal.ofReal K * entropyIntegral f P (ENNReal.ofReal δ) :=
  ⟨30, by norm_num, fun _ _ _ _ _ _ hf h0 ↦ by
    rw [ENNReal.ofReal_ofNat]
    refine ⟨fun F hF ↦ (hf.ofReal_integral_sup'_le_entropyIntegral h0 hF).trans ?_,
      fun δ _ F hF hFδ ↦
        hf.ofReal_integral_sup'_abs_sub_le_entropyIntegral (fun s t ↦ by rw [h0, h0]) hF hFδ⟩
    gcongr
    norm_num⟩

end TauCeti
