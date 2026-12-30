/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.ValueAtZero
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.MeasurePreserving

/-!
# The Klein–Gordon fundamental solution as a Riesz series

On Minkowski space `ℝ × E`, `n = dim E ≥ 1`, a fundamental solution of the Klein–Gordon operator
`□ + m²`, `□ = ∂ₜ² - Δ`, supported in the closed future cone is the series of Riesz distributions

`R^m = ∑ₖ (-m²)ᵏ R(2 + 2k)`.

It telescopes under `□ + m²` by the recursion `□R(α + 2) = R(α)`, which leaves `R(0) = δ₀`. This
file proves that the series converges and that `R^m` is a fundamental solution with support in the
closed future cone; space carries its Lebesgue measure, for which `R(0) = δ₀`. The parameter `m` is
any complex number: for real `m` this is the Klein–Gordon operator of mass `m`, and for `m = iκ`
the operator `□ - κ²`.

Two objects are defined. `TauCeti.Minkowski.kleinGordonRieszPairing μ m φ` is the distribution `R^m`
applied to a test function `φ`, in every dimension. `TauCeti.Minkowski.kleinGordonRiesz m` is the
series of the Riesz functions, summed pointwise. The terms with `2k ≥ n` are continuous functions
whose series converges locally uniformly, so the two differ only through the finitely many
distributions `R(2 + 2k)` with `2k < n`; for `n ≤ 2` all terms are locally integrable, and `R^m` is
the locally integrable function `kleinGordonRiesz m`.

## Main definitions

* `TauCeti.Minkowski.kleinGordonRiesz m p`: the pointwise sum `∑ₖ (-m²)ᵏ R(2 + 2k)(p)`.
* `TauCeti.Minkowski.kleinGordonRieszPairing μ m φ`: the distribution `R^m` applied to `φ`, the sum
  `∑ₖ (-m²)ᵏ R(2 + 2k)[φ]`.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `hasSum_kleinGordonRiesz`: the series of functions converges at every point.
* `hasSumLocallyUniformly_kleinGordonRiesz_sub_sum`: the series of the terms with `k ≥ K` converges
  locally uniformly, for every `K`; `continuous_rieszFunction_two_add`,
  `continuous_kleinGordonRiesz_sub_sum`: for `n ≤ 2K` these terms and their sum are continuous.
* `kleinGordonRiesz_of_norm_lt`: in the open future cone
  `R^m = ½ (2πγ)^ν E_ν(m²γ)`, with `ν = (1 - n)/2`, `γ = t² - ‖x‖²` and `E_ν` the entire function
  `Complex.besselJEntire ν`; `kleinGordonRiesz_of_finrank_eq_one`: for `n = 1` this is
  `½ J₀(m √γ)`.
* `locallyIntegrable_kleinGordonRiesz`: for `n ≤ 2` the function `R^m` is locally integrable.
* `hasSum_kleinGordonRieszPairing`: the series of distributions converges on every test function,
  and on every continuous compactly supported function.
* `kleinGordonRieszPairing_eq_sum_add_integral`: `R^m` is the sum of `(-m²)ᵏ R(2 + 2k)`, `k < K`,
  and a continuous function, for `n ≤ 2K`; `kleinGordonRieszPairing_eq_integral`: for `n ≤ 2` it
  is the function `kleinGordonRiesz m`.
* `kleinGordonRieszPairing_eq_zero_of_notMem_tsupport`: `supp R^m ⊆ J⁺(0)`;
  `kleinGordonRieszPairing_neg_fst_eq_zero_of_notMem_tsupport`: the time reversal of `R^m` is
  supported in `J⁻(0)`.
* `kleinGordonRieszPairing_dAlembertian_add`: `(□ + m²) R^m = δ₀` in every dimension `n ≥ 1`,
  with Lebesgue measure on space.
* `integral_kleinGordonRiesz_mul`: for `n ≤ 2`, `∫ R^m (□φ + m²φ) = φ(0)`.
* `kleinGordonRieszPairing_dAlembertian_add_neg_fst`, `integral_kleinGordonRiesz_neg_fst_mul`: the
  same for the advanced solution, the time reversal of `R^m`.

## Implementation notes

As for `TauCeti.Minkowski.rieszPairing`, the definition of the pairing does not ask `φ` to be a test
function; the theorems about `□ + m²` do, and convergence needs only `φ` continuous with compact
support. Convergence comes from the decay of the Riesz constants,
`TauCeti.Minkowski.summable_pow_mul_norm_rieszConst_add_two_mul`, and the bound
`TauCeti.Minkowski.norm_rieszFunction_le_of_fst_le` of `R(α)` on a half-space `{t ≤ T}`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  EMS, 2007, Chapters 1 and 2.
* F. G. Friedlander, *The Wave Equation on a Curved Space-Time*, Cambridge University Press, 1975.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The series of functions -/

/-- The *Klein–Gordon Riesz series* `R^m(p) = ∑ₖ (-m²)ᵏ R(2 + 2k)(p)` on Minkowski space `ℝ × E`,
summed pointwise, with `R(α)` the Riesz function `TauCeti.Minkowski.rieszFunction`. For
`dim E ≤ 2` it is locally integrable and is a fundamental solution of `□ + m²`
(`TauCeti.Minkowski.integral_kleinGordonRiesz_mul`); for `dim E ≥ 3` the fundamental solution is the
distribution `TauCeti.Minkowski.kleinGordonRieszPairing`, not this function. -/
def kleinGordonRiesz (m : ℂ) (p : ℝ × E) : ℂ :=
  ∑' k : ℕ, (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p

/-- The defining formula `R^m(p) = ∑ₖ (-m²)ᵏ R(2 + 2k)(p)`. -/
theorem kleinGordonRiesz_def (m : ℂ) (p : ℝ × E) :
    kleinGordonRiesz m p = ∑' k : ℕ, (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p :=
  (rfl)

/-- The majorant of the Klein–Gordon Riesz series on the half-space `{t ≤ T}`: the `k`-th term is at
most `T (‖m‖² T²)ᵏ ‖C(2 + 2k, n)‖` once `2k ≥ n` and `T ≥ 1`. -/
private theorem norm_neg_sq_pow_mul_rieszFunction_le (m : ℂ) {k : ℕ} (hk : finrank ℝ E ≤ 2 * k)
    {T : ℝ} (hT : 1 ≤ T) {p : ℝ × E} (hp : p.1 ≤ T) :
    ‖(-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p‖ ≤
      T * ((‖m‖ ^ 2 * T ^ 2) ^ k * ‖rieszConst (finrank ℝ E) (2 + 2 * k)‖) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hk' : (finrank ℝ E : ℝ) ≤ 2 * k := by exact_mod_cast hk
  have hre : (2 + 2 * k : ℂ).re = 2 + 2 * k := by simp
  have hpow : T ^ ((2 + 2 * k : ℂ).re - finrank ℝ E - 1) ≤ T * (T ^ 2) ^ k := by
    rw [← pow_mul, ← pow_succ', ← Real.rpow_natCast, hre]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    push_cast
    linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]
  rw [norm_mul, norm_pow, norm_neg, norm_pow]
  calc (‖m‖ ^ 2) ^ k * ‖rieszFunction (2 + 2 * k) p‖
      ≤ (‖m‖ ^ 2) ^ k * (‖rieszConst (finrank ℝ E) (2 + 2 * k)‖ * (T * (T ^ 2) ^ k)) := by
        gcongr
        exact (norm_rieszFunction_le_of_fst_le (by rw [hre]; linarith) hT0 hp).trans
          (by gcongr)
    _ = _ := by rw [mul_pow]; ring

/-- The majorant of the Klein–Gordon Riesz series is summable. -/
private theorem summable_majorant (n : ℕ) (m : ℂ) (T : ℝ) (K : ℕ) :
    Summable fun k : ℕ ↦
      T * ((‖m‖ ^ 2 * T ^ 2) ^ (k + K) * ‖rieszConst n (2 + 2 * (k + K : ℕ))‖) :=
  ((summable_nat_add_iff K).2
    (summable_pow_mul_norm_rieszConst_add_two_mul n 2 (‖m‖ ^ 2 * T ^ 2))).mul_left T

/-- **The Klein–Gordon Riesz series converges** at every point of Minkowski space. -/
theorem hasSum_kleinGordonRiesz (m : ℂ) (p : ℝ × E) :
    HasSum (fun k : ℕ ↦ (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p) (kleinGordonRiesz m p) := by
  refine Summable.hasSum ((summable_nat_add_iff (finrank ℝ E)).1 ?_)
  exact .of_norm_bounded (summable_majorant (finrank ℝ E) m (max 1 p.1) (finrank ℝ E)) fun k ↦
    norm_neg_sq_pow_mul_rieszFunction_le m (by omega) (le_max_left _ _) (le_max_right _ _)

/-- **Locally uniform convergence of the Klein–Gordon Riesz series**: for every `K`, the series of
the terms `(-m²)ᵏ R(2 + 2k)` with `k ≥ K` converges locally uniformly on Minkowski space. The terms
are continuous for `2k ≥ dim E` (`TauCeti.Minkowski.continuous_rieszFunction_two_add`). -/
theorem hasSumLocallyUniformly_kleinGordonRiesz_sub_sum (m : ℂ) (K : ℕ) :
    HasSumLocallyUniformly
      (fun (k : ℕ) (p : ℝ × E) ↦ (-m ^ 2) ^ (k + K) * rieszFunction (2 + 2 * (k + K : ℕ)) p)
      (fun p ↦ kleinGordonRiesz m p -
        ∑ k ∈ Finset.range K, (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p) := by
  refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun p ↦
    ⟨{q | q.1 < |p.1| + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds
      ((le_abs_self p.1).trans_lt (lt_add_one _)), ?_⟩
  have hbound : ∀ᶠ k : ℕ in cofinite, ∀ q ∈ {q : ℝ × E | q.1 < |p.1| + 1},
      ‖(-m ^ 2) ^ (k + K) * rieszFunction (2 + 2 * (k + K : ℕ)) q‖ ≤ (|p.1| + 1) *
        ((‖m‖ ^ 2 * (|p.1| + 1) ^ 2) ^ (k + K) *
          ‖rieszConst (finrank ℝ E) (2 + 2 * (k + K : ℕ))‖) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (finrank ℝ E)] with k hk q hq
    exact norm_neg_sq_pow_mul_rieszFunction_le m (by omega) (by linarith [abs_nonneg p.1])
      (le_of_lt hq)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually
    (summable_majorant (finrank ℝ E) m (|p.1| + 1) K) hbound).congr_right fun q _ ↦ ?_
  exact ((hasSum_nat_add_iff' K).2 (hasSum_kleinGordonRiesz m q)).tsum_eq

/-- **Continuity of the terms of the Klein–Gordon Riesz series**: for `2k ≥ n`, `n = dim E`, the
Riesz function `R(2 + 2k)` is continuous. -/
theorem continuous_rieszFunction_two_add {k : ℕ} (hk : finrank ℝ E ≤ 2 * k) :
    Continuous (rieszFunction (E := E) (2 + 2 * k)) := by
  have hk' : (finrank ℝ E : ℝ) ≤ 2 * k := by exact_mod_cast hk
  exact continuous_rieszFunction (by simp; linarith)

/-- For `n ≤ 2K`, `n = dim E`, the Klein–Gordon Riesz series differs from its partial sum over
`k < K` by a continuous function. -/
theorem continuous_kleinGordonRiesz_sub_sum (m : ℂ) {K : ℕ} (hK : finrank ℝ E ≤ 2 * K) :
    Continuous fun p : ℝ × E ↦ kleinGordonRiesz m p -
      ∑ k ∈ Finset.range K, (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p :=
  (hasSumLocallyUniformly_iff_tendstoLocallyUniformly.1
    (hasSumLocallyUniformly_kleinGordonRiesz_sub_sum m K)).continuous <|
      Frequently.of_forall fun s ↦ continuous_finsetSum s fun k _ ↦
        continuous_const.mul (continuous_rieszFunction_two_add (by omega))

/-- Off the open future cone the Klein–Gordon Riesz series vanishes. -/
@[simp]
theorem kleinGordonRiesz_of_le (m : ℂ) {p : ℝ × E} (hp : p.1 ≤ ‖p.2‖) :
    kleinGordonRiesz m p = 0 := by
  simp [kleinGordonRiesz_def, hp]

/-- For `m = 0` the Klein–Gordon Riesz series is the Riesz function `R(2)`. -/
@[simp]
theorem kleinGordonRiesz_zero : kleinGordonRiesz (E := E) 0 = rieszFunction 2 := by
  funext p
  rw [kleinGordonRiesz_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- **The Klein–Gordon Riesz series in closed form**: in the open future cone
`R^m = ½ (2π)^ν γ^ν E_ν(m²γ)`, with `ν = (1 - n)/2`, `n = dim E`, `γ = t² - ‖x‖²` and `E_ν` the
entire part `Complex.besselJEntire ν` of the Bessel function `J_ν`: `J_ν(z) = z^ν E_ν(z²)` for every
`z` (`Complex.besselJ_eq_cpow_mul_besselJEntire`). -/
theorem kleinGordonRiesz_of_norm_lt (m : ℂ) {p : ℝ × E} (hp : ‖p.2‖ < p.1) :
    kleinGordonRiesz m p = 1 / 2 * (2 * Real.pi : ℂ) ^ ((1 - finrank ℝ E : ℂ) / 2) *
      ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ ((1 - finrank ℝ E : ℂ) / 2) *
      besselJEntire ((1 - finrank ℝ E) / 2) (m ^ 2 * (p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ)) := by
  set γ : ℂ := ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ)
  have hγ : γ ≠ 0 := ofReal_ne_zero.mpr (sq_sub_sq_norm_pos hp).ne'
  set ν : ℂ := (1 - finrank ℝ E) / 2 with hν
  refine (hasSum_kleinGordonRiesz m p).unique
    (((hasSum_besselJEntire ν (m ^ 2 * γ)).mul_left _).congr_fun fun k ↦ ?_)
  have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  -- The coefficient `C(2 + 2k, n)`, in terms of `ν`.
  have hC : rieszConst (finrank ℝ E) (2 + 2 * k) =
      1 / 2 * (Real.pi : ℂ) ^ ν * (1 / 4) ^ k * (k.factorial : ℂ)⁻¹ * (Gamma (ν + k + 1))⁻¹ := by
    rw [rieszConst_add_two_mul, show (2 : ℂ) / 2 + k = k + 1 by ring, Gamma_nat_eq_factorial,
      show (2 - finrank ℝ E + 1 : ℂ) / 2 + k = ν + k + 1 by rw [hν]; ring,
      show (1 - 2 : ℂ) = -1 by norm_num, cpow_neg_one, one_div 2]
  have hpow : γ ^ ((2 + 2 * k - finrank ℝ E - 1 : ℂ) / 2) = γ ^ ν * γ ^ k := by
    rw [show (2 + 2 * k - finrank ℝ E - 1 : ℂ) / 2 = ν + k by rw [hν]; ring, cpow_add _ _ hγ,
      cpow_natCast]
  have harg : (-(m ^ 2 * γ) / 4) ^ k = (-m ^ 2) ^ k * (1 / 4) ^ k * γ ^ k := by
    rw [← mul_pow, ← mul_pow]
    ring
  rw [rieszFunction_of_norm_lt hp, hC, hpow, harg, ofNat_mul_cpow 2 (Real.pi : ℂ) ν]
  field_simp

/-- **The one-dimensional Klein–Gordon fundamental solution**: for `dim E = 1`, in the open future
cone, `R^m(t, x) = ½ J₀(m √(t² - ‖x‖²))`. -/
theorem kleinGordonRiesz_of_finrank_eq_one (hn : finrank ℝ E = 1) (m : ℂ) {p : ℝ × E}
    (hp : ‖p.2‖ < p.1) :
    kleinGordonRiesz m p = 1 / 2 * besselJ 0 (m * √(p.1 ^ 2 - ‖p.2‖ ^ 2)) := by
  rw [kleinGordonRiesz_of_norm_lt m hp, besselJ_eq_cpow_mul_besselJEntire, mul_pow,
    sq_ofReal_sqrt (sq_sub_sq_norm_pos hp).le]
  simp [hn]

/-- For `n ≤ 2k + 2`, `n = dim E`, the parameter `2 + 2k` is in the half-plane `Re α ≥ n`, where
`R(α)` is locally integrable and `R(α)[φ] = ∫ R(α) φ` by definition. -/
private theorem finrank_le_re_two_add {k : ℕ} (hk : finrank ℝ E ≤ 2 * k + 2) :
    (finrank ℝ E : ℝ) ≤ (2 + 2 * k : ℂ).re := by
  have hk' : (finrank ℝ E : ℝ) ≤ 2 * k + 2 := by exact_mod_cast hk
  simp
  linarith

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- **For `dim E ≤ 2` the Klein–Gordon Riesz series is locally integrable** on Minkowski space, for
Lebesgue measure in time and any Haar measure `μ` in space. -/
theorem locallyIntegrable_kleinGordonRiesz [BorelSpace E] [Nontrivial E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (hn : finrank ℝ E ≤ 2) (m : ℂ) :
    LocallyIntegrable (kleinGordonRiesz m) ((volume : Measure ℝ).prod μ) := by
  have h2 : LocallyIntegrable (rieszFunction 2) ((volume : Measure ℝ).prod μ) :=
    locallyIntegrable_rieszFunction ((sub_one_lt _).trans_le
      (by simpa using finrank_le_re_two_add (k := 0) hn))
  have hc := (continuous_kleinGordonRiesz_sub_sum (E := E) m (K := 1) hn).locallyIntegrable
    (μ := (volume : Measure ℝ).prod μ)
  simpa [Pi.add_def] using hc.add h2

/-! ### The distribution -/

/-- The *Klein–Gordon Riesz distribution* `R^m = ∑ₖ (-m²)ᵏ R(2 + 2k)` on Minkowski space `ℝ × E`,
applied to a function `φ`, with `R(α)` the Riesz distribution `TauCeti.Minkowski.rieszPairing` for
Lebesgue measure in time and `μ` in space.

It is meant for a Borel space `E` of finite dimension `n ≥ 1`, an additive Haar measure `μ` and
smooth compactly supported `φ`. Then each `R(2 + 2k)[φ]` is the value of the Riesz distribution and
the series converges to `R^m[φ]` (`TauCeti.Minkowski.hasSum_kleinGordonRieszPairing`); outside this
setting the value need not be meaningful. If moreover `μ` is Lebesgue measure, `R^m` is a
fundamental solution of `□ + m²` (`TauCeti.Minkowski.kleinGordonRieszPairing_dAlembertian_add`). Its
support lies in the closed future cone
(`TauCeti.Minkowski.kleinGordonRieszPairing_eq_zero_of_notMem_tsupport`). -/
def kleinGordonRieszPairing (μ : Measure E) (m : ℂ) (φ : ℝ × E → ℂ) : ℂ :=
  ∑' k : ℕ, (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ

/-- The defining formula `R^m[φ] = ∑ₖ (-m²)ᵏ R(2 + 2k)[φ]`. -/
theorem kleinGordonRieszPairing_def (μ : Measure E) (m : ℂ) (φ : ℝ × E → ℂ) :
    kleinGordonRieszPairing μ m φ = ∑' k : ℕ, (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ :=
  (rfl)

/-- For `m = 0` the Klein–Gordon Riesz distribution is the Riesz distribution `R(2)`. -/
@[simp]
theorem kleinGordonRieszPairing_zero (μ : Measure E) (φ : ℝ × E → ℂ) :
    kleinGordonRieszPairing μ 0 φ = rieszPairing μ 2 φ := by
  rw [kleinGordonRieszPairing_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- **`R^m` is supported in the closed future cone** `J⁺(0) = {‖x‖ ≤ t}`: it annihilates every
function whose support misses `J⁺(0)`. -/
theorem kleinGordonRieszPairing_eq_zero_of_notMem_tsupport {μ : Measure E} {φ : ℝ × E → ℂ}
    (hcone : ∀ p : ℝ × E, ‖p.2‖ ≤ p.1 → p ∉ tsupport φ) (m : ℂ) :
    kleinGordonRieszPairing μ m φ = 0 := by
  simp [kleinGordonRieszPairing_def, rieszPairing_eq_zero_of_notMem_tsupport hcone]

/-- **The time reversal of `R^m` is supported in the closed past cone** `J⁻(0) = {‖x‖ ≤ -t}`: the
advanced solution `φ ↦ R^m[φ(-t, x)]` annihilates every function whose support misses `J⁻(0)`. -/
theorem kleinGordonRieszPairing_neg_fst_eq_zero_of_notMem_tsupport {μ : Measure E}
    {φ : ℝ × E → ℂ} (hcone : ∀ p : ℝ × E, ‖p.2‖ ≤ -p.1 → p ∉ tsupport φ) (m : ℂ) :
    kleinGordonRieszPairing μ m (fun p ↦ φ (-p.1, p.2)) = 0 := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  have h : kleinGordonRieszPairing μ m (φ ∘ e) = 0 := by
    refine kleinGordonRieszPairing_eq_zero_of_notMem_tsupport (fun p hp h ↦ ?_) m
    exact hcone (e p) (by simpa [e] using hp)
      ((tsupport_comp_eq_preimage φ e.toHomeomorph).subset h)
  simpa [e, Function.comp_def] using h

variable [BorelSpace E] {φ : ℝ × E → ℂ}

/-- Termwise integration of the tail of the Klein–Gordon Riesz series against a continuous compactly
supported function. -/
private theorem hasSum_integral_kleinGordonRiesz_tail {ν : Measure (ℝ × E)}
    [IsFiniteMeasureOnCompacts ν] (m : ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) {K : ℕ}
    (hK : finrank ℝ E ≤ 2 * K) :
    HasSum (fun k : ℕ ↦ (-m ^ 2) ^ (k + K) * ∫ p, rieszFunction (2 + 2 * (k + K : ℕ)) p * φ p ∂ν)
      (∫ p, (kleinGordonRiesz m p -
        ∑ k ∈ Finset.range K, (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p) * φ p ∂ν) := by
  have hcont (k : ℕ) : Continuous fun p : ℝ × E ↦
      (-m ^ 2) ^ (k + K) * rieszFunction (2 + 2 * (k + K : ℕ)) p :=
    continuous_const.mul (continuous_rieszFunction_two_add (by omega))
  have hlim := TauCeti.MeasureTheory.tendsto_integral_smul_of_tendstoUniformlyOn (μ := ν)
    hφ.continuousOn hc (.of_forall fun s ↦ (continuous_finsetSum s fun k _ ↦ hcont k).continuousOn)
    ((hasSumLocallyUniformly_iff_tendstoLocallyUniformly.1
      (hasSumLocallyUniformly_kleinGordonRiesz_sub_sum m K)).tendstoUniformlyOn hc.isCompact)
  simp only [smul_eq_mul, mul_comm (φ _)] at hlim
  refine hlim.congr fun s ↦ ?_
  simp only [Finset.sum_mul]
  rw [integral_finsetSum (μ := ν) s (f := fun k p ↦
    (-m ^ 2) ^ (k + K) * rieszFunction (2 + 2 * (k + K : ℕ)) p * φ p) fun k _ ↦
      ((hcont k).mul hφ).integrable_of_hasCompactSupport hc.mul_left]
  simp only [mul_assoc, integral_const_mul]

section Continuous

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- The series of distributions converges, with its sum split at an index `K` with `n ≤ 2K`. -/
private theorem hasSum_rieszPairing_sum_add_integral (m : ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {K : ℕ} (hK : finrank ℝ E ≤ 2 * K) :
    HasSum (fun k : ℕ ↦ (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ)
      ((∫ p, (kleinGordonRiesz m p - ∑ k ∈ Finset.range K,
          (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p) * φ p ∂(volume.prod μ)) +
        ∑ k ∈ Finset.range K, (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ) := by
  refine (hasSum_nat_add_iff K).1 ((hasSum_integral_kleinGordonRiesz_tail m hφ hc
    hK).congr_fun fun k ↦ ?_)
  rw [rieszPairing_eq_integral_of_finrank_le_re μ (finrank_le_re_two_add (by omega))]

/-- **The Klein–Gordon Riesz series converges in the sense of distributions**:
`∑ₖ (-m²)ᵏ R(2 + 2k)[φ]` converges to `R^m[φ]` for every smooth compactly supported `φ`. Continuity
of `φ` suffices, since all but finitely many terms are the integrals `∫ R(2 + 2k) φ`. -/
theorem hasSum_kleinGordonRieszPairing (m : ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    HasSum (fun k : ℕ ↦ (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ)
      (kleinGordonRieszPairing μ m φ) :=
  (hasSum_rieszPairing_sum_add_integral m hφ hc (K := finrank ℝ E) (by omega)).summable.hasSum

/-- **The singular part of the Klein–Gordon fundamental solution**: for `n ≤ 2K`, `n = dim E`, `R^m`
is the sum of the distributions `(-m²)ᵏ R(2 + 2k)` with `k < K` and the continuous function
`∑_{k ≥ K} (-m²)ᵏ R(2 + 2k)` (`TauCeti.Minkowski.continuous_kleinGordonRiesz_sub_sum`). -/
theorem kleinGordonRieszPairing_eq_sum_add_integral (m : ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {K : ℕ} (hK : finrank ℝ E ≤ 2 * K) :
    kleinGordonRieszPairing μ m φ =
      ∑ k ∈ Finset.range K, (-m ^ 2) ^ k * rieszPairing μ (2 + 2 * k) φ +
      ∫ p, (kleinGordonRiesz m p - ∑ k ∈ Finset.range K,
        (-m ^ 2) ^ k * rieszFunction (2 + 2 * k) p) * φ p ∂(volume.prod μ) := by
  rw [add_comm]
  exact (hasSum_kleinGordonRieszPairing m hφ hc).unique
    (hasSum_rieszPairing_sum_add_integral m hφ hc hK)

end Continuous

variable [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `dim E ≤ 2` the distribution `R^m` is the locally integrable function
`TauCeti.Minkowski.kleinGordonRiesz m`: `R^m[φ] = ∫ R^m φ` for every continuous compactly supported
`φ`. -/
theorem kleinGordonRieszPairing_eq_integral (hn : finrank ℝ E ≤ 2) (m : ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    kleinGordonRieszPairing μ m φ = ∫ p, kleinGordonRiesz m p * φ p ∂(volume.prod μ) := by
  have h2 : (finrank ℝ E : ℝ) ≤ (2 : ℂ).re := by
    simpa using finrank_le_re_two_add (k := 0) hn
  have hi := (locallyIntegrable_rieszFunction (E := E) (μ := μ)
    ((sub_one_lt _).trans_le h2)).integrable_smul_right_of_hasCompactSupport hφ hc
  have hi' := (locallyIntegrable_kleinGordonRiesz (E := E) (μ := μ) hn
    m).integrable_smul_right_of_hasCompactSupport hφ hc
  rw [kleinGordonRieszPairing_eq_sum_add_integral (K := 1) m hφ hc hn]
  simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero, sub_mul]
  simp only [smul_eq_mul] at hi hi'
  rw [rieszPairing_eq_integral_of_finrank_le_re μ h2, integral_sub hi' hi]
  ring

/-- The Klein–Gordon Riesz distribution is additive in the test function. -/
theorem kleinGordonRieszPairing_add {ψ : ℝ × E → ℂ} (m : ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    kleinGordonRieszPairing μ m (φ + ψ) =
      kleinGordonRieszPairing μ m φ + kleinGordonRieszPairing μ m ψ := by
  refine (hasSum_kleinGordonRieszPairing (φ := φ + ψ) m (hφ.add hψ).continuous
    (hφc.add hψc)).unique
    (((hasSum_kleinGordonRieszPairing m hφ.continuous hφc).add
      (hasSum_kleinGordonRieszPairing m hψ.continuous hψc)).congr_fun fun k ↦ ?_)
  rw [rieszPairing_add hφ hφc hψ hψc, mul_add]

/-- The Klein–Gordon Riesz distribution is homogeneous in the test function. -/
theorem kleinGordonRieszPairing_const_smul (m : ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (c : ℂ) :
    kleinGordonRieszPairing μ m (c • φ) = c * kleinGordonRieszPairing μ m φ := by
  simp only [kleinGordonRieszPairing_def, rieszPairing_const_smul hφ hc, ← tsum_mul_left,
    mul_left_comm]

/-! ### The fundamental solution -/

/-- **`(□ + m²) R^m = R(0)`** for any Haar measure on space: `R^m[□φ + m²φ] = R(0)[φ]` for every
smooth compactly supported `φ`. For Lebesgue measure `R(0) = δ₀`
(`TauCeti.Minkowski.kleinGordonRieszPairing_dAlembertian_add`). -/
theorem kleinGordonRieszPairing_dAlembertian_add_eq_rieszPairing_zero (m : ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    kleinGordonRieszPairing μ m (fun p ↦ dAlembertian φ p + m ^ 2 * φ p) =
      rieszPairing μ 0 φ := by
  have hφ' : ContDiff ℝ ∞ (dAlembertian φ) := hφ.iterate_dAlembertian 1
  have hs := hasSum_kleinGordonRieszPairing (μ := μ) m hφ.continuous hc
  -- `a k = (-m²)ᵏ R(2k)[φ]`, so that `(-m²)ᵏ R(2 + 2k)[□φ] = a k`.
  set a : ℕ → ℂ := fun k ↦ (-m ^ 2) ^ k * rieszPairing μ (2 * k) φ with ha
  have hrec : ∀ k : ℕ, rieszPairing μ (2 + 2 * k) (dAlembertian φ) = rieszPairing μ (2 * k) φ :=
    fun k ↦ by rw [add_comm, rieszPairing_add_two_dAlembertian hφ hc]
  have hbox : HasSum a (kleinGordonRieszPairing μ m (dAlembertian φ)) :=
    (hasSum_kleinGordonRieszPairing m hφ'.continuous hc.dAlembertian).congr_fun fun k ↦ by
      rw [ha, hrec]
  -- The terms `a (k + 1) = -m² (-m²)ᵏ R(2 + 2k)[φ]` sum to `-m² R^m[φ]`.
  have htail : HasSum (fun k ↦ a (k + 1)) (-m ^ 2 * kleinGordonRieszPairing μ m φ) :=
    (hs.mul_left (-m ^ 2)).congr_fun fun k ↦ by
      simp only [ha, pow_succ]
      rw [show (2 : ℂ) * ((k + 1 : ℕ) : ℂ) = 2 + 2 * k by push_cast; ring]
      ring
  have h := hbox.unique ((hasSum_nat_add_iff 1).1 htail)
  have hadd := kleinGordonRieszPairing_add (μ := μ) m hφ' hc.dAlembertian
    (ψ := m ^ 2 • φ) (hφ.const_smul (m ^ 2)) (hc.smul_left (f := fun _ ↦ m ^ 2))
  rw [kleinGordonRieszPairing_const_smul m hφ hc, h] at hadd
  simp only [ha, Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, one_mul] at hadd
  exact hadd.trans (by ring)

end Measure

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {φ : ℝ × E → ℂ}

/-- **The Klein–Gordon fundamental solution**, `(□ + m²) R^m = δ₀` in every dimension `n ≥ 1`:
`R^m[□φ + m²φ] = φ(0)` for every smooth compactly supported `φ`, with Lebesgue measure on `E`. -/
theorem kleinGordonRieszPairing_dAlembertian_add (m : ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    kleinGordonRieszPairing volume m (fun p ↦ dAlembertian φ p + m ^ 2 * φ p) = φ 0 := by
  rw [kleinGordonRieszPairing_dAlembertian_add_eq_rieszPairing_zero m hφ hc,
    rieszPairing_zero hφ hc]

/-- **For `n ≤ 2`, the function `R^m` is a fundamental solution of the Klein–Gordon operator**:
`∫ R^m (□φ + m²φ) = φ(0)` for every smooth compactly supported `φ`, with Lebesgue measure. In these
dimensions `R^m` is locally integrable, so `(□ + m²) R^m = δ₀` is an identity of integrals. -/
theorem integral_kleinGordonRiesz_mul (hn : finrank ℝ E ≤ 2) (m : ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ p, kleinGordonRiesz m p * (dAlembertian φ p + m ^ 2 * φ p) ∂(volume.prod volume) = φ 0 := by
  have hφ' : ContDiff ℝ ∞ (dAlembertian φ) := hφ.iterate_dAlembertian 1
  rw [← kleinGordonRieszPairing_eq_integral hn m (hφ'.add (contDiff_const.mul hφ)).continuous
    (hc.dAlembertian.add hc.mul_left), kleinGordonRieszPairing_dAlembertian_add m hφ hc]

/-- **The advanced Klein–Gordon fundamental solution.** The time reversal `R^m₋` of `R^m`, that is
`R^m₋[ψ] = R^m[ψ(-t, x)]`, satisfies `(□ + m²) R^m₋ = δ₀`: `R^m₋[□φ + m²φ] = φ(0)` for every smooth
compactly supported `φ`, with Lebesgue measure on `E`. -/
theorem kleinGordonRieszPairing_dAlembertian_add_neg_fst (m : ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    kleinGordonRieszPairing volume m
      (fun p ↦ dAlembertian φ (-p.1, p.2) + m ^ 2 * φ (-p.1, p.2)) = φ 0 := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  simpa [e, Function.comp_def, LinearIsometryEquiv.negFst_apply, ← Prod.zero_eq_mk] using
    kleinGordonRieszPairing_dAlembertian_add m (hφ.comp e.contDiff)
      (hc.comp_homeomorph e.toHomeomorph)

/-- For `n ≤ 2`, the past function `R^m(-t, x)` is a fundamental solution of the Klein–Gordon
operator: `∫ R^m(-t, x) (□φ + m²φ)(t, x) = φ(0)` for every smooth compactly supported `φ`, with
Lebesgue measure. -/
theorem integral_kleinGordonRiesz_neg_fst_mul (hn : finrank ℝ E ≤ 2) (m : ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p : ℝ × E, kleinGordonRiesz m (-p.1, p.2) * (dAlembertian φ p + m ^ 2 * φ p)
      ∂(volume.prod volume) = φ 0 := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  have h := integral_kleinGordonRiesz_mul hn m (hφ.comp e.contDiff)
    (hc.comp_homeomorph e.toHomeomorph)
  rw [← integral_comp_neg_fst] at h
  simpa [e, Function.comp_def, LinearIsometryEquiv.negFst_apply, ← Prod.zero_eq_mk] using h

end Volume

end TauCeti.Minkowski
