/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Mollifiers between Bessel-potential spaces and the Bona–Smith bounds

Let `θ` be a scalar Schwartz function on a finite-dimensional real inner product space `E` and
`J_ε` the Fourier multiplier with symbol `θ(ε ξ)`, Mathlib's
`TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ θ (ε • ξ))`. For `ε ≠ 0` the symbol decays
faster than every power of `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`, so `J_ε` maps every `Hˢ` into every
`Hʳ`; this file bundles it as a bounded operator `Hˢ(E, F) → Hʳ(E, F)`
(`BesselPotentialSpace.mollifierCLM θ ε r s`), which acts on the underlying tempered distributions
by `J_ε` (`BesselPotentialSpace.toDistr_mollifierCLM`), so the operators of different orders agree
as distributions. On the weighted Fourier transforms `⟨ξ⟩ ^ s û` of `u ∈ Hˢ` it multiplies by
`θ(ε ξ) ⟨ξ⟩ ^ (r - s)` (`BesselPotentialSpace.mollifierSymbol`).

For `ε > 0` and `j ≥ 0` it proves the bounds of Bona and Smith on these mollifiers:

* **Smoothing.** For `ε ≤ 1`, `‖J_ε u‖_{s+j} ≤ C ε ^ (-j) ‖u‖_s` whenever `⟨η⟩ ^ j ‖θ η‖ ≤ C`
  for all `η` (`BesselPotentialSpace.norm_mollifierCLM_apply_le`), because
  `ε ^ j ⟨ξ⟩ ^ j ≤ ⟨ε ξ⟩ ^ j`.
* **Approximation.** If `θ = 1` on the ball of radius `c` and `‖θ - 1‖ ≤ D`, then
  `‖J_ε u - u‖_{s-j} ≤ D (ε / c) ^ j ‖u‖_s`
  (`BesselPotentialSpace.norm_mollifierCLM_sub_inclusion_le`), because `θ(ε ξ) - 1` vanishes
  unless `‖ξ‖ ≥ c / ε`, where `⟨ξ⟩ ^ (-j) ≤ (ε / c) ^ j`.
* **The little-o bounds.** For each `u ∈ Hˢ`, `ε ^ j ‖J_ε u‖_{s+j} → 0` for `j > 0`
  (`BesselPotentialSpace.tendsto_rpow_mul_norm_mollifierCLM`), and if `θ = 1` near `0`,
  `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0`
  (`BesselPotentialSpace.tendsto_rpow_neg_mul_norm_mollifierCLM_sub`) as `ε → 0⁺`. For `j = 0`
  the latter is the convergence `J_ε u → u` in `Hˢ`. Both limits are uniform for `u` in a compact
  subset of `Hˢ`
  (`BesselPotentialSpace.tendstoUniformlyOn_rpow_mul_norm_mollifierCLM`,
  `BesselPotentialSpace.tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub`). They are not
  uniform on bounded sets: the factor `ε ^ j ⟨ξ⟩ ^ j θ(ε ξ)` is not small at `‖ξ‖ ≈ 1 / ε`.

The limits are dominated convergence on the Fourier side
(`BesselPotentialSpace.tendsto_norm_of_coeFn_fourier_toLp`): the rescaled symbols are bounded
uniformly in `ε ∈ (0, 1]` by the constants of the first two bounds and tend to `0` pointwise.
Uniformity on compact sets follows since a uniformly bounded family of operators converging
strongly converges uniformly on compact sets
(`ContinuousLinearMap.tendstoUniformlyOn_of_isCompact`).

These are the estimates of the Bona–Smith method for continuous dependence of solutions of
quasilinear evolution equations on their data: one solves with the mollified data `J_ε u₀`,
which lie in `H^{s+1}` with norm `O(ε⁻¹)`, and compares the solutions for two values of `ε` in
`L²`, where the data differ by `o(ε ^ s)`.

Neither the radial symmetry of `θ` nor real values of `θ` are needed here; `θ = 1` near `0` is
needed only for the approximation statements. For `ε = 0` the symbol `θ 0` need not map `Hˢ` into
`Hʳ`, and `mollifierCLM θ 0 r s` is the junk value `0`.

## References

* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*,
  Philos. Trans. Roy. Soc. London Ser. A 278 (1975), 555–601, Lemma 5.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open FourierTransform TemperedDistribution
open scoped ENNReal NNReal BesselPotentialSpace SchwartzMap

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {r s : ℝ}

/-! ### Dominated convergence on the Fourier side -/

/-- **Dominated convergence on the Fourier side.** If the weighted Fourier transforms of
`v i ∈ Hʳ` are eventually `n i ξ` times that of `u ∈ Hˢ`, where the symbols `n i` are eventually
bounded by a constant and tend to `0` at almost every frequency, then `‖v i‖ → 0`. -/
theorem tendsto_norm_of_coeFn_fourier_toLp {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {n : ι → E → ℂ} {B : ℝ} (hB : ∀ᶠ i in l, ∀ᵐ ξ, ‖n i ξ‖ ≤ B)
    (hlim : ∀ᵐ ξ, Tendsto (fun i ↦ n i ξ) l (𝓝 0))
    {u : H^{s}(E, F)} {v : ι → H^{r}(E, F)}
    (hv : ∀ᶠ i in l, ⇑(𝓕 (v i).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ n i ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ) :
    Tendsto (fun i ↦ ‖v i‖) l (𝓝 0) := by
  set G : Lp F 2 (volume : Measure E) := 𝓕 u.toLp
  have h := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := 0) ENNReal.ofNat_ne_top
    (f := fun i ξ ↦ n i ξ • G ξ)
    (hv.mono fun i hi ↦ (Lp.aestronglyMeasurable _).congr hi) (Lp.memLp G) (C := B.toNNReal)
    (hB.mono fun i hi ↦ hi.mono fun ξ hξ ↦ by
      rw [Pi.zero_apply, sub_zero, eNorm_smul, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal', ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hξ.trans (le_max_left _ _)) (norm_nonneg _)))
    (hlim.mono fun ξ hξ ↦ by simpa using hξ.smul_const (G ξ))
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hv] with i hi
  rw [Function.comp_apply, sub_zero, ← eLpNorm_congr_ae hi, ← Lp.norm_def, Lp.norm_fourier_eq,
    norm_toLp_eq]

/-! ### The mollifier symbols -/

/-- The symbol `θ(ε ξ) ⟨ξ⟩ ^ a` of the mollifier `J_ε : Hˢ → H^{s+a}` on the weighted Fourier
transforms, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. -/
def mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) (ξ : E) : ℂ :=
  θ (ε • ξ) * (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mollifier symbol is smooth with derivatives of polynomial growth, so it is a Fourier
multiplier on tempered distributions. -/
theorem hasTemperateGrowth_mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) :
    (mollifierSymbol θ ε a).HasTemperateGrowth := by
  unfold mollifierSymbol
  fun_prop

/-- For `ε ≠ 0` the mollifier symbol `θ(ε ξ) ⟨ξ⟩ ^ a` is bounded, for every real `a`. -/
theorem memLp_mollifierSymbol (θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    MemLp (mollifierSymbol θ ε a) ∞ volume := by
  -- The Schwartz function `θ` absorbs the weight `⟨ε⁻¹ η⟩ ^ a` at `η = ε ξ`.
  have h (ξ : E) := SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le (𝕜 := ℝ) ε⁻¹ a 0 θ (ε • ξ)
  simp only [smul_smul, inv_mul_cancel₀ hε, one_smul, CharP.cast_eq_zero, neg_zero,
    Real.rpow_zero, mul_one] at h
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖θ (ε • ξ)‖ ≤ C := ⟨_, h⟩
  refine memLp_top_of_bound
    (hasTemperateGrowth_mollifierSymbol θ ε a).1.continuous.aestronglyMeasurable C
    (.of_forall fun ξ ↦ ?_)
  rw [mollifierSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  exact hC ξ

/-- The mollifier symbol `θ(ε ξ) ⟨ξ⟩ ^ a` as an element of `L^∞`, for `ε ≠ 0`; the junk value `0`
for `ε = 0`. -/
def mollifierSymbolLinfty (θ : 𝓢(E, ℂ)) (ε a : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  if hε : ε = 0 then 0 else (memLp_mollifierSymbol θ hε a).toLp _

/-- For `ε ≠ 0`, the class `mollifierSymbolLinfty θ ε a` is represented by the symbol. -/
theorem coeFn_mollifierSymbolLinfty (θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    mollifierSymbolLinfty θ ε a =ᵐ[volume] mollifierSymbol θ ε a := by
  simp only [mollifierSymbolLinfty, hε, ↓reduceDIte]
  exact (memLp_mollifierSymbol θ hε a).coeFn_toLp

/-! ### The mollifier between the spaces `Hˢ` -/

/-- The **mollifier** `J_ε : Hˢ → Hʳ` with symbol `θ(ε ·)`, for a scalar Schwartz function `θ` and
`ε ≠ 0`: on the weighted Fourier transforms it multiplies by `θ(ε ξ) ⟨ξ⟩ ^ (r - s)`
(`BesselPotentialSpace.coeFn_fourier_toLp_mollifierCLM`), and on the underlying tempered
distributions it is the Fourier multiplier with symbol `θ(ε ·)`
(`BesselPotentialSpace.toDistr_mollifierCLM`). For `ε = 0` it is the junk value `0`. -/
def mollifierCLM (θ : 𝓢(E, ℂ)) (ε r s : ℝ) : H^{s}(E, F) →L[ℂ] H^{r}(E, F) :=
  fourierMultiplierLinftyCLM r s (mollifierSymbolLinfty θ ε (r - s))

/-- **The symbol of the mollifier.** For `ε ≠ 0`, the weighted Fourier transform of
`J_ε u ∈ Hʳ` is `θ(ε ξ) ⟨ξ⟩ ^ (r - s)` times that of `u ∈ Hˢ`. -/
theorem coeFn_fourier_toLp_mollifierCLM (θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : ε ≠ 0) (u : H^{s}(E, F)) :
    ⇑(𝓕 (mollifierCLM θ ε r s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ mollifierSymbol θ ε (r - s) ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := r)
      (mollifierSymbolLinfty θ ε (r - s)) u, coeFn_mollifierSymbolLinfty θ hε (r - s)]
    with ξ h₁ h₂
  rw [← h₂]
  exact h₁

/-- **The mollifier is the Fourier multiplier with symbol `θ(ε ·)`**: for `ε ≠ 0`, the tempered
distribution of `J_ε u ∈ Hʳ` is `TemperedDistribution.fourierMultiplierCLM F (θ(ε ·))` applied to
that of `u ∈ Hˢ`. In particular the mollifiers of all orders agree as distributions. -/
@[simp]
theorem toDistr_mollifierCLM (θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : ε ≠ 0) (u : H^{s}(E, F)) :
    (mollifierCLM θ ε r s u).toDistr = fourierMultiplierCLM F (fun ξ ↦ θ (ε • ξ)) u.toDistr := by
  have hw (t : ℝ) : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hθ : (fun ξ : E ↦ θ (ε • ξ)).HasTemperateGrowth := by fun_prop
  -- Apply `J^r`: both sides become Fourier multipliers applied to `u`, with the same symbol.
  refine besselPotential_injective r ?_
  rw [(mollifierCLM θ ε r s u).bessel_toDistr_eq_toLp, mollifierCLM,
    toLp_fourierMultiplierLinftyCLM]
  simp only [mollifierSymbolLinfty, hε, ↓reduceDIte]
  rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq _
      (hasTemperateGrowth_mollifierSymbol θ ε (r - s)),
    ← u.bessel_toDistr_eq_toLp]
  rw [besselPotential, besselPotential]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (hw s)
      (hasTemperateGrowth_mollifierSymbol θ ε (r - s)),
    fourierMultiplierCLM_fourierMultiplierCLM_apply hθ (hw r)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, mollifierSymbol]
  rw [mul_left_comm, ← Complex.ofReal_mul, ← TauCeti.one_add_norm_sq_rpow_add, add_sub_cancel]

/-! ### The smoothing and approximation bounds -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The smoothing symbol bound.** If `⟨η⟩ ^ j ‖θ η‖ ≤ C` for every `η`, where
`⟨η⟩ = (1 + ‖η‖ ^ 2) ^ (1 / 2)` and `j ≥ 0`, then `‖θ(ε ξ) ⟨ξ⟩ ^ j‖ ≤ C ε ^ (-j)` for
`0 < ε ≤ 1`, because `ε ^ j ⟨ξ⟩ ^ j ≤ ⟨ε ξ⟩ ^ j`. -/
theorem norm_mollifierSymbol_le (θ : 𝓢(E, ℂ)) {ε j C : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hj : 0 ≤ j) (hC : ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C) (ξ : E) :
    ‖mollifierSymbol θ ε j ξ‖ ≤ C * ε ^ (-j) := by
  have hεj : 0 < ε ^ j := Real.rpow_pos_of_pos hε₀ j
  have hε : ε ^ j = (ε ^ 2) ^ (j / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]
    congr 1
    push_cast
    ring
  have hbracket : ε ^ j * (1 + ‖ξ‖ ^ 2) ^ (j / 2) ≤ (1 + ‖ε • ξ‖ ^ 2) ^ (j / 2) := by
    rw [hε, ← Real.mul_rpow (by positivity) (by positivity), norm_smul,
      Real.norm_of_nonneg hε₀.le]
    gcongr
    nlinarith [sq_nonneg ‖ξ‖, mul_nonneg hε₀.le hε₀.le]
  rw [mollifierSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hε₀.le, ← div_eq_mul_inv, le_div_iff₀ hεj]
  calc ‖θ (ε • ξ)‖ * (1 + ‖ξ‖ ^ 2) ^ (j / 2) * ε ^ j
      = ε ^ j * (1 + ‖ξ‖ ^ 2) ^ (j / 2) * ‖θ (ε • ξ)‖ := by ring
    _ ≤ (1 + ‖ε • ξ‖ ^ 2) ^ (j / 2) * ‖θ (ε • ξ)‖ := by gcongr
    _ ≤ C := hC _

/-- **The smoothing bound of Bona and Smith.** If `⟨η⟩ ^ j ‖θ η‖ ≤ C` for every `η`, where
`⟨η⟩ = (1 + ‖η‖ ^ 2) ^ (1 / 2)` and `j ≥ 0`, then for `0 < ε ≤ 1` the mollifier gains `j`
derivatives at the cost `ε ^ (-j)`: `‖J_ε u‖_{s+j} ≤ C ε ^ (-j) ‖u‖_s`. -/
theorem norm_mollifierCLM_apply_le (θ : 𝓢(E, ℂ)) {ε j C : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hj : 0 ≤ j) (hC : ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C) (u : H^{s}(E, F)) :
    ‖mollifierCLM θ ε (s + j) s u‖ ≤ C * ε ^ (-j) * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  filter_upwards [coeFn_fourier_toLp_mollifierCLM θ hε₀.ne' u] with ξ hξ
  rw [hξ, norm_smul, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (norm_mollifierSymbol_le θ hε₀ hε₁ hj hC ξ) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol `(θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)` of `J_ε - 1 : Hˢ → H^{s-j}` is at most `D (ε / c) ^ j`
when `θ = 1` on the ball of radius `c` and `‖θ - 1‖ ≤ D`. -/
private theorem norm_sub_one_mul_one_add_norm_sq_rpow_le (θ : 𝓢(E, ℂ)) {ε j c D : ℝ}
    (hε : 0 < ε) (hj : 0 ≤ j) (hc : 0 < c) (hθ : ∀ η : E, ‖η‖ < c → θ η = 1)
    (hD : ∀ η : E, ‖θ η - 1‖ ≤ D) (ξ : E) :
    ‖(θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ)‖ ≤ D * (ε / c) ^ j := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  by_cases h : ‖ε • ξ‖ < c
  · rw [hθ _ h, sub_self, zero_mul, norm_zero]
    positivity
  rw [norm_smul, Real.norm_of_nonneg hε.le, not_lt, ← div_le_iff₀' hε] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (hD _) ?_ (by positivity) hD0
  -- Away from the ball, `⟨ξ⟩ ^ (-j) ≤ (c / ε) ^ (-j) = (ε / c) ^ j`.
  calc (1 + ‖ξ‖ ^ 2) ^ (-j / 2) ≤ ((c / ε) ^ 2) ^ (-j / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [pow_le_pow_left₀ (by positivity) h 2]) (by linarith)
    _ = (ε / c) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-j / 2) = -j by push_cast; ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]

/-- **The approximation bound of Bona and Smith.** If `θ = 1` on the ball of radius `c > 0` and
`‖θ η - 1‖ ≤ D` for every `η`, then for `ε > 0` and `j ≥ 0` the mollifier approximates the
identity to order `j` in the norm `j` derivatives weaker:
`‖J_ε u - u‖_{s-j} ≤ D (ε / c) ^ j ‖u‖_s`, where `u` is read in `H^{s-j}` through the inclusion. -/
theorem norm_mollifierCLM_sub_inclusion_le (θ : 𝓢(E, ℂ)) {ε j c D : ℝ} (hε : 0 < ε) (hj : 0 ≤ j)
    (hc : 0 < c) (hθ : ∀ η : E, ‖η‖ < c → θ η = 1) (hD : ∀ η : E, ‖θ η - 1‖ ≤ D)
    (u : H^{s}(E, F)) :
    ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖ ≤ D * (ε / c) ^ j * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  rw [toLp_sub, fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (mollifierCLM θ ε (s - j) s u).toLp : Lp F 2 (volume : Measure E))
      (𝓕 (inclusion (sub_le_self s hj) u).toLp),
    coeFn_fourier_toLp_mollifierCLM θ hε.ne' u, coeFn_fourier_toLp_inclusion (sub_le_self s hj) u]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, sub_sub_cancel_left, mollifierSymbol, ← sub_smul, ← sub_one_mul,
    norm_smul]
  exact mul_le_mul_of_nonneg_right
    (norm_sub_one_mul_one_add_norm_sq_rpow_le θ hε hj hc hθ hD ξ) (norm_nonneg _)

/-! ### The little-o bounds -/

/-- **The little-o smoothing bound.** For `j > 0` and every `u ∈ Hˢ`,
`ε ^ j ‖J_ε u‖_{s+j} → 0` as `ε → 0⁺`. -/
theorem tendsto_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C :=
    ⟨_, fun η ↦ by simpa using SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le (𝕜 := ℝ) 1 j 0 θ η⟩
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled symbols `ε ^ j θ(ε ξ) ⟨ξ⟩ ^ j` are bounded by `C` and tend to `0`.
  refine (tendsto_norm_of_coeFn_fourier_toLp (u := u)
    (v := fun ε ↦ ((ε ^ j : ℝ) : ℂ) • mollifierCLM θ ε (s + j) s u)
    (n := fun ε ξ ↦ ((ε ^ j : ℝ) : ℂ) * mollifierSymbol θ ε j ξ) (B := C)
    ?_ ?_ ?_).congr' ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
    calc ε ^ j * ‖mollifierSymbol θ ε j ξ‖ ≤ ε ^ j * (C * ε ^ (-j)) :=
          mul_le_mul_of_nonneg_left (norm_mollifierSymbol_le θ hε.1 hε.2 hj.le hC ξ)
            (Real.rpow_nonneg hε.1.le _)
      _ = C := by
          rw [Real.rpow_neg hε.1.le]
          field_simp [(Real.rpow_pos_of_pos hε.1 j).ne']
  · refine .of_forall fun ξ ↦ ?_
    have h₁ : Tendsto (fun ε : ℝ ↦ ((ε ^ j : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 j (Or.inr hj.le)).tendsto
      rw [Real.zero_rpow hj.ne'] at h
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp h
    have h₂ : Continuous fun ε : ℝ ↦ mollifierSymbol θ ε j ξ := by
      unfold mollifierSymbol
      fun_prop
    simpa using (h₁.mul (h₂.tendsto 0)).mono_left nhdsWithin_le_nhds
  · filter_upwards [hpos] with ε hε
    filter_upwards [Lp.coeFn_smul ((ε ^ j : ℝ) : ℂ)
        (𝓕 (mollifierCLM θ ε (s + j) s u).toLp : Lp F 2 (volume : Measure E)),
      coeFn_fourier_toLp_mollifierCLM θ hε.ne' u] with ξ h₁ h₂
    rw [toLp_smul, fourier_smul, h₁, Pi.smul_apply, h₂, add_sub_cancel_left, smul_smul]
  · filter_upwards [hpos] with ε hε
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]

/-- **The little-o approximation bound.** If `θ = 1` near `0`, then for `j ≥ 0` and every
`u ∈ Hˢ`, `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0` as `ε → 0⁺`. For `j = 0` this is the convergence
`J_ε u → u` in `Hˢ`. -/
theorem tendsto_rpow_neg_mul_norm_mollifierCLM_sub (θ : 𝓢(E, ℂ)) (hθ : ∀ᶠ η in 𝓝 0, θ η = 1)
    {j : ℝ} (hj : 0 ≤ j) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, hθc⟩ := Metric.eventually_nhds_iff.1 hθ
  replace hθc : ∀ η : E, ‖η‖ < c → θ η = 1 := fun η hη ↦ hθc (by rwa [dist_zero_right])
  set D := SchwartzMap.seminorm ℝ 0 0 θ + 1
  have hD (η : E) : ‖θ η - 1‖ ≤ D :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left (θ.norm_le_seminorm ℝ η) 1)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  set w : ℝ → H^{s - j}(E, F) := fun ε ↦
    mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u
  -- The rescaled symbols `ε ^ (-j) (θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)` are bounded by `D / c ^ j` and vanish
  -- at each `ξ` once `ε ‖ξ‖ < c`.
  refine (tendsto_norm_of_coeFn_fourier_toLp (u := u) (v := fun ε ↦ ((ε ^ (-j) : ℝ) : ℂ) • w ε)
    (n := fun ε ξ ↦ ((ε ^ (-j) : ℝ) : ℂ) *
      ((θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ))) (B := D / c ^ j)
    ?_ ?_ ?_).congr' ?_
  · filter_upwards [hpos] with ε hε
    refine .of_forall fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
    calc ε ^ (-j) * ‖(θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ)‖
        ≤ ε ^ (-j) * (D * (ε / c) ^ j) := by
          gcongr
          exact norm_sub_one_mul_one_add_norm_sq_rpow_le θ hε hj hc hθc hD ξ
      _ = D / c ^ j := by
          rw [Real.div_rpow hε.le hc.le, Real.rpow_neg hε.le]
          field_simp
  · refine .of_forall fun ξ ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < c / (‖ξ‖ + 1) by positivity)] with ε hε
    have hεξ : ‖ε • ξ‖ < c := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      calc ε * ‖ξ‖ ≤ ε * (‖ξ‖ + 1) := by nlinarith [hε.1]
        _ < c := (lt_div_iff₀ (by positivity)).1 hε.2
    rw [hθc _ hεξ, sub_self, zero_mul, mul_zero]
  · filter_upwards [hpos] with ε hε
    filter_upwards [Lp.coeFn_smul ((ε ^ (-j) : ℝ) : ℂ)
        (𝓕 (w ε).toLp : Lp F 2 (volume : Measure E)),
      Lp.coeFn_sub (𝓕 (mollifierCLM θ ε (s - j) s u).toLp : Lp F 2 (volume : Measure E))
        (𝓕 (inclusion (sub_le_self s hj) u).toLp),
      coeFn_fourier_toLp_mollifierCLM θ hε.ne' u, coeFn_fourier_toLp_inclusion (sub_le_self s hj) u]
      with ξ h₁ h₂ h₃ h₄
    rw [toLp_smul, fourier_smul, h₁, Pi.smul_apply, toLp_sub, fourier_sub, h₂, Pi.sub_apply, h₃,
      h₄, sub_sub_cancel_left, mollifierSymbol, ← sub_smul, ← sub_one_mul, smul_smul]
  · filter_upwards [hpos] with ε hε
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]

/-- **The little-o smoothing bound is uniform on compact sets.** For `j > 0` and a compact set
`K ⊆ Hˢ`, `ε ^ j ‖J_ε u‖_{s+j} → 0` as `ε → 0⁺`, uniformly for `u ∈ K`. -/
theorem tendstoUniformlyOn_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j)
    {K : Set H^{s}(E, F)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε u ↦ ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖) 0 (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C :=
    ⟨_, fun η ↦ by simpa using SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le (𝕜 := ℝ) 1 j 0 θ η⟩
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC 0)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  -- The rescaled mollifiers, cut off outside `(0, 1]`, are uniformly bounded operators.
  set A : ℝ → H^{s}(E, F) →L[ℂ] H^{s + j}(E, F) := fun ε ↦
    if ε ∈ Ioc 0 1 then ((ε ^ j : ℝ) : ℂ) • mollifierCLM θ ε (s + j) s else 0
  have hA (ε : ℝ) (hε : ε ∈ Ioc 0 1) (u : H^{s}(E, F)) :
      ‖A ε u‖ = ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖ := by
    simp only [A, hε, ↓reduceIte, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  have hAC (ε : ℝ) : ‖A ε‖ ≤ C := by
    by_cases hε : ε ∈ Ioc 0 1
    · refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u ↦ ?_
      rw [hA ε hε]
      calc ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖ ≤ ε ^ j * (C * ε ^ (-j) * ‖u‖) :=
            mul_le_mul_of_nonneg_left (norm_mollifierCLM_apply_le θ hε.1 hε.2 hj.le hC u)
              (Real.rpow_nonneg hε.1.le _)
        _ = C * ‖u‖ := by
            rw [Real.rpow_neg hε.1.le]
            field_simp [(Real.rpow_pos_of_pos hε.1 j).ne']
    · simp only [A, hε, ↓reduceIte, norm_zero]
      exact hC0
  have hlim (u : H^{s}(E, F)) : Tendsto (fun ε ↦ A ε u) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_norm_mollifierCLM θ hj u).congr' ?_
    filter_upwards [hmem] with ε hε
    rw [hA ε hε]
  have hu := uniformContinuous_norm.comp_tendstoUniformlyOn
    (ContinuousLinearMap.tendstoUniformlyOn_of_isCompact (A₀ := 0) hAC (by simpa using hlim) hK)
  rw [show norm ∘ ⇑(0 : H^{s}(E, F) →L[ℂ] H^{s + j}(E, F)) = 0 by ext; simp] at hu
  refine hu.congr ?_
  filter_upwards [hmem] with ε hε u _
  exact hA ε hε u

/-- **The little-o approximation bound is uniform on compact sets.** If `θ = 1` near `0`, then for
`j ≥ 0` and a compact set `K ⊆ Hˢ`, `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0` as `ε → 0⁺`, uniformly for
`u ∈ K`. -/
theorem tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub (θ : 𝓢(E, ℂ))
    (hθ : ∀ᶠ η in 𝓝 0, θ η = 1) {j : ℝ} (hj : 0 ≤ j) {K : Set H^{s}(E, F)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun ε u ↦ ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖) 0
      (𝓝[>] 0) K := by
  obtain ⟨c, hc, hθc⟩ := Metric.eventually_nhds_iff.1 hθ
  replace hθc : ∀ η : E, ‖η‖ < c → θ η = 1 := fun η hη ↦ hθc (by rwa [dist_zero_right])
  set D := SchwartzMap.seminorm ℝ 0 0 θ + 1
  have hD (η : E) : ‖θ η - 1‖ ≤ D :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left (θ.norm_le_seminorm ℝ η) 1)
  have hB0 : 0 ≤ D / c ^ j := by positivity
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled differences `ε ^ (-j) (J_ε - 1)`, cut off for `ε ≤ 0`, are uniformly bounded.
  set A : ℝ → H^{s}(E, F) →L[ℂ] H^{s - j}(E, F) := fun ε ↦
    if 0 < ε then ((ε ^ (-j) : ℝ) : ℂ) • (mollifierCLM θ ε (s - j) s - inclusion (sub_le_self s hj))
    else 0
  have hA (ε : ℝ) (hε : 0 < ε) (u : H^{s}(E, F)) :
      ‖A ε u‖ = ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖ := by
    simp only [A, hε, ↓reduceIte, smul_apply, sub_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hε.le _)]
  have hAB (ε : ℝ) : ‖A ε‖ ≤ D / c ^ j := by
    by_cases hε : 0 < ε
    · refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun u ↦ ?_
      rw [hA ε hε]
      calc ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖
          ≤ ε ^ (-j) * (D * (ε / c) ^ j * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              (norm_mollifierCLM_sub_inclusion_le θ hε hj hc hθc hD u) (Real.rpow_nonneg hε.le _)
        _ = D / c ^ j * ‖u‖ := by
            rw [Real.div_rpow hε.le hc.le, Real.rpow_neg hε.le]
            field_simp [(Real.rpow_pos_of_pos hε j).ne']
    · simp only [A, hε, ↓reduceIte, norm_zero]
      exact hB0
  have hlim (u : H^{s}(E, F)) : Tendsto (fun ε ↦ A ε u) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_neg_mul_norm_mollifierCLM_sub θ hθ hj u).congr' ?_
    filter_upwards [hpos] with ε hε
    rw [hA ε hε]
  have hu := uniformContinuous_norm.comp_tendstoUniformlyOn
    (ContinuousLinearMap.tendstoUniformlyOn_of_isCompact (A₀ := 0) hAB (by simpa using hlim) hK)
  rw [show norm ∘ ⇑(0 : H^{s}(E, F) →L[ℂ] H^{s - j}(E, F)) = 0 by ext; simp] at hu
  refine hu.congr ?_
  filter_upwards [hpos] with ε hε u _
  exact hA ε hε u

end BesselPotentialSpace
