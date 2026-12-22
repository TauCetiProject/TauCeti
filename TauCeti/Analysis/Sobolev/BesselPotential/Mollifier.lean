/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.ImaginaryOrder
public import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Sobolev.BesselPotential.Friedrichs
import TauCeti.Analysis.RCLike.NormSMul
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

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
  (`BesselPotentialSpace.norm_mollifierCLM_sub_inclusion_le`). On the Fourier side `J_ε - 1`
  multiplies by `(θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)`
  (`BesselPotentialSpace.coeFn_fourier_toLp_mollifierCLM_sub_inclusion`), and `θ(ε ξ) - 1`
  vanishes unless `‖ξ‖ ≥ c / ε`, where `⟨ξ⟩ ^ (-j) ≤ (ε / c) ^ j`.
* **The little-o bounds.** For each `u ∈ Hˢ`, `ε ^ j ‖J_ε u‖_{s+j} → 0` for `j > 0`
  (`BesselPotentialSpace.tendsto_rpow_mul_norm_mollifierCLM`), and if `θ = 1` near `0`,
  `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0`
  (`BesselPotentialSpace.tendsto_rpow_neg_mul_norm_mollifierCLM_sub`) as `ε → 0⁺`. For `j = 0`
  the latter is the convergence `J_ε u → u` in `Hˢ`. Both limits are uniform for `u` in a compact
  subset of `Hˢ`
  (`BesselPotentialSpace.tendstoUniformlyOn_rpow_mul_norm_mollifierCLM`,
  `BesselPotentialSpace.tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub`). They are not
  uniform on bounded sets: the factor `ε ^ j ⟨ξ⟩ ^ j θ(ε ξ)` is not small at `‖ξ‖ ≈ 1 / ε`.

The little-o limits are dominated convergence on the Fourier side
(`BesselPotentialSpace.tendsto_norm_of_coeFn_fourier_toLp`): the rescaled symbols are bounded
uniformly in `ε ∈ (0, 1]` by the constants of the first two bounds and tend to `0` pointwise.
Uniformity on compact sets follows since a uniformly bounded family of operators converging
strongly to `0` converges uniformly on compact sets
(`ContinuousLinearMap.tendstoUniformlyOn_norm_apply_of_isCompact`).

These are the estimates of the Bona–Smith method for continuous dependence of solutions of
quasilinear evolution equations on their data: one solves with the mollified data `J_ε u₀`,
which lie in `H^{s+1}` with norm `O(ε⁻¹)`, and compares the solutions for two values of `ε` in
`L²`, where the data differ by `o(ε ^ s)`.

The mollifiers also have the structure the Bona–Smith method uses:

* `J_ε` commutes with directional derivatives
  (`BesselPotentialSpace.lineDerivCLM_mollifierCLM`) and with the Bessel potentials
  (`BesselPotentialSpace.besselPotentialCLM_mollifierCLM`).
* For real-valued `θ` it is self-adjoint on every `Hˢ`, in particular on `L² = H⁰`
  (`BesselPotentialSpace.inner_mollifierCLM_left`); if `θ (-η) = conj (θ η)`, for instance for
  real even `θ`, it commutes with conjugation of the values, so it preserves real fields
  (`BesselPotentialSpace.mollifierCLM_conjPostcomp`).
* `‖J_ε u‖_r ≤ ‖θ‖_∞ ‖u‖_s` for `r ≤ s`, uniformly in `ε`
  (`BesselPotentialSpace.norm_mollifierCLM_apply_le_of_le`), and if only `θ 0 = 1`,
  `J_ε u → u` in `Hˢ` as `ε → 0`, `ε ≠ 0` (`BesselPotentialSpace.tendsto_mollifierCLM_self`).
* If `θ = 1` on the closed ball of radius `c` and `û` vanishes outside the ball of radius `N`,
  then `J_ε u = u` once `|ε| N ≤ c`
  (`BesselPotentialSpace.mollifierCLM_eq_self_of_truncationCLM_eq`).

The smoothing and approximation bounds and their little-o forms need neither radial symmetry nor
real values of `θ`, and among them only the approximation statements need `θ = 1` near `0`. The
structure results state the conditions on `θ` they need: real values for self-adjointness,
`θ (-η) = conj (θ η)` for the commutation with conjugation, `θ 0 = 1` for `J_ε u → u`, and `θ = 1`
on a closed ball for `J_ε u = u`. For `ε = 0` the symbol `θ 0` need not map `Hˢ` into
`Hʳ`, and `mollifierCLM θ 0 r s` is the junk value `0`.

## References

* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*,
  Philos. Trans. Roy. Soc. London Ser. A 278 (1975), 555–601, Lemma 5.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open FourierTransform TemperedDistribution
open scoped ENNReal NNReal BesselPotentialSpace SchwartzMap ComplexConjugate InnerProductSpace

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {r s : ℝ}

/-! ### The mollifier symbols -/

/-- The symbol `θ(ε ξ) ⟨ξ⟩ ^ a` of the mollifier `J_ε : Hˢ → H^{s+a}` on the weighted Fourier
transforms, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. -/
def mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) (ξ : E) : ℂ :=
  θ (ε • ξ) * (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The value of the mollifier symbol: `θ(ε ξ) ⟨ξ⟩ ^ a`. -/
theorem mollifierSymbol_apply (θ : 𝓢(E, ℂ)) (ε a : ℝ) (ξ : E) :
    mollifierSymbol θ ε a ξ = θ (ε • ξ) * (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ) :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mollifier symbol is smooth with derivatives of polynomial growth, so it is a Fourier
multiplier on tempered distributions. -/
theorem hasTemperateGrowth_mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) :
    (mollifierSymbol θ ε a).HasTemperateGrowth := by
  rw [funext (mollifierSymbol_apply θ ε a)]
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
  rw [mollifierSymbol_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_comm]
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

/-- For `ε = 0`, `mollifierSymbolLinfty θ 0 a` is the junk value `0`. -/
@[simp]
theorem mollifierSymbolLinfty_zero (θ : 𝓢(E, ℂ)) (a : ℝ) :
    mollifierSymbolLinfty θ 0 a = (0 : Lp ℂ ∞ (volume : Measure E)) := by
  simp only [mollifierSymbolLinfty, ↓reduceDIte]

/-! ### The mollifier between the spaces `Hˢ` -/

/-- The **mollifier** `J_ε : Hˢ → Hʳ` with symbol `θ(ε ·)`, for a scalar Schwartz function `θ` and
`ε ≠ 0`: on the weighted Fourier transforms it multiplies by `θ(ε ξ) ⟨ξ⟩ ^ (r - s)`
(`BesselPotentialSpace.coeFn_fourier_toLp_mollifierCLM`), and on the underlying tempered
distributions it is the Fourier multiplier with symbol `θ(ε ·)`
(`BesselPotentialSpace.toDistr_mollifierCLM`). For `ε = 0` it is the junk value `0`. -/
def mollifierCLM (θ : 𝓢(E, ℂ)) (ε r s : ℝ) : H^{s}(E, F) →L[ℂ] H^{r}(E, F) :=
  fourierMultiplierLinftyCLM r s (mollifierSymbolLinfty θ ε (r - s))

theorem mollifierCLM_def (θ : 𝓢(E, ℂ)) (ε r s : ℝ) :
    mollifierCLM (F := F) θ ε r s =
      fourierMultiplierLinftyCLM r s (mollifierSymbolLinfty θ ε (r - s)) :=
  (rfl)

/-- For `ε = 0`, `mollifierCLM θ 0 r s` is the junk value `0`. -/
@[simp]
theorem mollifierCLM_zero (θ : 𝓢(E, ℂ)) (r s : ℝ) : mollifierCLM (F := F) θ 0 r s = 0 := by
  ext1 u
  rw [zero_apply, ← norm_le_zero_iff]
  simpa [mollifierCLM_def] using norm_fourierMultiplierLinftyCLM_apply_le (r := r)
    (0 : Lp ℂ ∞ (volume : Measure E)) u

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
  simp only [Pi.mul_apply, mollifierSymbol_apply]
  rw [mul_left_comm, ← Complex.ofReal_mul, ← TauCeti.one_add_norm_sq_rpow_add, add_sub_cancel]

/-- **The mollifiers of all orders agree.** If `u ∈ Hˢ` and `v ∈ Hᵗ` are the same tempered
distribution, so are `J_ε u ∈ Hʳ` and `J_ε v ∈ H^{r'}`. -/
theorem toDistr_mollifierCLM_eq_of_toDistr_eq {t r' : ℝ} (θ : 𝓢(E, ℂ)) (ε : ℝ) {u : H^{s}(E, F)}
    {v : H^{t}(E, F)} (h : u.toDistr = v.toDistr) :
    (mollifierCLM θ ε r s u).toDistr = (mollifierCLM θ ε r' t v).toDistr := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [mollifierCLM_zero, zero_apply, toDistr_zero]
  · rw [toDistr_mollifierCLM θ hε, toDistr_mollifierCLM θ hε, h]

/-- The mollifier `J_ε u ∈ Hʳ`, read in a weaker `H^{r'}`, is the mollifier into `H^{r'}`. -/
@[simp]
theorem inclusion_mollifierCLM {r' : ℝ} (θ : 𝓢(E, ℂ)) (ε : ℝ) (h : r' ≤ r) (u : H^{s}(E, F)) :
    inclusion h (mollifierCLM θ ε r s u) = mollifierCLM θ ε r' s u :=
  ext (by rw [toDistr_inclusion, toDistr_mollifierCLM_eq_of_toDistr_eq θ ε rfl])

/-- The mollifier of `u ∈ Hˢ`, read in a weaker `H^{s'}`, is the mollifier of `u`. -/
@[simp]
theorem mollifierCLM_inclusion {s' : ℝ} (θ : 𝓢(E, ℂ)) (ε : ℝ) (h : s' ≤ s) (u : H^{s}(E, F)) :
    mollifierCLM θ ε r s' (inclusion h u) = mollifierCLM θ ε r s u :=
  ext (toDistr_mollifierCLM_eq_of_toDistr_eq θ ε (toDistr_inclusion h u))

/-! ### Structure -/

/-- **Mollifiers commute with directional derivatives**: `∂_v J_ε u = J_ε ∂_v u`. -/
theorem lineDerivCLM_mollifierCLM (θ : 𝓢(E, ℂ)) (ε : ℝ) (v : E) (u : H^{s + 1}(E, F)) :
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v (mollifierCLM θ ε (r + 1) (s + 1) u) =
      mollifierCLM θ ε r s (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v u) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [mollifierCLM_zero, zero_apply, map_zero]
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_lineDerivCLM v (mollifierCLM θ ε (r + 1) (s + 1) u),
    coeFn_fourier_toLp_mollifierCLM (r := r + 1) θ hε u,
    coeFn_fourier_toLp_mollifierCLM (r := r) θ hε
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v u),
    coeFn_fourier_toLp_lineDerivCLM v u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, add_sub_add_right_eq_sub, smul_comm]

/-- **Mollifiers commute with the Bessel potentials**: `Λᶻ J_ε u = J_ε Λᶻ u` in `H^{r - re z}` for
`u ∈ Hˢ`, every complex order `z`, in particular every real one, and every `ε`. -/
theorem besselPotentialCLM_mollifierCLM (θ : 𝓢(E, ℂ)) (ε : ℝ) (z : ℂ) (u : H^{s}(E, F)) :
    besselPotentialCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top z (mollifierCLM θ ε r s u) =
      mollifierCLM θ ε (r - z.re) (s - z.re)
        (besselPotentialCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top z u) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [mollifierCLM_zero, zero_apply, map_zero]
  have hθ : (fun ξ : E ↦ θ (ε • ξ)).HasTemperateGrowth := by fun_prop
  have hz := TauCeti.hasTemperateGrowth_japaneseBracketCpow (H := E) z
  refine ext ?_
  rw [toDistr_besselPotentialCLM, toDistr_mollifierCLM θ hε, toDistr_mollifierCLM θ hε,
    toDistr_besselPotentialCLM, fourierMultiplierCLM_fourierMultiplierCLM_apply hθ hz,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hz hθ, mul_comm]

/-- **Self-adjointness.** For real-valued `θ` the mollifier is self-adjoint on every `Hˢ`, in
particular on `L² = H⁰`. -/
theorem inner_mollifierCLM_left {θ : 𝓢(E, ℂ)} (hθ : ∀ η, conj (θ η) = θ η) (ε : ℝ)
    (u v : H^{s}(E, F)) :
    ⟪mollifierCLM θ ε s s u, v⟫_ℂ = ⟪u, mollifierCLM θ ε s s v⟫_ℂ := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [mollifierCLM_zero, zero_apply, inner_zero_left, inner_zero_right]
  refine inner_fourierMultiplierLinftyCLM_left (Lp.ext ?_) u v
  filter_upwards [Lp.coeFn_star (mollifierSymbolLinfty θ ε (s - s)),
    coeFn_mollifierSymbolLinfty θ hε (s - s)] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂, mollifierSymbol_apply, Complex.star_def, map_mul,
    Complex.conj_ofReal, hθ]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] in
/-- If `θ (-η) = conj (θ η)`, for instance if `θ` is real and even, the mollifier commutes with a
conjugate-linear map applied to the values. So it commutes with complex conjugation, and maps
real-valued functions to real-valued functions. -/
theorem mollifierCLM_conjPostcomp {θ : 𝓢(E, ℂ)} (hθ : ∀ η, conj (θ (-η)) = θ η) (ε : ℝ)
    (L : F →L⋆[ℂ] G) (u : H^{s}(E, F)) :
    mollifierCLM θ ε r s (conjPostcomp E s 2 L u) =
      conjPostcomp E r 2 L (mollifierCLM θ ε r s u) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp only [mollifierCLM_zero, zero_apply, map_zero]
  exact fourierMultiplierLinftyCLM_conjPostcomp
    (Lp.ae_eq_conj_neg_of_ae_eq (coeFn_mollifierSymbolLinfty θ hε (r - s)) fun ξ ↦ by
      rw [mollifierSymbol_apply, mollifierSymbol_apply, map_mul, Complex.conj_ofReal, norm_neg,
        smul_neg, hθ]) L u

/-- **The mollifiers are uniformly bounded.** From `Hˢ` to `Hʳ`, `r ≤ s`, the mollifier has norm
at most `sup ‖θ‖`, for every `ε`. -/
theorem norm_mollifierCLM_apply_le_of_le (θ : 𝓢(E, ℂ)) (h : r ≤ s) (ε : ℝ) (u : H^{s}(E, F)) :
    ‖mollifierCLM θ ε r s u‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ * ‖u‖ := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [mollifierCLM_zero, zero_apply, norm_zero]
    positivity
  refine norm_le_of_fourier_toLp ?_
  filter_upwards [coeFn_fourier_toLp_mollifierCLM θ hε u] with ξ hξ
  rw [hξ, norm_smul]
  gcongr
  rw [mollifierSymbol_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (TauCeti.one_add_norm_sq_rpow_le_one ξ (sub_nonpos.2 h))).trans
    (SchwartzMap.norm_le_seminorm ℝ θ _)

/-- **Convergence to the identity.** If `θ 0 = 1`, then `J_ε u → u` in `Hˢ` as `ε → 0`, `ε ≠ 0`,
for every `u ∈ Hˢ`. -/
theorem tendsto_mollifierCLM_self {θ : 𝓢(E, ℂ)} (hθ : θ 0 = 1) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ mollifierCLM θ ε s s u) (𝓝[≠] 0) (𝓝 u) := by
  obtain ⟨w, hw, hlim⟩ := exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le_and_tendsto s θ
    hθ u.bessel_toDistr_eq_toLp
  have h := ((toLpₗᵢ E F s 2).symm.continuous.tendsto _).comp
    (hlim.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  rw [toLpₗᵢ_symm_apply_eq_ofLp, ofLp_toLp] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) ↦ ext ?_)
  rw [Function.comp_apply, toLpₗᵢ_symm_apply_eq_ofLp, toDistr_ofLp, ← (hw ε).1,
    toDistr_mollifierCLM θ hε]
  simp

/-- **Band-limited functions.** If `θ = 1` on the closed ball of radius `c` and `u ∈ Hˢ` has only
frequencies `‖ξ‖ ≤ N`, then `J_ε u = u` for `ε ≠ 0` with `|ε| N ≤ c`. -/
theorem mollifierCLM_eq_self_of_truncationCLM_eq {θ : 𝓢(E, ℂ)} {c N ε : ℝ}
    (hθ : ∀ η ∈ Metric.closedBall (0 : E) c, θ η = 1) (hε₀ : ε ≠ 0) (hε : |ε| * N ≤ c)
    {u : H^{s}(E, F)} (hu : truncationCLM N s s u = u) : mollifierCLM θ ε s s u = u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  have h := coeFn_fourier_toLp_truncationCLM (r := s) N u
  rw [hu] at h
  filter_upwards [coeFn_fourier_toLp_mollifierCLM (r := s) θ hε₀ u, h] with ξ h₁ h₂
  rw [h₁]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · have hξc : ε • ξ ∈ Metric.closedBall (0 : E) c := by
      rw [mem_closedBall_zero_iff] at hξ ⊢
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hξ (abs_nonneg ε)).trans hε
    rw [mollifierSymbol_apply, hθ _ hξc]
    simp
  · rw [h₂, truncationSymbol_of_notMem hξ, zero_smul, smul_zero]

/-! ### The smoothing and approximation bounds -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The smoothing symbol bound.** If `⟨η⟩ ^ j ‖θ η‖ ≤ C` for every `η`, where
`⟨η⟩ = (1 + ‖η‖ ^ 2) ^ (1 / 2)` and `j ≥ 0`, then `‖θ(ε ξ) ⟨ξ⟩ ^ j‖ ≤ C ε ^ (-j)` for
`0 < ε ≤ 1`, because `ε ^ j ⟨ξ⟩ ^ j ≤ ⟨ε ξ⟩ ^ j`. -/
theorem norm_mollifierSymbol_le (θ : 𝓢(E, ℂ)) {ε j C : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hj : 0 ≤ j) (hC : ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C) (ξ : E) :
    ‖mollifierSymbol θ ε j ξ‖ ≤ C * ε ^ (-j) := by
  have hεj : 0 < ε ^ j := Real.rpow_pos_of_pos hε₀ j
  have hbracket :=
    TauCeti.min_mul_one_add_norm_sq_rpow_le_one_add_norm_smul_sq_rpow hε₀.ne' j ξ
  rw [abs_of_pos hε₀, min_eq_right (Real.rpow_le_one hε₀.le hε₁ hj)] at hbracket
  rw [mollifierSymbol_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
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

/-- **The symbol of `J_ε - 1`.** For `ε ≠ 0` and `j ≥ 0`, the weighted Fourier transform of
`J_ε u - u ∈ H^{s-j}`, where `u` is read in `H^{s-j}` through the inclusion, is
`(θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)` times that of `u ∈ Hˢ`. -/
theorem coeFn_fourier_toLp_mollifierCLM_sub_inclusion (θ : 𝓢(E, ℂ)) {ε j : ℝ} (hε : ε ≠ 0)
    (hj : 0 ≤ j) (u : H^{s}(E, F)) :
    ⇑(𝓕 (mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u).toLp :
        Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ)) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [toLp_sub, fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (mollifierCLM θ ε (s - j) s u).toLp : Lp F 2 (volume : Measure E))
      (𝓕 (inclusion (sub_le_self s hj) u).toLp),
    coeFn_fourier_toLp_mollifierCLM θ hε u, coeFn_fourier_toLp_inclusion (sub_le_self s hj) u]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, sub_sub_cancel_left, mollifierSymbol_apply, ← sub_smul,
    ← sub_one_mul]

/-- **The approximation bound of Bona and Smith.** If `θ = 1` on the ball of radius `c > 0` and
`‖θ η - 1‖ ≤ D` for every `η`, then for `ε > 0` and `j ≥ 0` the mollifier approximates the
identity to order `j` in the norm `j` derivatives weaker:
`‖J_ε u - u‖_{s-j} ≤ D (ε / c) ^ j ‖u‖_s`, where `u` is read in `H^{s-j}` through the inclusion. -/
theorem norm_mollifierCLM_sub_inclusion_le (θ : 𝓢(E, ℂ)) {ε j c D : ℝ} (hε : 0 < ε) (hj : 0 ≤ j)
    (hc : 0 < c) (hθ : ∀ η : E, ‖η‖ < c → θ η = 1) (hD : ∀ η : E, ‖θ η - 1‖ ≤ D)
    (u : H^{s}(E, F)) :
    ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖ ≤ D * (ε / c) ^ j * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  filter_upwards [coeFn_fourier_toLp_mollifierCLM_sub_inclusion θ hε.ne' hj u] with ξ hξ
  rw [hξ, norm_smul]
  exact mul_le_mul_of_nonneg_right
    (norm_sub_one_mul_one_add_norm_sq_rpow_le θ hε hj hc hθ hD ξ) (norm_nonneg _)

/-! ### The little-o bounds -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The rescaled smoothing symbol `ε ^ j θ(ε ξ) ⟨ξ⟩ ^ j` is bounded by `C` for `0 < ε ≤ 1`. -/
private theorem norm_rpow_mul_mollifierSymbol_le (θ : 𝓢(E, ℂ)) {ε j C : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (hj : 0 ≤ j) (hC : ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C) (ξ : E) :
    ‖((ε ^ j : ℝ) : ℂ) * mollifierSymbol θ ε j ξ‖ ≤ C := by
  refine (RCLike.norm_ofReal_smul_of_nonneg (K := ℂ) (Real.rpow_nonneg hε₀.le _) _).trans_le ?_
  calc ε ^ j * ‖mollifierSymbol θ ε j ξ‖ ≤ ε ^ j * (C * ε ^ (-j)) := by
        gcongr
        exact norm_mollifierSymbol_le θ hε₀ hε₁ hj hC ξ
    _ = C := by
        rw [Real.rpow_neg hε₀.le]
        field_simp [(Real.rpow_pos_of_pos hε₀ j).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The rescaled approximation symbol `ε ^ (-j) (θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)` is bounded by
`D / c ^ j` when `θ = 1` on the ball of radius `c` and `‖θ - 1‖ ≤ D`. -/
private theorem norm_rpow_neg_mul_sub_one_mul_le (θ : 𝓢(E, ℂ)) {ε j c D : ℝ} (hε : 0 < ε)
    (hj : 0 ≤ j) (hc : 0 < c) (hθ : ∀ η : E, ‖η‖ < c → θ η = 1)
    (hD : ∀ η : E, ‖θ η - 1‖ ≤ D) (ξ : E) :
    ‖((ε ^ (-j) : ℝ) : ℂ) * ((θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ))‖ ≤
      D / c ^ j := by
  refine (RCLike.norm_ofReal_smul_of_nonneg (K := ℂ) (Real.rpow_nonneg hε.le _) _).trans_le ?_
  calc ε ^ (-j) * ‖(θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ)‖
      ≤ ε ^ (-j) * (D * (ε / c) ^ j) := by
        gcongr
        exact norm_sub_one_mul_one_add_norm_sq_rpow_le θ hε hj hc hθ hD ξ
    _ = D / c ^ j := by
        rw [Real.div_rpow hε.le hc.le, Real.rpow_neg hε.le]
        field_simp

/-- The rescaled mollifiers `ε ^ j J_ε : Hˢ → H^{s+j}` are bounded by `C` for `0 < ε ≤ 1`. -/
private theorem norm_rpow_smul_mollifierCLM_apply_le (θ : 𝓢(E, ℂ)) {ε j C : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (hj : 0 ≤ j) (hC : ∀ η : E, (1 + ‖η‖ ^ 2) ^ (j / 2) * ‖θ η‖ ≤ C)
    (u : H^{s}(E, F)) :
    ‖((ε ^ j : ℝ) : ℂ) • mollifierCLM θ ε (s + j) s u‖ ≤ C * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  filter_upwards [coeFn_fourier_toLp_smul_of_ae_eq
    (coeFn_fourier_toLp_mollifierCLM θ hε₀.ne' u)] with ξ hξ
  rw [hξ, norm_smul, add_sub_cancel_left]
  gcongr
  exact norm_rpow_mul_mollifierSymbol_le θ hε₀ hε₁ hj hC ξ

/-- The rescaled differences `ε ^ (-j) (J_ε - 1) : Hˢ → H^{s-j}` are bounded by `D / c ^ j`
when `θ = 1` on the ball of radius `c` and `‖θ - 1‖ ≤ D`. -/
private theorem norm_rpow_neg_smul_mollifierCLM_sub_inclusion_le (θ : 𝓢(E, ℂ)) {ε j c D : ℝ}
    (hε : 0 < ε) (hj : 0 ≤ j) (hc : 0 < c) (hθ : ∀ η : E, ‖η‖ < c → θ η = 1)
    (hD : ∀ η : E, ‖θ η - 1‖ ≤ D) (u : H^{s}(E, F)) :
    ‖((ε ^ (-j) : ℝ) : ℂ) • (mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u)‖ ≤
      D / c ^ j * ‖u‖ := by
  refine norm_le_of_fourier_toLp ?_
  filter_upwards [coeFn_fourier_toLp_smul_of_ae_eq
    (coeFn_fourier_toLp_mollifierCLM_sub_inclusion θ hε.ne' hj u)] with ξ hξ
  rw [hξ, norm_smul]
  gcongr
  exact norm_rpow_neg_mul_sub_one_mul_le θ hε hj hc hθ hD ξ

/-- **The little-o smoothing bound.** For `j > 0` and every `u ∈ Hˢ`,
`ε ^ j ‖J_ε u‖_{s+j} → 0` as `ε → 0⁺`. -/
theorem tendsto_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := θ.exists_one_add_norm_sq_rpow_mul_norm_le j
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled symbols `ε ^ j θ(ε ξ) ⟨ξ⟩ ^ j` are bounded by `C` and tend to `0`.
  refine (tendsto_norm_of_coeFn_fourier_toLp (u := u)
    (v := fun ε ↦ ((ε ^ j : ℝ) : ℂ) • mollifierCLM θ ε (s + j) s u)
    (n := fun ε ξ ↦ ((ε ^ j : ℝ) : ℂ) * mollifierSymbol θ ε j ξ) (B := C)
    ?_ ?_ ?_).congr' ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact .of_forall (norm_rpow_mul_mollifierSymbol_le θ hε.1 hε.2 hj.le hC)
  · refine .of_forall fun ξ ↦ ?_
    have h₁ : Tendsto (fun ε : ℝ ↦ ((ε ^ j : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 j (Or.inr hj.le)).tendsto
      rw [Real.zero_rpow hj.ne'] at h
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp h
    have h₂ : Continuous fun ε : ℝ ↦ mollifierSymbol θ ε j ξ := by
      simp only [mollifierSymbol_apply]
      fun_prop
    simpa using (h₁.mul (h₂.tendsto 0)).mono_left nhdsWithin_le_nhds
  · filter_upwards [hpos] with ε hε
    have h := coeFn_fourier_toLp_smul_of_ae_eq (a := ((ε ^ j : ℝ) : ℂ))
      (coeFn_fourier_toLp_mollifierCLM (r := s + j) θ hε.ne' u)
    rwa [add_sub_cancel_left] at h
  · filter_upwards [hpos] with ε hε
    exact RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _

/-- **The little-o approximation bound.** If `θ = 1` near `0`, then for `j ≥ 0` and every
`u ∈ Hˢ`, `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0` as `ε → 0⁺`. For `j = 0` this is the convergence
`J_ε u → u` in `Hˢ`. -/
theorem tendsto_rpow_neg_mul_norm_mollifierCLM_sub (θ : 𝓢(E, ℂ)) (hθ : ∀ᶠ η in 𝓝 0, θ η = 1)
    {j : ℝ} (hj : 0 ≤ j) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, D, hθc, hD⟩ := SchwartzMap.exists_ball_eq_and_norm_sub_le hθ
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled symbols `ε ^ (-j) (θ(ε ξ) - 1) ⟨ξ⟩ ^ (-j)` are bounded by `D / c ^ j` and vanish
  -- at each `ξ` once `ε ‖ξ‖ < c`.
  refine (tendsto_norm_of_coeFn_fourier_toLp (u := u)
    (v := fun ε ↦ ((ε ^ (-j) : ℝ) : ℂ) •
      (mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u))
    (n := fun ε ξ ↦ ((ε ^ (-j) : ℝ) : ℂ) *
      ((θ (ε • ξ) - 1) * (((1 + ‖ξ‖ ^ 2) ^ (-j / 2) : ℝ) : ℂ))) (B := D / c ^ j)
    ?_ ?_ ?_).congr' ?_
  · filter_upwards [hpos] with ε hε
    exact .of_forall (norm_rpow_neg_mul_sub_one_mul_le θ hε hj hc hθc hD)
  · refine .of_forall fun ξ ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < c / (‖ξ‖ + 1) by positivity)] with ε hε
    have hεξ : ‖ε • ξ‖ < c := by
      rw [norm_smul, Real.norm_of_nonneg hε.1.le]
      calc ε * ‖ξ‖ ≤ ε * (‖ξ‖ + 1) := by nlinarith [hε.1]
        _ < c := (lt_div_iff₀ (by positivity)).1 hε.2
    rw [hθc _ hεξ, sub_self, zero_mul, mul_zero]
  · filter_upwards [hpos] with ε hε
    exact coeFn_fourier_toLp_smul_of_ae_eq
      (coeFn_fourier_toLp_mollifierCLM_sub_inclusion θ hε.ne' hj u)
  · filter_upwards [hpos] with ε hε
    exact RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _

/-- **The little-o smoothing bound is uniform on compact sets.** For `j > 0` and a compact set
`K ⊆ Hˢ`, `ε ^ j ‖J_ε u‖_{s+j} → 0` as `ε → 0⁺`, uniformly for `u ∈ K`. -/
theorem tendstoUniformlyOn_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j)
    {K : Set H^{s}(E, F)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε u ↦ ε ^ j * ‖mollifierCLM θ ε (s + j) s u‖) 0 (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ := θ.exists_one_add_norm_sq_rpow_mul_norm_le j
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC 0)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled mollifiers `ε ^ j J_ε` are bounded by `C` for `ε ∈ (0, 1]`.
  refine (ContinuousLinearMap.tendstoUniformlyOn_norm_apply_of_isCompact
    (A := fun ε ↦ ((ε ^ j : ℝ) : ℂ) • mollifierCLM θ ε (s + j) s) (C := C) ?_
    (fun u ↦ ?_) hK).congr ?_
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact ContinuousLinearMap.opNorm_le_bound _ hC0
      (norm_rpow_smul_mollifierCLM_apply_le θ hε.1 hε.2 hj.le hC)
  · refine (tendsto_rpow_mul_norm_mollifierCLM θ hj u).congr' ?_
    filter_upwards [hpos] with ε hε
    rw [smul_apply]
    exact (RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _).symm
  · filter_upwards [hpos] with ε hε u _
    dsimp only
    rw [smul_apply]
    exact RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _

/-- **The little-o approximation bound is uniform on compact sets.** If `θ = 1` near `0`, then for
`j ≥ 0` and a compact set `K ⊆ Hˢ`, `ε ^ (-j) ‖J_ε u - u‖_{s-j} → 0` as `ε → 0⁺`, uniformly for
`u ∈ K`. -/
theorem tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub (θ : 𝓢(E, ℂ))
    (hθ : ∀ᶠ η in 𝓝 0, θ η = 1) {j : ℝ} (hj : 0 ≤ j) {K : Set H^{s}(E, F)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun ε u ↦ ε ^ (-j) * ‖mollifierCLM θ ε (s - j) s u - inclusion (sub_le_self s hj) u‖) 0
      (𝓝[>] 0) K := by
  obtain ⟨c, hc, D, hθc, hD⟩ := SchwartzMap.exists_ball_eq_and_norm_sub_le hθ
  have hB0 : 0 ≤ D / c ^ j := by have := (norm_nonneg _).trans (hD 0); positivity
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  -- The rescaled differences `ε ^ (-j) (J_ε - 1)` are bounded by `D / c ^ j` for `ε > 0`.
  refine (ContinuousLinearMap.tendstoUniformlyOn_norm_apply_of_isCompact
    (A := fun ε ↦
      ((ε ^ (-j) : ℝ) : ℂ) • (mollifierCLM θ ε (s - j) s - inclusion (sub_le_self s hj)))
    (C := D / c ^ j) ?_ (fun u ↦ ?_) hK).congr ?_
  · filter_upwards [hpos] with ε hε
    exact ContinuousLinearMap.opNorm_le_bound _ hB0
      (norm_rpow_neg_smul_mollifierCLM_sub_inclusion_le θ hε hj hc hθc hD)
  · refine (tendsto_rpow_neg_mul_norm_mollifierCLM_sub θ hθ hj u).congr' ?_
    filter_upwards [hpos] with ε hε
    rw [smul_apply, sub_apply]
    exact (RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _).symm
  · filter_upwards [hpos] with ε hε u _
    dsimp only
    rw [smul_apply, sub_apply]
    exact RCLike.norm_ofReal_smul_of_nonneg (Real.rpow_nonneg hε.le _) _

end BesselPotentialSpace
