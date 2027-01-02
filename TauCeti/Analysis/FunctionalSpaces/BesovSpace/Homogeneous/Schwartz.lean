/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.DyadicPartition
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Schwartz functions and the homogeneous Besov spaces over `L²`

Let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump function `φ` on a
real inner product space `E` of dimension `n`. For a Schwartz function `f` the blocks `Pⱼ f` are
`L²` functions with two kinds of control:

* at high frequencies they decay faster than every power of `2^{-j}`, because `f` lies in every
  inhomogeneous Besov space `B^s_{2,∞}` (`SchwartzMap.memBesov`), whose blocks agree with the
  homogeneous ones for `j ≥ 1`;
* at low frequencies Bernstein's inequality from `L¹` to `L²`
  (`ContDiffBump.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le`) and the uniform `L¹`
  bound of the blocks give `‖Pⱼ f‖₂ ≤ C 2^{jn/2} ‖f‖₁`.

So `2^{js} ‖Pⱼ f‖₂` is bounded over `j ∈ ℤ` exactly when the low-frequency weight `2^{j(s + n/2)}`
stays bounded as `j → -∞`, that is for `s ≥ -n/2`
(`SchwartzMap.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le`): every Schwartz
function lies in `\dot B^s_{2,∞}` for `s ≥ -n/2` (`SchwartzMap.memHomogeneousBesov_two_top`).
The bound `s ≥ -n/2` cannot be lowered in general, since `‖Pⱼ f‖₂` is comparable to
`2^{jn/2} |𝓕 f (0)|` as `j → -∞`. For `s > -n/2` the weighted blocks decay geometrically in both
directions, so every Schwartz function lies in `\dot B^s_{2,q}` for every `q ≠ 0`
(`SchwartzMap.memHomogeneousBesov_two`), in particular in the spaces `\dot B^s_{2,1}` of the data of
the Strichartz estimates.

If `∫ f ≠ 0`, then `𝓕 f (0) ≠ 0`, and by Plancherel's theorem `‖Pⱼ f‖₂ ≥ c 2^{jn/2}` at low
frequencies. So `f` lies in `\dot B^s_{2,q}` only for `s > -n/2`, or `s = -n/2` and `q = ∞`
(`SchwartzMap.memHomogeneousBesov_two_iff_of_integral_ne_zero`).

With `σ = -s ≤ n/2` the bound reads `‖Pⱼ f‖₂ ≤ C 2^{jσ}`. Since the blocks are self-adjoint, it
bounds the pairing of `f` with every `v ∈ L²` whose spectrum lies at the scale `2^j`, in the sense
that `v` is reproduced by the blocks `P_{d + j}`, `-L ≤ d < L`:
`|⟪f, v⟫| ≤ K 2^{jσ} ‖v‖₂` (`SchwartzMap.exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq`). The
blocks of an element `u` of `\dot B^s_{2,q}` are such functions, and so are their images `A Pⱼ u`
under every bounded operator `A` on `L²` commuting with the `L²` Fourier multipliers, for every
order `σ ≤ n/2` of the bound (`TauCeti.HomogeneousBesovSpace.exists_norm_inner_apply_block_le`).
So under the realisation condition `s < n/2`, or `s = n/2` and `q ≤ 1`, the pairings `⟪f, A Pⱼ u⟫`
are dominated by a summable sequence, uniformly over the operators `A` of norm at most `1`
(`TauCeti.HomogeneousBesovSpace.exists_summable_norm_inner_apply_block_le`), and the pairings
`⟪f, Pⱼ u⟫` are absolutely summable
(`TauCeti.HomogeneousBesovSpace.summable_norm_inner_toLp_block`): at `s = n/2` the bound
with `σ = s` is the weighted block norm `2^{js} ‖Pⱼ u‖₂`, summable for `q ≤ 1`, and for `s < n/2`
the bounds with `σ = s ± ε`, `ε = n/2 - s`, gain the factor `2^{-ε|j|}` over the weighted block
norms, which are bounded for every `q`. This covers the homogeneous Sobolev spaces
`\dot H^s = \dot B^s_{2,2}` with `s < n/2`. The uniformity over `A` is what lets the pairings of
`f` with the dyadic series of an evolution `∑ⱼ A(t) Pⱼ u` be differentiated term by term in `t`.
For scalar `f`, the sum of the pairings
`∫ f(x) Pⱼ u(x) dx` is the value at `f` of the realisation `∑ⱼ Pⱼ u` of `u` as a tempered
distribution (`TauCeti.HomogeneousBesovSpace.hasSum_integral_mul_block`), and the sum of the
`⟪f, Pⱼ u⟫` is its value at `conj f` (`TauCeti.HomogeneousBesovSpace.hasSum_inner_toLp_block`).
The pairings `⟪f, ψⱼ(D) u⟫` with the blocks of any smooth homogeneous dyadic partition `ψ`
(`TauCeti.IsHomogeneousDyadicPartition`) have the same sum
(`TauCeti.HomogeneousBesovSpace.hasSum_inner_toLp_dyadicBlock`), because `ψⱼ(D) Pₖ u = 0` unless
`j` and `k` are close, and the remaining double series converges absolutely.
This is how test functions are paired with dyadic series of evolutions of homogeneous Besov and
Sobolev data.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.1
  (Bernstein) and Section 2.3.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology
open scoped ENNReal FourierTransform NNReal SchwartzMap ComplexConjugate InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace SchwartzMap

/-- **The homogeneous blocks of a Schwartz function are bounded in `\dot B^s_{2,∞}`.** Let `n` be
the dimension of `E` and `s ≥ -n/2`. For every Schwartz function `f` there is `C` such that
`2^{js} ‖Pⱼ f‖₂ ≤ C` for every `j ∈ ℤ`, where `Pⱼ` is the `L²` Fourier multiplier with any symbol
in `L^∞` almost everywhere equal to `ψⱼ`. -/
theorem exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le (f : 𝓢(E, F))
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : -((Module.finrank ℝ E : ℝ) / 2) ≤ s) :
    ∃ C : ℝ, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        (2 : ℝ) ^ (s * j) * ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ ≤ C := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  -- High frequencies: the blocks of `f ∈ B^{s'}_{2,∞} ⊆ \dot B^{s'}_{2,∞}` for `s' = max s 1 > 0`.
  set s' : ℝ := max s 1
  obtain ⟨g, hg, hmem⟩ := memHomogeneousBesov_iff.1 ((f.memBesov φ s' 2 (q := ∞)
    ENNReal.top_ne_zero).memHomogeneousBesov (lt_max_of_lt_right one_pos) ENNReal.top_ne_zero)
  obtain ⟨K, hK⟩ := memℓp_infty_iff.1 hmem
  have hgm (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E))
      (hm : m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))) :
      Lp.fourierMultiplierCLM F m (f.toLp 2) = g j :=
    Lp.toTemperedDistribution_injective <| by
      dsimp only
      rw [← hg, ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hm,
        Lp.toTemperedDistribution_toLp_eq]
  -- Low frequencies: Bernstein's inequality from `L¹`, `‖Pⱼ f‖₂ ≤ C 2^{jn/2} ‖f‖₁`.
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le_eLpNorm (F := F)
    le_rfl one_le_two
  set A : ℝ≥0∞ := C * eLpNorm f 1 volume
  have hlow (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E))
      (hm : m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))) :
      ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ ≤ A.toReal * (2 : ℝ) ^ (n / 2 * j) := by
    have hexp : ((2 : ℝ) ^ j) ^ (n * ((1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹)) =
        (2 : ℝ) ^ (n / 2 * j) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
      congr 1
      simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
      ring
    have h := hC j m hm (f.toLp 2)
    rw [eLpNorm_congr_ae (f.coeFn_toLp two_ne_zero volume), hexp, mul_right_comm] at h
    rw [Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ (n / 2 * j)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (f.memLp 1 one_ne_zero volume).eLpNorm_ne_top) ENNReal.ofReal_ne_top) h
  refine ⟨max K A.toReal, fun j m hm ↦ ?_⟩
  rcases le_or_gt 0 j with hj | hj
  · -- For `j ≥ 0`, `2^{js} ≤ 2^{js'}`.
    refine le_max_of_le_left ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      one_le_two (mul_le_mul_of_nonneg_right (le_max_left s 1) (Int.cast_nonneg_iff.2 hj)))
      (norm_nonneg _)).trans ?_)
    rw [hgm j m hm]
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (s' * j))] using
      hK ⟨j, rfl⟩
  · -- For `j < 0`, `2^{js} 2^{jn/2} = 2^{j(s + n/2)} ≤ 1`.
    refine le_max_of_le_right ((mul_le_mul_of_nonneg_left (hlow j m hm) (by positivity)).trans ?_)
    rw [mul_left_comm, ← Real.rpow_add two_pos]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos
      one_le_two ?_)
    nlinarith [(Int.cast_lt_zero.2 hj : (j : ℝ) < 0)]

/-- **Schwartz functions lie in `\dot B^s_{2,∞}` for `s ≥ -n/2`**, where `n` is the dimension of
`E`: the weighted blocks `2^{js} ‖Pⱼ f‖₂` of a Schwartz function `f` are bounded over `j ∈ ℤ`.
This is the case `p = 2`, `q = ∞` of the homogeneous Besov membership, the exponents of the `L²`
multiplier calculus. -/
theorem memHomogeneousBesov_two_top (f : 𝓢(E, F)) (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : -((Module.finrank ℝ E : ℝ) / 2) ≤ s) :
    (f : 𝓢'(E, F)).MemHomogeneousBesov φ s 2 ∞ := by
  obtain ⟨C, hC⟩ := f.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le φ hs
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine (memHomogeneousBesov_iff_memℓp (f := fun j ↦ Lp.fourierMultiplierCLM F (m j) (f.toLp 2))
    fun j ↦ ?_).2 (memℓp_infty_iff.2 ⟨C, ?_⟩)
  · rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j),
      Lp.toTemperedDistribution_toLp_eq]
  · rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC j (m j) (hm j)

/-- **Schwartz functions lie in `\dot B^s_{2,q}` for `s > -n/2`**, where `n` is the dimension of
`E`, for every `q ≠ 0`; in particular in `\dot B^s_{2,1}`, the data space of the Strichartz
estimates. Their weighted blocks are bounded at the orders `-n/2` and `s + 1`, so at the order `s`
they decay geometrically in both directions. -/
theorem memHomogeneousBesov_two (f : 𝓢(E, F)) (φ : ContDiffBump (0 : E)) {s : ℝ} {q : ℝ≥0∞}
    (hs : -((Module.finrank ℝ E : ℝ) / 2) < s) (hq : q ≠ 0) :
    (f : 𝓢'(E, F)).MemHomogeneousBesov φ s 2 q :=
  (f.memHomogeneousBesov_two_top φ le_rfl).of_lt_of_lt
    (f.memHomogeneousBesov_two_top φ (by linarith)) hs (lt_add_one s) hq

/-- By Plancherel's theorem the cutoff `ψⱼ` and its kernel `𝓕⁻ ψⱼ` have the same `L²` norm. -/
private theorem norm_toLp_two_littlewoodPaleySchwartz (φ : ContDiffBump (0 : E)) (j : ℤ) :
    ‖(φ.littlewoodPaleySchwartz j).toLp 2 (volume : Measure E)‖ =
      (eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) 2 volume).toReal := by
  rw [← φ.coe_littlewoodPaleySchwartz, ← fourierInv_coe, ← norm_toLp]
  have h := Lp.norm_fourier_eq ((𝓕⁻ (φ.littlewoodPaleySchwartz j)).toLp 2 (volume : Measure E))
  rwa [toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq] at h

/-- **Low-frequency lower bound.** If `∫ f ≠ 0`, then the `L²` norms of the homogeneous blocks of
the Schwartz function `f` are at least a multiple of `2^{jn/2}` at low frequencies, where `n` is the
dimension of `E`. -/
private theorem exists_forall_le_norm_fourierMultiplierCLM_littlewoodPaley [Nontrivial E]
    (f : 𝓢(E, F)) (φ : ContDiffBump (0 : E)) (hf : ∫ x, f x ≠ 0) :
    ∃ c > 0, ∃ N : ℤ, ∀ j ≤ N, ∀ m : Lp ℂ ∞ (volume : Measure E),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        c * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 * j) ≤
          ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ := by
  have hf0 : 0 < ‖𝓕 f 0‖ := by
    rw [norm_pos_iff, fourier_coe, Real.fourier_apply_zero]
    exact hf
  -- Near the origin `‖𝓕 f ξ‖ ≥ ‖𝓕 f 0‖ / 2`, and `ψⱼ` lives there for `j ≤ N`.
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((𝓕 f).continuous.norm.tendsto 0).eventually_const_lt (half_lt_self hf0))
  obtain ⟨N, hN⟩ := ((TauCeti.tendsto_zpow_atBot_nhds_zero_of_one_lt
    (one_lt_two (α := ℝ))).eventually_lt_const (div_pos hδ φ.rOut_pos)).exists_forall_of_atBot
  set K := ‖(φ.littlewoodPaleySchwartz 0).toLp 2 (volume : Measure E)‖
  have hnorm (j : ℤ) : ‖(φ.littlewoodPaleySchwartz j).toLp 2 (volume : Measure E)‖ =
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 * j) * K := by
    simp only [K, norm_toLp_two_littlewoodPaleySchwartz]
    rw [φ.eLpNorm_fourierInv_littlewoodPaley j 2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
      ← Real.rpow_intCast_mul zero_le_two]
    ring_nf
  have hK : 0 < K := by
    simp only [K, norm_toLp_two_littlewoodPaleySchwartz]
    exact ENNReal.toReal_pos (φ.eLpNorm_fourierInv_littlewoodPaley_ne_zero 0 two_ne_zero)
      (φ.memLp_fourierInv_littlewoodPaley 0 2 two_ne_zero).eLpNorm_ne_top
  refine ⟨‖𝓕 f 0‖ / 2 * K, by positivity, N, fun j hj m hm ↦ ?_⟩
  have hlow : ‖𝓕 f 0‖ / 2 * K * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 * j) =
      ‖(‖𝓕 f 0‖ / 2) • (φ.littlewoodPaleySchwartz j).toLp 2 (volume : Measure E)‖ := by
    rw [norm_smul, hnorm, Real.norm_of_nonneg (by positivity)]
    ring
  have hblock : ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ = ‖m • (𝓕 f).toLp 2‖ := by
    rw [← Lp.norm_fourier_eq, Lp.fourier_fourierMultiplierCLM, toLp_fourier_eq]
  rw [hlow, hblock]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_smul (‖𝓕 f 0‖ / 2) ((φ.littlewoodPaleySchwartz j).toLp 2),
    (φ.littlewoodPaleySchwartz j).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_lpSMul (r := 2) m ((𝓕 f).toLp 2), hm, (𝓕 f).coeFn_toLp two_ne_zero volume]
    with ξ h₁ h₂ h₃ h₄ h₅
  have hl : ‖((‖𝓕 f 0‖ / 2) • (φ.littlewoodPaleySchwartz j).toLp 2 (volume : Measure E)) ξ‖ =
      ‖(φ.littlewoodPaley j ξ : ℂ)‖ * (‖𝓕 f 0‖ / 2) := by
    rw [h₁, Pi.smul_apply, h₂, φ.littlewoodPaleySchwartz_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_comm]
  have hr : ‖(m • (𝓕 f).toLp 2) ξ‖ = ‖(φ.littlewoodPaley j ξ : ℂ)‖ * ‖𝓕 f ξ‖ := by
    rw [h₃, Pi.smul_apply', h₄, h₅, norm_smul]
  rw [hl, hr]
  by_cases hξ : ‖ξ‖ < δ
  · gcongr
    exact (hball (by simpa using hξ)).le
  · rw [φ.littlewoodPaley_eq_zero_of_le_norm ?_]
    · simp
    · exact ((le_div_iff₀ φ.rOut_pos).1 (hN j hj).le).trans (not_lt.1 hξ)

/-- **The homogeneous Besov regularity of a Schwartz function with nonzero integral.** On a real
inner product space of dimension `n ≥ 1`, a Schwartz function `f` with `∫ f ≠ 0` lies in
`\dot B^s_{2,q}`, `q ≠ 0`, exactly when `s > -n/2`, or `s = -n/2` and `q = ∞`. In particular such a
function is never in `\dot H^{-n/2} = \dot B^{-n/2}_{2,2}`: its Fourier transform is nonzero at the
origin. -/
theorem memHomogeneousBesov_two_iff_of_integral_ne_zero [Nontrivial E] (f : 𝓢(E, F))
    (φ : ContDiffBump (0 : E)) {s : ℝ} {q : ℝ≥0∞} (hf : ∫ x, f x ≠ 0) (hq : q ≠ 0) :
    (f : 𝓢'(E, F)).MemHomogeneousBesov φ s 2 q ↔
      -((Module.finrank ℝ E : ℝ) / 2) < s ∨ s = -((Module.finrank ℝ E : ℝ) / 2) ∧ q = ∞ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc, N, hN⟩ := f.exists_forall_le_norm_fourierMultiplierCLM_littlewoodPaley φ hf
    set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
      (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
    have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
      (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
    have hmem := (memHomogeneousBesov_iff_memℓp
      (f := fun j ↦ Lp.fourierMultiplierCLM F (m j) (f.toLp 2)) fun j ↦ by
        rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j),
          Lp.toTemperedDistribution_toLp_eq]).1 h
    -- Along `j = N - i`, `i ∈ ℕ`, the weighted norms dominate a geometric sequence.
    have hgeom : Memℓp (fun i : ℕ ↦ c * 2 ^ ((s + (Module.finrank ℝ E : ℝ) / 2) * N) *
        ((2 : ℝ) ^ (-(s + (Module.finrank ℝ E : ℝ) / 2))) ^ i) q := by
      have hinj : Function.Injective fun i : ℕ ↦ N - i := fun i k hik ↦ by simpa using hik
      refine (Memℓp.comp_injective hmem hinj).mono fun i ↦ ?_
      have hexp : (2 : ℝ) ^ (s * (N - i : ℤ)) * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * (N - i : ℤ)) =
          2 ^ ((s + (Module.finrank ℝ E : ℝ) / 2) * N) *
            (2 ^ (-(s + (Module.finrank ℝ E : ℝ) / 2))) ^ i := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        push_cast
        ring_nf
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ = (2 : ℝ) ^ (s * (N - i : ℤ)) *
              (c * 2 ^ ((Module.finrank ℝ E : ℝ) / 2 * (N - i : ℤ))) := by
            linear_combination (-c) * hexp
        _ ≤ _ := by
            gcongr
            exact hN _ (by omega) _ (hm _)
    rcases (TauCeti.memℓp_const_mul_two_rpow_pow_iff (by positivity) hq).1 hgeom with h | ⟨h, h'⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, h'⟩
  · rintro (hs | ⟨rfl, rfl⟩)
    · exact f.memHomogeneousBesov_two φ hs hq
    · exact f.memHomogeneousBesov_two_top φ le_rfl

/-- **Pairing a Schwartz function with a function at frequency scale `2^j`.** Let `n` be the
dimension of `E`, `σ ≤ n/2` and `L : ℕ`. For every Schwartz function `f` there is `K` such that
`‖⟪f, v⟫‖ ≤ K 2^{jσ} ‖v‖₂` for every `j ∈ ℤ` and every `v ∈ L²` reproduced by the blocks
`P_{d + j}`, `-L ≤ d < L`, that is with `∑_{-L ≤ d < L} P_{d + j} v = v`, where `Pₖ` is the `L²`
Fourier multiplier with any symbol in `L^∞` almost everywhere equal to `ψₖ`. -/
theorem exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq (f : 𝓢(E, F))
    (φ : ContDiffBump (0 : E)) {σ : ℝ} (hσ : σ ≤ (Module.finrank ℝ E : ℝ) / 2) (L : ℕ) :
    ∃ K : ℝ≥0, ∀ {m : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ k, m k =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ)) →
      ∀ (j : ℤ) (v : Lp F 2 (volume : Measure E)),
        ∑ d ∈ Finset.Ico (-(L : ℤ)) L, Lp.fourierMultiplierCLM F (m (d + j)) v = v →
          ‖⟪f.toLp 2, v⟫_ℂ‖ ≤ K * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
  obtain ⟨C, hC⟩ := f.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le φ
    (s := -σ) (by linarith)
  refine ⟨(max C 0).toNNReal * ∑ d ∈ Finset.Ico (-(L : ℤ)) L, (2 : ℝ≥0) ^ (σ * d),
    fun {m} hm j v hv ↦ ?_⟩
  -- `‖Pₖ f‖₂ ≤ C 2^{kσ}`.
  have hf (k : ℤ) : ‖Lp.fourierMultiplierCLM F (m k) (f.toLp 2)‖ ≤
      max C 0 * (2 : ℝ) ^ (σ * k) := by
    have h := hC k (m k) (hm k)
    rw [neg_mul, Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at h
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg zero_le_two _))
  simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (le_max_right C 0)]
  -- Write `v` as the sum of its blocks and move each `P_{d + j}` onto `f`.
  have e1 : ‖⟪f.toLp 2, v⟫_ℂ‖ = ‖∑ d ∈ Finset.Ico (-(L : ℤ)) L,
      ⟪Lp.fourierMultiplierCLM F (m (d + j)) (f.toLp 2), v⟫_ℂ‖ := by
    conv_lhs => rw [← hv, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact ((Lp.isSelfAdjoint_fourierMultiplierCLM
      (Lp.star_eq_self_of_ae_eq_ofReal (hm (d + j)))).isSymmetric _ _).symm
  have e2 : ‖∑ d ∈ Finset.Ico (-(L : ℤ)) L,
      ⟪Lp.fourierMultiplierCLM F (m (d + j)) (f.toLp 2), v⟫_ℂ‖ ≤
        ∑ d ∈ Finset.Ico (-(L : ℤ)) L, max C 0 * (2 : ℝ) ^ (σ * d) * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hf (d + j)).trans
      (le_of_eq ?_)) (norm_nonneg v))
    rw [Int.cast_add, mul_add, Real.rpow_add two_pos, mul_assoc]
  have e3 : ∑ d ∈ Finset.Ico (-(L : ℤ)) L, max C 0 * (2 : ℝ) ^ (σ * d) * (2 : ℝ) ^ (σ * j) * ‖v‖ =
      max C 0 * (∑ d ∈ Finset.Ico (-(L : ℤ)) L, (2 : ℝ) ^ (σ * d)) * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact e1.trans_le (e2.trans_eq e3)

end SchwartzMap

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {σ : ℝ}

variable (φ) in
/-- **Schwartz functions against operators applied to the blocks of `\dot B^σ_{2,q}`.** Let `n` be
the dimension of `E` and `τ ≤ n/2`. For every Schwartz function `f` there is `K` such that
`‖⟪f, A Pⱼ u⟫‖ ≤ K 2^{jτ} ‖A Pⱼ u‖₂` for every `u ∈ \dot B^σ_{2,q}`, every `j ∈ ℤ` and every bounded
operator `A` on `L²` commuting with the `L²` Fourier multipliers; with `A` the identity this bounds
the pairings with the blocks themselves. The order `τ` is independent of the regularity `σ` of
`u`. -/
theorem exists_norm_inner_apply_block_le {q : ℝ≥0∞} {τ : ℝ}
    (hτ : τ ≤ (Module.finrank ℝ E : ℝ) / 2) (f : 𝓢(E, F)) :
    ∃ K : ℝ≥0, ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
      (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
        A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) →
      ∀ (u : HomogeneousBesovSpace F φ σ 2 q) (j : ℤ),
        ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤ K * (2 : ℝ) ^ (τ * j) * ‖A (u.block j)‖ := by
  obtain ⟨L, hL⟩ := exists_sum_fourierMultiplierCLM_block_eq (G := F) (s := σ) (q := q) φ
  obtain ⟨K, hK⟩ := f.exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq φ hτ L
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  -- `A Pⱼ u` is reproduced by the blocks that reproduce `Pⱼ u`, since `A` commutes with them.
  refine ⟨K, fun A hA u j ↦ hK hm j (A (u.block j)) ?_⟩
  simp_rw [← hA, ← map_sum, hL hm u j]

/-- **Pairings of a Schwartz function with contractions applied to the blocks of
`\dot B^σ_{2,q}`** are dominated by a summable sequence under the realisation condition:
`σ < n/2`, or `σ = n/2` and `q ≤ 1`, where `n` is the dimension of `E`. For every Schwartz function
`f` there is a summable `a : ℤ → ℝ` with `‖⟪f, A Pⱼ u⟫‖ ≤ a j` for every `j ∈ ℤ` and every operator
`A` on `L²` of norm at most `1` commuting with the `L²` Fourier multipliers, such as the
propagators `cos(tD)` of the wave equation at all times `t` at once. At `σ = n/2` the pairings are
bounded by the weighted block norms, which are summable for `q ≤ 1`. Below it they are bounded by
`2^{-ε|j|}` times the weighted block norms, with `ε = n/2 - σ`, and the weighted block norms are
bounded for every `q`; in particular this covers the homogeneous Sobolev spaces
`\dot H^σ = \dot B^σ_{2,2}`, `σ < n/2`. -/
theorem exists_summable_norm_inner_apply_block_le {q : ℝ≥0∞}
    (hσ : RealizationCondition E σ 2 q) (u : HomogeneousBesovSpace F φ σ 2 q) (f : 𝓢(E, F)) :
    ∃ a : ℤ → ℝ, Summable a ∧
      ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
        (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
          A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) → ‖A‖ ≤ 1 →
        ∀ j : ℤ, ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤ a j := by
  -- `‖⟪f, A Pⱼ u⟫‖ ≤ K 2^{(τ - σ) j} ‖2^{jσ} Pⱼ u‖`.
  have hweight {τ : ℝ} (hτ : τ ≤ (Module.finrank ℝ E : ℝ) / 2) :
      ∃ K : ℝ≥0, ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
        (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
          A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) → ‖A‖ ≤ 1 →
        ∀ j : ℤ, ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤
          K * (2 : ℝ) ^ ((τ - σ) * j) * ‖u.weightedBlocks j‖ := by
    obtain ⟨K, hK⟩ := exists_norm_inner_apply_block_le (σ := σ) (q := q) φ hτ f
    refine ⟨K, fun A hA hA₁ j ↦ (hK A hA u j).trans ?_⟩
    have hAu : ‖A (u.block j)‖ ≤ ‖u.block j‖ :=
      (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA₁)
    refine (mul_le_mul_of_nonneg_left hAu (by positivity)).trans_eq ?_
    rw [norm_weightedBlocks_apply, ← mul_assoc, mul_assoc (K : ℝ) (2 ^ ((τ - σ) * j)),
      ← Real.rpow_add two_pos, sub_mul, sub_add_cancel]
  rcases hσ with hσ | ⟨hσ, hq⟩
  · -- Below the critical regularity the pairings gain `2^{-ε|j|}`, `ε = n/2 - σ`, over the
    -- bounded weighted block norms.
    have hσ' : σ < (Module.finrank ℝ E : ℝ) / 2 := by simpa [div_eq_mul_inv] using hσ
    set ε := (Module.finrank ℝ E : ℝ) / 2 - σ
    have hε : 0 < ε := sub_pos.2 hσ'
    obtain ⟨K₁, hK₁⟩ := hweight (τ := σ + ε) (by simp [ε])
    obtain ⟨K₂, hK₂⟩ := hweight (τ := σ - ε) (by linarith)
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 ((lp.memℓp u.weightedBlocks).of_exponent_ge le_top)
    have hC' (j : ℤ) : ‖u.weightedBlocks j‖ ≤ C := hC ⟨j, rfl⟩
    -- Each of the two bounds, with the decay `2^{-ε|j|}` on its side of `j = 0`, is dominated by
    -- `(K₁ + K₂) C 2^{-ε|j|}`.
    have hdom {K : ℝ≥0} {τ : ℝ} {j : ℤ} {z : ℂ} (hK : (K : ℝ) ≤ K₁ + K₂)
        (hexp : (τ - σ) * j = -ε * |(j : ℝ)|)
        (h : ‖z‖ ≤ K * (2 : ℝ) ^ ((τ - σ) * j) * ‖u.weightedBlocks j‖) :
        ‖z‖ ≤ ((K₁ : ℝ) + K₂) * C * 2 ^ (-ε * |(j : ℝ)|) := by
      refine h.trans ?_
      rw [hexp, mul_right_comm]
      gcongr
      exact hC' j
    refine ⟨fun j ↦ ((K₁ : ℝ) + K₂) * C * 2 ^ (-ε * |(j : ℝ)|),
      (summable_two_rpow_neg_mul_abs hε).mul_left _, fun A hA hA₁ j ↦ ?_⟩
    rcases lt_or_ge j 0 with hj | hj
    · refine hdom (le_add_of_nonneg_right K₂.coe_nonneg) ?_ (hK₁ A hA hA₁ j)
      rw [abs_of_neg (Int.cast_lt_zero.2 hj)]
      ring
    · refine hdom (le_add_of_nonneg_left K₁.coe_nonneg) ?_ (hK₂ A hA hA₁ j)
      rw [abs_of_nonneg (Int.cast_nonneg hj)]
      ring
  · -- At the critical regularity the weighted block norms are summable, since `q ≤ 1`.
    obtain ⟨K, hK⟩ := hweight (τ := σ) (by simp [hσ, div_eq_mul_inv])
    refine ⟨fun j ↦ (K : ℝ) * ‖u.weightedBlocks j‖,
      by simpa using ((lp.memℓp u.weightedBlocks).of_exponent_ge hq).summable (by simp)
        |>.mul_left (K : ℝ),
      fun A hA hA₁ j ↦ (hK A hA hA₁ j).trans_eq ?_⟩
    rw [sub_self, zero_mul, Real.rpow_zero, mul_one]

/-- **The pairings of a Schwartz function with the blocks of `\dot B^σ_{2,q}` are absolutely
summable** under the realisation condition: `σ < n/2`, or `σ = n/2` and `q ≤ 1`, where `n` is the
dimension of `E`. This is the case of the identity operator in
`TauCeti.HomogeneousBesovSpace.exists_summable_norm_inner_apply_block_le`; in particular it covers
the homogeneous Sobolev spaces `\dot H^σ = \dot B^σ_{2,2}`, `σ < n/2`. -/
theorem summable_norm_inner_toLp_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace F φ σ 2 q) (f : 𝓢(E, F)) :
    Summable fun j ↦ ‖⟪f.toLp 2, u.block j⟫_ℂ‖ := by
  obtain ⟨a, ha, hle⟩ := exists_summable_norm_inner_apply_block_le hσ u f
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ hle (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl) ContinuousLinearMap.norm_id_le j) ha

/-- **The realisation paired with a Schwartz function.** Let `u ∈ \dot B^σ_{2,q}` with `σ < n/2`,
or `σ = n/2` and `q ≤ 1`. The value of the realisation `∑ⱼ Pⱼ u` of `u` at a Schwartz function `ψ`
is the sum of the pairings `∫ ψ(x) Pⱼ u(x) dx`. These pairings are `⟪conj ψ, Pⱼ u⟫`, so the series
also converges absolutely, by `summable_norm_inner_toLp_block`. -/
theorem hasSum_integral_mul_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace ℂ φ σ 2 q) (ψ : 𝓢(E, ℂ)) :
    HasSum (fun j ↦ ∫ x, ψ x * u.block j x) (realization hσ u ψ) := by
  set χ := SchwartzMap.conjCLM ψ
  -- `ψ x * v = ⟪conj (ψ x), v⟫`.
  have hconj (j : ℤ) : ∫ x, ψ x * u.block j x = ⟪χ.toLp 2, u.block j⟫_ℂ := by
    rw [← χ.integral_inner_eq_inner_toLp]
    congr 1
    ext x
    rw [SchwartzMap.conjCLM_apply, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  have hsummable : Summable fun j ↦ ∫ x, ψ x * u.block j x :=
    Summable.of_norm (by simpa only [hconj] using summable_norm_inner_toLp_block hσ u χ)
  -- The partial sums over `(a, b]` tend both to the sum and to the realisation.
  convert hsummable.hasSum
  refine tendsto_nhds_unique (((continuous_eval_const ψ).tendsto _).comp
    (tendsto_sum_realization _ u))
    ((hsummable.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop).congr fun ab ↦ ?_)
  have heval (v : ℤ → 𝓢'(E, ℂ)) (s : Finset ℤ) : (∑ j ∈ s, v j) ψ = ∑ j ∈ s, v j ψ :=
    map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ) v s
  simp only [Function.comp_apply, heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coe_block, Lp.toTemperedDistribution_apply]
  simp_rw [smul_eq_mul]

/-- **The realisation paired with a Schwartz function, in inner product form.** Let
`u ∈ \dot B^σ_{2,q}` with `σ < n/2`, or `σ = n/2` and `q ≤ 1`. The pairings
`⟪ψ, Pⱼ u⟫ = ∫ conj (ψ(x)) Pⱼ u(x) dx` sum to the value of the realisation of `u` at `conj ψ`. -/
theorem hasSum_inner_toLp_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace ℂ φ σ 2 q) (ψ : 𝓢(E, ℂ)) :
    HasSum (fun j ↦ ⟪ψ.toLp 2, u.block j⟫_ℂ) (realization hσ u (SchwartzMap.conjCLM ψ)) := by
  convert hasSum_integral_mul_block hσ u (SchwartzMap.conjCLM ψ) using 2 with j
  rw [← ψ.integral_inner_eq_inner_toLp]
  congr 1
  ext x
  rw [SchwartzMap.conjCLM_apply, RCLike.inner_apply, mul_comm]

/-! ### The blocks of an arbitrary homogeneous dyadic partition -/

/-- The `L²` blocks of a homogeneous dyadic partition `ψ` and those of the bump function `φ`, on
`u ∈ \dot B^σ_{2,q}`: there are `L` and `L²` Fourier multipliers `Aⱼ`, uniformly bounded, with
`ψⱼ(D) u = ∑_{|k - j| < L} Aⱼ Pₖ u` and `Pₖ u = ∑_{|j - k| < L} Aⱼ Pₖ u`. -/
private theorem exists_dyadicBlock_eq_sum_and_block_eq_sum {q : ℝ≥0∞} {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) (u : HomogeneousBesovSpace F φ σ 2 q) :
    ∃ (L : ℕ) (C : ℝ) (m : ℤ → Lp ℂ ∞ (volume : Measure E)), (∀ j, ‖m j‖ ≤ C) ∧
      (∀ j, dyadicBlock hψ.toIsHomogeneousDyadicFamily j u =
        ∑ k ∈ Finset.Ioo (j - L) (j + L), Lp.fourierMultiplierCLM F (m j) (u.block k)) ∧
      ∀ k, u.block k =
        ∑ j ∈ Finset.Ioo (k - L) (k + L), Lp.fourierMultiplierCLM F (m j) (u.block k) := by
  have hφ := φ.isHomogeneousDyadicPartition_littlewoodPaley
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hφ.toIsHomogeneousDyadicFamily
  obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, div_one] at hB
  have hmem (j : ℤ) : MemLp (fun ξ ↦ (ψ j ξ : ℂ)) ∞ (volume : Measure E) :=
    (memLp_top_of_bound (hψ.contDiff j).continuous.aestronglyMeasurable B
      (.of_forall (hB j))).ofReal
  have hA (j k : ℤ) : (Lp.fourierMultiplierCLM F ((hmem j).toLp _) (u.block k) : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ))
        (TemperedDistribution.fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ))
          u.toDistr) := by
    rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ (hψ.hasTemperateGrowth_ofReal j)
      (hmem j), coe_block, TemperedDistribution.homogeneousLittlewoodPaleyBlock_apply]
  refine ⟨L, B, fun j ↦ (hmem j).toLp _, fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · refine Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hB 0 0)) ?_
    filter_upwards [(hmem j).coeFn_toLp] with ξ h
    rw [h, Complex.norm_real]
    exact hB j ξ
  · refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [Lp.toTemperedDistribution_sum, coe_dyadicBlock]
    simp_rw [hA]
    exact TemperedDistribution.fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul
      (fun k _ ↦ hφ.hasTemperateGrowth_ofReal k)
      (fun ξ ↦ by
        exact_mod_cast hφ.eq_sum_mul_of_forall_notMem_mul_eq_zero (hψ.apply_zero j)
          (fun k hk ↦ hL j k (by rw [Finset.mem_Ioo] at hk; omega)) ξ) _
  · refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [Lp.toTemperedDistribution_sum, coe_block,
      TemperedDistribution.homogeneousLittlewoodPaleyBlock_apply]
    simp_rw [hA, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_comm
      (fun ξ ↦ (ψ _ ξ : ℂ))]
    exact TemperedDistribution.fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul
      (fun j _ ↦ hψ.hasTemperateGrowth_ofReal j)
      (fun ξ ↦ by
        exact_mod_cast hψ.eq_sum_mul_of_forall_notMem_mul_eq_zero (hφ.apply_zero k)
          (fun j hj ξ ↦ by
            rw [mul_comm]
            exact hL j k (by rw [Finset.mem_Ioo] at hj; omega) ξ) ξ) _

/-- **The pairings with the blocks of any homogeneous dyadic partition have the same sum.** Let
`u ∈ \dot B^σ_{2,q}` with `σ < n/2`, or `σ = n/2` and `q ≤ 1`, and let `ψ` be a smooth homogeneous
dyadic partition. For every Schwartz function `f`, the pairings `⟪f, ψⱼ(D) u⟫` with the blocks for
`ψ` are summable, and their sum is that of the pairings `⟪f, Pₖ u⟫` with the Littlewood–Paley
blocks of `φ`. -/
theorem hasSum_inner_toLp_dyadicBlock_tsum_block {q : ℝ≥0∞} {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace F φ σ 2 q) (f : 𝓢(E, F)) :
    HasSum (fun j ↦ ⟪f.toLp 2, dyadicBlock hψ.toIsHomogeneousDyadicFamily j u⟫_ℂ)
      (∑' k, ⟪f.toLp 2, u.block k⟫_ℂ) := by
  obtain ⟨L, C, m, hm, hdyadic, hblock⟩ := exists_dyadicBlock_eq_sum_and_block_eq_sum hψ u
  obtain ⟨a, ha, hle⟩ := exists_summable_norm_inner_apply_block_le hσ u f
  have hC : 0 < max C 1 := lt_max_of_lt_right one_pos
  -- The pairings `b j k = ⟪f, Aⱼ Pₖ u⟫` are dominated by a summable sequence in `k`.
  set b : ℤ → ℤ → ℂ := fun j k ↦ ⟪f.toLp 2, Lp.fourierMultiplierCLM F (m j) (u.block k)⟫_ℂ
  have hb (j k : ℤ) : ‖b j k‖ ≤ max C 1 * a k := by
    have h := hle (Lp.fourierMultiplierCLM F ((((max C 1)⁻¹ : ℝ) : ℂ) • m j))
      (fun n x ↦ Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm _ _ _) (by
        refine (Lp.norm_fourierMultiplierCLM_le _).trans ?_
        rw [norm_smul, Complex.norm_of_nonneg (by positivity), inv_mul_le_one₀ hC]
        exact (hm j).trans (le_max_left _ _)) k
    rwa [Lp.fourierMultiplierCLM_smul, _root_.smul_apply, inner_smul_right, norm_mul,
      Complex.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC] at h
  -- Sum along the diagonals `j - k = d`, `|d| < L`.
  have hsum (d : ℤ) : Summable fun k ↦ b (k + d) k :=
    .of_norm_bounded (ha.mul_left _) fun k ↦ hb _ k
  have h₁ (k : ℤ) : ⟪f.toLp 2, u.block k⟫_ℂ = ∑ d ∈ Finset.Ioo (-(L : ℤ)) L, b (k + d) k := by
    conv_lhs => rw [hblock k, inner_sum]
    exact Finset.sum_nbij' (· - k) (k + ·) (fun j hj ↦ by rw [Finset.mem_Ioo] at *; omega)
      (fun d hd ↦ by rw [Finset.mem_Ioo] at *; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      fun j _ ↦ by simp only [b, add_sub_cancel]
  have h₂ (j : ℤ) : ⟪f.toLp 2, dyadicBlock hψ.toIsHomogeneousDyadicFamily j u⟫_ℂ =
      ∑ d ∈ Finset.Ioo (-(L : ℤ)) L, b j (j - d) := by
    rw [hdyadic j, inner_sum]
    exact Finset.sum_nbij' (j - ·) (j - ·) (fun k hk ↦ by rw [Finset.mem_Ioo] at *; omega)
      (fun d hd ↦ by rw [Finset.mem_Ioo] at *; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      fun k _ ↦ by simp only [b, sub_sub_cancel]
  simp_rw [h₁, h₂]
  rw [Summable.tsum_finsetSum fun d _ ↦ hsum d]
  refine hasSum_sum fun d _ ↦ (Equiv.addRight d).hasSum_iff.1 ?_
  simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using (hsum d).hasSum

/-- **The realisation paired with a Schwartz function, through any homogeneous dyadic partition.**
Let `u ∈ \dot B^σ_{2,q}` with `σ < n/2`, or `σ = n/2` and `q ≤ 1`, and let `ψ` be a smooth
homogeneous dyadic partition. The pairings `⟪f, ψⱼ(D) u⟫ = ∫ conj (f(x)) (ψⱼ(D) u)(x) dx` sum to the
value of the realisation of `u` at `conj f`. So the realisation does not depend on the dyadic
partition in which `u` is expanded. -/
theorem hasSum_inner_toLp_dyadicBlock {q : ℝ≥0∞} {ψ : ℤ → E → ℝ}
    (hψ : IsHomogeneousDyadicPartition ψ) (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace ℂ φ σ 2 q) (f : 𝓢(E, ℂ)) :
    HasSum (fun j ↦ ⟪f.toLp 2, dyadicBlock hψ.toIsHomogeneousDyadicFamily j u⟫_ℂ)
      (realization hσ u (SchwartzMap.conjCLM f)) :=
  (hasSum_inner_toLp_block hσ u f).tsum_eq ▸ hasSum_inner_toLp_dyadicBlock_tsum_block hψ hσ u f

end TauCeti.HomogeneousBesovSpace
