/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.PDE.Wave.Duhamel.Basic
public import TauCeti.Analysis.PDE.Wave.HomogeneousStrichartz
public import TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.PartitionComparison
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.Analysis.PDE.Wave.TimeExponentTwo
import TauCeti.MeasureTheory.Function.Lp.MixedNorm

/-!
# Strichartz estimates for the forced wave equation on a time interval

On a real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`, `j ∈ ℤ`, be the
`L²` Fourier multipliers whose symbols `ψⱼ` form a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`). This covers the dilates `ψⱼ = ψ (2^{-j} ·)` of
`ψ = χ (2⁻¹ ·) - χ` for every smooth compactly supported cutoff function `χ` equal to `1` near the
origin (`TauCeti.isHomogeneousDyadicPartition_telescope`), and in particular the homogeneous
Littlewood–Paley cutoffs of a bump function
(`ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley`). The Cauchy problem

`∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`

is solved by Duhamel's formula (`TauCeti.waveDuhamelSolution`)

`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`.

Let `(q, r)` be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞`, and let
`(q₁, r₁)` be wave-admissible with `2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`, where the
time exponent `2` is allowed, on either side or on both, in dimension `n ≥ 4`: the pairs `(2, r)`
with `r` at least the endpoint exponent `2 (n - 1) / (n - 3)`, `r = ∞` included. Put
`γ = n / 2 - n / r - 1 / q` and `γ₁ = n / 2 - n / r₁ - 1 / q₁`. This file proves the
**Strichartz estimate for the forced wave equation** on every time interval `[0, T]`, with data in
homogeneous Besov spaces and forcing in the dyadic `ℓ¹` class along the second pair:

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C (∑ⱼ 2^{jγ} ‖Pⱼ f‖₂ + ∑ⱼ 2^{j(γ - 1)} ‖Pⱼ g‖₂`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`

for every forcing `G` integrable on `[0, T]`, with `C` independent of `T`, `f`, `g` and `G`
(`IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum`). The same
estimate holds at the pairs `(∞, r)`, `2 ≤ r ≤ ∞`, with `γ = n / 2 - n / r`, when the forcing pair
also has `r₁ ≥ 2`, which is automatic in dimension `n ≥ 2`, and `q₁ = 2` only in dimension `n ≥ 4`
(`IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum`); at `(∞, ∞)`
it bounds the solution uniformly on `[0, T] × E`. Since a strong solution of the forced equation on
`[0, T]` is given by Duhamel's formula (`TauCeti.IsWaveSolutionOn.eq_waveDuhamelSolution`), both
estimates hold for strong solutions, with the data `u(0)` and `∂ₜu(0)`.

For `r < ∞` the three dyadic `ℓ¹` sums improve to square sums. The first two are the
Littlewood–Paley forms of the `\dot H^γ` and `\dot H^{γ - 1}` norms of the data, and the third is
the dyadic `ℓ²` sum of the norms of the forcing blocks:

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C ((∑ⱼ 2^{2jγ} ‖Pⱼ f‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ - 1)} ‖Pⱼ g‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Pⱼ G‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`

(`IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`), and the
same at the pairs `(∞, r)`, `2 ≤ r < ∞`
(`IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`),
again also for strong solutions.

## The argument

For `0 ≤ t ≤ T` the Duhamel term of `u(t)` is the retarded integral
`∫_{s < t} D⁻¹ sin((t - s)D) G₀(s) ds` of the forcing `G₀` restricted to `[0, T]` and extended by
zero (`TauCeti.waveDuhamelSolution_eq_setIntegral_Iio`). By Minkowski's inequality the mixed norm
of `u` on `[0, T]` is at most the mixed norm on the whole line of the free solution
`cos(tD) f + D⁻¹ sin(tD) g` plus that of this retarded integral
(`TauCeti.eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le`). The first is bounded by the
homogeneous Strichartz estimates of `TauCeti.Analysis.PDE.Wave.HomogeneousStrichartz`, and at the
pairs `(2, r)` by those of `TauCeti.Analysis.PDE.Wave.TimeExponentTwo`; the second is bounded by
the retarded estimates of `TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz`. For the square
sums, the first is bounded by those of `TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz`, and at the
pairs `(2, r)` again by those of `TauCeti.Analysis.PDE.Wave.TimeExponentTwo`. Since the
blocks are linear, `Pⱼ G₀` is `Pⱼ G` restricted to `[0, T]`, so the forcing norms on the whole line
are the norms on `[0, T]`.

Those estimates are stated for the Littlewood–Paley blocks of a bump function. The dyadic sums of
these blocks are bounded by those of the blocks of any smooth homogeneous dyadic partition, for the
data and, in mixed norm, for the forcing
(`TauCeti.IsHomogeneousDyadicPartition.exists_tsum_eLpNorm_eLpNorm_fourierMultiplierCLM_le`), so
the estimates hold for every such partition.

## Main declarations

* `TauCeti.eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le`: the splitting of the mixed norm of the
  solution into its free part and its retarded part.
* `IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum` and
  `IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum`: the
  Strichartz estimates for the forced wave equation on `[0, T]`.
* `IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_le_tsum_of_isWaveSolutionOn_Icc` and
  `IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_le_tsum_of_isWaveSolutionOn_Icc`: the
  same estimates for strong solutions.
* `IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`,
  `IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`,
  `IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn_Icc` and
  `IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn_Icc`:
  the estimates in square-sum form, for `r < ∞`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Corollary 1.3.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Let `1 ≤ q` and `1 ≤ r`. On a time interval `[0, T]`, the mixed norm `L^q([0, T]; L^r_x)` of
the solution `u` of the forced wave equation given by Duhamel's formula is at most the mixed norm
`L^q_t L^r_x` on the whole line of the free solution `cos(tD) f + D⁻¹ sin(tD) g`, plus that of the
retarded integral `∫_{s < t} D⁻¹ sin((t - s)D) G₀(s) ds` of the forcing `G₀` restricted to
`[0, T]` and extended by zero. -/
theorem eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (f g : Lp F 2 (volume : Measure E)) {G : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Set.Icc 0 T))) :
    eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution F f g G t) r volume) q
        (volume.restrict (Set.Icc 0 T)) ≤
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f + waveSinPropagator F t g) r volume) q
          volume +
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator F (t - s)
          ((Set.Icc 0 T).indicator G s) : Lp F 2 (volume : Measure E))) r volume) q volume := by
  have hrep : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      eLpNorm (waveDuhamelSolution F f g G t) r volume =
        eLpNorm (waveCosPropagator F t f + waveSinPropagator F t g + ∫ s in Set.Iio t,
          waveSinPropagator F (t - s) ((Set.Icc 0 T).indicator G s)) r volume :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [waveDuhamelSolution_eq_setIntegral_Iio f g G ht.1 ht.2]
  rw [eLpNorm_congr_ae hrep]
  have hGi : AEStronglyMeasurable ((Set.Icc 0 T).indicator G) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 hG
  refine (eLpNorm_eLpNorm_add_le ((continuous_waveCosPropagator_apply f).add
    (continuous_waveSinPropagator_apply g)).aestronglyMeasurable
    (aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub hGi).restrict hq hr).trans ?_
  exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Let `1 ≤ q` and `1 ≤ r`. If the free solutions satisfy
`‖cos(tD) f + D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ C₀ D(f, g)` and the retarded integrals of integrable
forcing terms satisfy `‖∫_{s < t} D⁻¹ sin((t - s)D) F(s) ds‖_{L^q_t L^r_x} ≤ C₁ N(Y)`, where `N`
aggregates the block norms `Yⱼ = ‖Pⱼ F‖_{L^{p₁}_t L^{r₁'}_x}` (for instance a weighted `ℓ¹` or `ℓ²`
sum), then on every time interval `[0, T]` the solution of the forced wave equation satisfies
`‖u‖_{L^q([0, T]; L^r_x)} ≤ (C₀ + C₁) (D(f, g) + N(Y'))` with the block norms
`Y'ⱼ = ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)}` of the forcing on `[0, T]`. -/
private theorem eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le_of_le {q r p₁ r₁' : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) {D : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) → ℝ≥0∞}
    {N : (ℤ → ℝ≥0∞) → ℝ≥0∞} {m : ℤ → Lp ℂ ∞ (volume : Measure E)} {C₀ C₁ : ℝ≥0}
    (hfree : ∀ f g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) q
        volume ≤ C₀ * D f g)
    (hret : ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
      eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (F s) :
          Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
        C₁ * N fun j ↦
          eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (F s)) r₁' volume) p₁ volume)
    (f g : Lp ℂ 2 (volume : Measure E)) {G : ℝ → Lp ℂ 2 (volume : Measure E)} {T : ℝ}
    (hG : IntegrableOn G (Set.Icc 0 T)) :
    eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) q
        (volume.restrict (Set.Icc 0 T)) ≤
      ((C₀ + C₁ : ℝ≥0) : ℝ≥0∞) * (D f g + N fun j ↦ eLpNorm (fun s ↦
        eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
          (volume.restrict (Set.Icc 0 T))) := by
  have hret' := hret _ (hG.integrable_indicator measurableSet_Icc)
  simp_rw [eLpNorm_eLpNorm_apply_indicator (map_zero _) measurableSet_Icc.nullMeasurableSet]
    at hret'
  grw [eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le hq hr f g hG.aestronglyMeasurable,
    hfree f g, hret', ENNReal.coe_add, add_mul]
  gcongr
  · exact le_self_add
  · exact le_add_self

/-- A strong solution of `∂ₜ²u - Δu = G` on `[0, T]` with `G` integrable on `[0, T]` agrees there
with Duhamel's formula for its data, so the two have the same `L^r` norms at almost every time of
`[0, T]`. -/
private theorem IsWaveSolutionOn.ae_restrict_eLpNorm_eq_waveDuhamelSolution
    {u u' u'' G : ℝ → Lp F 2 (volume : Measure E)} {T : ℝ}
    (hu : IsWaveSolutionOn u u' u'' G (Set.Icc 0 T)) (hG : IntegrableOn G (Set.Icc 0 T))
    {r : ℝ≥0∞} :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      eLpNorm (u t) r volume = eLpNorm (waveDuhamelSolution F (u 0) (u' 0) G t) r volume :=
  ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
    have hsub := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
    rw [hu.eq_waveDuhamelSolution hsub (hG.mono_set hsub).intervalIntegrable]

namespace IsHomogeneousDyadicPartition

variable {ψ : ℤ → E → ℝ}

/-- **Changing the dyadic partition on the right of an estimate.** Let `1 ≤ b < ∞`. Suppose that a
quantity `U f g G T` is bounded, for the Littlewood–Paley blocks `P'ⱼ` of a bump function, by `C₀`
times the sum of the dyadic `ℓ^b` norms with weights `2^{jσ₁}`, `2^{jσ₂}` and `2^{jσ₃}` of
`‖P'ⱼ f‖₂`, `‖P'ⱼ g‖₂` and `‖P'ⱼ G‖_{L^p([0, T]; L^r_x)}`. Then it satisfies the same bound, with
another constant, for the blocks of any smooth homogeneous dyadic partition. -/
private theorem exists_le_of_littlewoodPaley (hψ : IsHomogeneousDyadicPartition ψ)
    (φ : ContDiffBump (0 : E)) {b : ℝ} (hb : 1 ≤ b) {σ₁ σ₂ σ₃ : ℝ} {p r : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) {C₀ : ℝ≥0}
    {U : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) →
      (ℝ → Lp ℂ 2 (volume : Measure E)) → ℝ → ℝ≥0∞}
    (h : ∀ m' : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m' j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g G T, IntegrableOn G (Set.Icc 0 T) → U f g G T ≤
        C₀ * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₁) *
            ‖Lp.fourierMultiplierCLM ℂ (m' j) f‖ₑ) ^ b) ^ b⁻¹ +
          (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₂) *
            ‖Lp.fourierMultiplierCLM ℂ (m' j) g‖ₑ) ^ b) ^ b⁻¹ +
          (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₃) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m' j) (G s)) r volume) p
              (volume.restrict (Set.Icc 0 T))) ^ b) ^ b⁻¹)) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ f g G T, IntegrableOn G (Set.Icc 0 T) → U f g G T ≤
        C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₁) *
            ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ b) ^ b⁻¹ +
          (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₂) *
            ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ b) ^ b⁻¹ +
          (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ₃) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r volume) p
              (volume.restrict (Set.Icc 0 T))) ^ b) ^ b⁻¹) := by
  have hφ := φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily
  obtain ⟨C₁, h₁⟩ := hψ.exists_tsum_eNorm_fourierMultiplierCLM_le (F := ℂ) hφ σ₁ hb
  obtain ⟨C₂, h₂⟩ := hψ.exists_tsum_eNorm_fourierMultiplierCLM_le (F := ℂ) hφ σ₂ hb
  obtain ⟨C₃, h₃⟩ := hψ.exists_tsum_eLpNorm_eLpNorm_fourierMultiplierCLM_le (F := ℂ) hφ σ₃ hb
  have hm' (j : ℤ) := (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨C₀ * (C₁ + C₂ + C₃), fun m hm f g G T hG ↦ ?_⟩
  grw [h _ hm' f g G T hG, h₁ hm hm' f, h₂ hm hm' g, h₃ hm hm' hp hr hG.aestronglyMeasurable,
    ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  push_cast
  rw [mul_add, mul_add]
  gcongr
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

variable [Nontrivial E]

/-! ### Finite time exponents -/

section TimeExponentFinite

variable {q : ℝ≥0} {r : ℝ≥0∞}

/-- **The Strichartz estimate for the forced wave equation on `[0, T]`.** Let `E` be nontrivial of
dimension `n`, let `Pⱼ` be the `L²` Fourier multiplier with the piece `ψⱼ` of a smooth homogeneous
dyadic partition `ψ` as symbol, let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞`, and let `(q₁, r₁)` be wave-admissible with
`2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`, where `q = 2` and `q₁ = 2` are allowed only in
dimension `n ≥ 4`. Put `γ = n / 2 - n / r - 1 / q` and `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C`
such that for every `T`, all data `f, g ∈ L²(E)` and every forcing `G : ℝ → L²(E)` integrable on
`[0, T]`, the solution `u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` of
`∂ₜ²u - Δu = G` with `u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C (∑ⱼ 2^{jγ} ‖Pⱼ f‖₂ + ∑ⱼ 2^{j(γ - 1)} ‖Pⱼ g‖₂`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`. -/
theorem exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum
    (hψ : IsHomogeneousDyadicPartition ψ) (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) q
            (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ _ _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  -- The retarded estimate is stated with the extended real time exponent `(q : ℝ≥0∞)`.
  have hqinv : (((q : ℝ≥0∞))⁻¹).toReal = (q : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hq' : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hqr' : 2 * (((q : ℝ≥0∞))⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    rwa [hqinv, ← div_eq_mul_inv]
  obtain ⟨-, hr2⟩ := two_le_finrank_of_waveAdmissible_of_two_le hq' ENNReal.coe_ne_top hr0 hqr'
    Module.finrank_pos
  let φ : ContDiffBump (0 : E) := default
  obtain ⟨C₀, h₀⟩ :=
    φ.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_two_le hq hqr hq2
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum
    (p₁ := p₁) (r₁' := r₁') hq' ENNReal.coe_ne_top hqr' (fun h ↦ hq2 (by exact_mod_cast h)) hq₁
    hqr₁ hq₁2
  simp only [hqinv] at h₁
  simpa only [ENNReal.rpow_one, inv_one] using hψ.exists_le_of_littlewoodPaley φ le_rfl
    (ENNReal.HolderConjugate.one_le p₁ q₁) (ENNReal.HolderConjugate.one_le r₁' r₁)
    (C₀ := C₀ + C₁) fun m hm f g G T hG ↦ by
    simpa only [ENNReal.rpow_one, inv_one] using
      eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le_of_le
      (N := fun Y ↦ ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ _) * Y j)
      (by exact_mod_cast one_le_two.trans hq) (one_le_two.trans hr2) (h₀ m hm) (h₁ m hm) f g hG

/-- **The Strichartz estimate for strong solutions of the forced wave equation on `[0, T]`.** Under
the hypotheses of `IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum`,
there is `C` such that for every `T`, every strong solution `u` of `∂ₜ²u - Δu = G` on `[0, T]`, with
velocity `u'` and forcing `G` integrable on `[0, T]`, satisfies

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C (∑ⱼ 2^{jγ} ‖Pⱼ u(0)‖₂ + ∑ⱼ 2^{j(γ - 1)} ‖Pⱼ u'(0)‖₂`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`. -/
theorem exists_eLpNorm_eLpNorm_le_tsum_of_isWaveSolutionOn_Icc
    (hψ : IsHomogeneousDyadicPartition ψ) (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (T : ℝ) (u u' u'' G : ℝ → Lp ℂ 2 (volume : Measure E)),
        IsWaveSolutionOn u u' u'' G (Set.Icc 0 T) → IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum (p₁ := p₁) (r₁' := r₁')
    hq hqr hq2 hq₁ hqr₁ hq₁2
  refine ⟨C, fun m hm T u u' u'' G hu hG ↦ ?_⟩
  rw [eLpNorm_congr_ae (hu.ae_restrict_eLpNorm_eq_waveDuhamelSolution hG)]
  exact hC m hm _ _ G T hG

/-- **The Strichartz estimate for the forced wave equation on `[0, T]` in square-sum form.** Let
`E` be nontrivial of dimension `n`, let `Pⱼ` be the `L²` Fourier multiplier with the
piece `ψⱼ` of a smooth homogeneous dyadic partition `ψ` as symbol, let `(q, r)` be wave-admissible,
`2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞` and `r < ∞`, and let `(q₁, r₁)` be
wave-admissible with `2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`, where `q₁ = 2` only in
dimension `n ≥ 4`; `q = 2` with `r ≠ 0` forces `n ≥ 4`. Put `γ = n / 2 - n / r - 1 / q` and
`γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that for every `T`, all data `f, g ∈ L²(E)` and
every forcing `G : ℝ → L²(E)` integrable on `[0, T]`, the solution
`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` of `∂ₜ²u - Δu = G` with
`u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C ((∑ⱼ 2^{2jγ} ‖Pⱼ f‖₂²)^{1/2} + (∑ⱼ 2^{2j(γ - 1)} ‖Pⱼ g‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Pⱼ G‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`.

The three square sums are at most the `ℓ¹` sums of
`IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum`, so for `r < ∞`
this estimate is the stronger one. -/
theorem exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow
    (hψ : IsHomogeneousDyadicPartition ψ) (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) q
            (volume.restrict (Set.Icc 0 T)) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ _ _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  -- The retarded estimate is stated with the extended real time exponent `(q : ℝ≥0∞)`.
  have hqinv : (((q : ℝ≥0∞))⁻¹).toReal = (q : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hq' : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hqr' : 2 * (((q : ℝ≥0∞))⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    rwa [hqinv, ← div_eq_mul_inv]
  obtain ⟨-, hr2⟩ := two_le_finrank_of_waveAdmissible_of_two_le hq' ENNReal.coe_ne_top hr0 hqr'
    Module.finrank_pos
  -- The time exponent `2` with a finite `r ≠ 0` is admissible only in dimension `n ≥ 4`.
  have hq2 : (q : ℝ≥0∞) = 2 → 3 < Module.finrank ℝ E := fun h ↦ by
    rw [show q = 2 by exact_mod_cast h] at hqr
    simp only [NNReal.coe_ofNat, div_self (two_ne_zero (α := ℝ))] at hqr
    exact_mod_cast three_lt_of_le_endpoint_of_ne_top (Nat.one_le_cast.2 Module.finrank_pos) hr0
      hr hqr
  let φ : ContDiffBump (0 : E) := default
  obtain ⟨C₀, h₀⟩ :=
    φ.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow_of_two_le hq
      hqr hr
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum_sq_rpow
    (p₁ := p₁) (r₁' := r₁') hq' ENNReal.coe_ne_top hr hqr' hq2 hq₁ hqr₁ hq₁2
  simp only [hqinv] at h₁
  simpa only [ENNReal.rpow_two] using hψ.exists_le_of_littlewoodPaley φ one_le_two
    (ENNReal.HolderConjugate.one_le p₁ q₁) (ENNReal.HolderConjugate.one_le r₁' r₁)
    (C₀ := C₀ + C₁) fun m hm f g G T hG ↦ by
    simpa only [ENNReal.rpow_two] using
      eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le_of_le
      (N := fun Y ↦ (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ _) * Y j) ^ 2) ^ (2⁻¹ : ℝ))
      (by exact_mod_cast one_le_two.trans hq) (one_le_two.trans hr2) (h₀ m hm) (h₁ m hm) f g hG

/-- **The Strichartz estimate for strong solutions of the forced wave equation on `[0, T]` in
square-sum form.** Under the hypotheses of
`IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`, there is
`C` such that for every `T`, every strong solution `u` of `∂ₜ²u - Δu = G` on `[0, T]`, with velocity
`u'` and forcing `G` integrable on `[0, T]`, satisfies

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C ((∑ⱼ 2^{2jγ} ‖Pⱼ u(0)‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ - 1)} ‖Pⱼ u'(0)‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Pⱼ G‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`. -/
theorem exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn_Icc
    (hψ : IsHomogeneousDyadicPartition ψ) (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (T : ℝ) (u u' u'' G : ℝ → Lp ℂ 2 (volume : Measure E)),
        IsWaveSolutionOn u u' u'' G (Set.Icc 0 T) → IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict (Set.Icc 0 T)) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow (p₁ := p₁)
    (r₁' := r₁') hq hqr hr hq₁ hqr₁ hq₁2
  refine ⟨C, fun m hm T u u' u'' G hu hG ↦ ?_⟩
  rw [eLpNorm_congr_ae (hu.ae_restrict_eLpNorm_eq_waveDuhamelSolution hG)]
  exact hC m hm _ _ G T hG

end TimeExponentFinite

/-! ### The pairs `(∞, r)` -/

section TimeExponentTop

variable {r : ℝ≥0∞}

/-- **The Strichartz estimate for the forced wave equation on `[0, T]` at the pairs `(∞, r)`.**
Let `E` be nontrivial of dimension `n`, let `Pⱼ` be the `L²` Fourier multiplier with the
piece `ψⱼ` of a smooth homogeneous dyadic partition `ψ` as symbol, let `2 ≤ r ≤ ∞` and let
`γ = n / 2 - n / r`.
Let `(q₁, r₁)` be wave-admissible with `2 ≤ q₁ ≤ ∞` and `2 ≤ r₁`, with Hölder conjugates `p₁` and
`r₁'`, where `q₁ = 2` only in dimension `n ≥ 4`, and put `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is
`C` such that for every `T`, all data `f, g ∈ L²(E)` and every forcing `G : ℝ → L²(E)` integrable
on `[0, T]`, the solution
`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` of `∂ₜ²u - Δu = G` with
`u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^∞([0, T]; L^r_x)} ≤ C (∑ⱼ 2^{jγ} ‖Pⱼ f‖₂ + ∑ⱼ 2^{j(γ - 1)} ‖Pⱼ g‖₂`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`.

In dimension `n ≥ 2` the bound `2 ≤ r₁` follows from wave-admissibility
(`TauCeti.two_le_of_waveAdmissible`). -/
theorem exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum
    (hψ : IsHomogeneousDyadicPartition ψ) (hr : 2 ≤ r)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) ∞
            (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) * ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) := by
  let φ : ContDiffBump (0 : E) := default
  obtain ⟨C₀, h₀⟩ := φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum hr
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum
    (p₁ := p₁) (r₁' := r₁') hr hq₁ hr₁ hqr₁ hq₁2
  simpa only [ENNReal.rpow_one, inv_one] using hψ.exists_le_of_littlewoodPaley φ le_rfl
    (ENNReal.HolderConjugate.one_le p₁ q₁) (ENNReal.HolderConjugate.one_le r₁' r₁)
    (C₀ := C₀ + C₁) fun m hm f g G T hG ↦ by
    simpa only [ENNReal.rpow_one, inv_one] using
      eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le_of_le
      (N := fun Y ↦ ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ _) * Y j) le_top
      (one_le_two.trans hr) (h₀ m hm) (h₁ m hm) f g hG

/-- **The Strichartz estimate at the pairs `(∞, r)` for strong solutions of the forced wave equation
on `[0, T]`.** Under the hypotheses of
`IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum`, there is `C`
such that for every `T`, every strong solution `u` of `∂ₜ²u - Δu = G` on `[0, T]`, with velocity
`u'` and forcing `G` integrable on `[0, T]`, satisfies

`‖u‖_{L^∞([0, T]; L^r_x)} ≤ C (∑ⱼ 2^{jγ} ‖Pⱼ u(0)‖₂ + ∑ⱼ 2^{j(γ - 1)} ‖Pⱼ u'(0)‖₂`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Pⱼ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`. -/
theorem exists_eLpNorm_top_eLpNorm_le_tsum_of_isWaveSolutionOn_Icc
    (hψ : IsHomogeneousDyadicPartition ψ) (hr : 2 ≤ r)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (T : ℝ) (u u' u'' G : ℝ → Lp ℂ 2 (volume : Measure E)),
        IsWaveSolutionOn u u' u'' G (Set.Icc 0 T) → IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum (p₁ := p₁)
    (r₁' := r₁') hr hq₁ hr₁ hqr₁ hq₁2
  refine ⟨C, fun m hm T u u' u'' G hu hG ↦ ?_⟩
  rw [eLpNorm_congr_ae (hu.ae_restrict_eLpNorm_eq_waveDuhamelSolution hG)]
  exact hC m hm _ _ G T hG

/-- **The Strichartz estimate for the forced wave equation on `[0, T]` at the pairs `(∞, r)` in
square-sum form.** Let `E` be nontrivial of dimension `n`, let `Pⱼ` be the `L²` Fourier multiplier
with the piece `ψⱼ` of a smooth homogeneous dyadic partition `ψ` as symbol, let `2 ≤ r < ∞` and let
`γ = n / 2 - n / r`. Let `(q₁, r₁)` be wave-admissible with `2 ≤ q₁ ≤ ∞` and `2 ≤ r₁`, with Hölder
conjugates `p₁` and `r₁'`, where `q₁ = 2` only in dimension `n ≥ 4`, and put
`γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that for every `T`, all data
`f, g ∈ L²(E)` and every forcing `G : ℝ → L²(E)` integrable on `[0, T]`, the solution
`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds` of `∂ₜ²u - Δu = G` with
`u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L^∞([0, T]; L^r_x)} ≤ C ((∑ⱼ 2^{2jγ} ‖Pⱼ f‖₂²)^{1/2} + (∑ⱼ 2^{2j(γ - 1)} ‖Pⱼ g‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Pⱼ G‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`. -/
theorem exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow
    (hψ : IsHomogeneousDyadicPartition ψ) (hr : 2 ≤ r)
    (hr_top : r ≠ ∞) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁]
    (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) ∞
            (volume.restrict (Set.Icc 0 T)) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) := by
  let φ : ContDiffBump (0 : E) := default
  obtain ⟨C₀, h₀⟩ :=
    φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow hr hr_top
  obtain ⟨C₁, h₁⟩ :=
    φ.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum_sq_rpow
      (p₁ := p₁) (r₁' := r₁') hr hr_top hq₁ hr₁ hqr₁ hq₁2
  simpa only [ENNReal.rpow_two] using hψ.exists_le_of_littlewoodPaley φ one_le_two
    (ENNReal.HolderConjugate.one_le p₁ q₁) (ENNReal.HolderConjugate.one_le r₁' r₁)
    (C₀ := C₀ + C₁) fun m hm f g G T hG ↦ by
    simpa only [ENNReal.rpow_two] using
      eLpNorm_eLpNorm_waveDuhamelSolution_restrict_le_of_le
      (N := fun Y ↦ (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ _) * Y j) ^ 2) ^ (2⁻¹ : ℝ))
      le_top (one_le_two.trans hr) (h₀ m hm) (h₁ m hm) f g hG

/-- **The Strichartz estimate at the pairs `(∞, r)` for strong solutions of the forced wave equation
on `[0, T]` in square-sum form.** Under the hypotheses of
`IsHomogeneousDyadicPartition.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow`, there
is `C` such that for every `T`, every strong solution `u` of `∂ₜ²u - Δu = G` on `[0, T]`, with
velocity `u'` and forcing `G` integrable on `[0, T]`, satisfies

`‖u‖_{L^∞([0, T]; L^r_x)} ≤ C ((∑ⱼ 2^{2jγ} ‖Pⱼ u(0)‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ - 1)} ‖Pⱼ u'(0)‖₂²)^{1/2}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Pⱼ G‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`. -/
theorem exists_eLpNorm_top_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn_Icc
    (hψ : IsHomogeneousDyadicPartition ψ) (hr : 2 ≤ r)
    (hr_top : r ≠ ∞) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁]
    (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (T : ℝ) (u u' u'' G : ℝ → Lp ℂ 2 (volume : Measure E)),
        IsWaveSolutionOn u u' u'' G (Set.Icc 0 T) → IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict (Set.Icc 0 T)) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C, hC⟩ := hψ.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum_sq_rpow (p₁ := p₁)
    (r₁' := r₁') hr hr_top hq₁ hr₁ hqr₁ hq₁2
  refine ⟨C, fun m hm T u u' u'' G hu hG ↦ ?_⟩
  rw [eLpNorm_congr_ae (hu.ae_restrict_eLpNorm_eq_waveDuhamelSolution hG)]
  exact hC m hm _ _ G T hG

end TimeExponentTop

end IsHomogeneousDyadicPartition

end TauCeti
