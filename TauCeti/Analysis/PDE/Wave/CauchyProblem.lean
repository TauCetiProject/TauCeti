/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Schwartz
public import TauCeti.Analysis.PDE.Wave.Classical.Basic
public import TauCeti.Analysis.PDE.Wave.Duhamel.Strichartz
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.PDE.Wave.DistributionalUniqueness
import TauCeti.Analysis.PDE.Wave.WeakSolution
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series

/-!
# The dyadic Duhamel series for the wave equation with Besov data and dyadic forcing

On a nontrivial real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`,
`j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump function `φ`. For data
`f, g ∈ L²(E)` and a forcing `G : ℝ → L²(E)` integrable on `[0, T]`, the Cauchy problem

`∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`

is solved by Duhamel's formula (`TauCeti.waveDuhamelSolution`)

`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`,

which satisfies the Strichartz estimate on `[0, T]` with the dyadic `ℓ¹` norms of the data and of
the forcing on the right (`ContDiffBump.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum`). This
file constructs the candidate solution, and proves its Strichartz estimate, when the data lie in the
homogeneous Besov spaces themselves, `f ∈ \dot B^γ_{2,1}` and `g ∈ \dot B^{γ - 1}_{2,1}`
(`TauCeti.HomogeneousBesovSpace`), and the forcing `F(s)` is a tempered distribution at every time
`s` of `[0, T]`, known only through its blocks `Gⱼ(s) = Pⱼ F(s)`, which are `L²` functions
integrable on `[0, T]` with

`∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`.

Neither the data nor the forcing need be functions, so Duhamel's formula has no a priori meaning
for them, but it does for their blocks, and the candidate solution is the sum of the dyadic
Duhamel series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`,

whose terms are the solutions `waveDuhamelSolution ℂ (f.block j) (g.block j) (G j)` with the
blocks of the data and of the forcing. Let `(q, r)` and `(q₁, r₁)` be wave-admissible pairs as in
the Strichartz estimates on `[0, T]`, with Hölder conjugates `p₁` and `r₁'` of `q₁` and `r₁`. Then
the series converges: there is `U : ℝ → L^r`, determined for almost every `t ∈ [0, T]`, such that
the partial sums converge to `U(t)` in `L^r` for almost every `t ∈ [0, T]` and to `U` in
`L^q([0, T]; L^r_x)`, with

`‖U‖_{L^q([0, T]; L^r_x)} ≤ C (‖f‖_{\dot B^γ_{2,1}} + ‖g‖_{\dot B^{γ - 1}_{2,1}}`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`

and `C` independent of `T`, of the data and of the forcing. This holds at the pairs `(q, r)` with
`2 ≤ q < ∞`, the time exponent `2` in dimension `n ≥ 4` only
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block`), and at the
pairs `(∞, r)`, `2 ≤ r ≤ ∞`, with `γ = n / 2 - n / r`
(`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block`); at `(∞, ∞)`
the sum `U` is bounded uniformly on `[0, T] × E`.

The sum `U` solves the wave equation with forcing `∑ⱼ Gⱼ` on `(0, T)` in the sense of
distributions: for every Schwartz function `ψ` and every `C²` function `θ` of time vanishing
outside `[0, T]`, the series `∑ⱼ ∫ θ(t) ⟪ψ, Gⱼ(t)⟫ dt` of tested forcings converges, with sum
`∫ θ''(t) ∫ conj (ψ(x)) U(t)(x) dx dt - ∫ θ(t) ∫ conj (Δψ(x)) U(t)(x) dx dt`
(`ContDiffBump.hasSum_integral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block`). The partial
sums of the series are the solutions with the summed data and forcing, which satisfy the equation
with their own forcing
(`TauCeti.integral_deriv_deriv_mul_inner_waveDuhamelSolution_of_integrableOn`), and both sides
pass to the limit in mixed norm
(`TauCeti.tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution`). Against `θ(t) ψ(x)` with `θ`
vanishing with its derivative only at `T`, `U` satisfies the weak formulation of the Cauchy problem
on `[0, T)`, with the data and forcing terms summed jointly over the blocks
(`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`).

`U` attains the data `f` and `g` separately when `γ ≤ n / 2`, which holds at every pair `(q, r)`
above: the data are then realised as the tempered distributions `∑ⱼ Pⱼ f` and `∑ⱼ Pⱼ g`
(`TauCeti.HomogeneousBesovSpace.realization`), the data terms of the joint series converge on their
own, and so does the series of tested forcings. So `U` is a weak solution of the Cauchy problem
`∂ₜ²U - ΔU = ∑ⱼ Gⱼ`, `U(0) = f`, `∂ₜU(0) = g` on `[0, T)`: for every Schwartz function `ψ` and every
`C²` function `θ` vanishing with its derivative at `T`,

`∫₀ᵀ θ''(t) ⟨U(t), conj ψ⟩ dt - ∫₀ᵀ θ(t) ⟨U(t), conj (Δψ)⟩ dt`
`  = θ(0) ⟨g, conj ψ⟩ - θ'(0) ⟨f, conj ψ⟩ + ∑ⱼ ∫₀ᵀ θ(t) ⟪ψ, Gⱼ(t)⟫ dt`

(`ContDiffBump.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block`). The data
terms converge absolutely, since a Schwartz function has `‖Pⱼ ψ‖₂ ≤ C 2^{jσ}` for `σ ≤ n / 2`
(`TauCeti.HomogeneousBesovSpace.summable_norm_inner_toLp_block`), and their sum is the value of the
realisation (`TauCeti.HomogeneousBesovSpace.hasSum_inner_toLp_block`). This weak formulation, and
the uniqueness theorem below, hold for every limit `U` of the dyadic Duhamel series whose data lie
in `\dot B^γ_{2,b}` and `\dot B^{γ'}_{2,b'}` under the realisation conditions, `γ < n / 2` or
`γ = n / 2` and `b ≤ 1`, and likewise for `γ'` and `b'`; in particular for data in the homogeneous
Sobolev spaces `\dot H^γ = \dot B^γ_{2,2}` with `γ, γ' < n / 2`.

When the data are `L²` functions `f₀`, `g₀` and the forcing is a function `G₀ : ℝ → L²(E)`
integrable on `[0, T]`, with blocks `Gⱼ(s) = Pⱼ G₀(s)`, any such sum agrees with Duhamel's formula
`waveDuhamelSolution ℂ f₀ g₀ G₀ t` for almost every `t ∈ [0, T]`
(`ContDiffBump.ae_ae_eq_waveDuhamelSolution_of_tendsto`), so the series extends Duhamel's formula
to these data and forcings. In particular, for Schwartz data `f₀`, `g₀` and zero forcing the sum is
the classical solution `TauCeti.waveSolution f₀ g₀ t` for almost every `t ∈ [0, T]`
(`ContDiffBump.ae_ae_eq_waveSolution_of_tendsto`). Schwartz functions lie in `\dot B^γ_{2,1}` for
every `γ > -n / 2` (`SchwartzMap.memHomogeneousBesov_two`), so they are admissible data whenever
`γ - 1 > -n / 2`, which holds at every wave-admissible pair in dimension `n ≥ 3`.

For `1 < r ≤ ∞`, the sum `U` is the only weak solution of the Cauchy problem in
`L¹([0, T]; L^r_x)`, and hence in each Strichartz class `L^q([0, T]; L^r_x)` above: every weak
solution `V` in that class, tested as above against smooth `θ`, agrees with `U` for almost every
`t ∈ [0, T]`
(`ContDiffBump.ae_eq_of_hasSum_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution_block`).
This is the uniqueness theorem for the wave equation in `L¹_t L^r_x`
(`TauCeti.ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq`), applied to `V` and
`U`.

## The argument

The blocks are almost orthogonal: there is `L` such that `Pₖ Pⱼ = 0` unless `|k - j| < L`, and
they are bounded on every `Lᵖ`, `1 ≤ p`, uniformly in the scale, also in mixed norms (in the
namespace `TemperedDistribution`,
`exists_eLpNorm_eLpNorm_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock`).
So when the data and the forcing are the `j`-th blocks `Pⱼ f`, `Pⱼ g` and `Gⱼ`, the Strichartz
estimate on `[0, T]` for `L²` data and forcing has at most `2L - 1` nonzero terms in each of its
three sums, and it bounds the `j`-th term of the series by a constant times

`2^{jγ} ‖Pⱼ f‖₂ + 2^{j(γ - 1)} ‖Pⱼ g‖₂ + 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)}`

(`TauCeti.tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero`). Summed over `j` these are the norms of the
data in the Besov spaces and the dyadic norm of the forcing, and a series with summable mixed
norms converges (`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`).

For `L²` data and forcing, `Pⱼ` commutes with Duhamel's formula
(`TauCeti.fourierMultiplierCLM_waveDuhamelSolution`), so the partial sums of the series are the
partial sums `∑ⱼ Pⱼ u(t)` of the blocks of `u(t) = waveDuhamelSolution ℂ f₀ g₀ G₀ t`, which converge
to `u(t)` in `L²` (`ContDiffBump.tendsto_sum_fourierMultiplierCLM_littlewoodPaley`). Limits in `L²`
and in `L^r` are both limits in measure, so they agree almost everywhere
(`MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum`).

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block`: convergence of
  the dyadic Duhamel series on `[0, T]` with Besov data and dyadic forcing, with the Strichartz
  estimate of its sum at the pairs with `2 ≤ q < ∞`.
* `ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block`: the same at
  the pairs `(∞, r)`.
* `ContDiffBump.ae_ae_eq_waveDuhamelSolution_of_tendsto`: for `L²` data and forcing the series sums
  to Duhamel's formula.
* `ContDiffBump.ae_ae_eq_waveSolution_of_tendsto`: for Schwartz data and zero forcing the series
  sums to the classical solution.
* `ContDiffBump.hasSum_integral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block`: the sum of
  the series solves the forced wave equation on `(0, T)` in the sense of distributions.
* `ContDiffBump.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block`: the sum of
  the series is a weak solution of the Cauchy problem on `[0, T)` with the data `f` and `g`.
* `ContDiffBump.ae_eq_of_hasSum_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution_block`:
  it is the only weak solution in `L¹([0, T]; L^r_x)`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Corollary 1.3.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TauCeti TemperedDistribution
open scoped ENNReal NNReal FourierTransform SchwartzMap Laplacian InnerProductSpace

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- **The Strichartz estimate on `[0, T]` for data and forcing made of `j`-th blocks.** If the
solutions of the forced wave equation with `L²` data and forcing satisfy

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C (∑ₖ 2^{kγ} ‖Pₖ f‖₂ + ∑ₖ 2^{k(γ - 1)} ‖Pₖ g‖₂`
`  + ∑ₖ 2^{kσ} ‖Pₖ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`,

then there is `C'` such that, when `x`, `y` and `G(s)` for `s ∈ [0, T]` are `j`-th blocks of
tempered distributions, the solution with data `x`, `y` and forcing `G` satisfies

`‖u‖_{L^q([0, T]; L^r_x)} ≤ C' (2^{jγ} ‖x‖₂ + 2^{j(γ - 1)} ‖y‖₂`
`  + 2^{jσ} ‖G‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`,

with `C'` independent of `j` and `T`. -/
private theorem exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_of_eq_block {q r p₁ r₁' : ℝ≥0∞}
    (hr₁' : 1 ≤ r₁') {γ σ : ℝ} {C : ℝ≥0}
    (hC : ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) q
            (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T)))) :
    ∃ C' : ℝ≥0, ∀ (j : ℤ) (x y : Lp ℂ 2 (volume : Measure E))
      (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ), IntegrableOn G (Set.Icc 0 T) →
      (∃ v : 𝓢'(E, ℂ), (x : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) →
      (∃ v : 𝓢'(E, ℂ), (y : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) →
      (∀ s ∈ Set.Icc 0 T,
        ∃ v : 𝓢'(E, ℂ), (G s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ x y G t) r volume) q
            (volume.restrict (Set.Icc 0 T)) ≤
          C' * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * ‖x‖ₑ +
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ - 1)) * ‖y‖ₑ +
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
              eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨L, K, hLK⟩ :=
    exists_eLpNorm_eLpNorm_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock (G := ℂ) φ
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  -- The constant of the window `-L < d < L` for the weight exponent `a`.
  set S : ℝ → ℝ≥0 := fun a ↦ ∑ d ∈ Finset.Ioo (-(L : ℤ)) L, (((2 : ℝ) ^ d) ^ a).toNNReal
  refine ⟨C * K * (S γ + S (γ - 1) + S σ), fun j x y G T hG hx hy hblock ↦ ?_⟩
  -- Only the blocks `Pₖ` with `|k - j| < L` see the data, as constant families over a point, and
  -- the forcing on `[0, T]`, and each costs at most the factor `K`.
  have hdata {z : Lp ℂ 2 (volume : Measure E)}
      (hz : ∃ v : 𝓢'(E, ℂ), (z : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) (k : ℤ) :
      (k ∉ Finset.Ioo (j - L) (j + L) → ‖Lp.fourierMultiplierCLM ℂ (m k) z‖ₑ = 0) ∧
        ‖Lp.fourierMultiplierCLM ℂ (m k) z‖ₑ ≤ K * ‖z‖ₑ := by
    simpa only [eLpNorm_dirac _ _ one_ne_zero, eNorm_eq_self, ← Lp.eNorm_def] using
      hLK (ρ := Measure.dirac ()) (p := 1) one_le_two (x := fun _ ↦ z) aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ hz) (hm k)
  have hforcing (k : ℤ) := hLK (p := p₁) hr₁' hG.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc hblock) (hm k)
  refine (hC m hm x y G T hG).trans ?_
  grw [tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero γ (fun k hk ↦ (hdata hx k).1 hk)
      fun k _ ↦ (hdata hx k).2,
    tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero (γ - 1) (fun k hk ↦ (hdata hy k).1 hk)
      fun k _ ↦ (hdata hy k).2,
    tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero σ (fun k hk ↦ (hforcing k).1 hk)
      fun k _ ↦ (hforcing k).2]
  -- Each window constant is at most their sum.
  set S₀ := S γ + S (γ - 1) + S σ
  have hS₁ : (S γ : ℝ≥0∞) ≤ S₀ := by exact_mod_cast le_add_right le_self_add
  have hS₂ : (S (γ - 1) : ℝ≥0∞) ≤ S₀ := by exact_mod_cast le_add_right le_add_self
  have hS₃ : (S σ : ℝ≥0∞) ≤ S₀ := by exact_mod_cast le_add_self
  grw [hS₁, hS₂, hS₃]
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact le_of_eq (by ring)

/-- **Summation over the blocks.** If the solutions of the forced wave equation with `L²` data and
forcing satisfy the Strichartz estimate on `[0, T]` with the dyadic norms
`∑ₖ 2^{kγ} ‖Pₖ f‖₂`, `∑ₖ 2^{k(γ - 1)} ‖Pₖ g‖₂` and `∑ₖ 2^{kσ} ‖Pₖ G‖_{L^{p₁}([0, T]; L^{r₁'}_x)}`
on the right, then for data `f ∈ \dot B^γ_{2,1}`, `g ∈ \dot B^{γ - 1}_{2,1}` and a forcing with
blocks `Gⱼ`, the series of the solutions with the blocks of the data and of the forcing
converges, with the same estimate up to a constant. -/
private theorem exists_tendsto_of_eLpNorm_eLpNorm_waveDuhamelSolution_le {q r p₁ r₁' : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq : 1 ≤ q) (hr₁' : 1 ≤ r₁') {γ σ : ℝ} {C : ℝ≥0}
    (hC : ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (f g : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ),
        IntegrableOn G (Set.Icc 0 T) →
        eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ f g G t) r volume) q
            (volume.restrict (Set.Icc 0 T)) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
                eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (G s)) r₁' volume) p₁
                  (volume.restrict (Set.Icc 0 T)))) :
    ∃ C' : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ γ 2 1)
      (g : HomogeneousBesovSpace ℂ φ (γ - 1) 2 1) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T)) ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
            (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≤
          C' * (‖f‖ₑ + ‖g‖ₑ + ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨C', hC'⟩ := φ.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_of_eq_block hr₁' hC
  refine ⟨C', fun T f g F G hG hint hS ↦ ?_⟩
  set N : ℤ → ℝ≥0∞ := fun j ↦
    eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))
  -- The `j`-th term of the series is bounded by the `j`-th terms of the three dyadic norms.
  have hsum : ∑' j, eLpNorm (fun t ↦ eLpNorm (waveDuhamelSolution ℂ (f.block j) (g.block j)
      (G j) t) r volume) q (volume.restrict (Set.Icc 0 T)) ≤
        C' * (‖f‖ₑ + ‖g‖ₑ + ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * N j) := by
    calc _ ≤ ∑' j : ℤ, C' * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) * ‖f.block j‖ₑ +
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ - 1)) * ‖g.block j‖ₑ +
            ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * N j) :=
          tsum_le_tsum fun j ↦ hC' j (f.block j) (g.block j) (G j) T (hint j)
            ⟨f.toDistr, f.coe_block j⟩ ⟨g.toDistr, g.coe_block j⟩
            fun s hs ↦ ⟨F s, hG j s hs⟩
      _ = _ := by
          rw [ENNReal.tsum_mul_left, tsum_add, tsum_add]
          simp_rw [HomogeneousBesovSpace.ofReal_mul_eNorm_block,
            HomogeneousBesovSpace.tsum_eNorm_weightedBlocks]
  have hmeas (j : ℤ) : AEStronglyMeasurable
      (fun t ↦ waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)
        (volume.restrict (Set.Icc 0 T)) :=
    aestronglyMeasurable_waveDuhamelSolution_restrict _ _ (hint j).aestronglyMeasurable
  have hfin : C' * (‖f‖ₑ + ‖g‖ₑ + ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * N j) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨eNorm_ne_top, eNorm_ne_top⟩, hS⟩)
  obtain ⟨U, hae, hmix, hle⟩ :=
    exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top hq hmeas (ne_top_of_le_ne_top hfin hsum)
  exact ⟨U, hae, hmix, hle.trans hsum⟩

variable [Nontrivial E]

/-- **Convergence of the dyadic Duhamel series on `[0, T]` with Besov data and dyadic forcing.**
Let `E` be nontrivial
of dimension `n`, let `Pⱼ` be the homogeneous Littlewood–Paley blocks built from `φ`, let `(q, r)`
be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞`, and let `(q₁, r₁)` be
wave-admissible with `2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`, where `q = 2` and
`q₁ = 2` are allowed only in dimension `n ≥ 4`. Put `γ = n / 2 - n / r - 1 / q` and
`γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that the following holds for every `T`, all data
`f ∈ \dot B^γ_{2,1}` and `g ∈ \dot B^{γ - 1}_{2,1}`, and every family `F(s)` of tempered
distributions whose blocks `Gⱼ(s) = Pⱼ F(s)` at the times `s ∈ [0, T]` are `L²` functions,
integrable on `[0, T]`, with `∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`: the
dyadic series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

converges, to some `U : ℝ → L^r` in `L^r` for almost every `t ∈ [0, T]` and in
`L^q([0, T]; L^r_x)`, with

`‖U‖_{L^q([0, T]; L^r_x)} ≤ C (‖f‖_{\dot B^γ_{2,1}} + ‖g‖_{\dot B^{γ - 1}_{2,1}}`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block {q : ℝ≥0}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 1)
      (g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1) 2 1) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T)) ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
            (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≤
          C * (‖f‖ₑ + ‖g‖ₑ + ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^
            (((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
              ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r₁⁻¹).toReal -
                (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_eLpNorm_waveDuhamelSolution_le_tsum (p₁ := p₁) (r₁' := r₁')
    hq hqr hq2 hq₁ hqr₁ hq₁2
  exact φ.exists_tendsto_of_eLpNorm_eLpNorm_waveDuhamelSolution_le
    (by exact_mod_cast one_le_two.trans hq) (ENNReal.HolderConjugate.one_le r₁' r₁) hC

/-- **Convergence of the dyadic Duhamel series on `[0, T]` with Besov data and dyadic forcing, at
the pairs `(∞, r)`.** Let `E` be nontrivial of dimension `n`, let `Pⱼ` be the homogeneous
Littlewood–Paley blocks built from `φ`, let `2 ≤ r ≤ ∞` and `γ = n / 2 - n / r`. Let `(q₁, r₁)` be
wave-admissible with `2 ≤ q₁ ≤ ∞` and `2 ≤ r₁`, with Hölder conjugates `p₁` and `r₁'`, where
`q₁ = 2` only in dimension `n ≥ 4`, and put `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such
that the following holds for every `T`, all data `f ∈ \dot B^γ_{2,1}` and
`g ∈ \dot B^{γ - 1}_{2,1}`, and every family `F(s)` of tempered distributions whose blocks
`Gⱼ(s) = Pⱼ F(s)` at the times `s ∈ [0, T]` are `L²` functions, integrable on `[0, T]`, with
`∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`: the dyadic series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

converges, to some `U : ℝ → L^r` in `L^r` for almost every `t ∈ [0, T]` and in
`L^∞([0, T]; L^r_x)`, with

`‖U‖_{L^∞([0, T]; L^r_x)} ≤ C (‖f‖_{\dot B^γ_{2,1}} + ‖g‖_{\dot B^{γ - 1}_{2,1}}`
`  + ∑ⱼ 2^{j(γ + γ₁ - 1)} ‖Gⱼ‖_{L^{p₁}([0, T]; L^{r₁'}_x)})`.

At `r = ∞` this bounds the sum `U` uniformly on `[0, T] × E`. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : 2 ≤ r) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁]
    [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 1)
      (g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 1) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T)) ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
            (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) ∞
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ (volume.restrict (Set.Icc 0 T)) ≤
          C * (‖f‖ₑ + ‖g‖ₑ + ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^
            (((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal) +
              ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r₁⁻¹).toReal -
                (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_eLpNorm_waveDuhamelSolution_le_tsum
    (p₁ := p₁) (r₁' := r₁') hr hq₁ hr₁ hqr₁ hq₁2
  exact φ.exists_tendsto_of_eLpNorm_eLpNorm_waveDuhamelSolution_le le_top
    (ENNReal.HolderConjugate.one_le r₁' r₁) hC

/-- **The dyadic series extends Duhamel's formula.** Let `f ∈ \dot B^γ_{2,b}` and
`g ∈ \dot B^{γ'}_{2,b'}` be `L²` functions `f₀` and `g₀`, and let `G₀ : ℝ → L²(E)` be integrable on
`[0, T]`. If the series `∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Pⱼ G₀(s) ds)`
converges in `L^r` to `U(t)` for almost every `t ∈ [0, T]`, then `U(t)` is Duhamel's formula
`cos(tD) f₀ + D⁻¹ sin(tD) g₀ + ∫₀ᵗ D⁻¹ sin((t - s)D) G₀(s) ds` for almost every `t ∈ [0, T]`. -/
theorem ae_ae_eq_waveDuhamelSolution_of_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)] {γ γ' : ℝ}
    {b b' : ℝ≥0∞} {f : HomogeneousBesovSpace ℂ φ γ 2 b} {g : HomogeneousBesovSpace ℂ φ γ' 2 b'}
    {f₀ g₀ : Lp ℂ 2 (volume : Measure E)} (hf : f.toDistr = f₀) (hg : g.toDistr = g₀)
    {m : ℤ → Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    {G₀ : ℝ → Lp ℂ 2 (volume : Measure E)} {T : ℝ} (hG₀ : IntegrableOn G₀ (Set.Icc 0 T))
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hU : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j)
        (fun τ ↦ Lp.fourierMultiplierCLM ℂ (m j) (G₀ τ)) t)) r volume) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ⇑(U t) =ᵐ[volume] ⇑(waveDuhamelSolution ℂ f₀ g₀ G₀ t) := by
  filter_upwards [hU, ae_restrict_mem measurableSet_Icc] with t ht htT
  have hGt : IntervalIntegrable G₀ volume 0 t :=
    (hG₀.mono_set (by rw [Set.uIcc_of_le htT.1]; exact Set.Icc_subset_Icc le_rfl htT.2)
      ).intervalIntegrable
  -- Along the partial sums over `(-N, N]`, the series tends to `U(t)` in `L^r` and to the
  -- solution in `L²`, since its partial sums are the partial sums of the blocks of the solution.
  refine ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum ht (Finset.tendsto_Ioc_neg (R := ℤ))
    ((φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley hm _).congr fun N ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- The blocks of the Besov data are the `L²` blocks of `f₀` and `g₀`.
  rw [fourierMultiplierCLM_waveDuhamelSolution _ _ _ hGt.waveSinPropagator_sub_apply,
    HomogeneousBesovSpace.block_eq_fourierMultiplierCLM hf (hm j),
    HomogeneousBesovSpace.block_eq_fourierMultiplierCLM hg (hm j)]

/-- **For Schwartz data the dyadic series sums to the classical solution.** Let `f₀` and `g₀` be
Schwartz functions, given as elements `f ∈ \dot B^γ_{2,b}` and `g ∈ \dot B^{γ'}_{2,b'}`; for
`γ, γ' > -n / 2` and `b, b' ≠ 0` they are such elements by `SchwartzMap.memHomogeneousBesov_two`.
If the dyadic series of the free wave equation

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g)`

converges in `L^r` to `U(t)` for almost every `t ∈ [0, T]`, then `U(t)` is the classical solution
`TauCeti.waveSolution f₀ g₀ t` of `∂ₜ²u = Δu`, `u(0) = f₀`, `∂ₜu(0) = g₀`, for almost every
`t ∈ [0, T]`. So with zero forcing and Schwartz data, the sums of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block` and
`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block` are the
classical solution. -/
theorem ae_ae_eq_waveSolution_of_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)] {γ γ' : ℝ} {b b' : ℝ≥0∞}
    {f : HomogeneousBesovSpace ℂ φ γ 2 b} {g : HomogeneousBesovSpace ℂ φ γ' 2 b'}
    {f₀ g₀ : 𝓢(E, ℂ)} (hf : f.toDistr = f₀) (hg : g.toDistr = g₀) {T : ℝ}
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hU : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) 0 t)) r volume) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ⇑(U t) =ᵐ[volume] waveSolution f₀ g₀ t := by
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  have hf₀ : f.toDistr = ((f₀.toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [hf, Lp.toTemperedDistribution_toLp_eq]
  have hg₀ : g.toDistr = ((g₀.toLp 2 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [hg, Lp.toTemperedDistribution_toLp_eq]
  have hU' : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j)
        (fun τ ↦ Lp.fourierMultiplierCLM ℂ (m j) ((0 : ℝ → Lp ℂ 2 (volume : Measure E)) τ)) t))
        r volume) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, map_zero, ← Pi.zero_def] using hU
  have h := φ.ae_ae_eq_waveDuhamelSolution_of_tendsto hf₀ hg₀ hm
    (integrableOn_zero : IntegrableOn (0 : ℝ → Lp ℂ 2 (volume : Measure E)) (Set.Icc 0 T)) hU'
  filter_upwards [h] with t ht
  rw [waveDuhamelSolution_zero_forcing] at ht
  exact ht.trans (waveSolution_ae_eq_waveCosPropagator_add_waveSinPropagator f₀ g₀ t).symm

omit [Nontrivial E] in
/-- **The sum of the dyadic Duhamel series solves the forced wave equation.** Let
`f ∈ \dot B^γ_{2,b}` and `g ∈ \dot B^{γ'}_{2,b'}`, let `Gⱼ : ℝ → L²(E)`, `j ∈ ℤ`, be integrable on
`[0, T]`, and let `U : ℝ → L^r` be a limit of the dyadic Duhamel series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

in `L^r` for almost every `t ∈ [0, T]` and in `L^q([0, T]; L^r_x)` for some `1 ≤ q`, such as the
sums of `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block` and
`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block`. Then
`∂ₜ²U - ΔU = ∑ⱼ Gⱼ` on `(0, T)` in the sense of distributions, tested against `θ(t) ψ(x)`: for
every Schwartz function `ψ` and every `C²` function `θ` of time vanishing outside `[0, T]`, the
series of tested forcings converges, with sum

`∑ⱼ ∫ θ(t) ⟪ψ, Gⱼ(t)⟫ dt`
`  = ∫ θ''(t) ∫ conj (ψ(x)) U(t)(x) dx dt - ∫ θ(t) ∫ conj (Δψ(x)) U(t)(x) dx dt`.

Neither the data nor the forcing `∑ⱼ Gⱼ` need be functions, and `U(t)` need not lie in `L²`; only
the blocks `Gⱼ` are `L²` functions. -/
theorem hasSum_integral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block {r q : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq : 1 ≤ q) {γ γ' : ℝ} {b b' : ℝ≥0∞} {f : HomogeneousBesovSpace ℂ φ γ 2 b}
    {g : HomogeneousBesovSpace ℂ φ γ' 2 b'} {T : ℝ} {G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ j, IntegrableOn (G j) (Set.Icc 0 T)) {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
        (𝓝 0))
    (hlim : Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (ψ : 𝓢(E, ℂ)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : tsupport θ ⊆ Set.Icc 0 T) :
    HasSum (fun j ↦ ∫ t, θ t * ⟪ψ.toLp 2, G j t⟫_ℂ)
      ((∫ t, deriv (deriv θ) t * ∫ x, ⟪ψ x, U t x⟫_ℂ) - ∫ t, θ t * ∫ x, ⟪(Δ ψ) x, U t x⟫_ℂ) := by
  rcases lt_or_ge T 0 with hT | hT
  · -- For `T < 0` the function `θ` vanishes and every term is `0`.
    have : θ = 0 := funext fun t ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      (Set.Icc_eq_empty hT.not_ge).subset (hθT h)
    subst this
    simp
  -- On `[0, T]`, the partial sums of the series are the solutions with the summed data and
  -- forcing.
  have hsum (s : Finset ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t =
        waveDuhamelSolution ℂ (∑ j ∈ s, f.block j) (∑ j ∈ s, g.block j) (∑ j ∈ s, G j) t :=
    (waveDuhamelSolution_sum s _ _ fun j _ ↦ ((hG j).mono_set
      (Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
        |>.waveSinPropagator_sub_apply).symm
  have hae' : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution ℂ (∑ j ∈ s, f.block j) (∑ j ∈ s, g.block j)
        (∑ j ∈ s, G j) t)) r volume) atTop (𝓝 0) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htT
    exact ht.congr fun s ↦ by rw [hsum s htT]
  have hlim' : Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
      eLpNorm (⇑(U t) - ⇑(waveDuhamelSolution ℂ (∑ j ∈ s, f.block j) (∑ j ∈ s, g.block j)
        (∑ j ∈ s, G j) t)) r volume) q (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) :=
    hlim.congr fun s ↦ eLpNorm_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by rw [hsum s ht])
  -- The tested forcings are integrable, since `θ` is bounded and vanishes outside `[0, T]`.
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hθT)
  have hint (j : ℤ) : Integrable fun t ↦ θ t * ⟪ψ.toLp 2, G j t⟫_ℂ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Icc 0 T)
      (((hG j).const_inner _).bdd_mul hθ.continuous.aestronglyMeasurable
        (Eventually.of_forall hC)) fun t ht ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hθT h), zero_mul]
  refine (tendsto_integral_mul_inner_of_tendsto_waveDuhamelSolution hq le_rfl hT
    (fun s ↦ integrable_finsetSum' s fun j _ ↦ hG j) hae' hlim' ψ hθ hθT).congr fun s ↦ ?_
  simp_rw [Finset.sum_apply, inner_sum, Finset.mul_sum]
  exact integral_finsetSum s fun j _ ↦ hint j

omit [Nontrivial E] in
/-- **The sum of the dyadic Duhamel series attains its Besov data.** Let `n` be the dimension of
`E`, let `f ∈ \dot B^γ_{2,b}` with `γ < n / 2`, or `γ = n / 2` and `b ≤ 1`, and likewise
`g ∈ \dot B^{γ'}_{2,b'}`, realised as the tempered distributions `∑ⱼ Pⱼ f` and `∑ⱼ Pⱼ g`, let
`Gⱼ : ℝ → L²(E)`, `j ∈ ℤ`, be integrable on `[0, T]`, `T ≥ 0`, and let `U : ℝ → L^r` be a limit of
the dyadic Duhamel series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

in `L^r` for almost every `t ∈ [0, T]` and in `L^q([0, T]; L^r_x)` for some `1 ≤ q`, such as, for
`b = b' = 1`, the sums of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block` and
`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block`. Then `U` is a
weak solution of the Cauchy problem `∂ₜ²U - ΔU = ∑ⱼ Gⱼ`, `U(0) = f`, `∂ₜU(0) = g` on `[0, T)`,
tested against `θ(t) ψ(x)`: for every Schwartz function `ψ` and every `C²` function `θ` with
`θ(T) = θ'(T) = 0`, the series of tested forcings converges, with

`∑ⱼ ∫₀ᵀ θ(t) ⟪ψ, Gⱼ(t)⟫ dt = ∫₀ᵀ θ''(t) ∫ ⟪ψ(x), U(t)(x)⟫ dx dt`
`  - ∫₀ᵀ θ(t) ∫ ⟪Δψ(x), U(t)(x)⟫ dx dt - θ(0) ⟨g, conj ψ⟩ + θ'(0) ⟨f, conj ψ⟩`.

Here `⟨f, conj ψ⟩` is the value of the realisation of `f` at `conj ψ`, the sum of the pairings
`⟪ψ, Pⱼ f⟫ = ∫ conj (ψ(x)) Pⱼ f(x) dx`. -/
theorem hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block {r q : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq : 1 ≤ q) {γ γ' : ℝ} {b b' : ℝ≥0∞}
    (hγ : HomogeneousBesovSpace.RealizationCondition E γ 2 b)
    (hγ' : HomogeneousBesovSpace.RealizationCondition E γ' 2 b')
    {f : HomogeneousBesovSpace ℂ φ γ 2 b} {g : HomogeneousBesovSpace ℂ φ γ' 2 b'} {T : ℝ}
    (hT : 0 ≤ T)
    {G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)} (hG : ∀ j, IntegrableOn (G j) (Set.Icc 0 T))
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
        (𝓝 0))
    (hlim : Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (ψ : 𝓢(E, ℂ)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθT : θ T = 0) (hθ'T : deriv θ T = 0) :
    HasSum (fun j ↦ ∫ t in Set.Icc 0 T, θ t * ⟪ψ.toLp 2, G j t⟫_ℂ)
      ((∫ t in Set.Icc 0 T, deriv (deriv θ) t * ∫ x, ⟪ψ x, U t x⟫_ℂ) -
        (∫ t in Set.Icc 0 T, θ t * ∫ x, ⟪(Δ ψ) x, U t x⟫_ℂ) -
        θ 0 * HomogeneousBesovSpace.realization hγ' g (SchwartzMap.conjCLM ψ) +
        deriv θ 0 * HomogeneousBesovSpace.realization hγ f (SchwartzMap.conjCLM ψ)) := by
  -- The data terms converge on their own, so the forcing terms of the joint series do too.
  have hdata := ((HomogeneousBesovSpace.hasSum_inner_toLp_block hγ' g ψ).mul_left (θ 0)).sub
    ((HomogeneousBesovSpace.hasSum_inner_toLp_block hγ f ψ).mul_left (deriv θ 0))
  convert (hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution hq hT hG hae hlim
    ψ hθ hθT hθ'T).sub hdata using 1
  · exact funext fun j ↦ (add_sub_cancel_left _ _).symm
  · ring

omit [Nontrivial E] in
/-- The pairings `t ↦ ∫ ⟪ψ(x), U(t)(x)⟫ dx` of a limit `U` of the dyadic Duhamel series in `L^r` at
almost every `t ∈ [0, T]` with Schwartz functions are almost everywhere strongly measurable on
`[0, T]`, as almost everywhere limits of those of the partial sums, which are continuous on
`[0, T]` with values in `L²`. -/
private theorem aestronglyMeasurable_integral_inner_of_tendsto_sum_waveDuhamelSolution_block
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {γ γ' : ℝ} {b b' : ℝ≥0∞} {f : HomogeneousBesovSpace ℂ φ γ 2 b}
    {g : HomogeneousBesovSpace ℂ φ γ' 2 b'} {T : ℝ} (hT : 0 ≤ T)
    {G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)} (hG : ∀ j, IntegrableOn (G j) (Set.Icc 0 T))
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
        (𝓝 0))
    (ψ : 𝓢(E, ℂ)) :
    AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, U t x⟫_ℂ) (volume.restrict (Set.Icc 0 T)) := by
  have : ((1 - r⁻¹)⁻¹).HolderConjugate r :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  refine aestronglyMeasurable_integral_inner_of_tendsto_eLpNorm_sub (l := atTop)
    (u := fun s t ↦ ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t))
    (U := fun t ↦ ⇑(U t)) (ψ.memLp (1 - r⁻¹)⁻¹
      (ENNReal.HolderConjugate.ne_zero _ r) volume) (ae_of_all _ fun t ↦ Lp.memLp (U t))
    (ae_of_all _ fun t s ↦
      (ψ.memLp 2 two_ne_zero volume).integrable_inner_of_holderConjugate (Lp.memLp _))
    (fun s ↦ ?_) hae
  -- The partial sums are continuous on `[0, T]` with values in `L²`.
  have hc : ContinuousOn (fun t ↦ ∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)
      (Set.Icc 0 T) :=
    continuousOn_finsetSum s fun j _ ↦
      continuousOn_waveDuhamelSolution_of_integrableOn _ _ le_rfl hT (hG j)
  have hm : AEStronglyMeasurable (fun t ↦ ⟪ψ.toLp 2 volume,
      ∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t⟫_ℂ)
        (volume.restrict (Set.Icc 0 T)) :=
    ((continuous_const.inner continuous_id).comp_continuousOn hc).aestronglyMeasurable
      measurableSet_Icc
  exact hm.congr (ae_of_all _ fun t ↦ (ψ.integral_inner_eq_inner_toLp _).symm)

omit [Nontrivial E] in
open scoped ContDiff in
/-- **The sum of the dyadic Duhamel series is the unique weak solution in `L¹([0, T]; L^r_x)`.**
Let `1 < r ≤ ∞`, let `f ∈ \dot B^γ_{2,b}` with `γ < n / 2`, or `γ = n / 2` and `b ≤ 1`, and
likewise `g ∈ \dot B^{γ'}_{2,b'}`, let `Gⱼ : ℝ → L²(E)`, `j ∈ ℤ`, be integrable on `[0, T]`,
`T ≥ 0`, and let `U : ℝ → L^r` be a limit of the dyadic Duhamel series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

in `L^r` for almost every `t ∈ [0, T]` and in `L^q([0, T]; L^r_x)` for some `1 ≤ q`, with
`‖U‖_{L^q([0, T]; L^r_x)}` finite. For `b = b' = 1`, the sums of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block` and
`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block` are such limits,
by their Strichartz estimates. Let `V : ℝ → L^r` have `t ↦ ‖V(t)‖_r` integrable on `[0, T]`, with
each pairing `t ↦ ∫ ⟪ψ(x), V(t)(x)⟫ dx` with a Schwartz function `ψ` almost everywhere strongly
measurable there, and let `V` be a weak solution of the same Cauchy problem `∂ₜ²V - ΔV = ∑ⱼ Gⱼ`,
`V(0) = f`, `∂ₜV(0) = g` on `[0, T)`, in the sense in which `U` is one
(`ContDiffBump.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block`), tested
against `θ(t) ψ(x)` for every Schwartz function `ψ` and every smooth real `θ` with
`θ(T) = θ'(T) = 0`:

`∑ⱼ ∫₀ᵀ θ(t) ⟪ψ, Gⱼ(t)⟫ dt = ∫₀ᵀ θ''(t) ∫ ⟪ψ(x), V(t)(x)⟫ dx dt`
`  - ∫₀ᵀ θ(t) ∫ ⟪Δψ(x), V(t)(x)⟫ dx dt - θ(0) ⟨g, conj ψ⟩ + θ'(0) ⟨f, conj ψ⟩`.

Then `V(t) = U(t)` for almost every `t ∈ [0, T]`. So the Cauchy problem with Besov data and dyadic
forcing has exactly one weak solution in `L¹([0, T]; L^r_x)`, and in each Strichartz class
`L^q([0, T]; L^r_x)`, `q ≥ 1`, that contains it; in particular any two limits of the series agree
almost everywhere on `[0, T]`. -/
theorem ae_eq_of_hasSum_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution_block
    {r q : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ 1) (hq : 1 ≤ q) {γ γ' : ℝ} {b b' : ℝ≥0∞}
    (hγ : HomogeneousBesovSpace.RealizationCondition E γ 2 b)
    (hγ' : HomogeneousBesovSpace.RealizationCondition E γ' 2 b')
    {f : HomogeneousBesovSpace ℂ φ γ 2 b} {g : HomogeneousBesovSpace ℂ φ γ' 2 b'} {T : ℝ}
    (hT : 0 ≤ T) {G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ j, IntegrableOn (G j) (Set.Icc 0 T)) {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) atTop
        (𝓝 0))
    (hlim : Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
      ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
        (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0))
    (hU : eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≠ ⊤)
    {V : ℝ → Lp ℂ r (volume : Measure E)} (hV : IntegrableOn (fun t ↦ ‖V t‖) (Set.Icc 0 T))
    (hVm : ∀ ψ : 𝓢(E, ℂ), AEStronglyMeasurable (fun t ↦ ∫ x, ⟪ψ x, V t x⟫_ℂ)
      (volume.restrict (Set.Icc 0 T)))
    (hVsol : ∀ (ψ : 𝓢(E, ℂ)) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → θ T = 0 → deriv θ T = 0 →
      HasSum (fun j ↦ ∫ t in Set.Icc 0 T, θ t • ⟪ψ.toLp 2, G j t⟫_ℂ)
        ((∫ t in Set.Icc 0 T, deriv (deriv θ) t • ∫ x, ⟪ψ x, V t x⟫_ℂ) -
          (∫ t in Set.Icc 0 T, θ t • ∫ x, ⟪(Δ ψ) x, V t x⟫_ℂ) -
          θ 0 • HomogeneousBesovSpace.realization hγ' g (SchwartzMap.conjCLM ψ) +
          deriv θ 0 • HomogeneousBesovSpace.realization hγ f (SchwartzMap.conjCLM ψ))) :
    V =ᵐ[volume.restrict (Set.Icc 0 T)] U := by
  set ρ := volume.restrict (Set.Icc (0 : ℝ) T)
  -- `t ↦ ‖U t‖_r` lies in `L^q`, hence in `L¹`, on `[0, T]`.
  have hUq : MemLp (fun t ↦ ‖U t‖ₑ) q ρ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq).ne').2 (lt_top_iff_ne_top.2 hU)
  have hU1 : IntegrableOn (fun t ↦ ‖U t‖) (Set.Icc 0 T) := by
    have h1 := hUq.mono_exponent hq
    refine (integrable_toReal_of_lintegral_ne_top h1.aestronglyMeasurable.aemeasurable ?_).congr
      (ae_of_all _ fun t ↦ toReal_eNorm _)
    convert h1.eLpNorm_ne_top using 1
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · simp
    · exact h1.aestronglyMeasurable
  -- The pairings of `U` are measurable, as limits of those of the partial sums.
  have hUm := φ.aestronglyMeasurable_integral_inner_of_tendsto_sum_waveDuhamelSolution_block hT hG
    hae
  refine ae_eq_of_forall_setIntegral_deriv_deriv_smul_integral_inner_sub_eq hr hV hU1 hVm hUm
    fun ψ θ hθ hθT hθ'T ↦ ?_
  -- `U` is a weak solution with the same data and forcing, tested against `θ` read in `ℂ`.
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hθd' : Differentiable ℝ (deriv θ) :=
    (contDiff_infty_iff_deriv.1 hθ).2.differentiable (by simp)
  have hd : deriv (fun t ↦ (θ t : ℂ)) = fun t ↦ ((deriv θ t : ℝ) : ℂ) :=
    funext fun t ↦ (hθd t).hasDerivAt.ofReal_comp.deriv
  have hdd : deriv (deriv fun t ↦ (θ t : ℂ)) = fun t ↦ ((deriv (deriv θ) t : ℝ) : ℂ) := by
    rw [hd]
    exact funext fun t ↦ (hθd' t).hasDerivAt.ofReal_comp.deriv
  have hUsol := φ.hasSum_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution_block hq hγ hγ'
    hT hG hae hlim ψ (θ := fun t ↦ (θ t : ℂ))
    ((Complex.ofRealCLM.contDiff.comp hθ).of_le (by simp)) (by simp [hθT]) (by simp [hd, hθ'T])
  rw [hdd, hd] at hUsol
  simp only [← Complex.real_smul] at hUsol
  linear_combination (hVsol ψ θ hθ hθT hθ'T).unique hUsol

end ContDiffBump
