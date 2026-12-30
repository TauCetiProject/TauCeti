/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.BandLimited
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# The inhomogeneous Littlewood–Paley decomposition of a tempered distribution

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space and
let `ψ₀ = φ`, `ψⱼ = φ (2^{-j} ·) - φ (2^{1-j} ·)` (`j ≥ 1`) be the inhomogeneous Littlewood–Paley
partition built from it (`ContDiffBump.inhomogeneousLittlewoodPaley`). The **Littlewood–Paley
blocks** of a tempered distribution `u` are the Fourier multipliers

`Δⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)`,

so that `Δ₀ u` carries the frequencies of `u` in the ball of radius `φ.rOut` and `Δⱼ u` those in
the annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`. Their partial sums are the low-pass truncations
`∑_{j ≤ N} Δⱼ u = 𝓕⁻ (φ (2^{-N} ·) • 𝓕 u)`. Every tempered distribution is reconstructed from its
Littlewood–Paley blocks, `u = ∑ⱼ Δⱼ u` unconditionally in `𝓢'(E, F)`: this is the bump-function
case of `TauCeti.IsDyadicPartition.hasSum_fourierMultiplierCLM`, which is dual to the convergence
`∑ⱼ ψⱼ f = f` in Schwartz space (`TauCeti.IsDyadicPartition.hasSum_smulLeftCLM`). The scaled
truncations `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 u)` also converge to `u` as `R → ∞`
(`TemperedDistribution.tendsto_fourierMultiplierCLM_contDiffBump`), by duality from the convergence
of the truncations `φ (R⁻¹ ·) • f → f` of Schwartz functions
(`SchwartzMap.tendsto_smulLeftCLM_contDiffBump`).

The blocks are almost orthogonal: there is `L`, depending only on `F` and `φ`, with `Δⱼ Δₖ = 0`
whenever `|j - k| ≥ L`. The same holds between the blocks `Δⱼ` and `Δ'ₖ` built from two bump
functions `φ` and `φ'`. For general dyadic partitions, each block of one is a finite sum of its
compositions with the nearby blocks of the other
(`TauCeti.IsDyadicPartition.exists_fourierMultiplierCLM_eq_sum_Ico`); the independence of the Besov
spaces from the partition is deduced from this in
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition`. When
`φ.rOut ≤ 2 φ.rIn`, as for a bump function equal to `1` on the ball of radius `1` and supported in
the ball of radius `2`, one can take `L = 2` for a single partition, and then the neighbouring
blocks reproduce each block, `(Δ_{j-1} + Δⱼ + Δ_{j+1}) Δⱼ = Δⱼ`. Blocks far from the spectrum of `u`
vanish: if `𝓕 u` vanishes outside the closed ball of radius `2^j R`, then `Δₖ u = 0` for
`k ≥ j + L`, and if it vanishes on the open ball of radius `2^j a`, `a > 0`, then `Δₖ u = 0` for
`k + L ≤ j`, with `L` depending only on `F`, `φ` and `R`, respectively `a`. So a distribution whose
spectrum lies in the dyadic annulus `2^j a ≤ ‖ξ‖ ≤ 2^j R` is the sum of its boundedly many blocks of
index near `j`. Being Fourier multipliers, the blocks commute with every Fourier multiplier,
in particular with the Bessel potentials `J^s` of Mathlib's Bessel-potential spaces.

The blocks are bounded on every `Lᵖ`, `1 ≤ p ≤ ∞`, uniformly in `j`: there is `C`, depending only on
`F` and `φ`, with `‖Δⱼ f‖_p ≤ C ‖f‖_p` for every `f ∈ Lᵖ`. The kernel `𝓕⁻ ψⱼ` of `Δⱼ` is a Schwartz
function, and for `j ≥ 1` it is the `L¹`-normalised dilate `2^{(j-1)n} 𝓕⁻ ψ₁ (2^{j-1} ·)` of the
first dyadic kernel, since `ψ_{j+1} = ψ₁ (2^{-j} ·)`; so all the kernels have `L¹` norm at most
`max ‖𝓕⁻ ψ₀‖₁ ‖𝓕⁻ ψ₁‖₁`, and Young's inequality bounds the blocks.

The same dilation makes the `k`-th moment `∫ ‖x‖ ^ k ‖𝓕⁻ ψⱼ x‖` of the kernel `O(2^{-jk})`: the
kernel lives at the spatial scale `2^{-j}`. Hence, by the first moment bound, the commutator of
`Δⱼ` with multiplication by a
`K`-Lipschitz function `f` gains one derivative,
`‖Δⱼ (f • g) - f • Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p` for `1 ≤ p ≤ ∞`, with `C` depending only on `F`
and `φ`:
the commutator gains the factor `2^{-j}` over the uniform bound `‖Δⱼ g‖_p ≤ C ‖g‖_p`, and the
estimate involves only the Lipschitz constant of `f`, not its size. This is the commutator
estimate used for paraproducts and transport equations (Bahouri–Chemin–Danchin, Lemma 2.97).

In `L²` the blocks are Fourier multipliers by the real symbols `ψⱼ`. The blocks of an `L²`
function are square summable, `∑ⱼ ‖Δⱼ f‖₂² ≤ C ‖f‖₂²`, by the `L²` Littlewood–Paley inequality
`TauCeti.exists_sum_norm_fourierMultiplierCLM_sq_le`. Conversely, if the blocks `gⱼ = Δⱼ v` of a
tempered distribution are `L²` functions, each `gⱼ` is fixed by the multiplier by the enlarged
cutoff `Ψⱼ` (`ContDiffBump.enlargedLittlewoodPaley`), which annihilates `gₖ` for `k` far above
`j`. That multiplier is self-adjoint, so `gⱼ` and `gₖ` are orthogonal, and when `∑ⱼ ‖gⱼ‖₂² < ∞`
the series `∑ⱼ gⱼ` converges in `L²`; by reconstruction its sum is `v`.

This decomposition underlies the dyadic description of Besov spaces and of the Bessel-potential
spaces `H^{s,p}`: the Besov norm of `u` is a weighted sequence norm of the `Lᵖ` norms of the
blocks `Δⱼ u`.

## Main declarations

* `TemperedDistribution.littlewoodPaleyBlock`: the Littlewood–Paley block `Δⱼ`.
* `TemperedDistribution.littlewoodPaleyLowPass`: the low-frequency truncation `Sⱼ = ∑_{k < j} Δₖ`,
  the Fourier multiplier by `φ (2^{1-j} ·)` for `j ≥ 1`
  (`littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`), with its expression as an average
  against the dilates of the kernel `𝓕⁻ φ` (`ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq`),
  whose integral is `1` (`ContDiffBump.integral_fourierInv`).
* `TemperedDistribution.tendsto_fourierMultiplierCLM_contDiffBump`: the low-pass truncations
  `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 u)` converge to `u` as `R → ∞`.
* `TemperedDistribution.hasSum_littlewoodPaleyBlock`: `u = ∑ⱼ Δⱼ u` unconditionally in `𝓢'(E, F)`,
  with the convergence of the partial sums
  `TemperedDistribution.tendsto_sum_littlewoodPaleyBlock`; in particular `u` is determined by its
  blocks (`eq_of_forall_littlewoodPaleyBlock_eq`).
* `TemperedDistribution.tendsto_sum_littlewoodPaleyBlock_apply`: its tested form
  `u f = ∑ⱼ (Δⱼ u) f` for scalar Schwartz functions `f`.
* `TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock`: the Fourier transform of
  `Δⱼ u` vanishes outside the ball of radius `2^j φ.rOut`, and for `j ≥ 1` also inside the ball of
  radius `2^{j-1} φ.rIn` (`isVanishingOn_fourier_littlewoodPaleyBlock_succ`); the Fourier transform
  of a sum of blocks of index at most `n` vanishes outside the ball of radius `2^n φ.rOut`
  (`isVanishingOn_fourier_sum_littlewoodPaleyBlock`).
* `TemperedDistribution.littlewoodPaleyBlock_lineDerivOp`,
  `TemperedDistribution.littlewoodPaleyBlock_iteratedLineDerivOp`: the blocks commute with
  derivatives.
* `TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`: the blocks
  away from the spectrum vanish, and
  `TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm`: for a
  spectrum in the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+n} φ.rIn`, every block outside the
  explicit window `Δ_{j+1}, …, Δ_{j+n}` vanishes;
  `TemperedDistribution.littlewoodPaleyBlock_eq_ite_of_isVanishingOn`: a spectrum in the closed
  ball of radius `φ.rIn` gives `Δ₀ u = u` and no other block;
  `TemperedDistribution.sum_littlewoodPaleyBlock_eq_self`: a distribution with finitely many
  nonzero blocks is their sum.
* `TemperedDistribution.littlewoodPaleyBlock_eq_sum_Ico_of_hasSum`: the block `Δₖ` of a series
  whose terms have `Δₖ uⱼ = 0` unless `k - L ≤ j < k + L` is the finite sum over that window.
* `TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero`:
  blocks whose pieces have disjoint supports compose to zero.
* `TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_le_two_mul`:
  almost orthogonality with width two between the blocks of `φ` and `φ'` when
  `φ.rOut ≤ 2 φ'.rIn`, and, when `φ.rOut ≤ 2 φ.rIn`,
  `littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le` and
  `TemperedDistribution.sum_Icc_littlewoodPaleyBlock_compL_littlewoodPaleyBlock`: `Δⱼ Δₖ = 0` for
  `|j - k| ≥ 2`, and the three neighbouring blocks reproducing `Δⱼ`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero`: almost orthogonality, also
  between the blocks of two bump functions, and
  `TemperedDistribution.exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock`,
  `TemperedDistribution.exists_littlewoodPaleyBlock_sub_sum_range_eq`: its forms for the low-pass
  truncations and their remainders.
* `TemperedDistribution.enlargedLittlewoodPaleyBlock`: the enlarged multiplier `Δ'ⱼ` by the cutoff
  `ContDiffBump.enlargedLittlewoodPaley L j`, equal to `∑_{j + 1 - L ≤ m < j + L} Δₘ`
  (`TemperedDistribution.enlargedLittlewoodPaleyBlock_eq_sum_Ico`), fixing `Δⱼ`
  (`TemperedDistribution.enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`) and annihilated
  by distant blocks
  (`TemperedDistribution.littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`).
* `TemperedDistribution.littlewoodPaleyBlock_besselPotential_comm`,
  `TemperedDistribution.littlewoodPaleyBlock_postcomp`,
  `TemperedDistribution.littlewoodPaleyBlock_postcomp_eq_compLp`: the blocks commute with the
  Bessel potentials and with post-composition by continuous linear maps on the fiber.
* `TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight`: the blocks commute with
  translations.
* `TemperedDistribution.littlewoodPaleyBlock_apply_apply`: the blocks are symmetric for the
  pairing with Schwartz functions, `(Δⱼ u) f = u (Δⱼ f)`.
* `TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite`: a Schwartz function
  whose Fourier transform is carried by the region where `ψⱼ = 1` is its own `j`-th block and has
  no other block.
* `TemperedDistribution.littlewoodPaleyBlock_delta_zero`,
  `TemperedDistribution.littlewoodPaleyBlock_delta_zero_eq_toLp`,
  `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta`,
  `TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_norm_le`, and
  `TemperedDistribution.littlewoodPaleyBlock_toTemperedDistribution_volume`: the blocks of the
  Dirac mass `δ₀` are the kernels `𝓕⁻ ψⱼ`, the blocks of low-frequency plane waves `𝓕⁻ δ_ξ`
  (`‖ξ‖ ≤ φ.rIn`), and the constant `1` has only the `Δ₀` block.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le`: the blocks are bounded on
  `Lᵖ`, `1 ≤ p ≤ ∞`, uniformly in `j`, as are those of any smooth dyadic family
  (`TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_eq_and_norm_le`), such as the enlarged
  cutoffs (`ContDiffBump.isDyadicFamily_enlargedLittlewoodPaley`); and so are the low-pass
  truncations `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 ·)`, uniformly in the scale `R ≠ 0`, by `‖𝓕⁻ φ‖₁`
  (`TemperedDistribution.exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le`), in particular the
  truncations `S_{N+1} = ∑_{j ≤ N} Δⱼ`
  (`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_and_norm_le`).
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add`: the blocks `Δₖ x` of
  an `Lʳ` function `x` are `O(2^{-M |k - j|})` if its spectrum lies in a ball of radius `O(2^j)` and
  avoids the ball of radius `2^j a t` up to an error `O(t ^ M)`; the cases `k < j` and `j ≤ k` are
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_lt` and
  `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_ge`.
* `TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_inv_smul_of_support_subset`:
  a low-pass truncation is absorbed by a multiplier supported where the truncation symbol is `1`.
* `SchwartzMap.littlewoodPaleyBlock` and `SchwartzMap.littlewoodPaleyLowPass`: the blocks `Δⱼ` and
  truncations `Sⱼ` on Schwartz functions, which extend to the operators on tempered distributions
  (`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass`), have spectra in balls
  (`SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass`), and are bounded on `Lᵖ` uniformly
  in `j` (`SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le`).
* `TemperedDistribution.littlewoodPaleyBlockLp` and
  `TemperedDistribution.toTemperedDistribution_littlewoodPaleyBlockLp`: the blocks as bounded
  operators on `Lᵖ`, `1 ≤ p ≤ ∞`.
* `TemperedDistribution.littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM`: on a function in
  `Lᵖ ∩ L²`, the block in `Lᵖ` agrees almost everywhere with the `L²` Fourier multiplier with
  symbol `ψⱼ`.
* `TemperedDistribution.littlewoodPaleyBlock_mem_closure_range_schwartz_toLp`: the blocks preserve
  the `Lᵖ` closure of the Schwartz functions.
* `TemperedDistribution.ae_eq_convolution_of_littlewoodPaleyBlock_eq`: on `Lᵖ`, the block `Δⱼ` is
  convolution with `𝓕⁻ ψⱼ`.
* `TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le`: the commutator of
  `Δⱼ` with a Lipschitz function is `O(2^{-j})` on `Lᵖ`.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_le`: Bernstein's inequality
  `‖Δⱼ u‖_r ≤ C 2^{j n (1/p - 1/r)} ‖Δⱼ u‖_p` for `p ≤ r`.
* `exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq`, in the namespace
  `TemperedDistribution`: a bounded block `Δⱼ u` has a smooth representative `G` with
  `‖D^m G‖ ≤ C_m 2^{jm} ‖Δⱼ u‖_∞` at every point.
* `TemperedDistribution.exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum`: a tempered
  distribution is the sum of `C^k` representatives of its blocks if their derivatives have summable
  bounds.
* `TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le`: the blocks of an
  `L²` function are square summable in `L²`.
* `TemperedDistribution.exists_inner_eq_zero_of_littlewoodPaleyBlock_eq`: `L²` blocks with indices
  far apart are orthogonal, also for blocks of two distributions built from two bump functions.
* `TemperedDistribution.exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq`: a tempered
  distribution whose blocks are square-summable `L²` functions is an `L²` function.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2 and Lemma 2.97 (the commutator estimate).
-/

public section

open Filter Topology
open FourierTransform
open scoped SchwartzMap LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The **Littlewood–Paley block** `Δⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)` of a tempered distribution, the Fourier
multiplier by the `j`-th piece `ψⱼ` of the inhomogeneous Littlewood–Paley partition built from
`φ`. -/
noncomputable def littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)

variable (φ : ContDiffBump (0 : E))

/-- Unfolding `TemperedDistribution.littlewoodPaleyBlock`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
  (rfl)

/-- Unfolding `TemperedDistribution.littlewoodPaleyBlock` on a tempered distribution. -/
theorem littlewoodPaleyBlock_apply (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) u :=
  (rfl)

/-- **The Littlewood–Paley blocks are symmetric.** For a tempered distribution `u` and a Schwartz
function `f`, `(Δⱼ u) f = u (Δⱼ f)`, where on the right `Δⱼ` is the Fourier multiplier by `ψⱼ` on
Schwartz functions. This holds because `ψⱼ` is even
(`ContDiffBump.inhomogeneousLittlewoodPaley_neg`). -/
theorem littlewoodPaleyBlock_apply_apply (j : ℕ) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    littlewoodPaleyBlock F φ j u f =
      u (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f) :=
  fourierMultiplierCLM_apply_apply_of_even
    (fun ξ ↦ by simp only [φ.inhomogeneousLittlewoodPaley_neg]) u f

variable (F) in
/-- The **low-frequency truncation** `Sⱼ = ∑_{k < j} Δₖ`, the sum of the Littlewood–Paley blocks of
index below `j`. For `j ≥ 1` it is the Fourier multiplier by `φ (2^{1-j} ·)`
(`TemperedDistribution.littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`), and `S₀ = 0`. These
are the truncations from which Bony's paraproducts are built. -/
noncomputable def littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k

theorem littlewoodPaleyLowPass_def (j : ℕ) :
    littlewoodPaleyLowPass F φ j = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k :=
  (rfl)

/-- `Sⱼ u` is the sum `∑_{k < j} Δₖ u` of the Littlewood–Paley blocks of `u`. -/
theorem littlewoodPaleyLowPass_apply (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyLowPass F φ j u = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k u := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply]

@[simp]
theorem littlewoodPaleyLowPass_zero : littlewoodPaleyLowPass F φ 0 = 0 := by
  simp [littlewoodPaleyLowPass_def]

theorem littlewoodPaleyLowPass_succ (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      littlewoodPaleyLowPass F φ j + littlewoodPaleyBlock F φ j := by
  simp only [littlewoodPaleyLowPass_def, Finset.sum_range_succ]

/-- `S_{j+1} = ∑_{k ≤ j} Δₖ` is the Fourier multiplier by `φ (2^{-j} ·)`. -/
theorem littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      fourierMultiplierCLM F fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := by
  simp_rw [littlewoodPaleyLowPass_def, littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F
    fun k _ ↦ φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
  simp_rw [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]

/-- **Convergence of the low-pass truncations.** For every tempered distribution `u`, the
truncations `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 u)` converge to `u` along any family of scales `R → ∞`. -/
theorem tendsto_fourierMultiplierCLM_contDiffBump {α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (u : 𝓢'(E, F)) :
    Tendsto (fun a ↦ fourierMultiplierCLM F (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) u) l (𝓝 u) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  simp only [fourierMultiplierCLM_apply_apply]
  have h := ((map_continuous u).tendsto _).comp <|
    ((fourierCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump hR φ (𝓕⁻ f))
  rwa [fourierCLM_apply, FourierTransform.fourier_fourierInv_eq] at h

/-- **Littlewood–Paley reconstruction.** Every tempered distribution is the unconditional sum in
`𝓢'(E, F)` of its Littlewood–Paley blocks: `u = ∑ⱼ Δⱼ u`. -/
theorem hasSum_littlewoodPaleyBlock (u : 𝓢'(E, F)) :
    HasSum (fun j ↦ littlewoodPaleyBlock F φ j u) u := by
  simpa only [littlewoodPaleyBlock_apply] using
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.hasSum_fourierMultiplierCLM u

/-- Every tempered distribution is the limit in `𝓢'(E, F)` of the partial sums of its
Littlewood–Paley blocks. -/
theorem tendsto_sum_littlewoodPaleyBlock (u : 𝓢'(E, F)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) atTop (𝓝 u) :=
  (hasSum_littlewoodPaleyBlock φ u).tendsto_sum_nat

/-- **Littlewood–Paley reconstruction, tested.** For every scalar Schwartz function `f`, the
series `∑ⱼ (Δⱼ u) f` converges to `u f`. -/
theorem tendsto_sum_littlewoodPaleyBlock_apply (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u f) atTop (𝓝 (u f)) := by
  simpa only [sum_apply] using PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
    (tendsto_sum_littlewoodPaleyBlock φ u) f

/-- A tempered distribution is determined by its Littlewood–Paley blocks. -/
theorem eq_of_forall_littlewoodPaleyBlock_eq {u v : 𝓢'(E, F)}
    (h : ∀ j, littlewoodPaleyBlock F φ j u = littlewoodPaleyBlock F φ j v) : u = v :=
  tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ u) <| by
    simpa only [h] using tendsto_sum_littlewoodPaleyBlock φ v

open Distribution in
/-- **The spectrum of a block.** The Fourier transform of `Δⱼ u` vanishes outside the closed ball
of radius `2^j φ.rOut`, which carries the piece `ψⱼ`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ j u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [littlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
    (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le, Complex.ofReal_zero]

open Distribution in
/-- **The spectrum of a dyadic block.** The Fourier transform of `Δ_{j+1} u` vanishes outside the
annulus `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^{j+1} φ.rOut`, which carries the piece `ψ_{j+1}`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock_succ (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ (j + 1) u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ (j + 1) * φ.rOut) \ Metric.ball 0 (2 ^ j * φ.rIn))ᶜ := by
  rw [littlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  simp only [Set.mem_compl_iff, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
    not_and_or, not_le, not_not] at hξ
  rcases hξ with hξ | hξ
  · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ.le, Complex.ofReal_zero]
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ.le, Complex.ofReal_zero]

open Distribution in
/-- **The spectrum of a sum of blocks.** If every index in `s` is at most `n`, the Fourier
transform of `∑_{k ∈ s} Δₖ u` vanishes outside the closed ball of radius `2^n φ.rOut`. -/
theorem isVanishingOn_fourier_sum_littlewoodPaleyBlock {s : Finset ℕ} {n : ℕ}
    (hs : ∀ k ∈ s, k ≤ n) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (∑ k ∈ s, littlewoodPaleyBlock F φ k u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ n * φ.rOut))ᶜ := by
  simp_rw [littlewoodPaleyBlock_apply, ← _root_.sum_apply,
    ← fourierMultiplierCLM_sum F fun k _ ↦
      φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ Finset.sum_eq_zero fun k hk ↦ ?_) u
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
  have hkn : (2 : ℝ) ^ k * φ.rOut ≤ 2 ^ n * φ.rOut :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hs k hk)) φ.rOut_pos.le
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (hkn.trans hξ.le)]

/-- The Littlewood–Paley blocks commute with directional derivatives. -/
theorem littlewoodPaleyBlock_lineDerivOp (j : ℕ) (m : E) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (∂_{m} u) = ∂_{m} (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply, lineDerivOp_fourierMultiplierCLM]

/-- The Littlewood–Paley blocks commute with iterated directional derivatives. -/
theorem littlewoodPaleyBlock_iteratedLineDerivOp (j : ℕ) {k : ℕ} (m : Fin k → E)
    (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (∂^{m} u) = ∂^{m} (littlewoodPaleyBlock F φ j u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      littlewoodPaleyBlock_lineDerivOp, ih]

/-- A tempered distribution whose blocks vanish outside a finite set of indices is the sum of
its blocks over that set. -/
theorem sum_littlewoodPaleyBlock_eq_self {u : 𝓢'(E, F)} (s : Finset ℕ)
    (hs : ∀ k ∉ s, littlewoodPaleyBlock F φ k u = 0) :
    ∑ k ∈ s, littlewoodPaleyBlock F φ k u = u := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_sum_littlewoodPaleyBlock φ u)
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with N hN
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 ?_) fun k _ hk ↦ hs k hk
  exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le hN

/-- The block `Δₖ` of a series of tempered distributions `uⱼ` with `Δₖ uⱼ = 0` unless
`k - L ≤ j < k + L` is the finite sum of the `Δₖ uⱼ` over that window. -/
theorem littlewoodPaleyBlock_eq_sum_Ico_of_hasSum {u : ℕ → 𝓢'(E, F)} {U : 𝓢'(E, F)}
    (hU : HasSum u U) {L : ℕ}
    (hL : ∀ j k, k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k (u j) = 0) (k : ℕ) :
    littlewoodPaleyBlock F φ k U =
      ∑ j ∈ Finset.Ico (k - L) (k + L), littlewoodPaleyBlock F φ k (u j) := by
  refine (hU.map (littlewoodPaleyBlock F φ k) (map_continuous _)).unique
    (hasSum_sum_of_ne_finset_zero fun j hj ↦ hL j k ?_)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
  omega

open Distribution in
/-- **Blocks off the spectrum vanish.** If the Fourier transform of `u` vanishes on a set
containing the support of the piece `ψₖ`, then `Δₖ u = 0`. -/
theorem littlewoodPaleyBlock_eq_zero_of_isVanishingOn {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) {k : ℕ}
    (hk : tsupport (φ.inhomogeneousLittlewoodPaley k) ⊆ s) : littlewoodPaleyBlock F φ k u = 0 :=
  fourierMultiplierCLM_eq_zero_of_isVanishingOn hu <|
    (tsupport_comp_subset Complex.ofReal_zero _).trans hk

open Distribution in
/-- **Blocks far above the spectrum vanish.** For every `R` there is `L`, depending only on `F`, `φ`
and `R`, such that if the Fourier transform of `u` vanishes outside the closed ball of radius
`2^j R`, then `Δₖ u = 0` for every `k ≥ j + L`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (R : ℝ) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * R))ᶜ →
        j + L ≤ k → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / φ.rIn) one_lt_two
  rw [div_lt_iff₀ φ.rIn_pos] at hN
  refine ⟨N + 1, fun j k u hu hjk ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- The piece `ψ_{k+1}` lives where `2^k φ.rIn ≤ ‖ξ‖`, beyond the radius `2^j R`.
  refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu <|
    (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k).trans fun ξ hξ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  calc 2 ^ j * R < 2 ^ j * (2 ^ N * φ.rIn) := by gcongr
    _ = 2 ^ (j + N) * φ.rIn := by ring
    _ ≤ 2 ^ k * φ.rIn :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le
    _ ≤ ‖ξ‖ := hξ.1

open Distribution in
/-- **Blocks far below the spectrum vanish.** For every `a > 0` there is `L`, depending only on
`F`, `φ` and `a`, such that if the Fourier transform of `u` vanishes on the open ball of radius
`2^j a`, then `Δₖ u = 0` for every `k` with `k + L ≤ j`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball {a : ℝ} (ha : 0 < a) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * a)) →
        k + L ≤ j → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (φ.rOut / a) one_lt_two
  rw [div_lt_iff₀ ha] at hL
  refine ⟨L, fun j k u hu hkj ↦ ?_⟩
  -- The piece `ψₖ` lives in the closed ball of radius `2^k φ.rOut`, inside the radius `2^j a`.
  refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu <|
    (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
      (Metric.closedBall_subset_ball ?_)
  calc 2 ^ k * φ.rOut < 2 ^ k * (2 ^ L * a) := by gcongr
    _ = 2 ^ (k + L) * a := by ring
    _ ≤ 2 ^ j * a := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkj) ha.le

open Distribution in
/-- **Blocks away from a dyadic annulus vanish.** For `a > 0` and every `b` there is `L`, depending
only on `F`, `φ`, `a` and `b`, with the following property. If the Fourier transform of `u` vanishes
outside the closed ball of radius `2^j b` and, when `j > 0`, on the open ball of radius `2^j a`,
then `Δₖ u = 0` whenever `k + L ≤ j` or `j + L ≤ k`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * b))ᶜ →
        (0 < j → IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * a))) →
          k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨L₁, hL₁⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball (F := F) φ ha
  obtain ⟨L₂, hL₂⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  refine ⟨max L₁ L₂ + 1, fun j k u hb ha hjk ↦ ?_⟩
  rcases hjk with hjk | hjk
  · exact hL₁ j k u (ha (by omega)) (by omega)
  · exact hL₂ j k u hb (by omega)

open Distribution in
/-- **Blocks off a dyadic annulus vanish, with an explicit window.** If the Fourier transform of
`u` vanishes where `‖ξ‖ < 2^j φ.rOut` and where `2^{j+n} φ.rIn < ‖ξ‖`, so that it is carried by
the closed annulus `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+n} φ.rIn`, then `Δₖ u = 0` unless `j < k ≤ j + n`:
the other pieces meet the annulus only on its boundary spheres. -/
theorem littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm {u : 𝓢'(E, F)}
    {j n k : ℕ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + n) * φ.rIn < ‖ξ‖})
    (hk : k ≤ j ∨ j + n < k) : littlewoodPaleyBlock F φ k u = 0 := by
  rcases hk with hk | hk
  · -- The piece `ψₖ` lives in the closed ball of radius `2^k φ.rOut ≤ 2^j φ.rOut`.
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ
      (TemperedDistribution.isVanishingOn_closedBall_of_isVanishingOn_ball
        (mul_pos (pow_pos two_pos _) φ.rOut_pos)
        (hu.mono fun _ h ↦ Or.inl (mem_ball_zero_iff.1 h))) <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans <|
        Metric.closedBall_subset_closedBall ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) φ.rOut_pos.le
  · -- The piece `ψ_{k+1}` lives where `2^{j+n} φ.rIn ≤ 2^k φ.rIn ≤ ‖ξ‖`.
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ
      (TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall
        (mul_pos (pow_pos two_pos _) φ.rIn_pos) (hu.mono fun _ h ↦ Or.inr <| by simpa using h)) <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k).trans fun ξ hξ ↦ ?_
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
    refine le_trans ?_ hξ.1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le

open Distribution in
/-- **The blocks of a distribution with only low frequencies.** If the Fourier transform of `u`
vanishes outside the closed ball of radius `ρ ≤ φ.rIn`, then `u` is its own low-frequency block,
`Δ₀ u = u`, and all its other blocks vanish. -/
theorem littlewoodPaleyBlock_eq_ite_of_isVanishingOn {u : 𝓢'(E, F)} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : ρ ≤ φ.rIn) (j : ℕ) :
    littlewoodPaleyBlock F φ j u = if j = 0 then u else 0 := by
  -- The Fourier transform of `u` vanishes off the open ball of radius `φ.rIn`.
  have hu' : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 φ.rIn)ᶜ :=
    TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall φ.rIn_pos
      (hu.mono (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hρ)))
  rcases j with _ | j
  · -- The piece `ψ₀ = φ` is `1` on the open ball of radius `φ.rIn`.
    rw [ite_eq_left rfl, littlewoodPaleyBlock_apply]
    refine fourierMultiplierCLM_eq_self_of_isVanishingOn hu'
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0) <|
        closure_minimal (fun ξ hξ hmem ↦ hξ ?_) Metric.isOpen_ball.isClosed_compl
    rw [Pi.sub_apply, Pi.one_apply, φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hmem), Complex.ofReal_one, sub_self]
  · -- The piece `ψ_{j+1}` lives where `φ.rIn ≤ 2^j φ.rIn ≤ ‖ξ‖`.
    rw [ite_eq_right j.succ_ne_zero]
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu' <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j).trans fun ξ hξ ↦ ?_
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)).trans hξ.1

/-- The composition of the Littlewood–Paley blocks of two bump functions is the Fourier
multiplier by the product of the two pieces. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock (φ' : ContDiffBump (0 : E)) (j k : ℕ) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k =
      fourierMultiplierCLM F fun ξ ↦
        ((φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ : ℝ) : ℂ) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM, littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ'.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]
  congr 1
  funext ξ
  simp [mul_comm]

/-- **Disjoint pieces give orthogonal blocks.** If the piece `ψⱼ` of `φ` and the piece `ψ'ₖ` of
`φ'` have disjoint supports, then `Δⱼ Δ'ₖ = Δ'ₖ Δⱼ = 0`, where `Δ` and `Δ'` are the blocks built
from `φ` and `φ'`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero
    (φ' : ContDiffBump (0 : E)) {j k : ℕ}
    (h : ∀ ξ, φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
      littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 := by
  refine ⟨?_, ?_⟩
  · simp_rw [littlewoodPaleyBlock_compL_littlewoodPaleyBlock, h, Complex.ofReal_zero,
      fourierMultiplierCLM_const, zero_smul]
  · simp_rw [littlewoodPaleyBlock_compL_littlewoodPaleyBlock,
      mul_comm _ (φ.inhomogeneousLittlewoodPaley j _), h, Complex.ofReal_zero,
      fourierMultiplierCLM_const, zero_smul]

/-- **Almost orthogonality of the Littlewood–Paley blocks.** For two bump functions `φ` and `φ'`,
there is `L` such that `Δⱼ Δ'ₖ = Δ'ₖ Δⱼ = 0` whenever `j + L ≤ k`, where `Δ` and `Δ'` are the
blocks built from `φ` and `φ'`. For `φ' = φ` this is the almost orthogonality of the blocks of a
single partition. -/
theorem exists_littlewoodPaleyBlock_compL_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k →
      littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
        littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 :=
  let ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  ⟨L, fun j k hjk ↦
    littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ' (hL j k hjk)⟩

/-- **Almost orthogonality with width two.** If `φ.rOut ≤ 2 φ'.rIn`, then `Δⱼ Δ'ₖ = Δ'ₖ Δⱼ = 0`
whenever `j + 2 ≤ k`, where `Δ` and `Δ'` are the blocks built from `φ` and `φ'`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_le_two_mul
    (φ' : ContDiffBump (0 : E)) (h : φ.rOut ≤ 2 * φ'.rIn) {j k : ℕ} (hjk : j + 2 ≤ k) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
      littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 :=
  littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ'
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ' h hjk)

/-- **Almost orthogonality of a single partition with width two.** If `φ.rOut ≤ 2 φ.rIn`, as for a
bump function equal to `1` on the ball of radius `1` and supported in the ball of radius `2`, then
`Δⱼ Δₖ = 0` whenever `|j - k| ≥ 2`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le
    (hφ : φ.rOut ≤ 2 * φ.rIn) {j k : ℕ} (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ k = 0 :=
  (littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le hφ hjk)).1

variable (F) in
/-- The **enlarged Littlewood–Paley block** `Δ'ⱼ u = 𝓕⁻ (Ψⱼ • 𝓕 u)` of width `L`, the Fourier
multiplier by the enlarged cutoff `ContDiffBump.enlargedLittlewoodPaley L j`, i.e., the sum
`∑_{j + 1 - L ≤ m < j + L} Δₘ` (`enlargedLittlewoodPaleyBlock_eq_sum_Ico`). When pieces of `φ` at
index distance at least `L` have disjoint supports (for instance `L = φ.littlewoodPaleyOverlap φ`),
it fixes `Δⱼ` (`enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`) and is annihilated by
distant blocks (`littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`). -/
noncomputable def enlargedLittlewoodPaleyBlock (L j : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)

/-- Unfolding `TemperedDistribution.enlargedLittlewoodPaleyBlock`. -/
theorem enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM (L j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j =
      fourierMultiplierCLM F fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ) :=
  (rfl)

/-- Unfolding `TemperedDistribution.enlargedLittlewoodPaleyBlock` on a tempered distribution. -/
theorem enlargedLittlewoodPaleyBlock_apply (L j : ℕ) (u : 𝓢'(E, F)) :
    enlargedLittlewoodPaleyBlock F φ L j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)) u :=
  (rfl)

/-- The enlarged Littlewood–Paley block is the finite sum of the blocks of index in
`[j + 1 - L, j + L)`. -/
theorem enlargedLittlewoodPaleyBlock_eq_sum_Ico (L j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j =
      ∑ m ∈ Finset.Ico (j + 1 - L) (j + L), littlewoodPaleyBlock F φ m := by
  rw [enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  simp_rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F
    fun m _ ↦ φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m]
  congr 1
  funext ξ
  rw [φ.enlargedLittlewoodPaley_apply, Complex.ofReal_sum]

/-- **The enlarged block fixes the corresponding Littlewood–Paley block.** If pieces of `φ` whose
indices differ by at least `L` have disjoint supports (for instance `L = φ.littlewoodPaleyOverlap φ`
via `ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero`), then `Δ'ⱼ ∘ Δⱼ = Δⱼ`. -/
theorem enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j ∘L littlewoodPaleyBlock F φ j =
      littlewoodPaleyBlock F φ j := by
  rw [enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (φ.hasTemperateGrowth_ofReal_enlargedLittlewoodPaley L j)]
  congr 1
  funext ξ
  rw [Pi.mul_apply, ← Complex.ofReal_mul, mul_comm,
    φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]

/-- Applied form of `enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`:
`Δ'ⱼ (Δⱼ u) = Δⱼ u`. -/
theorem enlargedLittlewoodPaleyBlock_littlewoodPaleyBlock {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) (u : 𝓢'(E, F)) :
    enlargedLittlewoodPaleyBlock F φ L j (littlewoodPaleyBlock F φ j u) =
      littlewoodPaleyBlock F φ j u :=
  congr($(enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock (F := F) φ hL j) u)

/-- **The neighbouring blocks reproduce `Δⱼ`.** If `φ.rOut ≤ 2 φ.rIn`, then
`(Δ_{j-1} + Δⱼ + Δ_{j+1}) Δⱼ = Δⱼ`, the term `Δ_{j-1}` being absent for `j = 0`. -/
theorem sum_Icc_littlewoodPaleyBlock_compL_littlewoodPaleyBlock (hφ : φ.rOut ≤ 2 * φ.rIn)
    (j : ℕ) :
    ∑ k ∈ Finset.Icc (j - 1) (j + 1), littlewoodPaleyBlock F φ k ∘L littlewoodPaleyBlock F φ j =
      littlewoodPaleyBlock F φ j := by
  have hW : Finset.Icc (j - 1) (j + 1) = Finset.Ico (j + 1 - 2) (j + 2) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h := enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock (F := F) φ (L := 2)
    (fun _ _ ↦ φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ hφ) j
  rw [enlargedLittlewoodPaleyBlock_eq_sum_Ico, ← hW] at h
  refine Eq.trans ?_ h
  ext1 u
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]

/-- **Almost orthogonality of single and enlarged blocks.** If pieces of `φ` whose indices differ
by at least `L'` have disjoint supports (for instance `L' = φ.littlewoodPaleyOverlap φ`), then
`Δₖ ∘ Δ'ⱼ = 0` whenever `|k - j| ≥ L + L'`, where `Δ'ⱼ` has width `L`. -/
theorem littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero {L L' : ℕ}
    (hL' : ∀ j k : ℕ, j + L' ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    {j k : ℕ} (hjk : k + (L + L') ≤ j ∨ j + (L + L') ≤ k) :
    littlewoodPaleyBlock F φ k ∘L enlargedLittlewoodPaleyBlock F φ L j = 0 := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_enlargedLittlewoodPaley L j)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)]
  have hfn : ((fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)) *
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) = fun _ ↦ 0 := by
    funext ξ
    rw [Pi.mul_apply, ← Complex.ofReal_mul, φ.enlargedLittlewoodPaley_apply, Finset.sum_mul,
      Finset.sum_eq_zero fun m hm ↦ ?_, Complex.ofReal_zero]
    rw [Finset.mem_Ico] at hm
    rcases hjk with hjk | hjk
    · rw [mul_comm]
      exact hL' k m (by omega) ξ
    · exact hL' m k (by omega) ξ
  rw [hfn, fourierMultiplierCLM_const, zero_smul]

/-- Applied form of `littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`:
`Δₖ (Δ'ⱼ u) = 0` whenever `|k - j| ≥ L + L'`. -/
theorem littlewoodPaleyBlock_enlargedLittlewoodPaleyBlock_eq_zero {L L' : ℕ}
    (hL' : ∀ j k : ℕ, j + L' ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    {j k : ℕ} (hjk : k + (L + L') ≤ j ∨ j + (L + L') ≤ k) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ k (enlargedLittlewoodPaleyBlock F φ L j u) = 0 :=
  congr($(littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero (F := F) φ hL' hjk) u)

/-- **Low-pass truncations against single blocks.** There is `L`, depending only on `F` and `φ`,
such that the low-pass truncation `S_N = ∑_{j ≤ N} Δⱼ` fixes the block `Δₖ u` when `k + L ≤ N`, and
the block `Δₖ` annihilates `S_N u` when `N + L ≤ k`. -/
theorem exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock :
    ∃ L : ℕ, ∀ k N : ℕ,
      (k + L ≤ N → ∀ u : 𝓢'(E, F),
        ∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u) =
          littlewoodPaleyBlock F φ k u) ∧
      (N + L ≤ k → ∀ u : 𝓢'(E, F),
        littlewoodPaleyBlock F φ k (∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ j u) =
          0) := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun k N ↦ ⟨fun hkN u ↦ ?_, fun hNk u ↦ ?_⟩⟩
  · refine sum_littlewoodPaleyBlock_eq_self φ _ fun j hj ↦ ?_
    have hkj : k + L ≤ j := by
      have := Finset.mem_range.not.1 hj
      omega
    simpa using DFunLike.congr_fun (hL k j hkj).2 u
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j + L ≤ k := by
      have := Finset.mem_range.1 hj
      omega
    simpa using DFunLike.congr_fun (hL j k hjk).2 u

/-- **Window-sum formula for low-pass truncation remainders.** There is `L`, depending only on `F`
and `φ`, such that for every `k` and `N`, the block `Δₖ (u - ∑_{j < N} Δⱼ u)` is the finite window
sum of `Δₖ Δⱼ u` over `k - L ≤ j < k + L` with `N ≤ j`. -/
theorem exists_littlewoodPaleyBlock_sub_sum_range_eq :
    ∃ L : ℕ, ∀ (N k : ℕ) (u : 𝓢'(E, F)),
      littlewoodPaleyBlock F φ k (u - ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) =
        ∑ j ∈ Finset.Ico (k - L) (k + L),
          if N ≤ j then littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) else 0 := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun N k u ↦ ?_⟩
  have hvanish {j : ℕ} (hj : j ∉ Finset.Ico (k - L) (k + L)) :
      littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) = 0 := by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rcases hj with hj | hj
    · exact congr($((hL j k (by omega)).2) u)
    · exact congr($((hL k j (by omega)).1) u)
  have hfull : littlewoodPaleyBlock F φ k u =
      ∑ j ∈ Finset.Ico (k - L) (k + L),
        littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) := by
    refine tendsto_nhds_unique
      (((map_continuous (littlewoodPaleyBlock F φ k)).tendsto u).comp
        (tendsto_sum_littlewoodPaleyBlock φ u))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (k + L)] with M hM
    simp only [Function.comp_apply, map_sum]
    exact Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hM))
      fun j _ hj ↦ hvanish hj
  have hpart : littlewoodPaleyBlock F φ k (∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) =
      ∑ j ∈ Finset.Ico (k - L) (k + L),
        if j < N then littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) else 0 := by
    rw [map_sum, ← Finset.sum_filter]
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
      fun j hj hj' ↦ hvanish fun hIco ↦
        hj' (Finset.mem_filter.2 ⟨hIco, Finset.mem_range.1 hj⟩)).symm
  rw [map_sub, hfull, hpart, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_or_ge j N with hj | hj
  · simp [hj, not_le.2 hj]
  · simp [hj, not_lt.2 hj]

/-- The Littlewood–Paley blocks commute with every Fourier multiplier. -/
theorem littlewoodPaleyBlock_fourierMultiplierCLM_comm (g : E → ℂ) (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_comm]

/-- **The Littlewood–Paley blocks commute with translations**: `Δⱼ (T (· + a)) = (Δⱼ T) (· + a)`. -/
theorem littlewoodPaleyBlock_compCLM_addRight (j : ℕ) (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (littlewoodPaleyBlock F φ j T) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compCLM_addRight _ a hφ hψ T

/-- The Littlewood–Paley blocks commute with each other. -/
theorem littlewoodPaleyBlock_comm (j k : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u) =
      littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) := by
  simp only [littlewoodPaleyBlock_apply φ k]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ _ j u

/-- The Littlewood–Paley blocks commute with the Bessel potentials `J^s`. -/
theorem littlewoodPaleyBlock_besselPotential_comm (s : ℝ) (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (besselPotential E F s u) =
      besselPotential E F s (littlewoodPaleyBlock F φ j u) := by
  simp only [besselPotential]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ _ j u

/-- Littlewood–Paley blocks commute with post-composition by a continuous linear map on the fiber:
`Δⱼ` acts on test functions, whereas `L` acts on values. -/
theorem littlewoodPaleyBlock_postcomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (j : ℕ) (L : F →L[ℂ] G) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock G φ j (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u) =
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L (littlewoodPaleyBlock F φ j u) := by
  simp only [littlewoodPaleyBlock_apply, fourierMultiplierCLM_postcomp]

/-- On a Schwartz function, the Littlewood–Paley block is the Schwartz Fourier multiplier
by `ψⱼ`. -/
theorem littlewoodPaleyBlock_toTemperedDistributionCLM_eq [CompleteSpace F] (j : ℕ)
    (f : 𝓢(E, F)) :
    littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) =
      (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f :
        𝓢'(E, F)) := by
  rw [littlewoodPaleyBlock_apply]
  exact fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) f

/-- **A Schwartz function carried by one block.** If on the support of the Fourier transform of
a Schwartz function `f` the piece `ψⱼ` equals `1` and every other piece `ψₖ` vanishes, then
`Δⱼ f = f` and `Δₖ f = 0` for `k ≠ j`. -/
theorem littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite [CompleteSpace F] {j : ℕ}
    {f : 𝓢(E, F)}
    (hf : ∀ k ξ, 𝓕 f ξ ≠ 0 → φ.inhomogeneousLittlewoodPaley k ξ = if k = j then 1 else 0)
    (k : ℕ) :
    littlewoodPaleyBlock F φ k (f : 𝓢'(E, F)) = if k = j then (f : 𝓢'(E, F)) else 0 := by
  have h : SchwartzMap.smulLeftCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) (𝓕 f) =
      if k = j then 𝓕 f else 0 := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)]
    by_cases hξ : 𝓕 f ξ = 0
    · split_ifs <;> simp [hξ]
    · rw [hf k ξ hξ]
      split_ifs <;> simp
  rw [littlewoodPaleyBlock_toTemperedDistributionCLM_eq, SchwartzMap.fourierMultiplierCLM_apply, h]
  split_ifs
  · rw [FourierTransform.fourierInv_fourier_eq]
  · simp

/-- **The blocks of the Dirac mass are the Littlewood–Paley kernels.** The block `Δⱼ δ₀` is the
Schwartz function `𝓕⁻ ψⱼ`, since the Fourier transform of `δ₀` is `1`. -/
@[simp]
theorem littlewoodPaleyBlock_delta_zero (j : ℕ) :
    littlewoodPaleyBlock ℂ φ j (delta 0) =
      (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j) : 𝓢(E, ℂ)) := by
  rw [← fourierInv_toTemperedDistributionCLM_eq, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_apply, fourier_delta_zero]
  congr 1
  ext u
  simp [φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j, mul_comm]

/-- **The Littlewood–Paley blocks of a plane wave.** The block `Δⱼ` multiplies the plane wave
`𝓕⁻ δ_ξ` by the value `ψⱼ(ξ)` of the `j`-th piece of the partition. -/
@[simp]
theorem littlewoodPaleyBlock_fourierInv_delta (j : ℕ) (ξ : E) :
    littlewoodPaleyBlock ℂ φ j (𝓕⁻ (delta ξ)) =
      (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) • 𝓕⁻ (delta ξ) := by
  rw [littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierInv_delta
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]

/-- **A plane wave of low frequency is its own low-frequency block.** If `‖ξ‖ ≤ φ.rIn`, then the
plane wave `𝓕⁻ δ_ξ` is its block `Δ₀`, and all its other blocks vanish. -/
theorem littlewoodPaleyBlock_fourierInv_delta_of_norm_le {ξ : E} (h : ‖ξ‖ ≤ φ.rIn) (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = 0 then 𝓕⁻ (delta ξ) else 0 := by
  rw [littlewoodPaleyBlock_fourierInv_delta]
  rcases k with _ | k
  · rw [φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)]
    simp
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
      (h.trans (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)))]
    simp

section Lp

open MeasureTheory
open scoped ENNReal NNReal

/-- For every `1 ≤ p ≤ ∞`, the block `Δⱼ δ₀` is the `Lᵖ` function `𝓕⁻ ψⱼ`. -/
theorem littlewoodPaleyBlock_delta_zero_eq_toLp (j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    littlewoodPaleyBlock ℂ φ j (delta 0) =
      ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)).toLp p (volume : Measure E) :
        𝓢'(E, ℂ)) := by
  rw [Lp.toTemperedDistribution_toLp_eq, littlewoodPaleyBlock_delta_zero]

/-- **The Littlewood–Paley blocks of the constant `1`.** The constant function `1`, the tempered
distribution `volume.toTemperedDistribution`, is its own low-frequency block `Δ₀`, and its blocks
`Δⱼ`, `j ≥ 1`, vanish. -/
@[simp]
theorem littlewoodPaleyBlock_toTemperedDistribution_volume (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (volume : Measure E).toTemperedDistribution =
      if k = 0 then (volume : Measure E).toTemperedDistribution else 0 := by
  rw [← fourierInv_delta_zero]
  exact littlewoodPaleyBlock_fourierInv_delta_of_norm_le φ (by simpa using φ.rIn_pos.le) k

variable {φ} in
/-- If the `j`-th Littlewood–Paley block of `u` is the `Lᵖ` function `f`, then the `j`-th block of
`L ∘ u` is `L.compLp f`. -/
theorem littlewoodPaleyBlock_postcomp_eq_compLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace F] [CompleteSpace G] {j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : F →L[ℂ] G) {u : 𝓢'(E, F)} {f : Lp F p (volume : Measure E)}
    (hf : littlewoodPaleyBlock F φ j u = f) :
    littlewoodPaleyBlock G φ j (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u) =
      (L.compLp f : 𝓢'(E, G)) := by
  rw [littlewoodPaleyBlock_postcomp, hf]
  ext ψ
  rw [PointwiseConvergenceCLM.postcomp_apply_apply, Lp.toTemperedDistribution_compLp_apply]

/-- **The Littlewood–Paley blocks are bounded on `Lᵖ` uniformly in `j`.** There is `C`, depending
only on `F` and `φ`, such that for every `1 ≤ p ≤ ∞`, every `j` and every `f ∈ Lᵖ`, the block `Δⱼ f`
is a function in `Lᵖ` with `‖Δⱼ f‖_p ≤ C ‖f‖_p`. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  simpa only [littlewoodPaleyBlock_apply] using
    φ.isDyadicPartition_inhomogeneousLittlewoodPaley.exists_fourierMultiplierCLM_eq_and_norm_le
      (F := F)

open Distribution in
/-- **Decay of the blocks below the spectrum.** For `a > 0` and `M : ℕ` there is `C ≥ 0`, depending
only on `F`, `φ`, `a` and `M`, with the following property. Let `x ∈ Lʳ` have
`‖x‖ ≤ P`, and suppose that, for `0 < t ≤ 1 / 2`, up to an error of norm at most `t ^ M P`, the
spectrum of `x` avoids the ball of radius `2^j a t`. Then the blocks of `x` with `k < j` satisfy
`‖Δₖ x‖ ≤ C 2^{-M |k - j|} P`: take `t` comparable to `2^{k - j}`. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_lt [CompleteSpace F] {a : ℝ} (ha : 0 < a)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp F r (volume : Measure E), x = y + z ∧
        ‖y‖ ≤ t ^ M * P ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * (a * t)))) →
      ∀ k < j, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  have hrOut := φ.rOut_pos
  set B : ℝ := 2 * φ.rOut / a with hB
  have hB0 : 0 < B := by positivity
  set A := max C₀ 0
  refine ⟨A * (2 * B) ^ M, by positivity, fun {r} _ x j P hxP hsplit k hkj ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rw [abs_sub_comm, ← Real.pow_div_pow_pow_eq_rpow_of_le two_pos hkj.le]
  set e : ℝ := 2 ^ k / 2 ^ j with he
  -- Split at `t = B e`, unless this is large.
  rcases le_or_gt (B * e) (1 / 2) with ht | ht
  · obtain ⟨y, z, hxyz, hy, hz⟩ := hsplit (B * e) (by positivity) ht
    obtain ⟨w, hw, hwn⟩ := hC₀ k y
    have hz0 : littlewoodPaleyBlock F φ k (z : 𝓢'(E, F)) = 0 := by
      refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hz
        ((φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
          (Metric.closedBall_subset_ball ?_))
      have : 2 ^ j * (a * (B * e)) = 2 * (2 ^ k * φ.rOut) := by
        rw [hB, he]
        field_simp
      rw [this]
      linarith [show 0 < 2 ^ k * φ.rOut by positivity]
    refine ⟨w, by rw [hxyz, Lp.toTemperedDistribution_add, map_add, hz0, add_zero, hw],
      hwn.trans ?_⟩
    calc C₀ * ‖y‖ ≤ A * ((B * e) ^ M * P) :=
          mul_le_mul (le_max_left _ _) hy (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 * B * e) ^ M * P) := by gcongr; linarith
      _ = _ := by rw [mul_pow (2 * B)]; ring
  · obtain ⟨w, hw, hwn⟩ := hC₀ k x
    refine ⟨w, hw, hwn.trans ?_⟩
    calc C₀ * ‖x‖ ≤ A * (1 * P) :=
          mul_le_mul (le_max_left _ _) (by simpa using hxP) (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 * B * e) ^ M * P) := by gcongr; exact one_le_pow₀ (by linarith)
      _ = _ := by rw [mul_pow (2 * B)]; ring

open Distribution in
/-- **Decay of the blocks above the spectrum.** For `b : ℝ` and `M : ℕ` there is `C ≥ 0`, depending
only on `F`, `φ`, `b` and `M`, with the following property. If the spectrum of
`x ∈ Lʳ` lies in the closed ball of radius `2^j b` and `‖x‖ ≤ P`, then the blocks of `x` with
`j ≤ k` satisfy `‖Δₖ x‖ ≤ C 2^{-M |k - j|} P`, since only boundedly many of them are nonzero. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_ge [CompleteSpace F] (b : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → IsVanishingOn (𝓕 (x : 𝓢'(E, F)) : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * b))ᶜ →
      ∀ k ≥ j, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨L, hL⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  set A := max C₀ 0
  refine ⟨A * (2 ^ L) ^ M, by positivity, fun {r} _ x j P hxP hxb k hjk ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rw [← Real.pow_div_pow_pow_eq_rpow_of_le two_pos hjk]
  rcases le_or_gt (j + L) k with hk | hk
  · exact ⟨0, by rw [hL j k _ hxb hk, Lp.toTemperedDistribution_zero], by
      rw [norm_zero]; positivity⟩
  · obtain ⟨w, hw, hwn⟩ := hC₀ k x
    refine ⟨w, hw, hwn.trans ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ L * (2 ^ j / 2 ^ k) := by
      rw [← mul_div_assoc, one_le_div (by positivity), ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    calc C₀ * ‖x‖ ≤ A * (1 * P) :=
          mul_le_mul (le_max_left _ _) (by simpa using hxP) (norm_nonneg _) (le_max_right _ _)
      _ ≤ A * ((2 ^ L * (2 ^ j / 2 ^ k)) ^ M * P) := by gcongr; exact one_le_pow₀ h1
      _ = _ := by rw [mul_pow (2 ^ L)]; ring

open Distribution in
/-- **Decay of the blocks away from an almost annular spectrum.** Let `a > 0`, `b : ℝ` and `M : ℕ`.
Suppose that `x ∈ Lʳ` has `‖x‖ ≤ P` and spectrum in the closed ball of radius `2^j b`, and that, for
`0 < t ≤ 1 / 2`, this spectrum avoids the ball of radius `2^j a t` up to an error of norm at most
`t ^ M P`. Then `‖Δₖ x‖ ≤ C 2^{-M |k - j|} P` for every `k`, with `C` depending only on `F`, `φ`,
`a`, `b` and `M`. This combines `exists_littlewoodPaleyBlock_eq_and_norm_le_of_lt` and
`exists_littlewoodPaleyBlock_eq_and_norm_le_of_ge`. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_eq_add [CompleteSpace F] {a : ℝ}
    (ha : 0 < a) (b : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Lp F r (volume : Measure E)) (j : ℕ) (P : ℝ),
      ‖x‖ ≤ P → IsVanishingOn (𝓕 (x : 𝓢'(E, F)) : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * b))ᶜ →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y z : Lp F r (volume : Measure E), x = y + z ∧
        ‖y‖ ≤ t ^ M * P ∧
        IsVanishingOn (𝓕 (z : 𝓢'(E, F)) : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * (a * t)))) →
      ∀ k : ℕ, ∃ w : Lp F r (volume : Measure E), littlewoodPaleyBlock F φ k (x : 𝓢'(E, F)) = w ∧
        ‖w‖ ≤ C * 2 ^ (-(M * |(k : ℝ) - j|)) * P := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_lt (F := F) φ ha M
  obtain ⟨C₂, -, h₂⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le_of_ge (F := F) φ b M
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun x j P hxP hxb hsplit k ↦ ?_⟩
  have hP : 0 ≤ P := (norm_nonneg _).trans hxP
  rcases lt_or_ge k j with hkj | hjk
  · obtain ⟨w, hw, hwn⟩ := h₁ x j P hxP hsplit k hkj
    exact ⟨w, hw, hwn.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨w, hw, hwn⟩ := h₂ x j P hxP hxb k hjk
    exact ⟨w, hw, hwn.trans (by gcongr; exact le_max_right _ _)⟩

variable (F) in
/-- The `j`-th Littlewood–Paley block as a bounded operator on `Lᵖ`, for `1 ≤ p ≤ ∞`. -/
noncomputable def littlewoodPaleyBlockLp [CompleteSpace F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  let hC := (exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ).choose_spec
  let i : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap
  let B : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (littlewoodPaleyBlock F φ j).toLinearMap ∘ₗ i
  have hmem : ∀ u, B u ∈ LinearMap.range i :=
    fun u ↦ let ⟨g, hg, _⟩ := hC j u; ⟨g, hg.symm⟩
  let T₀ := LinearMap.codRestrictOfInjective B i Lp.toTemperedDistribution_injective hmem
  T₀.mkContinuous (exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ).choose fun u ↦ by
    obtain ⟨g, hg, hgn⟩ := hC j u
    have hT₀ : (T₀ u : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) :=
      LinearMap.codRestrictOfInjective_comp_apply B i Lp.toTemperedDistribution_injective hmem u
    have hug : T₀ u = g := Lp.toTemperedDistribution_injective (hT₀.trans hg)
    simpa only [hug] using hgn

/-- The tempered distribution of `littlewoodPaleyBlockLp F φ p j u` is
`littlewoodPaleyBlock F φ j (u : 𝓢'(E, F))`. -/
@[simp]
theorem toTemperedDistribution_littlewoodPaleyBlockLp [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) (u : Lp F p (volume : Measure E)) :
    (littlewoodPaleyBlockLp F φ p j u : 𝓢'(E, F)) =
      littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) := by
  dsimp only [littlewoodPaleyBlockLp]
  exact LinearMap.codRestrictOfInjective_comp_apply _
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap Lp.toTemperedDistribution_injective _ u

/-- **Littlewood–Paley blocks preserve the `Lᵖ` closure of Schwartz functions.** If `f ∈ Lᵖ` lies in
the `Lᵖ` closure of the Schwartz functions and its block `Δⱼ f` is represented by `v ∈ Lᵖ`, then
`v` also lies in the `Lᵖ` closure of the Schwartz functions. -/
theorem littlewoodPaleyBlock_mem_closure_range_schwartz_toLp [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp F p (volume : Measure E)}
    (hf : f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p)) {j : ℕ}
    {v : Lp F p (volume : Measure E)}
    (hv : littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = v) :
    v ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p) := by
  have hvT : v = littlewoodPaleyBlockLp F φ p j f :=
    Lp.toTemperedDistribution_injective
      (hv.symm.trans (toTemperedDistribution_littlewoodPaleyBlockLp φ j f).symm)
  rw [hvT]
  refine map_mem_closure (littlewoodPaleyBlockLp F φ p j).continuous hf fun _ ⟨g, hg⟩ ↦ ?_
  refine ⟨SchwartzMap.fourierMultiplierCLM F
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) g,
    Lp.toTemperedDistribution_injective ?_⟩
  dsimp only
  rw [← hg, toTemperedDistribution_littlewoodPaleyBlockLp, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq, littlewoodPaleyBlock_toTemperedDistributionCLM_eq]

/-- **The low-pass truncations are bounded on `Lᵖ` uniformly in the scale.** For every
`1 ≤ p ≤ ∞`, every `R ≠ 0` and every `f ∈ Lᵖ`, the truncation `𝓕⁻ (φ (R⁻¹ ·) • 𝓕 f)` is a
function in `Lᵖ` with norm at most `‖𝓕⁻ φ‖₁ ‖f‖_p`: its kernel is an `L¹`-normalised dilate of
`𝓕⁻ φ`. -/
theorem exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {R : ℝ} (hR : R ≠ 0) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      fourierMultiplierCLM F (fun ξ ↦ (φ (R⁻¹ • ξ) : ℂ)) (f : 𝓢'(E, F)) = g ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ := by
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (φ.lowPassSchwartz hR) f
  rw [φ.coe_lowPassSchwartz, TauCeti.integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ))
    (inv_ne_zero hR)] at hgf
  exact ⟨g, by rw [← hg, φ.coe_lowPassSchwartz], hgf⟩

/-- **A low-pass truncation is absorbed by a narrower multiplier.** If the symbol `g`, of temperate
growth, is supported in the ball of radius `R * φ.rIn`, `R > 0`, on which `φ (R⁻¹ ·)` equals `1`,
then truncating by `φ (R⁻¹ ·)` before applying the multiplier by `g` changes nothing. -/
theorem fourierMultiplierCLM_fourierMultiplierCLM_inv_smul_of_support_subset {R : ℝ} (hR : 0 < R)
    {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hsupp : Function.support g ⊆ Metric.closedBall 0 (R * φ.rIn)) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (fourierMultiplierCLM F (fun ξ ↦ (φ (R⁻¹ • ξ) : ℂ)) u) =
      fourierMultiplierCLM F g u := by
  rw [← φ.coe_lowPassSchwartz hR.ne', fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.lowPassSchwartz hR.ne').hasTemperateGrowth hg,
    mul_comm, φ.mul_lowPassSchwartz_of_support_subset hR hsupp]

/-- **The low-frequency truncations are bounded on `Lᵖ` uniformly in `N`.** For every
`1 ≤ p ≤ ∞`, every `N` and every `f ∈ Lᵖ`, the truncation `S_{N+1} f = ∑_{j ≤ N} Δⱼ f` is a
function in `Lᵖ` with `‖S_{N+1} f‖_p ≤ ‖𝓕⁻ φ‖₁ ‖f‖_p`. -/
theorem exists_littlewoodPaleyLowPass_succ_eq_and_norm_le [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (N : ℕ) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      littlewoodPaleyLowPass F φ (N + 1) (f : 𝓢'(E, F)) = g ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ := by
  rw [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM]
  exact exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ (by positivity) f

/-- If the blocks `Δₖ u` of an `Lᵖ` function `u` are the `Lᵖ` functions `zₖ`, then the truncation
`S_N u` is the `Lᵖ` function `∑_{k < N} zₖ`. -/
theorem littlewoodPaleyLowPass_eq_sum [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {z : ℕ → Lp F p (volume : Measure E)}
    (hz : ∀ k, littlewoodPaleyBlock F φ k (u : 𝓢'(E, F)) = z k) (N : ℕ) :
    littlewoodPaleyLowPass F φ N (u : 𝓢'(E, F)) =
      ((∑ k ∈ Finset.range N, z k : Lp F p volume) : 𝓢'(E, F)) := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply, Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hz k

open ContinuousLinearMap in
open scoped Convolution in
/-- **The blocks of an `Lᵖ` function are convolutions.** For `1 ≤ p, q ≤ ∞` and `h ∈ Lᵖ`, if the
block `Δⱼ h` is an `Lᵠ` function `v` (as it is for `q = p`, by
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le`), then `v` is almost
everywhere the convolution `𝓕⁻ ψⱼ ⋆ h` of `h` with the kernel of `Δⱼ`. -/
theorem ae_eq_convolution_of_littlewoodPaleyBlock_eq [CompleteSpace F] (j : ℕ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h : Lp F p (volume : Measure E)}
    {v : Lp F q (volume : Measure E)} (hv : littlewoodPaleyBlock F φ j (h : 𝓢'(E, F)) = v) :
    (v : E → F) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ⋆[lsmul ℂ ℂ] (h : E → F) := by
  rw [littlewoodPaleyBlock_apply, ← φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hv
  rw [← φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  exact ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hv

open ContinuousLinearMap in
open scoped Convolution in
/-- **The commutator of a Littlewood–Paley block with a Lipschitz function gains one
derivative.** There is `C`, depending only on `F` and `φ`, with the following property. Let
`1 ≤ p, q, r, s ≤ ∞`, let `f : E → ℂ` be `K`-Lipschitz, and let `g ∈ Lᵖ` be such that `f • g` is in
`Lᵠ`, represented by `fg`. If `u ∈ Lʳ` and `w ∈ Lˢ` are the functions `Δⱼ g` and `Δⱼ (f • g)`
(for instance with `r = p` and `s = q`, by
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le`), then the commutator satisfies

`‖Δⱼ (f • g) - f • Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p`.

Compared with the uniform bound `‖Δⱼ g‖_p ≤ C ‖g‖_p`, the commutator gains the factor `2^{-j}`,
one derivative at the frequency scale `2^j` of the block. The bound does not involve the size of
`f`, which may be unbounded, only its Lipschitz constant. -/
theorem exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le [CompleteSpace F] :
    ∃ C : ℝ≥0, ∀ {p q r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
      (j : ℕ) {f : E → ℂ} {K : ℝ≥0}, LipschitzWith K f →
      ∀ (g : Lp F p (volume : Measure E)) (fg : Lp F q (volume : Measure E))
        (u : Lp F r (volume : Measure E)) (w : Lp F s (volume : Measure E)),
        fg =ᵐ[volume] (fun x ↦ f x • g x) →
        littlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = u →
        littlewoodPaleyBlock F φ j (fg : 𝓢'(E, F)) = w →
        eLpNorm (fun x ↦ w x - f x • u x) p volume ≤
          C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_ofReal_integral_norm_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le
  refine ⟨C, fun {p q r s} _ _ _ _ j f K hf g fg u w hfg hu hw ↦ ?_⟩
  rw [littlewoodPaleyBlock_apply, ← φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hu hw
  refine (eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq hf hfg hu hw).trans ?_
  -- The first moment of the kernel of `Δⱼ` is at most `C 2^{-j}`.
  rw [φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  calc _ ≤ K * (C * (2 ^ j)⁻¹) * eLpNorm g p volume := by gcongr; exact hC j
    _ = C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by ring

/-- **Bernstein's inequality for the Littlewood–Paley blocks.** For `1 ≤ p ≤ r ≤ ∞` there is `C`,
depending only on `E`, `p`, `r` and `φ`, with the following property. If the block `Δⱼ u` of a
tempered distribution with values in any complex Banach space `F` is an `Lᵖ` function `f`, then it
is also an `Lʳ` function `g`, with

`‖g‖_r ≤ C 2^{j n (1/p - 1/r)} ‖f‖_p`,

where `n` is the dimension of `E` and `1/∞ = 0`. The Fourier transform of the block is carried by
the ball of radius `2^j φ.rOut`, so this is Bernstein's inequality at that radius. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_le {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (j : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ j u = f → ∃ g : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ j u = g ∧
          ‖g‖ ≤ C * 2 ^ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) * j) * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) hpr
  set a : ℝ := Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)
  refine ⟨C * φ.rOut ^ a, mul_nonneg hC (Real.rpow_nonneg φ.rOut_pos.le a),
    fun {F} _ _ _ j u f hf ↦ ?_⟩
  -- Bernstein's inequality without derivatives, at the radius `2^j φ.rOut` carrying `Δⱼ u`.
  obtain ⟨g, hg, hgf⟩ := hB (mul_pos (pow_pos two_pos j) φ.rOut_pos) f
    (hf ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
  refine ⟨g, hf.trans hg, hgf.trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) φ.rOut_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) a]
  ring

open scoped ContDiff in
/-- **Smooth representatives of the Littlewood–Paley blocks.** There are constants `C m`, depending
only on `E`, `m` and `φ`, with the following property. If the block `Δⱼ u` of a tempered
distribution with values in any complex Banach space `F` is an `L^∞` function `g`, then `g` agrees
almost everywhere with a smooth function `G` such that `‖D^m G‖_∞ ≤ C m 2^{jm} ‖g‖_∞` for every
order `m`. The Fourier transform of the block is carried by the ball of radius `2^j φ.rOut`, so
these are Bernstein's inequalities at that radius. -/
theorem exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq :
    ∃ C : ℕ → ℝ≥0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {j : ℕ} {u : 𝓢'(E, F)} {g : Lp F ∞ (volume : Measure E)},
      littlewoodPaleyBlock F φ j u = g → ∃ G : E → F, g =ᵐ[volume] G ∧ ContDiff ℝ ∞ G ∧
        ∀ m x, ‖iteratedFDeriv ℝ m G x‖ ≤ C m * ((2 : ℝ) ^ j) ^ m * ‖g‖ := by
  obtain ⟨C, hC, hB⟩ :=
    TauCeti.exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_isVanishingOn_fourier (E := E) ∞
  lift C to ℝ≥0 using hC
  refine ⟨fun m ↦ C ^ (m + 1) * φ.rOut.toNNReal ^ m, fun {F} _ _ _ {j u g} hg ↦ ?_⟩
  obtain ⟨G, hgG, hG, hGm⟩ := hB (mul_pos (pow_pos two_pos j) φ.rOut_pos) g
    (hg ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
  refine ⟨G, hgG, hG, fun m x ↦ (hGm m x).trans_eq ?_⟩
  rw [ENNReal.toReal_top, div_zero, add_zero, Real.rpow_natCast, mul_pow, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_pow, Real.coe_toNNReal _ φ.rOut_pos.le]
  ring

variable {φ} in
open BoundedContinuousFunction in
/-- **Summing smooth representatives of the blocks.** Let `u` be a tempered distribution whose
Littlewood–Paley blocks `Δⱼ u` are `L^∞` functions with `C^k` representatives `Gⱼ`, `k ≤ ∞`, and
suppose that for every finite `m ≤ k` the derivatives `D^m Gⱼ` are bounded by the terms of a
summable series. Then `u` is the tempered distribution of a bounded `C^k` function, whose
derivatives of finite order `m ≤ k` are the sums of those of the `Gⱼ`. -/
theorem exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum [CompleteSpace F] {k : ℕ∞}
    {u : 𝓢'(E, F)} {g : ℕ → Lp F ∞ (volume : Measure E)}
    (hu : ∀ j, littlewoodPaleyBlock F φ j u = g j) {G : ℕ → E → F}
    (hG : ∀ j, g j =ᵐ[volume] G j) (hGk : ∀ j, ContDiff ℝ k (G j))
    {v : ℕ → ℕ → ℝ} (hv : ∀ m : ℕ, m ≤ k → Summable (v m))
    (hGv : ∀ m : ℕ, m ≤ k → ∀ j x, ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j) :
    ∃ f : E →ᵇ F, (toLpTop volume ℂ f : 𝓢'(E, F)) = u ∧ ContDiff ℝ k f ∧
      ∀ m : ℕ, m ≤ k → iteratedFDeriv ℝ m f = fun x ↦ ∑' j, iteratedFDeriv ℝ m (G j) x := by
  have hGv' (m j : ℕ) (x : E) (hm : m ≤ k) : ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j := hGv m hm j x
  have hv0 : Summable (v 0) := hv 0 zero_le
  have h0 (j : ℕ) (x : E) : ‖G j x‖ ≤ v 0 j := by
    simpa only [norm_iteratedFDeriv_zero] using hGv 0 zero_le j x
  have hk : ContDiff ℝ k fun x ↦ ∑' j, G j x := contDiff_tsum hGk hv hGv'
  refine ⟨ofNormedAddCommGroup _ hk.continuous (∑' j, v 0 j) fun x ↦
    tsum_of_norm_bounded hv0.hasSum (h0 · x), ?_, hk, fun m hm ↦ iteratedFDeriv_tsum hGk hv hGv' hm⟩
  set f : E →ᵇ F := ofNormedAddCommGroup _ hk.continuous _ _
  -- The blocks are absolutely summable in `L^∞`, and their sum is the class of `f`.
  have hsum : Summable fun j ↦ ‖g j‖ := hv0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (h0 j 0)) <| by
      filter_upwards [hG j] with x hx
      exact hx ▸ h0 j x
  have hf : toLpTop volume ℂ f = ∑' j, g j := Lp.ext <| by
    filter_upwards [coeFn_toLpTop (𝕜 := ℂ) volume f,
      Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.2 hsum), ae_all_iff.2 hG] with x h₁ h₂ h₃
    rw [h₁, h₂, tsum_congr h₃, coe_ofNormedAddCommGroup]
  -- In `𝓢'` the blocks sum to `u`.
  have h := hsum.of_norm.hasSum.mapL (Lp.toTemperedDistributionCLM F volume ∞)
  simp only [Lp.toTemperedDistributionCLM_apply, ← hu] at h
  rw [hf]
  exact h.unique (hasSum_littlewoodPaleyBlock φ u)

/-- **`S_{j+1}` averages against the dilates of `𝓕⁻ φ`.** If `f ∈ Lᵖ` and the truncation
`S_{j+1} f` is the `Lᵖ` function `g`, then almost everywhere

`g x = ∫ 𝓕⁻ φ (s) • f (x - 2^{-j} s) ds`.

Since `∫ 𝓕⁻ φ = φ 0 = 1`, this exhibits `S_{j+1}` as an approximate identity. -/
theorem ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℕ) {f g : Lp F p (volume : Measure E)}
    (hg : littlewoodPaleyLowPass F φ (j + 1) (f : 𝓢'(E, F)) = g) :
    g =ᵐ[volume] fun x ↦ ∫ s, 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) s • f (x - ((2 : ℝ) ^ j)⁻¹ • s) := by
  rw [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM,
    ← φ.coe_lowPassSchwartz (pow_ne_zero j two_ne_zero)] at hg
  refine (ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hg).trans
    (Eventually.of_forall fun x ↦ ?_)
  -- The kernel is `2^{jn} 𝓕⁻ φ (2^j ·)`; substitute `t = 2^{-j} s` in the convolution integral.
  have h0 : 𝓕⁻ ⇑(φ.lowPassSchwartz one_ne_zero) = 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) := by
    simp [φ.coe_lowPassSchwartz]
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply,
    φ.fourierInv_lowPassSchwartz_apply (pow_pos two_pos j), h0, smul_assoc]
  have h := Measure.integral_comp_smul volume
    (fun t ↦ 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) (((2 : ℝ) ^ j) • t) • f (x - t)) ((2 : ℝ) ^ j)⁻¹
  simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero j (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul] at h
  rw [integral_smul, h, inv_pow, abs_of_pos (by positivity), inv_inv]

section L2

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The `Lᵖ` and the `L²` Littlewood–Paley blocks agree.** If `f ∈ Lᵖ` and `f' ∈ L²` are
almost everywhere equal, then the block `Δⱼ f` in `Lᵖ` is almost everywhere equal to the `L²`
Fourier multiplier with symbol `ψⱼ` applied to `f'`. The symbol enters as any element of `L^∞`
almost everywhere equal to `ψⱼ`. -/
theorem littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)}
    (hf : f =ᵐ[volume] f') :
    littlewoodPaleyBlockLp H φ p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' := by
  have hψ := φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume
  have hm' : m = hψ.toLp _ := Lp.ext (hm.trans hψ.coeFn_toLp.symm)
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
  rw [toTemperedDistribution_littlewoodPaleyBlockLp,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf, littlewoodPaleyBlock_apply,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f'
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hψ, ← hm']

/-- **The Littlewood–Paley blocks of an `L²` function are square summable.** There is `C ≥ 0`,
depending only on `H` and `φ`, such that the blocks `Δⱼ f` of every `f ∈ L²` are `L²` functions with
`∑ⱼ ‖Δⱼ f‖² ≤ C ‖f‖²`. -/
theorem exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp H 2 (volume : Measure E), ∃ g : ℕ → Lp H 2 (volume : Measure E),
      (∀ j, littlewoodPaleyBlock H φ j (f : 𝓢'(E, H)) = g j) ∧
        ∀ t : Finset ℕ, ∑ j ∈ t, ‖g j‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_sum_norm_fourierMultiplierCLM_sq_le (F := H) φ
  have hm := fun j ↦ φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j (volume : Measure E)
  refine ⟨C, hC0, fun f ↦ ⟨fun j ↦ Lp.fourierMultiplierCLM H ((hm j).toLp _) f, fun j ↦ ?_,
    hC _ (fun j ↦ (hm j).coeFn_toLp) f⟩⟩
  rw [littlewoodPaleyBlock_apply]
  exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq f
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (hm j)

/-- **Almost orthogonality of `L²` blocks.** Let `Δ` and `Δ'` be the Littlewood–Paley blocks built
from `φ` and `φ'`. There is `L`, depending only on `H`, `φ` and `φ'`, such that if the block `Δᵢ u`
of a tempered distribution `u` is an `L²` function `f` and the block `Δ'ₖ v` of a tempered
distribution `v` is an `L²` function `g`, then `⟪f, g⟫ = 0` whenever `i + L ≤ k`. -/
theorem exists_inner_eq_zero_of_littlewoodPaleyBlock_eq (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {u v : 𝓢'(E, H)} {i k : ℕ} {f g : Lp H 2 (volume : Measure E)},
      littlewoodPaleyBlock H φ i u = f → littlewoodPaleyBlock H φ' k v = g → i + L ≤ k →
        ⟪f, g⟫_ℂ = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  obtain ⟨L', hL'⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  refine ⟨L + L', fun {u v i k f g} hf hg hik ↦ ?_⟩
  -- The enlarged cutoff `Ψᵢ` is `1` on the support of `ψᵢ` and vanishes on the support of `ψ'ₖ`
  -- for `k ≥ i + L + L'`.
  have hΨ : ∀ ξ, φ.enlargedLittlewoodPaley L i ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 := by
    intro ξ
    rw [φ.enlargedLittlewoodPaley_apply, Finset.sum_mul]
    exact Finset.sum_eq_zero fun l hl ↦ hL' l k (by rw [Finset.mem_Ico] at hl; omega) ξ
  have hgrowth : (fun ξ ↦ (φ.enlargedLittlewoodPaley L i ξ : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport_enlargedLittlewoodPaley L i).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
        (Complex.ofRealCLM.contDiff.comp (φ.contDiff_enlargedLittlewoodPaley L i))
  have hM : MemLp (fun ξ ↦ (φ.enlargedLittlewoodPaley L i ξ : ℂ)) ∞ (volume : Measure E) :=
    ((φ.contDiff_enlargedLittlewoodPaley L i (n := 0)).continuous.memLp_top_of_hasCompactSupport
      (φ.hasCompactSupport_enlargedLittlewoodPaley L i) volume).ofReal
  set T : Lp H 2 (volume : Measure E) →L[ℂ] Lp H 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM H (hM.toLp _)
  -- `Ψᵢ` is real, so `T` is self-adjoint.
  have hTs : IsSelfAdjoint T :=
    Lp.isSelfAdjoint_fourierMultiplierCLM (Lp.star_eq_self_of_ae_eq_ofReal hM.coeFn_toLp)
  -- `T` applied to the `L²` block `Δ''ₖ w = h` is the multiplier by `ψ''ₖ Ψᵢ` applied to `w`.
  have hT : ∀ (φ'' : ContDiffBump (0 : E)) (k : ℕ) (w : 𝓢'(E, H)) (h : Lp H 2 (volume : Measure E)),
      littlewoodPaleyBlock H φ'' k w = h → (T h : 𝓢'(E, H)) = fourierMultiplierCLM H (fun ξ ↦
        ((φ''.inhomogeneousLittlewoodPaley k ξ * φ.enlargedLittlewoodPaley L i ξ : ℝ) : ℂ)) w := by
    intro φ'' k w h hh
    rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ hgrowth hM, ← hh,
      littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ''.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) hgrowth]
    congr 2
    funext ξ
    simp
  have hTf : T f = f := Lp.toTemperedDistribution_injective <| by
    simp only [hT φ i u f hf, ← hf, littlewoodPaleyBlock_apply]
    congr 2
    funext ξ
    rw [mul_comm, φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]
  have hTg : T g = 0 := Lp.toTemperedDistribution_injective <| by
    simp only [hT φ' k v g hg, mul_comm _ (φ.enlargedLittlewoodPaley L i _), hΨ,
      Complex.ofReal_zero, Lp.toTemperedDistribution_zero]
    simp [fourierMultiplierCLM_const]
  rw [← hTf, ← hTs.adjoint_eq, ContinuousLinearMap.adjoint_inner_left, hTg, inner_zero_right]

/-- **A tempered distribution with square-summable `L²` blocks is an `L²` function.** There is
`C`, depending only on `H` and `φ`, such that if every block `Δⱼ v` of `v ∈ 𝓢'` is an `L²` function
`gⱼ` with `∑ⱼ ‖gⱼ‖² < ∞`, then `v = ∑ⱼ gⱼ` is an `L²` function `f` with `‖f‖² ≤ C ∑ⱼ ‖gⱼ‖²`. -/
theorem exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : 𝓢'(E, H)) (g : ℕ → Lp H 2 (volume : Measure E)),
      (∀ j, littlewoodPaleyBlock H φ j v = g j) → Summable (fun j ↦ ‖g j‖ ^ 2) →
        ∃ f : Lp H 2 (volume : Measure E), v = f ∧ ‖f‖ ^ 2 ≤ C * ∑' j, ‖g j‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_inner_eq_zero_of_littlewoodPaleyBlock_eq (H := H) φ φ
  refine ⟨L, by positivity, fun v g hg hsq ↦ ?_⟩
  have hv : ∀ i j, i + L ≤ j → ⟪g i, g j⟫_ℂ = 0 := fun i j ↦ hL (hg i) (hg j)
  refine ⟨∑' j, g j, ?_, TauCeti.norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero_nat hv hsq⟩
  -- In `𝓢'`, the partial sums `∑_{j < N} gⱼ` tend both to `v` and to `∑' j, gⱼ`.
  have h1 := tendsto_sum_littlewoodPaleyBlock φ v
  simp_rw [hg] at h1
  refine tendsto_nhds_unique h1 ?_
  have h2 := ((Lp.toTemperedDistributionCLM H (volume : Measure E) 2).continuous.tendsto _).comp
    (TauCeti.summable_of_inner_eq_zero_nat hv hsq).hasSum.tendsto_sum_nat
  simpa [Function.comp_def, map_sum] using h2

end L2

end Lp

end TemperedDistribution

namespace SchwartzMap

open MeasureTheory
open scoped ENNReal

variable (F) in
/-- The **Littlewood–Paley block** `Δⱼ f = 𝓕⁻ (ψⱼ • 𝓕 f)` of a Schwartz function, the Fourier
multiplier by the `j`-th piece `ψⱼ` of the inhomogeneous Littlewood–Paley partition built from `φ`.
On tempered distributions it is `TemperedDistribution.littlewoodPaleyBlock`
(`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyBlock`). -/
noncomputable def littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)

variable (F) in
/-- The **low-frequency truncation** `Sⱼ = ∑_{k < j} Δₖ` of Schwartz functions, the sum of the
Littlewood–Paley blocks of index below `j`. On tempered distributions it is
`TemperedDistribution.littlewoodPaleyLowPass`
(`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass`). -/
noncomputable def littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k

variable (φ : ContDiffBump (0 : E))

/-- Unfolding `SchwartzMap.littlewoodPaleyBlock`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
  (rfl)

/-- Unfolding `SchwartzMap.littlewoodPaleyLowPass`. -/
theorem littlewoodPaleyLowPass_def (j : ℕ) :
    littlewoodPaleyLowPass F φ j = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k :=
  (rfl)

/-- `Sⱼ u` is the sum `∑_{k < j} Δₖ u` of the Littlewood–Paley blocks of `u`. -/
theorem littlewoodPaleyLowPass_apply (j : ℕ) (u : 𝓢(E, F)) :
    littlewoodPaleyLowPass F φ j u = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k u := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply]

/-- `S₀ = 0`: the empty sum of blocks. -/
@[simp]
theorem littlewoodPaleyLowPass_zero : littlewoodPaleyLowPass F φ 0 = 0 := by
  simp [littlewoodPaleyLowPass_def]

/-- `S_{j+1} = Sⱼ + Δⱼ`. -/
theorem littlewoodPaleyLowPass_succ (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      littlewoodPaleyLowPass F φ j + littlewoodPaleyBlock F φ j := by
  simp only [littlewoodPaleyLowPass_def, Finset.sum_range_succ]

variable [CompleteSpace F]

/-- The tempered distribution of the block `Δⱼ u` of a Schwartz function is the block of the
tempered distribution of `u`. -/
@[simp]
theorem toTemperedDistributionCLM_littlewoodPaleyBlock (j : ℕ) (u : 𝓢(E, F)) :
    (littlewoodPaleyBlock F φ j u : 𝓢'(E, F)) =
      TemperedDistribution.littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) :=
  (TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq φ j u).symm

/-- The tempered distribution of the truncation `Sⱼ u` of a Schwartz function is the truncation of
the tempered distribution of `u`. -/
@[simp]
theorem toTemperedDistributionCLM_littlewoodPaleyLowPass (j : ℕ) (u : 𝓢(E, F)) :
    (littlewoodPaleyLowPass F φ j u : 𝓢'(E, F)) =
      TemperedDistribution.littlewoodPaleyLowPass F φ j (u : 𝓢'(E, F)) := by
  simp [littlewoodPaleyLowPass_apply, TemperedDistribution.littlewoodPaleyLowPass_apply]

open Distribution in
/-- **The spectrum of a block.** The Fourier transform of `Δⱼ u` vanishes outside the closed ball
of radius `2^j φ.rOut`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock (j : ℕ) (u : 𝓢(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ j u : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [toTemperedDistributionCLM_littlewoodPaleyBlock]
  exact TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock φ j _

open Distribution in
/-- **The spectrum of a truncation.** If `j ≤ n + 1`, the Fourier transform of `Sⱼ u` vanishes
outside the closed ball of radius `2^n φ.rOut`. -/
theorem isVanishingOn_fourier_littlewoodPaleyLowPass {j n : ℕ} (hjn : j ≤ n + 1) (u : 𝓢(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyLowPass F φ j u : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ n * φ.rOut))ᶜ := by
  rw [toTemperedDistributionCLM_littlewoodPaleyLowPass,
    TemperedDistribution.littlewoodPaleyLowPass_apply]
  exact TemperedDistribution.isVanishingOn_fourier_sum_littlewoodPaleyBlock φ
    (fun k hk ↦ by have := Finset.mem_range.1 hk; omega) _

/-- **The truncations are bounded on `Lᵖ` uniformly in `j`.** For `1 ≤ p ≤ ∞`,
`‖Sⱼ u‖_p ≤ ‖𝓕⁻ φ‖₁ ‖u‖_p`. -/
theorem eLpNorm_littlewoodPaleyLowPass_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢(E, F)) :
    eLpNorm (littlewoodPaleyLowPass F φ j u) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm u p volume := by
  rcases j with _ | N
  · simp
  obtain ⟨g, hg, hgn⟩ :=
    TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_and_norm_le φ N (u.toLp p volume)
  rw [Lp.toTemperedDistribution_toLp_eq, ← toTemperedDistributionCLM_littlewoodPaleyLowPass,
    ← Lp.toTemperedDistribution_toLp_eq (p := p) (μ := volume)] at hg
  rw [← Lp.toTemperedDistribution_injective hg, norm_toLp, norm_toLp] at hgn
  rw [← ENNReal.ofReal_toReal (eLpNorm_lt_top _ p volume).ne,
    ← ENNReal.ofReal_toReal (eLpNorm_lt_top u p volume).ne,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hgn

end SchwartzMap
