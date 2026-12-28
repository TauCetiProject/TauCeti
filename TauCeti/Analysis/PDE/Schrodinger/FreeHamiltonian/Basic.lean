/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Fourier.Laplacian.Symbol
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.PhaseGroup
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
public import TauCeti.Analysis.Normed.Operator.LinearPMap.EssentialSpectrum
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.PDE.HeatKernel.Core
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power
import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# The free Hamiltonian `-Δ / (2m)` on `L²`

Let `E` be a finite-dimensional real inner product space and `F` a complex Hilbert space. The free
Hamiltonian of mass `m` is the unbounded operator `H₀ = -Δ / (2m)` on `L²(E; F)`. It is defined
here as the conjugate of multiplication by `4π² ‖ξ‖² / (2m)`, on its maximal domain, by the unitary
Fourier transform of `L²`. For `m ≠ 0` this file identifies the operator with `-1/(2m)` times the
Laplacian in the sense of distributions, and its domain with the Sobolev space `H²(E; F)`. It
proves that the operator is self-adjoint, that it is nonnegative for `m ≥ 0`, that test functions
and Schwartz functions are cores, and that for `m > 0` its spectrum and its essential spectrum
are `[0, ∞)`. It is also the Stone generator of the unitary group `exp(itH₀)`, whose reversal in
time is the free Schrödinger evolution.

## Main definitions

* `TauCeti.freeHamiltonian`: the operator `-Δ / (2m)` as a partial linear map on `L²(E; F)`.

## Main results

* `TauCeti.conj_freeHamiltonian`: the Fourier transform intertwines `H₀` with multiplication by
  `4π² ‖ξ‖² / (2m)`.
* `TauCeti.mem_graph_freeHamiltonian_iff_laplacian`: `H₀ u = v` exactly when `Δu = -2m v` as
  tempered distributions.
* `TauCeti.mem_graph_freeHamiltonian_iff_weakLaplacianLp`: the same against test functions, so that
  `-2m H₀` is the `L²` Laplacian `TauCeti.weakLaplacianLp`, the generator of the heat semigroup.
* `TauCeti.mem_domain_freeHamiltonian_iff_memSobolev`: for `m ≠ 0`, the domain is `H²(E; F)`.
* `TauCeti.freeHamiltonian_eq_smul`: for nonzero masses, the free Hamiltonian of mass `m'` is
  `m / m'` times that of mass `m`.
* `TauCeti.isRelativelyBounded_freeHamiltonian`: the free Hamiltonian of mass `m'` is bounded
  relative to that of mass `m ≠ 0`, with constants `0` and `|m / m'|`.
* `TauCeti.isSelfAdjoint_freeHamiltonian`: `H₀` is self-adjoint.
* `TauCeti.freeHamiltonian_eq_stoneGenerator`: `H₀` is the Stone generator of the unitary group
  `TauCeti.phaseGroup` with phase `ξ ↦ 4π² ‖ξ‖² / (2m)`, that is, `-laplacianSymbol / (2m)`.
* `TauCeti.re_inner_freeHamiltonian_self`: `re ⟪H₀ u, u⟫ = ∫ 4π² ‖ξ‖² / (2m) ‖𝓕 u ξ‖² dξ`.
* `TauCeti.hasCore_freeHamiltonian_testFunction` and `TauCeti.hasCore_freeHamiltonian_schwartzMap`:
  the test functions, and the Schwartz functions, form a core.
* `TauCeti.spectrum_freeHamiltonian`: for `m > 0`, `E ≠ 0` and `F ≠ 0`, the spectrum is `[0, ∞)`.
  For `E = 0` the operator is zero (`TauCeti.freeHamiltonian_of_subsingleton`), so the hypothesis
  on `E` cannot be dropped.
* `TauCeti.essentialSpectrum_freeHamiltonian`: under the same hypotheses the essential spectrum is
  also `[0, ∞)`, since that set has no isolated points; so the discrete spectrum is empty
  (`TauCeti.discreteSpectrum_freeHamiltonian`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Section 7.2.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Set TemperedDistribution Topology
  TopologicalSpace
open scoped Distributions ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : ℝ}

variable (F) in
/-- **The free Hamiltonian** `H₀ = -Δ / (2m)` on `L²(E; F)`: the conjugate by the inverse Fourier
transform of the maximal operator of multiplication by `4π² ‖ξ‖² / (2m)`. For `m ≠ 0` its domain is
`H²(E; F)` (`TauCeti.mem_domain_freeHamiltonian_iff_memSobolev`). For `m = 0` the multiplier is `0`
by the convention for division, and the definition gives the zero operator
(`TauCeti.freeHamiltonian_zero`). -/
def freeHamiltonian (m : ℝ) :
    Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E) :=
  (Lp.maximalMultiplication 2 (volume : Measure E)
    fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)).conj
      (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.toLinearEquiv

theorem freeHamiltonian_def (m : ℝ) :
    freeHamiltonian F m = (Lp.maximalMultiplication 2 (volume : Measure E)
      fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)).conj
        (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.toLinearEquiv :=
  (rfl)

/-- On a zero-dimensional space the free Hamiltonian is the everywhere-defined zero operator. -/
theorem freeHamiltonian_of_subsingleton [Subsingleton E] (m : ℝ) :
    freeHamiltonian (E := E) F m = 0 := by
  have h : (fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)) = 0 := by
    ext ξ
    simp [Subsingleton.elim ξ 0]
  rw [freeHamiltonian_def, h, Lp.maximalMultiplication_zero, LinearPMap.zero_conj]

/-- At mass `0` the multiplier `4π² ‖ξ‖² / (2m)` is `0` by the convention for division, and the
free Hamiltonian is the everywhere-defined zero operator. -/
@[simp]
theorem freeHamiltonian_zero : freeHamiltonian (E := E) F 0 = 0 := by
  have h : (fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * 0) : ℝ) : ℂ)) = 0 := by
    ext ξ
    simp
  rw [freeHamiltonian_def, h, Lp.maximalMultiplication_zero, LinearPMap.zero_conj]

/-- **The Fourier transform diagonalises the free Hamiltonian**: `𝓕 H₀ 𝓕⁻¹` is multiplication by
`4π² ‖ξ‖² / (2m)` on its maximal domain. -/
theorem conj_freeHamiltonian (m : ℝ) :
    (freeHamiltonian F m).conj (Lp.fourierTransformₗᵢ E F).toContinuousLinearEquiv.toLinearEquiv =
      Lp.maximalMultiplication 2 (volume : Measure E)
        fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) :=
  LinearPMap.conj_symm_conj _
    (Lp.fourierTransformₗᵢ E F).toContinuousLinearEquiv.toLinearEquiv

/-- On the Fourier side, `H₀ u = v` says that `𝓕 v = 4π² ‖ξ‖² / (2m) 𝓕 u` almost everywhere. -/
theorem mem_graph_freeHamiltonian_iff {u v : Lp F 2 (volume : Measure E)} :
    (u, v) ∈ (freeHamiltonian F m).graph ↔
      (𝓕 v : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
        ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) •
          (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  rw [freeHamiltonian_def, LinearPMap.mem_graph_conj_iff,
    Lp.mem_graph_maximalMultiplication_iff]
  simp only [LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Lp.fourierTransformₗᵢ_apply]

/-- The domain of the free Hamiltonian consists of the `u` for which `4π² ‖ξ‖² / (2m) 𝓕 u` is
square integrable. -/
theorem mem_domain_freeHamiltonian_iff {u : Lp F 2 (volume : Measure E)} :
    u ∈ (freeHamiltonian F m).domain ↔
      MemLp (fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) •
        (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  rw [freeHamiltonian_def, LinearPMap.mem_conj_domain_iff, Lp.mem_domain_maximalMultiplication]
  simp only [LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Lp.fourierTransformₗᵢ_apply]

/-- The Fourier transform of `H₀ u` is `4π² ‖ξ‖² / (2m) 𝓕 u`. -/
theorem coeFn_fourier_freeHamiltonian (u : (freeHamiltonian (E := E) F m).domain) :
    (𝓕 (freeHamiltonian F m u) : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) •
        (𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ :=
  mem_graph_freeHamiltonian_iff.1 ((freeHamiltonian F m).mem_graph u)

/-! ### The free Hamiltonian is a multiple of the distributional Laplacian -/

/-- **`H₀ u = v` means `Δu = -2m v`** in the sense of tempered distributions. -/
theorem mem_graph_freeHamiltonian_iff_laplacian (hm : m ≠ 0) {u v : Lp F 2 (volume : Measure E)} :
    (u, v) ∈ (freeHamiltonian F m).graph ↔
      Δ (u : 𝓢'(E, F)) = ((-(2 * m : ℂ) • v : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  rw [mem_graph_freeHamiltonian_iff, Lp.laplacian_toTemperedDistribution_eq_iff,
    FourierTransform.fourier_smul]
  refine eventually_congr ?_
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  filter_upwards [Lp.coeFn_smul (-(2 * m : ℂ)) (𝓕 v : Lp F 2 (volume : Measure E))] with ξ hξ
  rw [hξ, Pi.smul_apply, laplacianSymbol_apply,
    ← smul_right_injective F (neg_ne_zero.2 (mul_ne_zero two_ne_zero hm')) |>.eq_iff, smul_smul]
  congr! 2
  push_cast
  field_simp

/-- The action of `H₀` on its domain, as a tempered distribution: `Δu = -2m H₀ u`. -/
theorem laplacian_toTemperedDistribution_eq_freeHamiltonian (hm : m ≠ 0)
    (u : (freeHamiltonian (E := E) F m).domain) :
    Δ ((u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      ((-(2 * m : ℂ) • freeHamiltonian F m u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
  (mem_graph_freeHamiltonian_iff_laplacian hm).1 ((freeHamiltonian F m).mem_graph u)

/-- The domain of the free Hamiltonian consists of the `u ∈ L²` whose distributional Laplacian is
in `L²`. -/
theorem mem_domain_freeHamiltonian_iff_exists_laplacian_eq (hm : m ≠ 0)
    {u : Lp F 2 (volume : Measure E)} :
    u ∈ (freeHamiltonian F m).domain ↔
      ∃ h : Lp F 2 (volume : Measure E), Δ (u : 𝓢'(E, F)) = (h : 𝓢'(E, F)) := by
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  refine ⟨fun hu ↦ ⟨_, laplacian_toTemperedDistribution_eq_freeHamiltonian hm ⟨u, hu⟩⟩,
    fun ⟨h, hh⟩ ↦ LinearPMap.mem_domain_of_mem_graph (y := (-(2 * m : ℂ))⁻¹ • h) ?_⟩
  rwa [mem_graph_freeHamiltonian_iff_laplacian hm, smul_inv_smul₀ hm']

/-- **The domain of the free Hamiltonian is the Sobolev space `H²`.** -/
theorem mem_domain_freeHamiltonian_iff_memSobolev (hm : m ≠ 0)
    {u : Lp F 2 (volume : Measure E)} :
    u ∈ (freeHamiltonian F m).domain ↔ MemSobolev 2 2 (u : 𝓢'(E, F)) := by
  rw [mem_domain_freeHamiltonian_iff_exists_laplacian_eq hm, ← zero_add (2 : ℝ),
    memSobolev_add_two_iff_neg_laplacian_add_smul one_pos, one_smul, memSobolev_zero_iff]
  simp only [← Lp.toTemperedDistributionCLM_apply]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨u - h, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨u - g, ?_⟩⟩
  · rw [map_sub, hh]
    abel
  · rw [map_sub, ← hg]
    abel

/-- **The domain is the same for all nonzero masses.** -/
theorem domain_freeHamiltonian_eq (hm : m ≠ 0) {m' : ℝ} (hm' : m' ≠ 0) :
    (freeHamiltonian (E := E) F m).domain = (freeHamiltonian F m').domain :=
  SetLike.ext fun _ ↦ (mem_domain_freeHamiltonian_iff_memSobolev hm).trans
    (mem_domain_freeHamiltonian_iff_memSobolev hm').symm

/-- **Changing the mass rescales the free Hamiltonian**: on the domain at mass `m ≠ 0`, the operator
of mass `m'` is `m / m'` times that of mass `m`. For `m' = 0` both `m / m'` and the operator of mass
`m'` are zero. -/
theorem smul_freeHamiltonian_mem_graph_freeHamiltonian (hm : m ≠ 0) (m' : ℝ)
    (u : (freeHamiltonian (E := E) F m).domain) :
    ((u : Lp F 2 (volume : Measure E)), ((m / m' : ℝ) : ℂ) • freeHamiltonian F m u) ∈
      (freeHamiltonian F m').graph := by
  rw [mem_graph_freeHamiltonian_iff, FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_smul ((m / m' : ℝ) : ℂ)
    (𝓕 (freeHamiltonian F m u) : Lp F 2 (volume : Measure E)),
    coeFn_fourier_freeHamiltonian u] with ξ h₁ h₂
  have hs : m / m' * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m)) =
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m') := by
    rcases eq_or_ne m' 0 with rfl | hm'
    · simp
    · field_simp
  rw [h₁, Pi.smul_apply, h₂, smul_smul, ← Complex.ofReal_mul, hs]

/-- **The free Hamiltonians of two nonzero masses are proportional**: `H₀` at mass `m'` is `m / m'`
times `H₀` at mass `m`, with the same domain. -/
theorem freeHamiltonian_eq_smul (hm : m ≠ 0) {m' : ℝ} (hm' : m' ≠ 0) :
    freeHamiltonian (E := E) F m' = ((m / m' : ℝ) : ℂ) • freeHamiltonian F m :=
  LinearPMap.ext (domain_freeHamiltonian_eq hm' hm) fun u hu hu' ↦
    (freeHamiltonian F m').mem_graph_snd_inj ((freeHamiltonian F m').mem_graph ⟨u, hu⟩)
      (smul_freeHamiltonian_mem_graph_freeHamiltonian hm m' ⟨u, hu'⟩) rfl

/-- The free Hamiltonian of mass `m'` is bounded relative to that of mass `m ≠ 0`, with constants
`0` and `|m / m'|`. -/
theorem isRelativelyBounded_freeHamiltonian (hm : m ≠ 0) (m' : ℝ) :
    (freeHamiltonian (E := E) F m').IsRelativelyBounded (freeHamiltonian F m) 0 |m / m'| := by
  refine ⟨fun u hu ↦ LinearPMap.mem_domain_of_mem_graph
    (smul_freeHamiltonian_mem_graph_freeHamiltonian hm m' ⟨u, hu⟩), fun u ↦ ?_⟩
  rw [(freeHamiltonian F m').mem_graph_snd_inj ((freeHamiltonian F m').mem_graph _)
    (smul_freeHamiltonian_mem_graph_freeHamiltonian hm m' u) rfl,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, zero_mul, zero_add]

/-- A Schwartz function and its Laplacian, divided by `-2m`, form a pair on the graph. For `m = 0`
both the operator and `(-2m)⁻¹` are zero. -/
theorem toLp_mem_graph_freeHamiltonian (f : 𝓢(E, F)) :
    (f.toLp 2 volume, (-(2 * m : ℂ))⁻¹ • (Δ f).toLp 2 volume) ∈
      (freeHamiltonian (E := E) F m).graph := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  rw [mem_graph_freeHamiltonian_iff_laplacian hm, smul_inv_smul₀ hm',
    Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

/-- **The action on Schwartz functions**: `H₀ f = -Δf / (2m)`. -/
theorem freeHamiltonian_toLp (f : 𝓢(E, F))
    (hf : f.toLp 2 volume ∈ (freeHamiltonian (E := E) F m).domain) :
    freeHamiltonian F m ⟨f.toLp 2 volume, hf⟩ = (-(2 * m : ℂ))⁻¹ • (Δ f).toLp 2 volume :=
  (freeHamiltonian F m).mem_graph_snd_inj ((freeHamiltonian F m).mem_graph ⟨_, hf⟩)
    (toLp_mem_graph_freeHamiltonian f) rfl

/-! ### Self-adjointness and positivity -/

/-- **The free Hamiltonian is self-adjoint.** -/
theorem isSelfAdjoint_freeHamiltonian (m : ℝ) : IsSelfAdjoint (freeHamiltonian (E := E) F m) := by
  rw [freeHamiltonian_def]
  refine (Lp.isSelfAdjoint_maximalMultiplication ?_ ?_).conj (Lp.fourierTransformₗᵢ E F).symm
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun ξ ↦ Complex.conj_ofReal _

open Semigroups.StronglyContinuousGroup in
/-- **`H₀` is the Stone generator of the unitary group `exp(itH₀)`**, the time reversal of the
free Schrödinger evolution: `H₀` is the self-adjoint generator of the unitary group with phase
`ξ ↦ -laplacianSymbol ξ / (2m) = 4π² ‖ξ‖² / (2m)`, constructed in `TauCeti.phaseGroup`. -/
theorem freeHamiltonian_eq_stoneGenerator (m : ℝ) :
    freeHamiltonian (E := E) F m =
      (phaseGroup E F ((2 * m)⁻¹ • -laplacianSymbol)).stoneGenerator (isUnitary_phaseGroup _) := by
  have hω (ξ : E) : ((((2 * m)⁻¹ • -laplacianSymbol : C(E, ℝ)) ξ : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) := by
    simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply,
      laplacianSymbol_apply, smul_eq_mul, neg_neg, inv_mul_eq_div]
  refine LinearPMap.ext (SetLike.ext fun u ↦ ?_) fun u hu hu' ↦ ?_
  · refine mem_domain_freeHamiltonian_iff.trans ?_
    simp only [← hω]
    rw [← mem_domain_phaseGroup_iff, ← mem_complexGenerator_domain_phaseGroup_iff]
    -- The `rw` lemmas for the Stone generator are stated for the real structure of `L²` obtained
    -- from its complex one, so their domains are compared through `congrArg` instead.
    exact Iff.of_eq (congrArg (u ∈ ·)
      ((complexGenerator_domain _ _).trans (stoneGenerator_domain _ _).symm))
  · -- On the Fourier side `i H₀ u` is `i ω 𝓕 u`, so it is the complex generator applied to `u`.
    have h : 𝓕 (Complex.I • freeHamiltonian F m ⟨u, hu⟩) =ᵐ[volume] fun ξ ↦
        (Complex.I * ((2 * m)⁻¹ • -laplacianSymbol : C(E, ℝ)) ξ) • 𝓕 u ξ := by
      rw [FourierTransform.fourier_smul]
      filter_upwards [Lp.coeFn_smul Complex.I (𝓕 (freeHamiltonian F m ⟨u, hu⟩)),
        coeFn_fourier_freeHamiltonian ⟨u, hu⟩] with ξ h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, hω, mul_smul]
    refine Eq.trans ?_ (stoneGenerator_apply _ _ ⟨u, hu'⟩).symm
    rw [complexGenerator_phaseGroup_apply_of_ae_eq _ h, smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]

/-- **The quadratic form of the free Hamiltonian**, on the Fourier side. -/
theorem re_inner_freeHamiltonian_self (u : (freeHamiltonian (E := E) F m).domain) :
    (⟪freeHamiltonian F m u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re =
      ∫ ξ, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) *
        ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  -- On the Fourier side `H₀` is multiplication by the real symbol `4π² ‖ξ‖² / (2m)`.
  let w : (Lp.maximalMultiplication (E := F) 2 (volume : Measure E)
      fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)).domain :=
    ⟨𝓕 (u : Lp F 2 (volume : Measure E)), Lp.mem_domain_maximalMultiplication.2
      (mem_domain_freeHamiltonian_iff.1 u.property)⟩
  have h : (𝓕 (freeHamiltonian F m u) : Lp F 2 (volume : Measure E)) =
      Lp.maximalMultiplication 2 volume
        (fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)) w :=
    Lp.ext ((coeFn_fourier_freeHamiltonian u).trans (Lp.coeFn_maximalMultiplication w).symm)
  rw [← Lp.inner_fourier_eq, h, ← RCLike.re_to_complex]
  exact Lp.re_inner_maximalMultiplication_self w

/-- **The free Hamiltonian is nonnegative** for a nonnegative mass. -/
theorem re_inner_freeHamiltonian_self_nonneg (hm : 0 ≤ m)
    (u : (freeHamiltonian (E := E) F m).domain) :
    0 ≤ (⟪freeHamiltonian F m u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re := by
  rw [re_inner_freeHamiltonian_self]
  exact integral_nonneg fun ξ ↦ by positivity

/-! ### Cores -/

/-- The graph of the free Hamiltonian against test functions: `H₀ u = v` exactly when `Δu = -2m v`
weakly, that is, `-2m H₀` is the `L²` Laplacian `TauCeti.weakLaplacianLp`, the generator of the
heat semigroup. -/
theorem mem_graph_freeHamiltonian_iff_weakLaplacianLp (hm : m ≠ 0)
    {u v : Lp F 2 (volume : Measure E)} :
    (u, v) ∈ (freeHamiltonian F m).graph ↔
      (u, -(2 * m : ℂ) • v) ∈ (weakLaplacianLp E F 2).graph := by
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  refine ⟨fun h ↦ mem_graph_weakLaplacianLp_of_laplacian_toTemperedDistribution_eq
    ((mem_graph_freeHamiltonian_iff_laplacian hm).1 h), fun h ↦ ?_⟩
  -- The pairs `(a, b)` with `H₀ a = -b / (2m)` form a closed set containing the Schwartz pairs.
  have hcl : IsClosed {q : Lp F 2 (volume : Measure E) × Lp F 2 (volume : Measure E) |
      (q.1, (-(2 * m : ℂ))⁻¹ • q.2) ∈ (freeHamiltonian F m).graph} :=
    (isSelfAdjoint_freeHamiltonian (E := E) (F := F) m).isClosed.preimage
      (continuous_fst.prodMk (continuous_snd.const_smul (-(2 * m : ℂ))⁻¹))
  have hsub := (weakLaplacianLp_hasCore_range_ambientToLp (E := E) (F := F) (p := 2)
    ENNReal.ofNat_ne_top).graph_subset_of_isClosed hcl
    (graph_weakLaplacianLp_domRestrict_subset_range_toLp_laplacian.trans
      (range_subset_iff.2 fun φ ↦ toLp_mem_graph_freeHamiltonian φ))
  have := hsub h
  rwa [mem_ofPred_eq, inv_smul_smul₀ hm'] at this

/-- The classes of Schwartz functions lie in the domain of the free Hamiltonian. -/
private theorem range_toLpCLM_le_domain_freeHamiltonian :
    LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap ≤
      (freeHamiltonian (E := E) F m).domain := by
  rintro _ ⟨φ, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (toLp_mem_graph_freeHamiltonian φ)

omit [CompleteSpace F] in
/-- The classes of test functions are classes of Schwartz functions. -/
private theorem range_ambientToLp_le_range_toLpCLM :
    LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap ≤
      LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap := by
  rintro _ ⟨φ, rfl⟩
  exact ⟨TestFunction.toSchwartzMapCLM ℝ φ,
    (TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM φ).symm⟩

/-- Test functions form a core for the free Hamiltonian of nonzero mass. -/
private theorem hasCore_freeHamiltonian_testFunction_of_ne_zero (hm : m ≠ 0) :
    (freeHamiltonian (E := E) F m).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) := by
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  have hle := range_ambientToLp_le_range_toLpCLM.trans
    (range_toLpCLM_le_domain_freeHamiltonian (E := E) (F := F) (m := m))
  have hcl := (isSelfAdjoint_freeHamiltonian (E := E) (F := F) m).isClosed
  refine (hcl.hasCore_iff_graph_subset_closure hle).2 fun q hq ↦ ?_
  have hW := (weakLaplacianLp_hasCore_range_ambientToLp (E := E) (F := F) (p := 2)
    ENNReal.ofNat_ne_top).graph_subset_of_isClosed isClosed_closure subset_closure
    ((mem_graph_freeHamiltonian_iff_weakLaplacianLp hm).1 hq)
  have hcont : Continuous fun q : Lp F 2 (volume : Measure E) × Lp F 2 (volume : Measure E) ↦
      (q.1, (-(2 * m : ℂ))⁻¹ • q.2) :=
    continuous_fst.prodMk (continuous_snd.const_smul (-(2 * m : ℂ))⁻¹)
  have := map_mem_closure hcont hW (t := ((freeHamiltonian (E := E) F m).domRestrict
    (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
      𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap)).graph) ?_
  · simpa only [inv_smul_smul₀ hm'] using this
  rintro _ hp
  obtain ⟨⟨x, ⟨φ, hφ⟩, hx⟩, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hp
  have hg : ((x : Lp F 2 (volume : Measure E)), (-(2 * m : ℂ))⁻¹ • weakLaplacianLp E F 2 ⟨x, hx⟩) ∈
      (freeHamiltonian F m).graph := by
    rw [mem_graph_freeHamiltonian_iff_weakLaplacianLp hm, smul_inv_smul₀ hm']
    exact LinearPMap.mem_graph _ ⟨x, hx⟩
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 hg
  have hyx : (y : Lp F 2 (volume : Measure E)) = x := hy
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨x, ⟨⟨φ, ?_⟩, hyx ▸ y.property⟩⟩, rfl, ?_⟩
  · -- The `ℂ`-linear and the `ℝ`-linear map `ambientToLp` both send `φ` to its class `[φ]`.
    rw [← hφ, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      TestFunction.ambientToLp_apply, TestFunction.ambientToLp_apply]
  · exact (LinearPMap.domRestrict_apply (y := y) hy.symm).trans hy'

/-- **Test functions form a core for the free Hamiltonian.** -/
theorem hasCore_freeHamiltonian_testFunction :
    (freeHamiltonian (E := E) F m).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- At mass `0` the operator is zero, and the core at mass `1` is dense.
    rw [freeHamiltonian_zero]
    exact LinearPMap.hasCore_zero_of_dense
      ((hasCore_freeHamiltonian_testFunction_of_ne_zero one_ne_zero).dense
        (isSelfAdjoint_freeHamiltonian 1).dense_domain)
  · exact hasCore_freeHamiltonian_testFunction_of_ne_zero hm

/-- **Schwartz functions form a core for the free Hamiltonian.** -/
theorem hasCore_freeHamiltonian_schwartzMap :
    (freeHamiltonian (E := E) F m).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_freeHamiltonian_testFunction.mono (isSelfAdjoint_freeHamiltonian m).isClosed
    range_ambientToLp_le_range_toLpCLM range_toLpCLM_le_domain_freeHamiltonian

/-! ### The spectrum -/

section Spectrum

variable [Nontrivial E] [Nontrivial F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial F] in
/-- The values of the multiplier `4π² ‖ξ‖² / (2m)` are exactly the nonnegative reals. -/
private theorem range_multiplier (hm : 0 < m) :
    range (fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ)) =
      Complex.ofReal '' Ici 0 := by
  ext z
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, mem_Ici.2 (by positivity), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_norm_eq E (Real.sqrt_nonneg (2 * m * t / (4 * Real.pi ^ 2)))
    refine ⟨ξ, congrArg _ ?_⟩
    rw [hξ, Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) ht) (by positivity))]
    field_simp

/-- **The spectrum of the free Hamiltonian is `[0, ∞)`.** -/
theorem spectrum_freeHamiltonian (hm : 0 < m) :
    (freeHamiltonian (E := E) F m).spectrum = Complex.ofReal '' Ici 0 := by
  have hc : Continuous fun ξ : E ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) := by fun_prop
  have hcl : IsClosed (Complex.ofReal '' Ici 0) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  rw [freeHamiltonian_def, LinearPMap.spectrum_conj,
    Lp.spectrum_maximalMultiplication_of_continuous hc hc.aestronglyMeasurable, range_multiplier hm,
    hcl.closure_eq]

/-- The spectrum `[0, ∞)` of the free Hamiltonian has no isolated points. -/
private theorem preperfect_spectrum_freeHamiltonian (hm : 0 < m) :
    Preperfect (freeHamiltonian (E := E) F m).spectrum := by
  rw [spectrum_freeHamiltonian hm]
  exact (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn).preperfect_of_nontrivial
    (Complex.ofReal_injective.injOn.nontrivial_image_iff.2 ⟨0, self_mem_Ici, 1, zero_le_one,
      zero_ne_one⟩)

/-- **The essential spectrum of the free Hamiltonian is `[0, ∞)`**, since its spectrum `[0, ∞)` has
no isolated points. -/
theorem essentialSpectrum_freeHamiltonian (hm : 0 < m) :
    (freeHamiltonian (E := E) F m).essentialSpectrum = Complex.ofReal '' Ici 0 := by
  rw [LinearPMap.essentialSpectrum_eq_spectrum_of_preperfect
    (preperfect_spectrum_freeHamiltonian hm), spectrum_freeHamiltonian hm]

/-- The free Hamiltonian has no discrete spectrum: no point of its spectrum is isolated. -/
theorem discreteSpectrum_freeHamiltonian (hm : 0 < m) :
    (freeHamiltonian (E := E) F m).discreteSpectrum = ∅ :=
  LinearPMap.discreteSpectrum_eq_empty_of_preperfect (preperfect_spectrum_freeHamiltonian hm)

/-- The real spectrum of the free Hamiltonian is `[0, ∞)`. -/
theorem realSpectrum_freeHamiltonian (hm : 0 < m) :
    LinearPMap.realSpectrum (freeHamiltonian (E := E) F m) = Ici 0 := by
  ext t
  rw [LinearPMap.mem_realSpectrum_iff, spectrum_freeHamiltonian hm]
  exact Complex.ofReal_injective.mem_set_image

/-- The bottom of the spectrum of the free Hamiltonian is `0`. -/
theorem spectralBottom_freeHamiltonian (hm : 0 < m) :
    (freeHamiltonian (E := E) F m).spectralBottom = 0 := by
  rw [LinearPMap.spectralBottom_def, realSpectrum_freeHamiltonian hm, csInf_Ici]

end Spectrum

end TauCeti
