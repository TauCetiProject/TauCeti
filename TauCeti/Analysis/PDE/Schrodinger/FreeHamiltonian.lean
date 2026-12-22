/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Fourier.Laplacian.Symbol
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
Fourier transform of `L²`. This file identifies the operator with the Laplacian in the sense of
distributions, its domain with the Sobolev space `H²(E; F)`, and proves that it is self-adjoint and
nonnegative, that test functions and Schwartz functions are cores, and that its spectrum is
`[0, ∞)`.

## Main definitions

* `TauCeti.freeHamiltonian`: the operator `-Δ / (2m)` as a partial linear map on `L²(E; F)`.

## Main results

* `TauCeti.conj_freeHamiltonian`: the Fourier transform intertwines `H₀` with multiplication by
  `4π² ‖ξ‖² / (2m)`.
* `TauCeti.mem_graph_freeHamiltonian_iff_laplacian`: `H₀ u = v` exactly when `Δu = -2m v` as
  tempered distributions.
* `TauCeti.mem_graph_freeHamiltonian_iff_weakLaplacianLp`: the same against test functions, so that
  `-2m H₀` is the `L²` Laplacian `TauCeti.weakLaplacianLp`, the generator of the heat semigroup.
* `TauCeti.mem_domain_freeHamiltonian_iff_memSobolev`: the domain is `H²(E; F)`.
* `TauCeti.isSelfAdjoint_freeHamiltonian`: `H₀` is self-adjoint.
* `TauCeti.re_inner_freeHamiltonian_self`: `⟪H₀ u, u⟫ = ∫ 4π² ‖ξ‖² / (2m) ‖𝓕 u ξ‖² dξ`.
* `TauCeti.hasCore_freeHamiltonian_testFunction` and `TauCeti.hasCore_freeHamiltonian_schwartzMap`:
  the test functions, and the Schwartz functions, form a core.
* `TauCeti.spectrum_freeHamiltonian`: for `m > 0`, `E ≠ 0` and `F ≠ 0`, the spectrum is `[0, ∞)`.
  For `E = 0` the operator is zero (`TauCeti.freeHamiltonian_of_subsingleton`), so the hypothesis
  on `E` cannot be dropped.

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
by the convention for division, and the definition gives the zero operator. -/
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
  rw [freeHamiltonian_def, h, Lp.maximalMultiplication_zero]
  exact LinearPMap.ext (SetLike.ext fun u ↦ by simp) fun u hu _ ↦ by simp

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
  exact Iff.rfl

/-- The domain of the free Hamiltonian consists of the `u` for which `4π² ‖ξ‖² / (2m) 𝓕 u` is
square integrable. -/
theorem mem_domain_freeHamiltonian_iff {u : Lp F 2 (volume : Measure E)} :
    u ∈ (freeHamiltonian F m).domain ↔
      MemLp (fun ξ ↦ ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) : ℝ) : ℂ) •
        (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 volume := by
  rw [freeHamiltonian_def, LinearPMap.mem_conj_domain_iff, Lp.mem_domain_maximalMultiplication]
  exact Iff.rfl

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

/-- **The domain does not depend on the mass.** -/
theorem domain_freeHamiltonian_eq (hm : m ≠ 0) {m' : ℝ} (hm' : m' ≠ 0) :
    (freeHamiltonian (E := E) F m).domain = (freeHamiltonian F m').domain :=
  SetLike.ext fun _ ↦ (mem_domain_freeHamiltonian_iff_memSobolev hm).trans
    (mem_domain_freeHamiltonian_iff_memSobolev hm').symm

/-- A Schwartz function and its Laplacian, divided by `-2m`, form a pair on the graph. -/
theorem toLp_mem_graph_freeHamiltonian (hm : m ≠ 0) (f : 𝓢(E, F)) :
    (f.toLp 2 volume, (-(2 * m : ℂ))⁻¹ • (Δ f).toLp 2 volume) ∈
      (freeHamiltonian (E := E) F m).graph := by
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  rw [mem_graph_freeHamiltonian_iff_laplacian hm, smul_inv_smul₀ hm',
    Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

/-- **The action on Schwartz functions**: `H₀ f = -Δf / (2m)`. -/
theorem freeHamiltonian_toLp (hm : m ≠ 0) (f : 𝓢(E, F))
    (hf : f.toLp 2 volume ∈ (freeHamiltonian (E := E) F m).domain) :
    freeHamiltonian F m ⟨f.toLp 2 volume, hf⟩ = (-(2 * m : ℂ))⁻¹ • (Δ f).toLp 2 volume :=
  (freeHamiltonian F m).mem_graph_snd_inj ((freeHamiltonian F m).mem_graph ⟨_, hf⟩)
    (toLp_mem_graph_freeHamiltonian hm f) rfl

/-! ### Self-adjointness and positivity -/

/-- **The free Hamiltonian is self-adjoint.** -/
theorem isSelfAdjoint_freeHamiltonian (m : ℝ) : IsSelfAdjoint (freeHamiltonian (E := E) F m) := by
  rw [freeHamiltonian_def]
  refine (Lp.isSelfAdjoint_maximalMultiplication ?_ ?_).conj (Lp.fourierTransformₗᵢ E F).symm
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun ξ ↦ Complex.conj_ofReal _

/-- **The quadratic form of the free Hamiltonian**, on the Fourier side. -/
theorem re_inner_freeHamiltonian_self (u : (freeHamiltonian (E := E) F m).domain) :
    (⟪freeHamiltonian F m u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re =
      ∫ ξ, 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 / (2 * m) *
        ‖(𝓕 (u : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  rw [← Lp.inner_fourier_eq, L2.inner_def, ← RCLike.re_to_complex,
    ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_freeHamiltonian u] with ξ hξ
  rw [hξ, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, ← RCLike.ofReal_pow]
  exact (Complex.re_ofReal_mul _ _).trans (congrArg _ (Complex.ofReal_re _))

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
      (range_subset_iff.2 fun φ ↦ toLp_mem_graph_freeHamiltonian hm φ))
  have := hsub h
  rwa [mem_ofPred_eq, inv_smul_smul₀ hm'] at this

/-- **Test functions form a core for the free Hamiltonian.** -/
theorem hasCore_freeHamiltonian_testFunction (hm : m ≠ 0) :
    (freeHamiltonian (E := E) F m).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) := by
  have hm' : -(2 * m : ℂ) ≠ 0 := by simpa using hm
  have hle : LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
      𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap ≤
        (freeHamiltonian (E := E) F m).domain := by
    rintro _ ⟨φ, rfl⟩
    refine LinearPMap.mem_domain_of_mem_graph (y := (-(2 * m : ℂ))⁻¹ •
      (Δ (TestFunction.toSchwartzMapCLM ℂ φ)).toLp 2 volume) ?_
    convert toLp_mem_graph_freeHamiltonian hm (TestFunction.toSchwartzMapCLM ℂ φ) using 2
    refine Lp.ext ((TestFunction.coeFn_ambientToLp φ).trans ?_)
    rw [← TestFunction.coe_toSchwartzMapCLM (𝕜 := ℂ)]
    exact (SchwartzMap.coeFn_toLp _ two_ne_zero volume).symm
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
  · rw [← hφ]
    exact Lp.ext ((TestFunction.coeFn_ambientToLp φ).trans
      (TestFunction.coeFn_ambientToLp φ).symm)
  · exact (LinearPMap.domRestrict_apply (y := y) hy.symm).trans hy'

/-- **Schwartz functions form a core for the free Hamiltonian.** -/
theorem hasCore_freeHamiltonian_schwartzMap (hm : m ≠ 0) :
    (freeHamiltonian (E := E) F m).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) := by
  have hle : LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap ≤
      (freeHamiltonian (E := E) F m).domain := by
    rintro _ ⟨φ, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (toLp_mem_graph_freeHamiltonian hm φ)
  have hcl := (isSelfAdjoint_freeHamiltonian (E := E) (F := F) m).isClosed
  refine (hcl.hasCore_iff_graph_subset_closure hle).2 ?_
  refine (hasCore_freeHamiltonian_testFunction hm).graph_subset_of_isClosed isClosed_closure
    (Subset.trans ?_ subset_closure)
  refine LinearPMap.le_graph_of_le ⟨inf_le_inf_right _ ?_, fun x y h ↦ ?_⟩
  swap
  · let z : (freeHamiltonian (E := E) F m).domain := ⟨x, (Submodule.mem_inf.1 x.property).2⟩
    rw [LinearPMap.domRestrict_apply (y := z) rfl, LinearPMap.domRestrict_apply (y := z) h.symm]
  rintro _ ⟨φ, rfl⟩
  refine ⟨TestFunction.toSchwartzMapCLM ℂ φ, Lp.ext ?_⟩
  refine (SchwartzMap.coeFn_toLp _ two_ne_zero volume).trans ?_
  rw [TestFunction.coe_toSchwartzMapCLM]
  exact (TestFunction.coeFn_ambientToLp φ).symm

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
