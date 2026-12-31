/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.Sobolev.Homogeneous.Conjugation
public import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.Homogeneous.Besov
import TauCeti.Analysis.Sobolev.Homogeneous.Laplacian
import TauCeti.Analysis.Sobolev.Homogeneous.Pairing
import TauCeti.Analysis.Sobolev.VectorD1p.Besov
import TauCeti.Analysis.Sobolev.VectorD1p.CovariantLaplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt

/-!
# The energy space `\dot H^1` and its dual as realised homogeneous Sobolev spaces

Let `E` be a Euclidean space of dimension `n > 2`, let `1/q + 1/n = 1/2`, and let `V` be a real
inner product space of finite dimension, with complexification `V_ℂ`. The space
`\dot H^1(E; V) = {u ∈ L^q : ∇u ∈ L²}` is `TauCeti.VectorD1p volume ⊤ V q 2`. This file maps it to
the real elements of `\dot W^{1,2}(E; V_ℂ)` (`TauCeti.HomogeneousSobolevSpace.realSubmodule`) and
identifies its dual with the real elements of `\dot W^{-1,2}(E; V_ℂ)`, which are the distributions
`F` with values in `V` whose Riesz potential `|D|^{-1} F` is in `L²`.

* **Plancherel's theorem.** For `u, w ∈ \dot H^1(E; V)`,
  `∫ ⟪∇u, ∇w⟫ = ∫ ⟪|D| u, |D| w⟫`, with the Hilbert–Schmidt inner product of the derivatives
  (`TauCeti.VectorD1p.integral_hilbertSchmidtInner_weakFDerivTopL`).
* **Duality.** A real `F ∈ \dot W^{-1,2}` defines the functional `w ↦ ∫ ⟪|D|^{-1} F, |D| w⟫` on
  `\dot H^1(E; V)`, whose value at the test function `ψ • v` is `⟪v, F ψ⟫`. Every functional has
  this form for exactly one `F` (`TauCeti.VectorD1p.realSobolevDualEquiv`).

By Plancherel's theorem, `F = -Δ u` for `u ∈ \dot H^1(E; V)` represents the functional
`w ↦ ∫ ⟪∇u, ∇w⟫`. So surjectivity in the second item is the solvability of the weak Poisson equation
in `\dot H^1(E; V)`, a case of `TauCeti.covariantLaplacian_surjective`.

## Main declarations

* `TauCeti.VectorD1p.toHomogeneousSobolevSpace`: for `T : V →L[ℝ] G`, the bounded map `u ↦ T ∘ u`
  from `\dot H^1(E; V)` to `\dot W^{1,2}(E; G)`.
* `TauCeti.VectorD1p.toRealSubmodule`: the map from `\dot H^1(E; V)` to the real elements of
  `\dot W^{1,2}(E; V_ℂ)`.
* `TauCeti.VectorD1p.integral_hilbertSchmidtInner_weakFDerivTopL`: Plancherel's theorem.
* `TauCeti.VectorD1p.realSobolevDualEquiv`: the real elements of `\dot W^{-1,2}(E; V_ℂ)` are the
  dual of `\dot H^1(E; V)`, with `TauCeti.VectorD1p.realSobolevDualEquiv_apply_ofTestFunctionₗ`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436 (2022),
  [arXiv:1709.08599](https://arxiv.org/abs/1709.08599), Sections 3 and 4.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal InnerProductSpace Laplacian SchwartzMap

namespace TauCeti.VectorD1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-! ### The map to `\dot W^{1,2}` -/

section Map

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (φ : ContDiffBump (0 : E))

/-- **The energy space in the realised homogeneous Sobolev scale.** For a real-linear map
`T : V →L[ℝ] G` into a complex Hilbert space, the bounded map `u ↦ T ∘ u` from `\dot H^1(E; V)` to
`\dot W^{1,2}(E; G)`. -/
def toHomogeneousSobolevSpace (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (T : V →L[ℝ] G) :
    VectorD1p (volume : Measure E) ⊤ V q 2 →L[ℝ] HomogeneousSobolevSpace G φ 1 2 :=
  ((HomogeneousSobolevSpace.ofHomogeneousBesovSpaceTwo G φ
    (HomogeneousBesovSpace.realizationCondition_one_two_two
      (two_lt_of_inv_add_inv_eq_inv_two hq hexp))).restrictScalars ℝ).comp
    (toHomogeneousBesovSpace φ hq hexp T)

/-- The image of `u` in `\dot W^{1,2}(E; G)` is the tempered distribution of the function
`T ∘ u ∈ L^q`. -/
@[simp]
theorem toDistr_toHomogeneousSobolevSpace (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (T : V →L[ℝ] G)
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    (toHomogeneousSobolevSpace φ hq hexp T u).toDistr =
      (T.compLp (valueTopL volume V q 2 u) : 𝓢'(E, G)) := by
  have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
  -- The function `T ∘ u ∈ L^q`, `q < ∞`, vanishes at low frequencies, so it is its realisation.
  have hmem : (T.compLp (valueTopL volume V q 2 u) : 𝓢'(E, G)) ∈
      vanishingAtLowFrequencies G φ := by
    rw [← mem_vanishingAtLowFrequenciesLp, vanishingAtLowFrequenciesLp_eq_top φ hq]
    exact Submodule.mem_top
  rw [toHomogeneousSobolevSpace, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',
    HomogeneousSobolevSpace.toDistr_ofHomogeneousBesovSpaceTwo,
    HomogeneousBesovSpace.realization_eq_toDistr _ _
      ((toDistr_toHomogeneousBesovSpace φ hq hexp T u).symm ▸ hmem),
    toDistr_toHomogeneousBesovSpace]

end Map

/-! ### Real elements -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] (φ : ContDiffBump (0 : E))

/-- **The energy space `\dot H^1(E; V)` in the real homogeneous Sobolev space**: the bounded map
that sends `u ∈ L^q(E; V)` with `∇u ∈ L²` to itself, as a real element of `\dot W^{1,2}(E; V_ℂ)`. -/
def toRealSubmodule (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    VectorD1p (volume : Measure E) ⊤ V q 2 →L[ℝ]
      HomogeneousSobolevSpace.realSubmodule V φ 1 2 :=
  (toHomogeneousSobolevSpace φ hq hexp
    (complexificationOfRealₗᵢ V).toContinuousLinearMap).codRestrict _ fun u ↦ by
      rw [HomogeneousSobolevSpace.mem_realSubmodule_iff_toDistr, toDistr_toHomogeneousSobolevSpace,
        conjPostcompCLM_toTemperedDistribution_eq_self_iff]
      filter_upwards [(complexificationOfRealₗᵢ V).toContinuousLinearMap.coeFn_compLp
        (valueTopL volume V q 2 u)] with x hx
      rw [hx, LinearIsometry.coe_toContinuousLinearMap, complexificationOfRealₗᵢ_apply,
        complexificationConj_toLp_ofReal]

/-- The distribution of `toRealSubmodule u` is the function `u ∈ L^q(E; V)`, with values in
`V_ℂ`. -/
@[simp]
theorem toDistr_toRealSubmodule (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    (toRealSubmodule φ hq hexp u).val.toDistr =
      ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp (valueTopL volume V q 2 u) :
        𝓢'(E, WithLp 2 (Complexification V))) :=
  toDistr_toHomogeneousSobolevSpace φ hq hexp _ u

variable {φ}

/-- The complex Schwartz function of a real test function. -/
private abbrev toSchwartz (ψ : 𝓓((⊤ : Opens E), ℝ)) : 𝓢(E, ℂ) :=
  TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM ψ)

/-- **The pairing with a test function.** For `F ∈ \dot W^{-1,2}(E; V_ℂ)`, a real test function `ψ`
and `v ∈ V`, the real part of the pairing of `F` with `ψ • v` is the real part of `⟪v, F ψ⟫`. -/
theorem re_inner_rieszDeriv_toRealSubmodule_ofTestFunctionₗ (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (F : HomogeneousSobolevSpace (WithLp 2 (Complexification V)) φ (-1) 2)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : V) :
    (⟪F.rieszDeriv, (toRealSubmodule φ hq hexp (ofTestFunctionₗ volume ⊤ V q 2
      (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ))).val.rieszDeriv⟫_ℂ).re =
      ⟪v, complexificationReCLM V (toDistribution ⊤ F.toDistr ψ)⟫_ℝ := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ)
    (pos_of_gt (two_lt_of_inv_add_inv_eq_inv_two hq hexp))
  have hu : (toRealSubmodule φ hq hexp (ofTestFunctionₗ volume ⊤ V q 2
      (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ))).val.toDistr =
      (((toSchwartz ψ).postcompCLM (.toSpanSingleton ℂ (complexificationOfRealₗᵢ V v))).toLp 2
        volume : 𝓢'(E, WithLp 2 (Complexification V))) := by
    rw [toDistr_toRealSubmodule, valueTopL_ofTestFunctionₗ,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [(complexificationOfRealₗᵢ V).toContinuousLinearMap.coeFn_compLp
        (TestFunction.ambientToLp ℝ q volume (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)),
      TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := (volume : Measure E))
        (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ),
      ((toSchwartz ψ).postcompCLM (.toSpanSingleton ℂ (complexificationOfRealₗᵢ V v))).coeFn_toLp
        two_ne_zero volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [Complex.coe_smul]
  rw [← inner_conj_symm, HomogeneousSobolevSpace.inner_rieszDeriv_eq_inner_toDistr_apply hu,
    toSchwartz, TestFunction.toSchwartzMapCLM_postcompCLM,
    SchwartzMap.conjCLM_postcompCLM_ofRealCLM,
    Complex.conj_re, toDistribution_apply, complexification_re_inner]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ q)] in
/-- The condition `s < n / p` of the realised homogeneous Sobolev spaces, for `s = -1`, `p = 2`. -/
private theorem neg_one_lt_finrank_mul_inv_two (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    (-1 : ℝ) < finrank ℝ E * (2 : ℝ≥0∞).toReal⁻¹ := by
  have h : (0 : ℝ) < finrank ℝ E :=
    Nat.cast_pos.2 (pos_of_gt (two_lt_of_inv_add_inv_eq_inv_two hq hexp))
  rw [ENNReal.toReal_ofNat]
  linarith

/-- **The Laplacian maps `\dot H^1(E; V)` to `\dot W^{-1,2}(E; V)`**: for `u ∈ \dot H^1(E; V)` the
distribution `Δ u` is a real element of `\dot W^{-1,2}(E; V_ℂ)`. -/
theorem exists_realSubmodule_toDistr_eq_laplacian (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    ∃ F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2,
      F.val.toDistr =
        Δ (toRealSubmodule φ hq hexp u).val.toDistr := by
  obtain ⟨F, hF, -⟩ := HomogeneousSobolevSpace.exists_rieszDeriv_eq (φ := φ) (s := -1) (p := 2)
    (neg_one_lt_finrank_mul_inv_two hq hexp)
    (neg_mem (toRealSubmodule φ hq hexp u).val.rieszDeriv_mem_vanishingAtLowFrequenciesLp)
  refine ⟨⟨F, HomogeneousSobolevSpace.mem_realSubmodule_iff_rieszDeriv.2 ?_⟩,
    ((HomogeneousSobolevSpace.laplacian_toDistr_eq_iff (by norm_num)).2 hF).symm⟩
  filter_upwards [HomogeneousSobolevSpace.mem_realSubmodule_iff_rieszDeriv.1
    (toRealSubmodule φ hq hexp u).property,
    Lp.coeFn_neg (toRealSubmodule φ hq hexp u).val.rieszDeriv] with x h₁ h₂
  rw [hF, h₂, Pi.neg_apply, map_neg, h₁]

/-- The pairing of a real `u ∈ \dot H^1` with a test function, integrated by parts. -/
private theorem re_inner_rieszDeriv_toRealSubmodule_eq (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (u : VectorD1p (volume : Measure E) ⊤ V q 2)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : V) :
    (⟪(toRealSubmodule φ hq hexp u).val.rieszDeriv,
      (toRealSubmodule φ hq hexp (ofTestFunctionₗ volume ⊤ V q 2
        (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ))).val.rieszDeriv⟫_ℂ).re =
      -∫ x, ⟪valueTopL volume V q 2 u x, LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), V)
        (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ) x⟫_ℝ := by
  -- `F = Δ u` lies in `\dot W^{-1,2}`, with `|D|^{-1} F = -|D| u`.
  obtain ⟨F, hΔ⟩ := exists_realSubmodule_toDistr_eq_laplacian (φ := φ) hq hexp u
  have hF := (HomogeneousSobolevSpace.laplacian_toDistr_eq_iff (by norm_num)).1 hΔ.symm
  have h := re_inner_rieszDeriv_toRealSubmodule_ofTestFunctionₗ hq hexp F.val ψ v
  rw [hF, inner_neg_left, Complex.neg_re, neg_eq_iff_eq_neg] at h
  have hq' : (1 - q⁻¹)⁻¹.HolderConjugate q :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have hint : Integrable (fun x ↦ Δ (toSchwartz ψ) x •
      (complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp (valueTopL volume V q 2 u) x) :=
    memLp_one_iff_integrable.1 (((Δ (toSchwartz ψ)).memLp (1 - q⁻¹)⁻¹
      (by simp) volume).smul (Lp.memLp _))
  rw [h, hΔ, toDistribution_apply, laplacian_apply_apply, toDistr_toRealSubmodule,
    Lp.toTemperedDistribution_apply, ← (complexificationReCLM V).integral_comp_comm hint,
    ← integral_inner ((complexificationReCLM V).integrable_comp hint)]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [(complexificationOfRealₗᵢ V).toContinuousLinearMap.coeFn_compLp
    (valueTopL volume V q 2 u)] with x hx
  have hψ : ContDiffAt ℝ 2 (ψ : E → ℝ) x := (ψ.contDiff.of_le (by simp)).contDiffAt
  have h₁ : Δ (toSchwartz ψ) x = ((Δ (ψ : E → ℝ) x : ℝ) : ℂ) := by
    have h₀ : (toSchwartz ψ : E → ℂ) = Complex.ofRealCLM ∘ ψ := by
      ext x
      simp
    rw [SchwartzMap.laplacian_apply, h₀]
    exact hψ.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  have h₂ : LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), V)
      (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ) x = Δ (ψ : E → ℝ) x • v := by
    rw [TestFunction.laplacianCLM_apply]
    exact hψ.laplacian_CLM_comp_left (l := .toSpanSingleton ℝ v)
  rw [hx, h₁, h₂, Complex.coe_smul, map_smul, LinearIsometry.coe_toContinuousLinearMap,
    complexificationReCLM_complexificationOfRealₗᵢ, inner_smul_right, inner_smul_right,
    real_inner_comm]

/-! ### Plancherel's theorem and the dual of the energy space -/

variable (V φ) in
/-- The Riesz derivative `|D| u ∈ L²(E; V_ℂ)` of `u ∈ \dot H^1(E; V)`. -/
private def rieszDerivL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    VectorD1p (volume : Measure E) ⊤ V q 2 →L[ℝ]
      Lp (WithLp 2 (Complexification V)) 2 (volume : Measure E) :=
  ((HomogeneousSobolevSpace.rieszDerivₗᵢ _ φ 1 2).toContinuousLinearMap.restrictScalars ℝ).comp
    ((HomogeneousSobolevSpace.realSubmodule V φ 1 2).subtypeL.comp (toRealSubmodule φ hq hexp))

private theorem rieszDerivL_apply (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    rieszDerivL V φ hq hexp u =
      (toRealSubmodule φ hq hexp u).val.rieszDeriv :=
  HomogeneousSobolevSpace.rieszDerivₗᵢ_apply _

variable (V φ) in
/-- The pairing `(g, u) ↦ Re ∫ ⟪g, |D| u⟫` of `L²(E; V_ℂ)` with `\dot H^1(E; V)`. -/
private def pairingL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    Lp (WithLp 2 (Complexification V)) 2 (volume : Measure E) →L[ℝ]
      StrongDual ℝ (VectorD1p (volume : Measure E) ⊤ V q 2) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun g u ↦ (⟪g, rieszDerivL V φ hq hexp u⟫_ℂ).re)
      (fun g g' u ↦ by rw [inner_add_left, Complex.add_re])
      (fun c g u ↦ by
        rw [← algebraMap_smul ℂ c g, inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal,
          Complex.re_ofReal_mul, smul_eq_mul])
      (fun g u u' ↦ by rw [map_add, inner_add_right, Complex.add_re])
      fun c g u ↦ by
        rw [map_smul, ← algebraMap_smul ℂ c (rieszDerivL V φ hq hexp u), inner_smul_right,
          Complex.coe_algebraMap, Complex.re_ofReal_mul, smul_eq_mul])
    ‖rieszDerivL V φ hq hexp‖ fun g u ↦
      calc ‖(⟪g, rieszDerivL V φ hq hexp u⟫_ℂ).re‖ ≤ ‖g‖ * ‖rieszDerivL V φ hq hexp u‖ :=
            (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖g‖ * (‖rieszDerivL V φ hq hexp‖ * ‖u‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖rieszDerivL V φ hq hexp‖ * ‖g‖ * ‖u‖ := by ring

private theorem pairingL_apply_apply (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (g : Lp (WithLp 2 (Complexification V)) 2 (volume : Measure E))
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    pairingL V φ hq hexp g u = (⟪g, (toRealSubmodule φ hq hexp u).val.rieszDeriv⟫_ℂ).re := by
  rw [← rieszDerivL_apply]
  -- `rw` cannot use this lemma: the bound in `pairingL` is stated for the formula, not for `mk₂`.
  exact LinearMap.mkContinuous₂_apply _ _ g u

/-- **Plancherel's theorem for the energy space.** For `u, w ∈ \dot H^1(E; V)`,
`∫ ⟪∇u, ∇w⟫ = Re ∫ ⟪|D| u, |D| w⟫`, where linear maps are paired by the Hilbert–Schmidt inner
product. -/
theorem integral_hilbertSchmidtInner_weakFDerivTopL (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (u w : VectorD1p (volume : Measure E) ⊤ V q 2) :
    ∫ x, (weakFDerivTopL volume V q 2 u x).hilbertSchmidtInner (weakFDerivTopL volume V q 2 w x) =
      (⟪(toRealSubmodule φ hq hexp u).val.rieszDeriv,
        (toRealSubmodule φ hq hexp w).val.rieszDeriv⟫_ℂ).re := by
  let P : StrongDual ℝ (VectorD1p (volume : Measure E) ⊤ V q 2) :=
    ((hilbertSchmidtInnerSL (W := E) (V := V)).lpPairing volume 2 2
      (weakFDerivTopL volume V q 2 u)).comp (weakFDerivTopL volume V q 2)
  have hP (w : VectorD1p (volume : Measure E) ⊤ V q 2) : P w =
      ∫ x, (weakFDerivTopL volume V q 2 u x).hilbertSchmidtInner
        (weakFDerivTopL volume V q 2 w x) := by
    simp only [P, ContinuousLinearMap.comp_apply, lpPairing_eq_integral,
      hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]
  -- It suffices to compare the two functionals on the test functions `ψ • v`.
  have hψ (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : V) :
      P (ofTestFunctionₗ volume ⊤ V q 2 (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)) =
        pairingL V φ hq hexp (toRealSubmodule φ hq hexp u).val.rieszDeriv
          (ofTestFunctionₗ volume ⊤ V q 2 (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)) := by
    rw [hP, pairingL_apply_apply, re_inner_rieszDeriv_toRealSubmodule_eq,
      ← (hasWeakFDerivOn_top
        u).integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM,
      weakFDerivTopL_ofTestFunctionₗ]
    exact integral_congr_ae ((TestFunction.coeFn_ambientToLp_fderivCLM (p := 2)
      (ν := (volume : Measure E)) (k := ⊤) le_top
        (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)).mono fun x hx ↦ by simp only [hx])
  have hφ (χ : 𝓓((⊤ : Opens E), V)) : P (ofTestFunctionₗ volume ⊤ V q 2 χ) =
      pairingL V φ hq hexp (toRealSubmodule φ hq hexp u).val.rieszDeriv
        (ofTestFunctionₗ volume ⊤ V q 2 χ) := by
    rw [← TestFunction.sum_postcompCLM_toSpanSingleton_coord (Module.finBasis ℝ V) χ]
    simp only [map_sum, hψ]
  rw [← hP, ← pairingL_apply_apply]
  exact congrFun ((denseRange_ofTestFunctionₗ hq hexp).equalizer P.continuous
    (pairingL V φ hq hexp _).continuous (funext hφ)) w

variable (V φ) in
/-- The functional `u ↦ ∫ ⟪|D|^{-1} F, |D| u⟫` on `\dot H^1(E; V)` of a real `F ∈ \dot W^{-1,2}`. -/
private def realSobolevDualL (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    HomogeneousSobolevSpace.realSubmodule V φ (-1) 2 →L[ℝ]
      StrongDual ℝ (VectorD1p (volume : Measure E) ⊤ V q 2) :=
  (pairingL V φ hq hexp).comp
    (((HomogeneousSobolevSpace.rieszDerivₗᵢ _ φ (-1) 2).toContinuousLinearMap.restrictScalars
      ℝ).comp (HomogeneousSobolevSpace.realSubmodule V φ (-1) 2).subtypeL)

private theorem realSobolevDualL_apply_apply (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2)
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    realSobolevDualL V φ hq hexp F u = (⟪F.val.rieszDeriv,
      (toRealSubmodule φ hq hexp u).val.rieszDeriv⟫_ℂ).re := by
  rw [← pairingL_apply_apply]
  exact congrArg (pairingL V φ hq hexp · u) (HomogeneousSobolevSpace.rieszDerivₗᵢ_apply _)

private theorem realSobolevDualL_injective (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    Function.Injective (realSobolevDualL V φ hq hexp) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF ↦ Subtype.ext (HomogeneousSobolevSpace.ext
    (toDistribution_injective (DFunLike.ext _ _ fun ψ ↦ ?_)))
  -- `F ψ` is a real vector orthogonal to every `v ∈ V`.
  have h₀ : complexificationReCLM V (toDistribution ⊤ F.val.toDistr ψ) = 0 :=
    ext_inner_left ℝ fun v ↦ by
      rw [← re_inner_rieszDeriv_toRealSubmodule_ofTestFunctionₗ hq hexp,
        ← realSobolevDualL_apply_apply, hF, zero_apply, inner_zero_right]
  rw [← HomogeneousSobolevSpace.complexificationOfRealₗᵢ_complexificationReCLM_toDistribution
    F.property, h₀, map_zero]
  simp

/-- If `F = Δ u`, then the functional of `F` is `w ↦ -∫ ⟪∇u, ∇w⟫`. -/
private theorem realSobolevDualL_apply_of_eq_laplacian (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) {u : VectorD1p (volume : Measure E) ⊤ V q 2}
    {F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2}
    (hF : F.val.toDistr =
      Δ (toRealSubmodule φ hq hexp u).val.toDistr)
    (w : VectorD1p (volume : Measure E) ⊤ V q 2) :
    realSobolevDualL V φ hq hexp F w =
      -∫ x, (weakFDerivTopL volume V q 2 u x).hilbertSchmidtInner
        (weakFDerivTopL volume V q 2 w x) := by
  rw [realSobolevDualL_apply_apply,
    (HomogeneousSobolevSpace.laplacian_toDistr_eq_iff (by norm_num)).1 hF.symm, inner_neg_left,
    Complex.neg_re, integral_hilbertSchmidtInner_weakFDerivTopL (φ := φ) hq hexp]

private theorem realSobolevDualL_surjective (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    Function.Surjective (realSobolevDualL V φ hq hexp) := by
  intro Λ
  have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
  have : Fact (1 ≤ (finrank ℝ E : ℝ≥0∞)) := ⟨by exact_mod_cast (one_lt_two.trans hd).le⟩
  have : ENNReal.HolderTriple (finrank ℝ E : ℝ≥0∞) q 2 := ⟨(add_comm _ _).trans hexp⟩
  -- Solve the weak Poisson equation `Δ u = Λ`, a covariant Laplace equation without potential.
  obtain ⟨u, hu⟩ := covariantLaplacian_surjective (E := E) (μ := volume) (U := ℝ) (V := V)
    (r := (finrank ℝ E : ℝ≥0∞)) (ρ := 0) (by simp) hq hexp 0 Λ
  obtain ⟨F, hF⟩ := exists_realSubmodule_toDistr_eq_laplacian (φ := φ) hq hexp u
  refine ⟨F, ContinuousLinearMap.ext fun w ↦ ?_⟩
  rw [realSobolevDualL_apply_of_eq_laplacian hq hexp hF, ← hu, covariantLaplacian_apply_apply,
    covariantDerivL_zero]

variable (V φ) in
/-- **The dual of the energy space.** The real elements of `\dot W^{-1,2}(E; V_ℂ)` are the dual of
`\dot H^1(E; V) = {u ∈ L^q : ∇u ∈ L²}`: a real `F` corresponds to the functional
`u ↦ ∫ ⟪|D|^{-1} F, |D| u⟫`, whose value at the test function `ψ • v` is `⟪v, F ψ⟫`
(`TauCeti.VectorD1p.realSobolevDualEquiv_apply_ofTestFunctionₗ`). -/
def realSobolevDualEquiv (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) :
    HomogeneousSobolevSpace.realSubmodule V φ (-1) 2 ≃L[ℝ]
      StrongDual ℝ (VectorD1p (volume : Measure E) ⊤ V q 2) :=
  haveI : CompleteSpace (HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) :=
    HomogeneousSobolevSpace.completeSpace_realSubmodule V φ (neg_one_lt_finrank_mul_inv_two hq hexp)
  ContinuousLinearEquiv.ofBijective (realSobolevDualL V φ hq hexp)
    (LinearMap.ker_eq_bot.2 (realSobolevDualL_injective hq hexp))
    (LinearMap.range_eq_top.2 (realSobolevDualL_surjective hq hexp))

/-- The functional of a real `F ∈ \dot W^{-1,2}` is `u ↦ Re ∫ ⟪|D|^{-1} F, |D| u⟫`. -/
theorem realSobolevDualEquiv_apply_apply (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2)
    (u : VectorD1p (volume : Measure E) ⊤ V q 2) :
    realSobolevDualEquiv V φ hq hexp F u =
      (⟪F.val.rieszDeriv,
        (toRealSubmodule φ hq hexp u).val.rieszDeriv⟫_ℂ).re :=
  realSobolevDualL_apply_apply hq hexp F u

/-- **The functional of `F` extends the distribution `F`**: its value at the test function `ψ • v`,
for a real test function `ψ` and `v ∈ V`, is `⟪v, F ψ⟫`, where `F ψ` is a vector of `V`. -/
theorem realSobolevDualEquiv_apply_ofTestFunctionₗ (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2) (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : V) :
    realSobolevDualEquiv V φ hq hexp F (ofTestFunctionₗ volume ⊤ V q 2
      (TestFunction.postcompCLM (.toSpanSingleton ℝ v) ψ)) =
        ⟪v, complexificationReCLM V (toDistribution ⊤
          F.val.toDistr ψ)⟫_ℝ := by
  rw [realSobolevDualEquiv_apply_apply, re_inner_rieszDeriv_toRealSubmodule_ofTestFunctionₗ]

/-- If `F = Δ u` for `u ∈ \dot H^1(E; V)`, then the functional of `F` is `w ↦ -∫ ⟪∇u, ∇w⟫`. -/
theorem realSobolevDualEquiv_apply_of_toDistr_eq_laplacian (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) {u : VectorD1p (volume : Measure E) ⊤ V q 2}
    {F : HomogeneousSobolevSpace.realSubmodule V φ (-1) 2}
    (hF : F.val.toDistr =
      Δ (toRealSubmodule φ hq hexp u).val.toDistr)
    (w : VectorD1p (volume : Measure E) ⊤ V q 2) :
    realSobolevDualEquiv V φ hq hexp F w =
      -∫ x, (weakFDerivTopL volume V q 2 u x).hilbertSchmidtInner
        (weakFDerivTopL volume V q 2 w x) :=
  realSobolevDualL_apply_of_eq_laplacian hq hexp hF w

end TauCeti.VectorD1p
