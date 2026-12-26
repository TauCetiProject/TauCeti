/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.SpectralMeasure
public import TauCeti.Dynamics.Ergodic.Eigenfunction
public import TauCeti.Dynamics.Ergodic.WeakMixing.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.Correlation
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pow
import TauCeti.Dynamics.Ergodic.Action.Mixing.L2
import TauCeti.Dynamics.Ergodic.WeakMixing.Product
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import TauCeti.MeasureTheory.Function.L2Space.MeasurePreserving

/-!
# Spectral characterizations of weak and strong mixing of a map

Let `T` preserve a probability measure `μ`, and let `U f = f ∘ T` be its Koopman isometry on
`L²(μ; ℂ)`. The spectral measure of `f` is the finite measure `σ_f` on the circle with
`∫ zⁿ dσ_f(z) = ⟪f, Uⁿ f⟫` for `n ≥ 0`. This file proves:

* `TauCeti.weakMixing_iff_hasEigenvector_ae_const`: `T` is weakly mixing exactly when every
  eigenvector of `U` is almost everywhere constant;
* `TauCeti.weakMixing_iff_exists_atomless_spectralMeasure`: `T` is weakly mixing exactly when `σ_f`
  has no atoms for every `f` of integral `0`;
* `TauCeti.weakMixing_iff_tendsto_cesaro`: `T` is weakly mixing exactly when for all measurable sets
  the Cesàro means `N⁻¹ ∑_{n < N} |μ(A ∩ T⁻ⁿ B) - μ(A) μ(B)|` tend to `0`;
* `TauCeti.mixing_iff_exists_rajchman_spectralMeasure`: `T` is strongly mixing exactly when
  `∫ zⁿ dσ_f(z) → 0` for every `f` of integral `0`.

The first three are proved in a cycle.

1. Eigenfunctions of a weakly mixing map are constant
   (`TauCeti.WeakMixing.exists_ae_eq_const_of_comp_ae_eq_mul`).
2. The mass of the atom of `σ_f` at `a` is the squared norm of the projection of `f` to the
   eigenspace of `U` for `a`. If eigenvectors are constant and `∫ f = 0`, this projection is `0`.
3. If `σ_f` has no atoms, Wiener's lemma gives `N⁻¹ ∑_{n < N} |⟪f, Uⁿ f⟫|² → 0`. Removing the square
   and polarizing, `N⁻¹ ∑_{n < N} |⟪g, Uⁿ f⟫| → 0` for all `f`, `g` of integral `0`
   (`LinearIsometry.tendsto_cesaro_norm_inner_pow_of_forall_mem`). Apply this to `1_B - μ(B)` and
   `1_A - μ(A)`.
4. If set correlations decay in Cesàro mean then an invariant set has `μ(A) = μ(A)²`, so `T` is
   ergodic, and then `T × T` is ergodic by
   `MeasureTheory.MeasurePreserving.ergodic_prodMap_of_tendsto_cesaro`.

## References

* O. Sarig, *Lecture notes on ergodic theory*, 2023, Theorem 3.2, p. 91, and Proposition 3.3, p. 93.
-/

public section

open Filter MeasureTheory Module.End Topology
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-! ### Correlations of centered indicators -/

section Koopman

variable [IsProbabilityMeasure μ]

/-- The centered indicator `1_A - μ(A)`. -/
private noncomputable def centeredIndicator {A : Set X} (hA : MeasurableSet A) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) 1 - Lp.const 2 μ (μ.real A : ℂ)

private theorem centeredIndicator_mem {A : Set X} (hA : MeasurableSet A) :
    centeredIndicator (μ := μ) hA ∈ μ.meanZeroL2 ℂ := by
  have h := Measure.sub_const_integral_mem_meanZeroL2 (𝕜 := ℂ)
    (indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) (1 : ℂ))
  rw [integral_indicatorConstLp, Complex.real_smul, mul_one] at h
  rwa [centeredIndicator.eq_1]

/-- The centered indicators are orthogonal to the constants. -/
private theorem inner_centeredIndicator_const {A : Set X} (hA : MeasurableSet A) (c : ℂ) :
    ⟪centeredIndicator (μ := μ) hA, Lp.const 2 μ c⟫_ℂ = 0 := by
  rw [L2.inner_const_right, Measure.mem_meanZeroL2_iff.1 (centeredIndicator_mem hA),
    inner_zero_left]

/-- The correlation of the centered indicators of `A` and `B` is `μ(A ∩ T⁻ⁿ B) - μ(A) μ(B)`. -/
private theorem inner_centeredIndicator (hT : MeasurePreserving T μ μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    ⟪centeredIndicator hA, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) (centeredIndicator hB)⟫_ℂ =
      ((μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B : ℝ) : ℂ) := by
  have hiter (f : Lp ℂ 2 μ) : (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f =
      (Lp.compMeasurePreserving T hT)^[n] f := by
    rw [LinearIsometry.coe_pow, Lp.coe_compMeasurePreservingₗᵢ]
  have hconst : (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) (Lp.const 2 μ (μ.real B : ℂ)) =
      Lp.const 2 μ (μ.real B : ℂ) := by
    rw [hiter]
    exact Function.iterate_fixed (Lp.compMeasurePreserving_const _ _) n
  have hBint : ∫ x, (Lp.compMeasurePreserving T^[n] (hT.iterate n)
      (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) (1 : ℂ))) x ∂μ = μ.real B := by
    rw [Lp.indicatorConstLp_compMeasurePreserving, integral_indicatorConstLp,
      (hT.iterate n).measureReal_preimage hB.nullMeasurableSet]
    simp
  -- The constant part of the second vector is orthogonal to the first.
  have hcB : ⟪centeredIndicator hA, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n)
      (centeredIndicator hB)⟫_ℂ = ⟪centeredIndicator hA, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n)
        (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) 1)⟫_ℂ := by
    rw [centeredIndicator.eq_1 hB, map_sub, hconst, inner_sub_right,
      inner_centeredIndicator_const, sub_zero]
  -- The correlation of the indicators is `μ(A ∩ T⁻ⁿ B)`.
  have hAB : ⟪indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) (1 : ℂ),
      (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) 1)⟫_ℂ =
        (μ.real (A ∩ T^[n] ⁻¹' B) : ℂ) := by
    rw [hiter, Lp.compMeasurePreserving_iterate]
    exact L2.inner_indicatorConstLp_compMeasurePreserving (hT.iterate n) hA hB _ _
  -- The correlation of the constant `μ(A)` with the indicator is `μ(A) μ(B)`.
  have hcA : ⟪Lp.const 2 μ (μ.real A : ℂ),
      (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) 1)⟫_ℂ =
        (μ.real A * μ.real B : ℂ) := by
    rw [hiter, Lp.compMeasurePreserving_iterate, L2.inner_const_left, hBint]
    simp [mul_comm]
  rw [hcB, centeredIndicator.eq_1 hA, inner_sub_left, hAB, hcA, Complex.ofReal_sub,
    Complex.ofReal_mul]

end Koopman

/-! ### Weak mixing -/

section WeakMixing

variable [IsProbabilityMeasure μ]

/-- The Koopman eigenvectors of a weakly mixing map are constant. -/
private theorem WeakMixing.exists_ae_eq_const_of_hasEigenvector (h : WeakMixing T μ)
    (hT : MeasurePreserving T μ μ) {c : ℂ} {f : Lp ℂ 2 μ}
    (hf : HasEigenvector (Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap c f) :
    ∃ a : ℂ, (f : X → ℂ) =ᵐ[μ] fun _ ↦ a := by
  exact h.exists_ae_eq_const_of_comp_ae_eq_mul (Lp.aestronglyMeasurable f)
    (LinearIsometry.norm_eq_one_of_hasEigenvalue _ (hasEigenvalue_of_hasEigenvector hf))
    ((Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff hT).1 hf.1)

/-- If the Koopman eigenvectors are constant, the spectral measures of functions of integral `0`
have no atoms. -/
private theorem spectralMeasure_singleton_eq_zero (hT : MeasurePreserving T μ μ)
    (h : ∀ (c : ℂ) (f : Lp ℂ 2 μ),
      HasEigenvector (Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap c f →
        ∃ a : ℂ, (f : X → ℂ) =ᵐ[μ] fun _ ↦ a) {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) (z : Circle) :
    (Lp.compMeasurePreservingₗᵢ ℂ T hT).spectralMeasure f {z} = 0 := by
  rw [LinearIsometry.spectralMeasure_singleton_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu0
  · exact inner_zero_left _
  obtain ⟨a, ha⟩ := h z u ⟨hu, hu0⟩
  obtain rfl : u = Lp.const 2 μ a := Lp.ext (ha.trans (Lp.coeFn_const 2 μ a).symm)
  rw [L2.inner_const_left, hf, inner_zero_right]

/-- If the spectral measures of functions of integral `0` have no atoms, set correlations decay in
Cesàro mean. -/
private theorem tendsto_cesaro_of_spectralMeasure (hT : MeasurePreserving T μ μ)
    (h : ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 →
      ∀ z, (Lp.compMeasurePreservingₗᵢ ℂ T hT).spectralMeasure f {z} = 0)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
  have hlim := LinearIsometry.tendsto_cesaro_norm_inner_pow_of_forall_mem (H := Lp ℂ 2 μ)
    (Lp.compMeasurePreservingₗᵢ ℂ T hT)
    (fun v hv ↦ h v (Measure.mem_meanZeroL2_iff.1 hv))
    (centeredIndicator_mem hB) (centeredIndicator_mem hA)
  simpa only [inner_centeredIndicator hT hA hB, Complex.norm_real, Real.norm_eq_abs] using hlim

/-- If set correlations decay in Cesàro mean, the map is weakly mixing. -/
private theorem weakMixing_of_tendsto_cesaro (hT : MeasurePreserving T μ μ)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0)) :
    WeakMixing T μ := by
  refine ⟨hT, hT.ergodic_prodMap_of_tendsto_cesaro h (.of_preimage_eq hT fun A hA hinv ↦ ?_)⟩
  -- For an invariant set all terms of the average are `|μ(A) - μ(A)²|`.
  have hpre (n : ℕ) : T^[n] ⁻¹' A = A := by
    rw [Set.preimage_iterate_eq]
    exact Function.iterate_fixed hinv n
  have hlim := h A A hA hA
  simp only [hpre, Set.inter_self] at hlim
  have h0 := tendsto_nhds_unique
    (tendsto_const_nhds (x := |μ.real A - μ.real A * μ.real A|)).cesaro hlim
  have hsq := eq_zero_or_one_of_sq_eq_self
    ((pow_two _).trans (sub_eq_zero.1 (abs_eq_zero.1 h0)).symm)
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hA]
  rcases hsq with h1 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h1)
  · exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

/-- **Weak mixing and Cesàro decay of correlations.** A map preserving a probability measure is
weakly mixing exactly when, for all measurable sets `A` and `B`, the Cesàro means of
`|μ(A ∩ T⁻ⁿ B) - μ(A) μ(B)|` tend to `0`. -/
theorem weakMixing_iff_tendsto_cesaro (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0) :=
  ⟨fun h _ _ hA hB ↦ tendsto_cesaro_of_spectralMeasure hT (fun _ hf ↦
    spectralMeasure_singleton_eq_zero hT (fun _ _ ↦ h.exists_ae_eq_const_of_hasEigenvector hT) hf)
    hA hB, weakMixing_of_tendsto_cesaro hT⟩

/-- **The eigenfunction criterion for weak mixing.** A map preserving a probability measure is
weakly mixing exactly when every eigenvector of its Koopman operator on `L²(μ; ℂ)` is almost
everywhere constant. -/
theorem weakMixing_iff_hasEigenvector_ae_const (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ (c : ℂ) (f : Lp ℂ 2 μ),
      HasEigenvector (Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap c f →
        ∃ a : ℂ, (f : X → ℂ) =ᵐ[μ] fun _ ↦ a :=
  ⟨fun h _ _ ↦ h.exists_ae_eq_const_of_hasEigenvector hT, fun h ↦ weakMixing_of_tendsto_cesaro hT
    fun _ _ ↦ tendsto_cesaro_of_spectralMeasure hT fun _ ↦ spectralMeasure_singleton_eq_zero hT h⟩

/-- **The spectral criterion for weak mixing.** A map preserving a probability measure is weakly
mixing exactly when every `f ∈ L²(μ; ℂ)` of integral `0` has an atomless spectral measure: a finite
measure `σ` on the circle with `∫ zⁿ dσ(z) = ⟪f, Uⁿ f⟫` for the Koopman isometry `U f = f ∘ T`. -/
theorem weakMixing_iff_exists_atomless_spectralMeasure (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 →
      ∃ σ : Measure Circle, IsFiniteMeasure σ ∧
        (∀ n : ℕ, ∫ z, (z : ℂ) ^ n ∂σ =
          ⟪f, ((Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap ^ n) f⟫_ℂ) ∧
        ∀ z : Circle, σ {z} = 0 := by
  simp only [← LinearIsometry.toLinearMap_pow, LinearIsometry.coe_toLinearMap,
    LinearIsometry.exists_isFiniteMeasure_integral_pow_eq_and_iff (H := Lp ℂ 2 μ)
      (Lp.compMeasurePreservingₗᵢ ℂ T hT) _
      fun σ ↦ ∀ z, σ {z} = 0]
  exact ⟨fun h _ hf ↦ spectralMeasure_singleton_eq_zero hT
      (fun _ _ ↦ h.exists_ae_eq_const_of_hasEigenvector hT) hf,
    fun h ↦ weakMixing_of_tendsto_cesaro hT fun _ _ ↦ tendsto_cesaro_of_spectralMeasure hT h⟩

end WeakMixing

/-! ### Strong mixing -/

section Mixing

variable [IsProbabilityMeasure μ]

/-- For a strongly mixing map the correlations of a complex function of integral `0` with itself
tend to `0`. -/
private theorem tendsto_inner_pow_of_mixing (hT : MeasurePreserving T μ μ)
    (h : IsMixingOfOrder T μ 1) {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) :
    Tendsto (fun n : ℕ ↦ ⟪f, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f⟫_ℂ) atTop (𝓝 0) := by
  have := hT.measurable.measurableSMul₂_iterateMulAct
  have : SMulInvariantMeasure (IterateMulAct T) X μ := hT.smulInvariantMeasure_iterateMulAct
  have hlim := (isMixingOfOrder_one_iff.1 h).2.tendsto_integral_conj_mul (Lp.memLp f) (Lp.memLp f)
  rw [hf, map_zero, zero_mul, tendsto_map'_iff] at hlim
  refine hlim.congr fun n ↦ ?_
  have hiter : ⇑((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f) =ᵐ[μ] f ∘ T^[n] := by
    rw [LinearIsometry.coe_pow, Lp.coe_compMeasurePreservingₗᵢ,
      Lp.compMeasurePreserving_iterate hT n]
    exact Lp.coeFn_compMeasurePreserving f (hT.iterate n)
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hiter] with x hx
  simp [hx, RCLike.inner_apply, mul_comm]

/-- **The spectral criterion for strong mixing.** A map preserving a probability measure is strongly
mixing, that is, `μ(A ∩ T⁻ⁿ B) → μ(A) μ(B)` for all measurable sets, exactly when the spectral
measure of every `f ∈ L²(μ; ℂ)` of integral `0` is a Rajchman measure: its moments
`∫ zⁿ dσ(z) = ⟪f, Uⁿ f⟫` tend to `0`. -/
theorem mixing_iff_exists_rajchman_spectralMeasure (hT : MeasurePreserving T μ μ) :
    IsMixingOfOrder T μ 1 ↔
    ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 → ∃ σ : Measure Circle, IsFiniteMeasure σ ∧
      (∀ n : ℕ, ∫ z, (z : ℂ) ^ n ∂σ =
        ⟪f, ((Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap ^ n) f⟫_ℂ) ∧
      Tendsto (fun n : ℕ ↦ ∫ z, (z : ℂ) ^ n ∂σ) atTop (𝓝 0) := by
  simp only [← LinearIsometry.toLinearMap_pow, LinearIsometry.coe_toLinearMap,
    LinearIsometry.exists_isFiniteMeasure_integral_pow_eq_and_iff (H := Lp ℂ 2 μ)
      (Lp.compMeasurePreservingₗᵢ ℂ T hT) _
      fun σ ↦ Tendsto (fun n : ℕ ↦ ∫ z, (z : ℂ) ^ n ∂σ) atTop (𝓝 0),
    LinearIsometry.integral_pow_spectralMeasure]
  refine ⟨fun h _ ↦ tendsto_inner_pow_of_mixing hT h, fun h ↦ isMixingOfOrder_one_iff.2
    ⟨hT, mixingAlong_iterateMulAct_iff.2 fun A B hA hB ↦ ?_⟩⟩
  have hlim := tendsto_inner_of_forall_mem (H := Lp ℂ 2 μ) (l := atTop)
    (fun n : ℕ ↦ ((Lp.compMeasurePreservingₗᵢ ℂ T hT) ^ n).toLinearMap)
    (fun v hv ↦ h v (Measure.mem_meanZeroL2_iff.1 hv))
    (centeredIndicator_mem hB) (centeredIndicator_mem hA)
  simp only [LinearIsometry.coe_toLinearMap, inner_centeredIndicator hT hA hB] at hlim
  exact tendsto_sub_nhds_zero_iff.1 (by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp hlim)

end Mixing

end TauCeti
