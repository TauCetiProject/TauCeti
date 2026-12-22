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
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Operator.LinearIsometry.Pow
import TauCeti.Analysis.SpecificLimits.Cesaro.Density
import TauCeti.Dynamics.Ergodic.Action.Mixing.L2
import TauCeti.Dynamics.Ergodic.WeakMixing.Product
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Group.Circle.Wiener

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
   and polarizing, `N⁻¹ ∑_{n < N} |⟪g, Uⁿ f⟫| → 0` for all `f`, `g` of integral `0`. Apply this to
   `1_B - μ(B)` and `1_A - μ(A)`.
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

/-! ### Correlations of a linear isometry -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H)

/-- Polarization: the correlation of two vectors is at most a quarter of the sum of the correlations
of the vectors `f ± g` and `f ± i g` with themselves. -/
private theorem norm_inner_pow_le (n : ℕ) (f g : H) :
    ‖⟪g, (U ^ n) f⟫_ℂ‖ ≤ (‖⟪f + g, (U ^ n) (f + g)⟫_ℂ‖ + ‖⟪f - g, (U ^ n) (f - g)⟫_ℂ‖ +
      ‖⟪f + Complex.I • g, (U ^ n) (f + Complex.I • g)⟫_ℂ‖ +
      ‖⟪f - Complex.I • g, (U ^ n) (f - Complex.I • g)⟫_ℂ‖) / 4 :=
  (U ^ n).toLinearMap.norm_inner_le_add g f

/-- If the correlations `⟪v, Uⁿ v⟫` of every `v ∈ K` tend to `0` along a sequence of averages, or
along `n → ∞`, so do the correlations of any two vectors of `K`. Here `L N a` is the average. -/
private theorem tendsto_norm_inner_pow_of_forall_mem {K : Submodule ℂ H} {L : ℕ → (ℕ → ℝ) → ℝ}
    (hL0 : ∀ N a, (∀ n, 0 ≤ a n) → 0 ≤ L N a) (hLmono : ∀ N a b, (∀ n, a n ≤ b n) → L N a ≤ L N b)
    (hLadd : ∀ N a b, L N (fun n ↦ a n + b n) = L N a + L N b)
    (hLdiv : ∀ N a, L N (fun n ↦ a n / 4) = L N a / 4)
    (h : ∀ v ∈ K, Tendsto (fun N ↦ L N fun n ↦ ‖⟪v, (U ^ n) v⟫_ℂ‖) atTop (𝓝 0))
    {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun N ↦ L N fun n ↦ ‖⟪g, (U ^ n) f⟫_ℂ‖) atTop (𝓝 0) := by
  have hIg := K.smul_mem Complex.I hg
  have hlim := ((((h _ (K.add_mem hf hg)).add (h _ (K.sub_mem hf hg))).add
    (h _ (K.add_mem hf hIg))).add (h _ (K.sub_mem hf hIg))).div_const 4
  simp only [add_zero, zero_div] at hlim
  refine squeeze_zero (fun N ↦ hL0 N _ fun n ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  exact (hLmono N _ _ fun n ↦ norm_inner_pow_le U n f g).trans_eq (by simp only [hLdiv, hLadd])

/-- If the spectral measures of the vectors of a subspace have no atoms, the correlations of any two
of its vectors tend to `0` in Cesàro mean. -/
private theorem tendsto_cesaro_norm_inner_pow {K : Submodule ℂ H}
    (h : ∀ v ∈ K, ∀ z, U.spectralMeasure v {z} = 0) {f g : H} (hf : f ∈ K) (hg : g ∈ K) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖⟪g, (U ^ n) f⟫_ℂ‖) atTop (𝓝 0) := by
  refine tendsto_norm_inner_pow_of_forall_mem U
    (L := fun N a ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n)
    (fun N a ha ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ha n))
    (fun N a b hab ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hab n) (by positivity))
    (fun N a b ↦ by rw [Finset.sum_add_distrib, mul_add])
    (fun N a ↦ by rw [← Finset.sum_div, mul_div_assoc]) (fun v hv ↦ ?_) hf hg
  have hW := (Measure.tendsto_average_norm_integral_pow_sq_zero_iff (U.spectralMeasure v)).2
    (h v hv)
  simp only [LinearIsometry.integral_pow_spectralMeasure] at hW
  simpa only [abs_norm] using tendsto_cesaro_abs_of_tendsto_cesaro_sq hW

/-- If the correlations of the vectors of a subspace with themselves tend to `0`, so do the
correlations of any two of its vectors. -/
private theorem tendsto_inner_pow {K : Submodule ℂ H}
    (h : ∀ v ∈ K, Tendsto (fun n : ℕ ↦ ⟪v, (U ^ n) v⟫_ℂ) atTop (𝓝 0)) {f g : H} (hf : f ∈ K)
    (hg : g ∈ K) : Tendsto (fun n : ℕ ↦ ⟪g, (U ^ n) f⟫_ℂ) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| tendsto_norm_inner_pow_of_forall_mem U
    (L := fun n a ↦ a n) (fun n _ ha ↦ ha n) (fun n _ _ hab ↦ hab n) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun v hv ↦ tendsto_zero_iff_norm_tendsto_zero.1 (h v hv)) hf hg

/-- A finite measure whose nonnegative moments are the correlations of `f` is the spectral measure
of `f`. -/
private theorem exists_measure_iff (f : H) (P : Measure Circle → Prop) :
    (∃ σ : Measure Circle, IsFiniteMeasure σ ∧
      (∀ n : ℕ, ∫ z, (z : ℂ) ^ n ∂σ = ⟪f, (U.toLinearMap ^ n) f⟫_ℂ) ∧ P σ) ↔
      P (U.spectralMeasure f) := by
  simp only [← LinearIsometry.toLinearMap_pow, LinearIsometry.coe_toLinearMap]
  refine ⟨fun ⟨σ, hσ, hmom, hP⟩ ↦ (U.eq_spectralMeasure_iff f).2 hmom ▸ hP, fun hP ↦
    ⟨U.spectralMeasure f, inferInstance, U.integral_pow_spectralMeasure f, hP⟩⟩

end Hilbert

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-! ### Correlations of centered indicators -/

section Koopman

variable [IsProbabilityMeasure μ]

/-- The functions of integral `0` are the orthogonal complement of the constants. -/
private theorem mem_orthogonal_const_iff (f : Lp ℂ 2 μ) :
    f ∈ (Submodule.span ℂ {Lp.const 2 μ (1 : ℂ)})ᗮ ↔ ∫ x, f x ∂μ = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_const_one]

/-- The centered indicator `1_A - μ(A)`. -/
private noncomputable def centeredIndicator {A : Set X} (hA : MeasurableSet A) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hA (measure_ne_top μ A) 1 - Lp.const 2 μ (μ.real A : ℂ)

private theorem centeredIndicator_mem {A : Set X} (hA : MeasurableSet A) :
    centeredIndicator (μ := μ) hA ∈ (Submodule.span ℂ {Lp.const 2 μ (1 : ℂ)})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, centeredIndicator, inner_sub_right,
    L2.inner_const_one, L2.inner_const_right, integral_indicatorConstLp,
    integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℂ))]
  simp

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
  -- The first vector is orthogonal to the constants.
  have h0 : ⟪centeredIndicator (μ := μ) hA, Lp.const 2 μ (μ.real B : ℂ)⟫_ℂ = 0 := by
    rw [L2.inner_const_right, (mem_orthogonal_const_iff _).1 (centeredIndicator_mem hA),
      inner_zero_left]
  have hBint : ∫ x, ((Lp.compMeasurePreserving T hT)^[n]
      (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ))) x ∂μ = μ.real B := by
    rw [Lp.compMeasurePreserving_iterate hT n, Lp.indicatorConstLp_compMeasurePreserving,
      integral_indicatorConstLp, (hT.iterate n).measureReal_preimage hB.nullMeasurableSet]
    simp
  conv_lhs => rw [centeredIndicator, centeredIndicator, map_sub, hconst]
  rw [inner_sub_right, ← centeredIndicator, h0, sub_zero, centeredIndicator, inner_sub_left, hiter,
    L2.inner_indicatorConstLp_iterate_compMeasurePreserving hT hA hB, L2.inner_const_left, hBint]
  simp [mul_comm]

end Koopman

/-! ### Weak mixing -/

section WeakMixing

variable [IsProbabilityMeasure μ]

/-- The Koopman eigenvectors of a weakly mixing map are constant. -/
private theorem WeakMixing.exists_ae_eq_const_of_hasEigenvector (h : WeakMixing T μ)
    (hT : MeasurePreserving T μ μ) {c : ℂ} {f : Lp ℂ 2 μ}
    (hf : HasEigenvector (Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap c f) :
    ∃ a : ℂ, (f : X → ℂ) =ᵐ[μ] fun _ ↦ a := by
  have hc : ‖c‖ = 1 := by
    have hnorm := (Lp.compMeasurePreservingₗᵢ ℂ T hT).norm_map f
    rw [← LinearIsometry.coe_toLinearMap, hf.apply_eq_smul, norm_smul] at hnorm
    exact (mul_eq_right₀ (norm_ne_zero_iff.2 hf.2)).1 hnorm
  exact h.exists_ae_eq_const_of_comp_ae_eq_mul (Lp.aestronglyMeasurable f) hc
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
  have hlim := tendsto_cesaro_norm_inner_pow (H := Lp ℂ 2 μ) (Lp.compMeasurePreservingₗᵢ ℂ T hT)
    (fun v hv ↦ h v ((mem_orthogonal_const_iff v).1 hv))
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
  simp only [exists_measure_iff (H := Lp ℂ 2 μ) (Lp.compMeasurePreservingₗᵢ ℂ T hT) _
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
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B)))
    {f : Lp ℂ 2 μ} (hf : ∫ x, f x ∂μ = 0) :
    Tendsto (fun n : ℕ ↦ ⟪f, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f⟫_ℂ) atTop (𝓝 0) := by
  have : MeasurableConstSMul (IterateMulAct T) X := ⟨fun n ↦ hT.measurable.iterate n.val⟩
  have : SMulInvariantMeasure (IterateMulAct T) X μ := hT.smulInvariantMeasure_iterateMulAct
  have hmix := mixingAlong_iterateMulAct_iff.2 fun A B hA hB ↦ h A B hA hB
  have hfi : Integrable f μ := (Lp.memLp f).integrable one_le_two
  -- The four correlations of the real and imaginary parts of `f` tend to `0`.
  have hre : MemLp (fun x ↦ (f x).re) 2 μ := (Lp.memLp f).re
  have him : MemLp (fun x ↦ (f x).im) 2 μ := (Lp.memLp f).im
  have hre0 : ∫ x, (f x).re ∂μ = 0 := by
    simpa [hf] using integral_re (𝕜 := ℂ) hfi
  have him0 : ∫ x, (f x).im ∂μ = 0 := by
    simpa [hf] using integral_im (𝕜 := ℂ) hfi
  have hcorr {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hu0 : ∫ x, u x ∂μ = 0) :
      Tendsto (fun n : ℕ ↦ ∫ x, u x * v (T^[n] x) ∂μ) atTop (𝓝 0) := by
    have := hmix.tendsto_integral_mul hu hv
    rw [hu0, zero_mul, tendsto_map'_iff] at this
    exact this
  have hint {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (n : ℕ) :
      Integrable (fun x ↦ ((u x * v (T^[n] x) : ℝ) : ℂ)) μ :=
    (hu.integrable_mul (hv.comp_measurePreserving (hT.iterate n))).ofReal
  have hinner (n : ℕ) : ⟪f, (Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f⟫_ℂ =
      ((∫ x, (f x).re * (f (T^[n] x)).re ∂μ : ℝ) + (∫ x, (f x).im * (f (T^[n] x)).im ∂μ : ℝ)) +
        ((∫ x, (f x).re * (f (T^[n] x)).im ∂μ : ℝ) - (∫ x, (f x).im * (f (T^[n] x)).re ∂μ : ℝ)) *
          Complex.I := by
    have hiter : ⇑((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f) =ᵐ[μ] f ∘ T^[n] := by
      rw [LinearIsometry.coe_pow, Lp.coe_compMeasurePreservingₗᵢ,
        Lp.compMeasurePreserving_iterate hT n]
      exact Lp.coeFn_compMeasurePreserving f (hT.iterate n)
    have hsum := integral_add ((hint hre hre n).add (hint him him n))
      (((hint hre him n).sub (hint him hre n)).mul_const Complex.I)
    simp only [Pi.add_apply, Pi.sub_apply] at hsum
    rw [integral_add (hint hre hre n) (hint him him n), integral_mul_const,
      integral_sub (hint hre him n) (hint him hre n)] at hsum
    simp only [integral_complex_ofReal] at hsum
    rw [← hsum, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hiter] with x hx
    rw [hx]
    apply Complex.ext <;> simp [RCLike.inner_apply] <;> ring
  simp only [hinner]
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp (hcorr hre hre hre0)).add
    ((Complex.continuous_ofReal.tendsto _).comp (hcorr him him him0)) |>.add
    ((((Complex.continuous_ofReal.tendsto _).comp (hcorr hre him hre0)).sub
      ((Complex.continuous_ofReal.tendsto _).comp (hcorr him hre him0))).mul_const Complex.I)
  simpa [Function.comp_def] using hlim

/-- **The spectral criterion for strong mixing.** For a map preserving a probability measure,
`μ(A ∩ T⁻ⁿ B) → μ(A) μ(B)` for all measurable sets exactly when the spectral measure of every
`f ∈ L²(μ; ℂ)` of integral `0` is a Rajchman measure: its moments `∫ zⁿ dσ(z) = ⟪f, Uⁿ f⟫` tend to
`0`. -/
theorem mixing_iff_exists_rajchman_spectralMeasure (hT : MeasurePreserving T μ μ) :
    (∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) ↔
    ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 → ∃ σ : Measure Circle, IsFiniteMeasure σ ∧
      (∀ n : ℕ, ∫ z, (z : ℂ) ^ n ∂σ =
        ⟪f, ((Lp.compMeasurePreservingₗᵢ ℂ T hT).toLinearMap ^ n) f⟫_ℂ) ∧
      Tendsto (fun n : ℕ ↦ ∫ z, (z : ℂ) ^ n ∂σ) atTop (𝓝 0) := by
  simp only [exists_measure_iff (H := Lp ℂ 2 μ) (Lp.compMeasurePreservingₗᵢ ℂ T hT) _
    fun σ ↦ Tendsto (fun n : ℕ ↦ ∫ z, (z : ℂ) ^ n ∂σ) atTop (𝓝 0),
    LinearIsometry.integral_pow_spectralMeasure]
  refine ⟨fun h _ ↦ tendsto_inner_pow_of_mixing hT h, fun h A B hA hB ↦ ?_⟩
  have hlim := tendsto_inner_pow (H := Lp ℂ 2 μ) (Lp.compMeasurePreservingₗᵢ ℂ T hT)
    (fun v hv ↦ h v ((mem_orthogonal_const_iff v).1 hv))
    (centeredIndicator_mem hB) (centeredIndicator_mem hA)
  simp only [inner_centeredIndicator hT hA hB] at hlim
  exact tendsto_sub_nhds_zero_iff.1 (by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp hlim)

end Mixing

end TauCeti
