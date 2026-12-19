/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.FiniteDimensional
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex

/-!
# Classical approximations of `P ⊗ 1` and `1 ⊗ Q` in the Sobolev norms of `M × N`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). Let `E₀`, `E₁` be
smooth complex bundles over `M` and `F` one over `N`. A chart term `Op_e(a)` of an operator
`P : Γ(E₀) → Γ(E₁)`, localized in a chart `e'` of `N` by a cutoff `θ`, acts on pure tensors by
`s ⊠ u ↦ Op_e(a) s ⊠ θ u`. In the readings of the product chart `c`, this term is
`O(ε ^ m)`-close to the chart quantization `Q_ε` in `c` of the lift of `a ⊗ 1` cut off near the
axis of the first factor
(`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`).
This file carries that comparison to the Sobolev spaces `H^r(M × N; E₀ ⊠ F)` of any chart and frame
data of `M × N` (`TauCeti.sectionChartReading`), and sums it over the charts of `P` and a partition
of unity on `N`. The same is done for the chart terms `s ⊠ u ↦ θ s ⊠ Op_{e'}(b) u` of `1 ⊗ Q`.

* **One chart term**
  (`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le`).
  For `m ≥ 0` and charts `e`, `e'` whose sources lie in the base sets of the frames, there is `C`
  such that for every pure tensor `σ = s ⊠ u`,

  `‖Op_e(a) s ⊠ θ u - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

  uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`.
* **The sum over the charts**
  (`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le`).
  Let `Op_{eᵢ}(aᵢ)` be finitely many chart quantizations and `θⱼ` cutoffs in charts `e'ⱼ` of `N`
  whose pullbacks add up to `1`. Then the classical operator `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` on `M × N`
  satisfies the same estimate against `(∑ᵢ Op_{eᵢ}(aᵢ)) s ⊠ u`. On a compact `M` every classical
  operator `P` is such a sum up to an operator of order `-∞`
  (`exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`),
  with charts whose sources lie in the base sets of the frames, so this compares `P ⊗ 1` with a
  classical operator on `M × N` up to the amplified smoothing remainder.
* **The second factor**
  (`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le`,
  `TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le`).
  The same two estimates hold for `θ s ⊠ Op_{e'}(b) u` and `s ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) u`, with the
  lifts of `1 ⊗ b` cut off near the axis of the second factor and a partition of unity on `M`.

For `m = 1` and `r = 1` this is the bound `C ε` from `H¹(M × N)` to `L²(M × N)` by which the
chart terms of operators of order `1`, amplified to `M × N`, are approximated by classical
operators of order `1` on `M × N`.

Behind these is a transfer from one chart to the manifold
(`TauCeti.exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le`): a section `D` that lives where
a cutoff `Ξ` in a chart `c` is `1` is the chart cut-off section of its reading through `Ξ`
(`TauCeti.eq_chartCutoffSection_sectionCutoffPushforwardSchwartz`), so a bound on the Fourier side
of that reading by the reading of a section `σ` bounds the Sobolev norm of `D` on the manifold by
that of `σ`. The comparisons in the chart are on the Fourier side, with values in projective tensor
products, and are read in the `H^s` norms by
`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier` and
`SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp MeasureTheory
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap FourierTransform

namespace TauCeti

/-! ### Sections localized in a chart -/

section Localized

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE : c.source ⊆ t.baseSet)

/-- **A section localized in a chart is the chart cut-off section of its reading.** Let `Ξ` be a
cutoff in a chart `c` whose source lies in the base set of `t`. A smooth section `D` that vanishes
wherever `Ξ`, read on `M` through `c`, is not `1` is the section `t⁻¹ ((Ξ w) ∘ c)` of its reading
`w = Ξ · t(D ∘ c⁻¹)`. -/
theorem eq_chartCutoffSection_sectionCutoffPushforwardSchwartz
    (Ξ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hD : ∀ x, D x ≠ 0 → c.cutoffPullback hc Ξ 1 x = 1) :
    D = t.chartCutoffSection hc hE Ξ (c.sectionCutoffPushforwardSchwartz hc t Ξ
      ((c.symm_image_tsupport_subset_source Ξ).trans hE) D) := by
  ext x
  by_cases hx : x ∈ c.source
  · rw [t.chartCutoffSection_apply_of_mem hc hE _ _ hx,
      OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply, c.left_inv hx]
    by_cases hDx : D x = 0
    · rw [hDx, map_zero, smul_zero, smul_zero, ← t.symmL_apply (R := ℂ) (hE hx), map_zero]
    · have hΞ : Ξ (c x) = 1 := by
        rw [← c.cutoffPullback_one_apply_of_mem hc _ hx]
        exact hD x hDx
      rw [hΞ, one_smul, one_smul, ← t.symmL_apply (R := ℂ) (hE hx),
        t.symmL_continuousLinearMapAt (hE hx)]
  · rw [t.chartCutoffSection_apply_of_notMem hc hE _ _ hx]
    by_contra hDx
    have h := hD x hDx
    rw [c.cutoffPullback_apply_of_notMem hc _ _ hx] at h
    exact zero_ne_one h

/-- A chart quantization is nonzero only where its output cutoff, read on `M`, is nonzero. -/
theorem cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : M → Type*}
    [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
    [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
    {φ ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ : c.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : c.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M}
    (hx : c.sectionChartQuantization hc t t' φ ψ hφ hψ a s x ≠ 0) :
    c.cutoffPullback hc φ 1 x ≠ 0 := by
  intro h0
  exact hx (by rw [OpenPartialHomeomorph.sectionChartQuantization_apply, h0, zero_smul, map_zero])

end Localized

/-! ### Chart estimates on the Fourier side in the Sobolev norms of the manifold -/

section ChartEstimate

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {ρ' : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ' : ∀ j, tsupport (ρ' j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {T : Trivialization V (π V E)} [MemTrivializationAtlas T]
  {T' : Trivialization W (π W F)} [MemTrivializationAtlas T']
  (hT' : c.source ⊆ T'.baseSet)

/-- **A chart estimate on the Fourier side gives the estimate on the manifold.** Let `c` be a chart
whose source lies in the base set of a frame `T'` of `F`, and `Ξ`, `Ξ'` cutoffs in it, with
`c⁻¹(supp Ξ')` in the base set of a frame `T` of `E`. Read sections of `E` and of `F` with chart
and frame data, those of `E` with cutoffs adding up to `1` and frame cutoffs equal to `1` over
them. There is `K ≥ 0` such that, whenever a smooth
section `D` of `F` vanishes wherever `Ξ`, read on `M`, is not `1`, and its reading through `Ξ` is
bounded on the Fourier side by that of a smooth section `σ` of `E` through `Ξ'`,

`‖⟨ξ⟩ ^ q 𝓕 (Ξ · T'(D ∘ c⁻¹))‖_{L²} ≤ A ‖⟨ξ⟩ ^ r 𝓕 (Ξ' · T(σ ∘ c⁻¹))‖_{L²}`,

then `‖D‖_{H^q(M; F)} ≤ K A ‖σ‖_{H^r(M; E)}`. -/
theorem exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (Ξ Ξ' : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (hΞ' : c.symm '' tsupport Ξ' ⊆ T.baseSet)
    (r q : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (A : ℝ) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯), 0 ≤ A →
      (∀ x, D x ≠ 0 → c.cutoffPullback hc Ξ 1 x = 1) →
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) • 𝓕 (⇑(c.sectionCutoffPushforwardSchwartz
          hc T' Ξ ((c.symm_image_tsupport_subset_source Ξ).trans hT') D)) ξ) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
          𝓕 (⇑(c.sectionCutoffPushforwardSchwartz hc T Ξ' hΞ' σ)) ξ) 2 volume →
      ‖sectionChartReading he' ψ' t' ρ' hρ' b' q D‖ ≤
        K * A * ‖sectionChartReading he ψ t ρ hρ b r σ‖ := by
  -- The section `D` is read back from the chart, the `H^s` norms are compared with their Fourier
  -- side, and the reading of `σ` in the chart is bounded by its norm on `M`.
  obtain ⟨C₁, hC₁, hout⟩ := exists_norm_sectionChartReading_chartCutoffSection_le
    (he := he') (ψ := ψ') (t := t') (ρ := ρ') (hρ := hρ') (b := b') hc hT' Ξ q
  obtain ⟨C₂, hC₂, hB⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier
      (CoordinateSpace n) W q
  obtain ⟨C₄, hC₄, hF⟩ :=
    SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM
      (CoordinateSpace n) V r
  obtain ⟨C₅, hin⟩ := exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (b := b) hψ hρψ hc T Ξ' hΞ' r
  refine ⟨C₁ * C₂ * C₄ * max C₅ 0, by positivity, fun A σ D hA hD hest ↦ ?_⟩
  let w := c.sectionCutoffPushforwardSchwartz hc T' Ξ ((c.symm_image_tsupport_subset_source Ξ).trans
    hT') D
  let w' := c.sectionCutoffPushforwardSchwartz hc T Ξ' hΞ' σ
  have hW : (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) • 𝓕 w ξ) 2 volume).toReal ≤
      A * (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 w' ξ) 2 volume).toReal := by
    simp only [SchwartzMap.fourier_coe] at hest ⊢
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hest).trans_eq ?_
    · simpa only [SchwartzMap.fourier_coe] using
        (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r w' 2 two_ne_zero).eLpNorm_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  have h₅ : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w'‖ ≤
      max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖ :=
    (hin σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₁ : ‖sectionChartReading he' ψ' t' ρ' hρ' b' q D‖ ≤
      C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM q 2 w‖ := by
    rw [eq_chartCutoffSection_sectionCutoffPushforwardSchwartz hc hT' Ξ D hD]
    exact hout w
  calc ‖sectionChartReading he' ψ' t' ρ' hρ' b' q D‖
      ≤ C₁ * (C₂ * (A * (C₄ * (max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖)))) :=
        h₁.trans (mul_le_mul_of_nonneg_left ((hB w).trans (mul_le_mul_of_nonneg_left
          (hW.trans (mul_le_mul_of_nonneg_left ((hF w').trans
            (mul_le_mul_of_nonneg_left h₅ hC₄)) hA)) hC₂)) hC₁)
    _ = _ := by ring

end ChartEstimate

/-! ### Product cutoffs read on `M × N` -/

section ProductCutoff

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)

attribute [local instance] prodEuclideanChartedSpace

omit [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N] [T2Space M]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] in
/-- For cutoffs `φ` and `θ` in charts `e` and `e'` there are cutoffs `Ξ₁` and `Ξ₂` equal to `1` on
their supports, and the product cutoff `Ξ₁ ⊠ Ξ₂` is then `1` on the support of `φ ⊠ θ`. -/
private theorem exists_prodEuclideanCutoff_eqOn_one (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (θ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ (Ξ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (Ξ₂ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
      (∀ y ∈ tsupport φ, Ξ₁ y = 1) ∧ (∀ y ∈ tsupport θ, Ξ₂ y = 1) ∧
        EqOn (e.prodEuclideanCutoff e' Ξ₁ Ξ₂) 1 (support (e.prodEuclideanCutoff e' φ θ)) := by
  obtain ⟨Ξ₁, hΞ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) fun _ : Unit ↦ φ
  obtain ⟨Ξ₂, hΞ₂⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) fun _ : Unit ↦ θ
  refine ⟨Ξ₁ (), Ξ₂ (), hΞ₁ (), hΞ₂ (), fun z hz ↦ ?_⟩
  rw [mem_support, OpenPartialHomeomorph.prodEuclideanCutoff_apply] at hz
  rw [OpenPartialHomeomorph.prodEuclideanCutoff_apply, Pi.one_apply,
    hΞ₁ () _ (subset_tsupport _ (left_ne_zero_of_mul hz)),
    hΞ₂ () _ (subset_tsupport _ (right_ne_zero_of_mul hz)), mul_one]

/-- If cutoffs `Ξ₁` and `Ξ₂` equal `1` on the supports of `φ` and `θ`, then their product cutoff,
read on `M × N`, equals `1` wherever those of `φ` and `θ`, read on `M` and `N`, do not vanish. -/
private theorem cutoffPullback_prodEuclideanCutoff_eq_one {φ Ξ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {θ Ξ₂ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hΞ₁ : ∀ y ∈ tsupport φ, Ξ₁ y = 1)
    (hΞ₂ : ∀ y ∈ tsupport θ, Ξ₂ y = 1) {p : M × N} (hφ : e.cutoffPullback he φ 1 p.1 ≠ 0)
    (hθ : e'.cutoffPullback he' θ 1 p.2 ≠ 0) :
    (e.prodEuclidean e').cutoffPullback
      (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
      (e.prodEuclideanCutoff e' Ξ₁ Ξ₂) 1 p = 1 := by
  have h₁ : p.1 ∈ e.source := by
    by_contra h
    exact hφ (e.cutoffPullback_apply_of_notMem he _ _ h)
  have h₂ : p.2 ∈ e'.source := by
    by_contra h
    exact hθ (e'.cutoffPullback_apply_of_notMem he' _ _ h)
  rw [e.cutoffPullback_one_apply_of_mem he _ h₁] at hφ
  rw [e'.cutoffPullback_one_apply_of_mem he' _ h₂] at hθ
  rw [OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply he he',
    e.cutoffPullback_one_apply_of_mem he _ h₁, e'.cutoffPullback_one_apply_of_mem he' _ h₂,
    hΞ₁ _ (subset_tsupport _ hφ), hΞ₂ _ (subset_tsupport _ hθ), mul_one]

end ProductCutoff

/-! ### Chart terms of `P ⊗ 1` in the Sobolev norms of `M × N` -/

section Fst

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, AddCommGroup (F y)]
  [∀ y, Module ℝ (F y)] [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)]
  [FiberBundle G F] [VectorBundle ℝ G F] [VectorBundle ℂ G F]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G) (π _ (ExternalTensor ℂ E₀ F))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G) (π _ (ExternalTensor ℂ E₁ F))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G)}

omit [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [∀ y, Module ℝ (F y)] [VectorBundle ℝ G F] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] in
/-- The source of a product chart lies in the base set of the product of trivializations whose
base sets contain the sources of the factor charts. -/
theorem _root_.Bundle.Trivialization.prodEuclidean_source_subset_baseSet_externalTensor
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {E : M → Type*}
    [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {τ : Trivialization G (π G F)}
    [MemTrivializationAtlas τ] (hE : e.source ⊆ t.baseSet) (hτ : e'.source ⊆ τ.baseSet) :
    (e.prodEuclidean e').source ⊆ (t.externalTensor ℂ τ).baseSet := by
  rw [OpenPartialHomeomorph.prodEuclidean_source, Trivialization.baseSet_externalTensor]
  exact prod_mono hE hτ

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t₀ : Trivialization V₀ (π V₀ E₀)} [MemTrivializationAtlas t₀]
  {t₁ : Trivialization V₁ (π V₁ E₁)} [MemTrivializationAtlas t₁]
  {τ : Trivialization G (π G F)} [MemTrivializationAtlas τ]

/-- **One chart term of `P ⊗ 1` in the Sobolev norms of `M × N`.** Let `Op_e(a)` be the chart
quantization of a symbol `a` of order `m ≥ 0` in a chart `e` of `M` and frames `t₀`, `t₁`, with
cutoffs `φ`, `ψ`, and let `θ`, `θ'` be cutoffs in a chart `e'` of `N` with `θ' = 1` on the support
of `θ`, where the sources of `e` and `e'` lie in the base sets of the frames `t₀`, `t₁` and `τ`.
Let `Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'`, with cutoffs
`φ ⊠ θ` and `ψ ⊠ θ'`, of the lift of `a ⊗ 1` cut off near the axis of the first factor
(`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` of order
`m` on `M × N`. Read sections of `E₀ ⊠ F` and of `E₁ ⊠ F` with any chart and frame data of
`M × N`, those of `E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over
them. For every real `r` there is `C` such that, for every pure tensor `σ = s ⊠ u` and
`σ' = Op_e(a) s ⊠ θ u`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) (hE₀ : e.source ⊆ t₀.baseSet) (hE₁ : e.source ⊆ t₁.baseSet)
    (hτ : e'.source ⊆ τ.baseSet) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (a : ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (e.sectionChartQuantization he t₀ t₁ φ ψ
          ((e.symm_image_tsupport_subset_source φ).trans hE₁)
          ((e.symm_image_tsupport_subset_source ψ).trans hE₀) a s p.1 ⊗ₜ[ℂ]
          (e'.cutoffPullback he' θ 1 p.2 • u p.2) : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t₀.externalTensor ℂ τ) (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ)
            (e.prodEuclideanCutoff e' ψ θ')
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ))
            ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `φ ⊠ θ` and `Ξ' = Ψ₁ ⊠ Θ₂` equal to `1`
  -- on that of `ψ ⊠ θ'`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := exists_prodEuclideanCutoff_eqOn_one φ θ
  obtain ⟨Ψ₁, Θ₂, -, -, hΞ'1⟩ := exists_prodEuclideanCutoff_eqOn_one ψ θ'
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Ψ₁ Θ₂
  have hΞE : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₁E
  have hΞ'E : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t₀.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le
    he he' t₀ t₁ τ hm ((e.symm_image_tsupport_subset_source φ).trans hE₁)
    ((e.symm_image_tsupport_subset_source ψ).trans hE₀)
    ((e'.symm_image_tsupport_subset_source θ').trans hτ) hθθ' hΞE hΞ1 hΞ'E hΞ'1 a r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (he := hc₀) (ψ := ψ₀) (t := T₀) (ρ := ρ₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (ψ' := ψ₁)
    (t' := T₁) (ρ' := ρ₁) (hρ' := hρ₁) (b' := b₁) hc hc₁E hψ₀ hρψ₀ Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  refine (hKest _ σ _ (by positivity) (fun p hp ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq
    (by ring)
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  rw [ContMDiffSection.coe_sub, Pi.sub_apply] at hp
  by_cases h : σ' p = 0
  · rw [h, zero_sub, neg_ne_zero, OpenPartialHomeomorph.sectionChartQuantization_apply] at hp
    have h₀ : (e.prodEuclidean e').cutoffPullback hc (e.prodEuclideanCutoff e' φ θ) 1 p ≠ 0 :=
      fun h₀ ↦ hp (by rw [h₀, zero_smul, map_zero])
    rw [OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply he he'] at h₀
    exact cutoffPullback_prodEuclideanCutoff_eq_one he he' hΞ₁ hΞ₂
      (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)
  · rw [hσ'] at h
    have h₁ : e.sectionChartQuantization he t₀ t₁ φ ψ _ _ a s p.1 ≠ 0 := fun h₀ ↦
      h (by rw [h₀]; exact ExternalTensor.zero_tmul _)
    have h₂ : e'.cutoffPullback he' θ 1 p.2 ≠ 0 := fun h₀ ↦
      h (by rw [h₀, zero_smul]; exact ExternalTensor.tmul_zero _)
    exact cutoffPullback_prodEuclideanCutoff_eq_one he he' hΞ₁ hΞ₂
      (cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero he _ _ a s h₁) h₂

/-- **The chart terms of `P ⊗ 1` summed, in the Sobolev norms of `M × N`.** Let `Op_{eᵢ}(aᵢ)` be
finitely many chart quantizations of symbols `aᵢ` of order `m ≥ 0` in charts `eᵢ` of `M` and
frames `t₀ᵢ`, `t₁ᵢ`, and let `θⱼ` be cutoffs in charts `e'ⱼ` of `N` whose pullbacks add up to
`1`, with `θ'ⱼ = 1` on the support of `θⱼ`, where the sources of the charts lie in the base sets of
the frames. Let `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` be the sum of the chart quantizations in the product charts
`eᵢ.prodEuclidean e'ⱼ`, with cutoffs `φᵢ ⊠ θⱼ` and `ψᵢ ⊠ θ'ⱼ`, of the lifts of `aᵢ ⊗ 1` cut off
near the axis of the first factor, a classical operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` of order `m` on
`M × N`. Read sections of `E₀ ⊠ F` and of `E₁ ⊠ F` with any chart and frame data of `M × N`, those
of `E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. For every real
`r` there is `C` such that, for every pure tensor `σ = s ⊠ u` and `σ' = (∑ᵢ Op_{eᵢ}(aᵢ)) s ⊠ u`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ]
          u p.2 : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e i).prodEuclidean (e' j)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
            ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
            ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
            ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
            (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
      (he ij.1) (he' ij.2) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE₀ ij.1) (hE₁ ij.1) (hτ ij.2) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (a ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = Op_{eᵢ}(aᵢ) s ⊠ θⱼ u` of `σ'`, as smooth sections of `E₁ ⊠ F`.
  set σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
      ExternalTensor ℂ E₁ F⟯ := fun ij ↦
    (((e ij.1).sectionChartQuantization (he ij.1) (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1)
        s).externalTensorComplex
      ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 • u)).prodEuclideanChartedSpace
    with hσ''
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p = ((e ij.1).sectionChartQuantization (he ij.1)
      (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1) s p.1 ⊗ₜ[ℂ]
        ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 p.2 • u p.2) :
        ExternalTensor ℂ E₁ F p) := by
    rw [hσ'', ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_lhs => rw [← one_smul ℝ (u p.2), ← hθ p.2, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.sum_tmul]
    simp_rw [ExternalTensor.tmul_sum]
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

end Fst

/-! ### Chart terms of `1 ⊗ Q` in the Sobolev norms of `M × N` -/

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℝ (F₁ y)] [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)]
  [FiberBundle G₁ F₁] [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V G₀) (π _ (ExternalTensor ℂ E F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V G₁) (π _ (ExternalTensor ℂ E F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V G₁)}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {τ₀ : Trivialization G₀ (π G₀ F₀)} [MemTrivializationAtlas τ₀]
  {τ₁ : Trivialization G₁ (π G₁ F₁)} [MemTrivializationAtlas τ₁]

/-- **One chart term of `1 ⊗ Q` in the Sobolev norms of `M × N`.** Let `Op_{e'}(b)` be the chart
quantization of a symbol `b` of order `m ≥ 0` in a chart `e'` of `N` and frames `τ₀`, `τ₁`, with
cutoffs `φ`, `ψ`, and let `θ`, `θ'` be cutoffs in a chart `e` of `M` with `θ' = 1` on the support
of `θ`, where the sources of `e` and `e'` lie in the base sets of the frames `t`, `τ₀` and `τ₁`.
Let `Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'`, with cutoffs
`θ ⊠ φ` and `θ' ⊠ ψ`, of the lift of `1 ⊗ b` cut off near the axis of the second factor
(`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E ⊠ F₀) → Γ(E ⊠ F₁)` of order
`m` on `M × N`. Read sections of `E ⊠ F₀` and of `E ⊠ F₁` with any chart and frame data of
`M × N`, those of `E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over
them. For every real `r` there is `C` such that, for every pure tensor `σ = s ⊠ u` and
`σ' = θ s ⊠ Op_{e'}(b) u`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) (hE : e.source ⊆ t.baseSet) (hτ₀ : e'.source ⊆ τ₀.baseSet)
    (hτ₁ : e'.source ⊆ τ₁.baseSet) (φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (b : ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = ((e.cutoffPullback he θ 1 p.1 • s p.1) ⊗ₜ[ℂ]
          e'.sectionChartQuantization he' τ₀ τ₁ φ ψ
            ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
            ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀) b u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t.externalTensor ℂ τ₀) (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ)
            (e.prodEuclideanCutoff e' θ' ψ)
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀))
            ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `θ ⊠ φ` and `Ξ' = Θ₁ ⊠ Ψ₂` equal to `1`
  -- on that of `θ' ⊠ ψ`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := exists_prodEuclideanCutoff_eqOn_one θ φ
  obtain ⟨Θ₁, Ψ₂, -, -, hΞ'1⟩ := exists_prodEuclideanCutoff_eqOn_one θ' ψ
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Θ₁ Ψ₂
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_lTensor_le
    he he' t τ₀ τ₁ hm ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
    ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀)
    ((e.symm_image_tsupport_subset_source θ').trans hE) hθθ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ).trans hc₁E) hΞ1
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ').trans hc₀E) hΞ'1 b r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (he := hc₀) (ψ := ψ₀) (t := T₀) (ρ := ρ₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (ψ' := ψ₁)
    (t' := T₁) (ρ' := ρ₁) (hρ' := hρ₁) (b' := b₁) hc hc₁E hψ₀ hρψ₀ Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  refine (hKest _ σ _ (by positivity) (fun p hp ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq
    (by ring)
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  rw [ContMDiffSection.coe_sub, Pi.sub_apply] at hp
  by_cases h : σ' p = 0
  · rw [h, zero_sub, neg_ne_zero, OpenPartialHomeomorph.sectionChartQuantization_apply] at hp
    have h₀ : (e.prodEuclidean e').cutoffPullback hc (e.prodEuclideanCutoff e' θ φ) 1 p ≠ 0 :=
      fun h₀ ↦ hp (by rw [h₀, zero_smul, map_zero])
    rw [OpenPartialHomeomorph.cutoffPullback_prodEuclideanCutoff_one_apply he he'] at h₀
    exact cutoffPullback_prodEuclideanCutoff_eq_one he he' hΞ₁ hΞ₂
      (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)
  · rw [hσ'] at h
    have h₁ : e.cutoffPullback he θ 1 p.1 ≠ 0 := fun h₀ ↦
      h (by rw [h₀, zero_smul]; exact ExternalTensor.zero_tmul _)
    have h₂ : e'.sectionChartQuantization he' τ₀ τ₁ φ ψ _ _ b u p.2 ≠ 0 := fun h₀ ↦
      h (by rw [h₀]; exact ExternalTensor.tmul_zero _)
    exact cutoffPullback_prodEuclideanCutoff_eq_one he he' hΞ₁ hΞ₂ h₁
      (cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero he' _ _ b u h₂)

/-- **The chart terms of `1 ⊗ Q` summed, in the Sobolev norms of `M × N`.** Let `Op_{e'ᵢ}(bᵢ)` be
finitely many chart quantizations of symbols `bᵢ` of order `m ≥ 0` in charts `e'ᵢ` of `N` and
frames `τ₀ᵢ`, `τ₁ᵢ`, and let `θⱼ` be cutoffs in charts `eⱼ` of `M` whose pullbacks add up to `1`,
with `θ'ⱼ = 1` on the support of `θⱼ`, where the sources of the charts lie in the base sets of the
frames. Let `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` be the sum of the chart quantizations in the product charts
`eⱼ.prodEuclidean e'ᵢ`, with cutoffs `θⱼ ⊠ φᵢ` and `θ'ⱼ ⊠ ψᵢ`, of the lifts of `1 ⊗ bᵢ` cut off
near the axis of the second factor, a classical operator `Γ(E ⊠ F₀) → Γ(E ⊠ F₁)` of order `m` on
`M × N`. Read sections of `E ⊠ F₀` and of `E ⊠ F₁` with any chart and frame data of `M × N`, those
of `E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. For every real
`r` there is `C` such that, for every pure tensor `σ = s ⊠ u` and `σ' = s ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) u`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e j).prodEuclidean (e' i)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
            ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
            ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
            ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
            (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
      (he ij.2) (he' ij.1) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE ij.2) (hτ₀ ij.1) (hτ₁ ij.1) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (b ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = θⱼ s ⊠ Op_{e'ᵢ}(bᵢ) u` of `σ'`, as smooth sections of `E ⊠ F₁`.
  let σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
      ExternalTensor ℂ E F₁⟯ := fun ij ↦
    (((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 • s).externalTensorComplex
      ((e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1)
        u)).prodEuclideanChartedSpace
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p =
      ((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 p.1 • s p.1) ⊗ₜ[ℂ]
        (e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1) u p.2 :=
    -- `rw` leaves the two sides equal up to unfolding the instances of the scalar actions.
    by rw [ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]; rfl
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_lhs => rw [← one_smul ℝ (s p.1), ← hθ p.1, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.tmul_sum]
    simp_rw [ExternalTensor.sum_tmul]
    rfl
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

end Snd

end TauCeti
