/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Schwartz
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The `W^{k,p}` norm of smooth sections through cut-off chart readings

Let `M` be a smooth manifold modelled on `ℝⁿ`, `V → M` a smooth complex vector bundle with
finite-dimensional model fibre `V₀`, regarded as a real vector bundle, and `A` a finite bundle
atlas, so that `M` is compact. Sections of `V` have two kinds of Sobolev norms.

* The Sobolev space `W^{k,p}(V)` of `TauCeti.SobolevSection A volume p k` measures a section
  through the weak derivatives of its real coordinates `A.coord i s` on the chart images
  `A.image i`.
* The Sobolev estimates for pseudodifferential operators between bundles read a smooth section `s`
  through cutoffs `ψ` in charts `e`, trivializations `t` with cutoffs `ρ` and complex-linear
  functionals `ℓ` on `V₀`, as the complex Schwartz functions `ψ · (ρ ℓ(t s) ∘ e⁻¹)`
  (`OpenPartialHomeomorph.cutoffPushforwardSchwartz` of `Bundle.Trivialization.cutoffFrameCoeff`),
  and measure them in Mathlib's Bessel-potential spaces `H^{k,p}(ℝⁿ, ℂ)`.

For `1 < p < ∞` these agree on smooth sections when the readings use the charts and
trivializations of `A`:

* `TauCeti.SobolevSection.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection`:
  readings through cutoffs `ψᵢ` supported in the chart images `A.image i` are bounded by the
  `W^{k,p}` norm, `∑ᵢⱼ ‖ψᵢ · (ρᵢ ℓⱼ(tᵢ s) ∘ eᵢ⁻¹)‖_{H^{k,p}} ≤ C ‖s‖_{W^{k,p}}`;
* `TauCeti.SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM`:
  conversely, readings through cutoffs `φᵢ` equal to `1` on the chart images, with `χᵢ = 1` on the
  chart domains and the coordinates `b_j*` of a complex basis, bound the `W^{k,p}` norm,
  `‖s‖_{W^{k,p}} ≤ C ∑ᵢⱼ ‖φᵢ · (χᵢ b_j*(tᵢ s) ∘ eᵢ⁻¹)‖_{H^{k,p}}`.

These are the estimates through which an operator bounded in the chart readings, such as a
classical pseudodifferential operator, extends to the spaces `W^{k,p}(V)`. Cutoffs of both kinds
exist for every finite bundle atlas of a fibre bundle over a Hausdorff manifold modelled on a
finite-dimensional space:
`TauCeti.FiniteBundleAtlas.exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image` gives
cutoffs `ψᵢ` supported in the chart images whose readings on the manifold add up to `1`, with
functions `ρᵢ` equal to `1` over their supports, and
`TauCeti.FiniteBundleAtlas.exists_eq_one_image_and_eq_one_dom` gives cutoffs `φᵢ` equal to `1` on
the chart images, with functions `χᵢ` equal to `1` on the chart domains.

On the chart image `A.image i` a reading is `ψᵢ` times `ℓⱼ` of the chart coordinates. For the first
estimate, the real and imaginary parts of this product are the values of the elements of
`W^{k,p}(A.image i)` obtained from the scalar readings of the section
(`TauCeti.SectionChartData.chartFunctionalL`) by multiplication with the smooth function `ψᵢ`
(`TauCeti.Wkp.contDiffOnSMulL`), and they vanish off the support of `ψᵢ`, so their derivatives
are bounded in `Lᵖ` by the `W^{k,p}` norm of the section. The Euclidean comparison
`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_sum_lpNorm_iteratedFDeriv_re_add_im` turns
these `Lᵖ` bounds into the `H^{k,p}` bound. For the second, every real coordinate of `V₀` is a
sum of real-linear functions of the complex coordinates `b_j*`, so on the chart image the real
coordinates of the section agree with a real-linear combination of the readings, whose derivatives
are bounded in `Lᵖ` by the `H^{k,p}` norms of the readings
(`SchwartzMap.exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM`).

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on
  manifolds, defined through charts and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Complex
open scoped ENNReal Manifold ContDiff Distributions SchwartzMap

namespace TauCeti

section Cutoffs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (A : FiniteBundleAtlas EM M F V)

/-! ### Chart cutoffs adapted to a finite bundle atlas -/

namespace FiniteBundleAtlas

/-- **Chart cutoffs subordinate to a finite bundle atlas.** There are cutoffs `ψᵢ` supported in the
chart images `A.image i` whose readings `ψᵢ ∘ eᵢ` on `M` through the charts of `A` add up to `1`,
and smooth functions `ρᵢ` supported in the base sets of the trivializations of `A` and equal to `1`
over the supports of the `ψᵢ`. These are the source data of the Sobolev estimates for
pseudodifferential operators between bundles, read in the charts of `A`. -/
theorem exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image :
    ∃ (ψ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (ρ : Fin A.n → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯),
      (∀ i, tsupport (ψ i) ⊆ A.image i) ∧
      (∀ x, ∑ i, (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x = 1) ∧
      (∀ i, tsupport (ρ i) ⊆ (A.triv i).baseSet) ∧
      ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((A.chart i).symm y) = 1 := by
  have := A.compactSpace
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EM)
    isClosed_univ A.dom A.isOpen_dom fun x _ ↦ mem_iUnion.2 (A.exists_mem_dom x)
  -- In chart `i`, the partition function `fᵢ`, supported in the chart domain, is the pullback of a
  -- cutoff `ψᵢ`.
  choose ψ hψ using fun i ↦ (A.chart i).exists_cutoffPullback_one_eq
    (IsManifold.chart_mem_maximalAtlas _)
    ((A.isCompact_closure_dom i).of_isClosed_subset (isClosed_tsupport _)
      ((hf i).trans subset_closure))
    ((hf i).trans (A.dom_subset_chart_source i))
  have hsupp (i : Fin A.n) : (A.chart i).symm '' tsupport (ψ i) ⊆ A.dom i := by
    rw [← OpenPartialHomeomorph.tsupport_cutoffPullback_one
      (IsManifold.chart_mem_maximalAtlas (A.center i)), hψ i]
    exact hf i
  choose ρ hρ hρψ using fun i ↦ (A.chart i).exists_tsupport_subset_eq_one
    (IsManifold.chart_mem_maximalAtlas _) (ψ i) (A.triv i).open_baseSet
    ((hsupp i).trans (A.dom_subset_baseSet i))
  refine ⟨ψ, ρ, fun i y hy ↦ ?_, fun x ↦ ?_, hρ, hρψ⟩
  · have hyt : y ∈ (A.chart i).target := (ψ i).tsupport_subset hy
    exact A.mem_image.2 ⟨_, hsupp i (mem_image_of_mem _ hy), (A.chart i).right_inv hyt⟩
  · rw [← f.sum_eq_one (mem_univ x), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (hψ i) x

/-- **Chart cutoffs equal to `1` on a finite bundle atlas.** There are cutoffs `φᵢ` in the charts of
`A` equal to `1` on the chart images `A.image i`, and smooth functions `χᵢ` supported in the base
sets of the trivializations of `A` and equal to `1` on the chart domains. Through them the readings
of a section in the charts of `A` agree with its chart coordinates on the chart images. -/
theorem exists_eq_one_image_and_eq_one_dom :
    ∃ (φ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (χ : Fin A.n → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯),
      (∀ i, ∀ y ∈ A.image i, φ i y = 1) ∧ (∀ i, tsupport (χ i) ⊆ (A.triv i).baseSet) ∧
        ∀ i, ∀ x ∈ A.dom i, χ i x = 1 := by
  -- A cutoff equal to `1` near the compact set `eᵢ(closure (dom i))`, supported where the inverse
  -- chart lands in the base set.
  choose φ _ hφ1 hφU using fun i ↦ TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨(A.chart i).target, (A.chart i).open_target⟩) (n := ⊤)
    (A.isCompact_chart_image_closure_dom i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    (A.chart_image_closure_dom_subset i) inter_subset_left
  have hφ (i : Fin A.n) : ∀ y ∈ A.image i, φ i y = 1 := fun y hy ↦
    (hφ1 i).self_of_nhdsSet y (A.image_subset_chart_image_closure_dom i hy)
  choose χ hχ hχφ using fun i ↦ (A.chart i).exists_tsupport_subset_eq_one
    (IsManifold.chart_mem_maximalAtlas _) (φ i) (A.triv i).open_baseSet
    (image_subset_iff.2 fun y hy ↦ (hφU i hy).2)
  refine ⟨φ, χ, hφ, hχ, fun i x hx ↦ ?_⟩
  have hy : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  have h := hχφ i _ (subset_tsupport _ (by rw [Function.mem_support, hφ i _ hy]; exact one_ne_zero))
  rwa [(A.chart i).left_inv (A.dom_subset_chart_source i hx)] at h

end FiniteBundleAtlas

end Cutoffs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E) {p : ℝ≥0∞} [Fact (1 ≤ p)]


namespace SobolevSection

omit [FiniteDimensional ℂ V] in
/-- Where the cutoff `ρ` equals `1`, the reading `ψ · (ρ ℓ(t s) ∘ e⁻¹)` of a section `s` in chart
`i` of `A` is `ψ` times `ℓ` of the chart coordinates of `s`. -/
private theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_apply (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ (A.triv i).baseSet)
    (ℓ : V →L[ℂ] ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {y : CoordinateSpace n}
    (hy : ρ ((A.chart i).symm y) = 1) :
    (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
        ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u) y = ψ y • ℓ (A.coord i u y) := by
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    hρ (subset_tsupport _ (by rw [Function.mem_support, hy]; exact one_ne_zero))
  rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply,
    Bundle.Trivialization.cutoffFrameCoeff_apply, hy, one_smul,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hb, FiniteBundleAtlas.coord_def]

omit [FiniteDimensional ℂ V] in
/-- On the chart image, the reading `φ · (χ ℓ(t s) ∘ e⁻¹)` of a section `s` in chart `i` of `A`,
for `φ = 1` on the chart image and `χ = 1` on the chart domain, is `ℓ` of the chart coordinates. -/
private theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_apply_of_mem_image {i : Fin A.n}
    {φ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ)} (hφ : ∀ y ∈ A.image i, φ y = 1)
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : tsupport χ ⊆ (A.triv i).baseSet}
    (hχ1 : ∀ x ∈ A.dom i, χ x = 1) {ℓ : V →L[ℂ] ℂ} {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {y : CoordinateSpace n} (hy : y ∈ A.image i) :
    (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) φ
        ((A.triv i).cutoffFrameCoeff χ hχ ℓ u) y = ℓ (A.coord i u y) := by
  rw [cutoffPushforwardSchwartz_cutoffFrameCoeff_apply A i φ hχ ℓ u (hχ1 _ (A.symm_mem_dom hy)),
    hφ y hy, one_smul]

omit [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E] in
/-- **A cut-off scalar reading is bounded by the `W^{k,p}` norm.** For a cutoff `ψ` supported in
the chart image `A.image i` and a real functional `λ` on the model fibre, the derivatives through
order `k` of `y ↦ ψ y λ(A.coord i u y)` are bounded in `Lᵖ(ℝⁿ)` by the `W^{k,p}` norm of the
smooth section `u`. This function is the value of the element `ψ λ(w)` of `W^{k,p}(A.image i)`,
for `w` the Sobolev section of `u`, and it vanishes off the support of `ψ`. -/
private theorem exists_lpNorm_iteratedFDeriv_mul_le (k : ℕ) (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ)) (hψ : tsupport ψ ⊆ A.image i)
    (L : V →L[ℝ] ℝ) :
    ∃ K, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ a ≤ k,
      lpNorm (iteratedFDeriv ℝ a (fun y ↦ ψ y * L (A.coord i u y))) p volume ≤
        K * ‖ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖ := by
  -- Multiplication by `ψ` on `W^{k,p}(A.image i)`, and the scalar reading through `L`.
  have hS := Wkp.value_contDiffOnSMulL_ae (mu := volume) (p := p) uniqueDiffOn_univ
    (A.isCompact_closure_image i) (subset_univ _) k ψ.contDiff.contDiffOn
  have hF := A.sectionChartData.value_chartFunctionalL_ae volume p k i L
  set S := Wkp.contDiffOnSMulL (mu := volume) (p := p) uniqueDiffOn_univ
    (A.isCompact_closure_image i) (subset_univ _) k ψ.contDiff.contDiffOn
  set F := A.sectionChartData.chartFunctionalL volume p k i L
  refine ⟨‖S‖ * ‖F‖, fun u a ha ↦ ?_⟩
  set w := ofContMDiffSection A volume p k (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)
  set g := fun y ↦ ψ y * L (A.coord i u y)
  have hL : ContDiffOn ℝ k (fun y ↦ L (A.coord i u y)) (A.image i) :=
    L.contDiff.comp_contDiffOn (A.contDiffOn_coord_image
      (u.contMDiff.of_le (by exact_mod_cast le_top)) i)
  have hψk : ContDiffOn ℝ k ψ (A.image i) :=
    ψ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  have hg : ContDiffOn ℝ k g (A.image i) := hψk.mul hL
  -- The value of `ψ L(w)` is `g` almost everywhere on the chart image.
  have hval :
      (Wkp.value k (S (F w)) : CoordinateSpace n → ℝ) =ᵐ[volume.restrict (A.image i)] g := by
    filter_upwards [hS (F w), hF w, chartValueL_ofContMDiffSection_ae A volume p k
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u) i] with y h₁ h₂ h₃
    rw [h₁]
    exact (congrArg (ψ y * ·) h₂).trans (by rw [h₃, ContMDiffSection.coe_ofLE])
  -- `g` vanishes off the support of `ψ`, which lies in the chart image, so its derivatives have
  -- the same `Lᵖ` norm on the chart image as on `ℝⁿ`.
  have hsupp : Function.support (iteratedFDeriv ℝ a g) ⊆ A.image i :=
    (support_iteratedFDeriv_subset a).trans ((tsupport_mul_subset_left).trans hψ)
  have hgC : ContDiff ℝ k g := by
    simpa only [smul_eq_mul] using hL.contDiff_smul_of_tsupport_subset (A.image i).isOpen hψk hψ
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ a g) volume :=
    (hgC.continuous_iteratedFDeriv (by exact_mod_cast ha)).aestronglyMeasurable
  rw [← toReal_eLpNorm, ← eLpNorm_restrict_eq_of_support_subset hmeas hsupp, toReal_eLpNorm]
  calc lpNorm (iteratedFDeriv ℝ a g) p (volume.restrict (A.image i))
      ≤ ‖S (F w)‖ := Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k (S (F w)) hg hval a ha
    _ ≤ ‖S‖ * ‖F‖ * ‖w‖ := by
        rw [mul_assoc]
        exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (F.le_opNorm w) (norm_nonneg _))

omit [FiniteDimensional ℂ V] in
/-- The reading `ψ · (ρ ℓ(t s) ∘ e⁻¹)` of a section `s` in chart `i` of `A`, for a cutoff `ρ` equal
to `1` over the support of `ψ`, is `ψ` times `ℓ` of the chart coordinates of `s`, read through any
real-linear map `L : ℂ → ℝ`, such as the real and imaginary parts. -/
private theorem comp_cutoffPushforwardSchwartz_cutoffFrameCoeff (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ (A.triv i).baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ ((A.chart i).symm y) = 1) (ℓ : V →L[ℂ] ℂ) (L : ℂ →L[ℝ] ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    L ∘ (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
        ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u) =
      fun y ↦ ψ y * (L ∘L ℓ.restrictScalars ℝ) (A.coord i u y) := by
  funext y
  by_cases hy : ψ y = 0
  · simp [hy]
  · rw [Function.comp_apply, cutoffPushforwardSchwartz_cutoffFrameCoeff_apply A i ψ hρ ℓ u
      (hρψ y (subset_tsupport _ hy)), map_smul, smul_eq_mul]
    rfl

variable (hp : 1 < p) (hp_top : p ≠ ⊤)
include hp hp_top

/-- **Cut-off chart readings are bounded by the `W^{k,p}` norm.** Let `1 < p < ∞` and let `ψᵢ` be
cutoffs supported in the chart images `A.image i`, `ρᵢ` smooth functions supported in the base sets
of the trivializations of `A` and equal to `1` over the supports of the `ψᵢ`, and `ℓⱼ` finitely
many complex-linear functionals on the model fibre. There is a constant `C` such that the readings
`ψᵢ · (ρᵢ ℓⱼ(tᵢ u) ∘ eᵢ⁻¹)` of every smooth section `u` in the charts `eᵢ` and trivializations
`tᵢ` of `A` satisfy `∑ᵢⱼ ‖ψᵢ · (ρᵢ ℓⱼ(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{k,p}} ≤ C ‖u‖_{W^{k,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection (k : ℕ)
    (ψ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
    (hψ : ∀ i, tsupport (ψ i) ⊆ A.image i) (ρ : Fin A.n → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : ∀ i, tsupport (ρ i) ⊆ (A.triv i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((A.chart i).symm y) = 1)
    {ι : Type*} [Fintype ι] (ℓ : ι → V →L[ℂ] ℂ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM k p
          ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (ψ i)
            ((A.triv i).cutoffFrameCoeff (ρ i) (hρ i) (ℓ j) u))‖ ≤
        C * ‖ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖ := by
  obtain ⟨C₁, hC₁⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_sum_lpNorm_iteratedFDeriv_re_add_im
      (E := CoordinateSpace n) hp hp_top k
  -- The real and imaginary parts of each reading are cut-off scalar readings of the section.
  choose Kre hKre using fun i j ↦
    exists_lpNorm_iteratedFDeriv_mul_le A (p := p) k i (ψ i) (hψ i)
      (reCLM ∘L (ℓ j).restrictScalars ℝ)
  choose Kim hKim using fun i j ↦
    exists_lpNorm_iteratedFDeriv_mul_le A (p := p) k i (ψ i) (hψ i)
      (imCLM ∘L (ℓ j).restrictScalars ℝ)
  refine ⟨∑ i, ∑ j, max C₁ 0 * ((k + 1) * (Kre i j + Kim i j)), fun u ↦ ?_⟩
  set w := ofContMDiffSection A volume p k (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hre := comp_cutoffPushforwardSchwartz_cutoffFrameCoeff A i (ψ i) (hρ i) (hρψ i) (ℓ j)
    reCLM u
  have him := comp_cutoffPushforwardSchwartz_cutoffFrameCoeff A i (ψ i) (hρ i) (hρψ i) (ℓ j)
    imCLM u
  set G := (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (ψ i)
    ((A.triv i).cutoffFrameCoeff (ρ i) (hρ i) (ℓ j) u)
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM k p G‖
      ≤ max C₁ 0 * ∑ a ∈ Finset.range (k + 1),
          (lpNorm (iteratedFDeriv ℝ a (reCLM ∘ G)) p volume +
            lpNorm (iteratedFDeriv ℝ a (imCLM ∘ G)) p volume) :=
        (hC₁ G).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg lpNorm_nonneg lpNorm_nonneg))
    _ ≤ max C₁ 0 * ∑ _ ∈ Finset.range (k + 1), (Kre i j * ‖w‖ + Kim i j * ‖w‖) := by
        gcongr with a ha
        · rw [hre]
          exact hKre i j u a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
        · rw [him]
          exact hKim i j u a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
    _ = max C₁ 0 * ((k + 1) * (Kre i j + Kim i j)) * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

omit hp hp_top in
/-- Every real coordinate `f` of the model fibre, in the basis `Module.finBasis ℝ V`, is a sum of
real-linear functions `L j` of the complex coordinates `b_j*` of a complex basis `b`:
`f v = ∑ⱼ L j (b_j* v)`, with `L j z = f (z • b j)`. -/
private theorem finBasis_coord_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (r : Fin (finrank ℝ V)) (v : V) :
    (finBasis ℝ V).coord r v = ∑ j, (LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord r) ∘L
      (ContinuousLinearMap.toSpanSingleton ℂ (b j)).restrictScalars ℝ) (b.coord j v) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply]
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, Finsupp.finsetSum_apply]

omit hp hp_top in
/-- If a function agrees on an open set `Ω` with a real-linear combination `∑ⱼ Lⱼ ∘ Gⱼ` of complex
Schwartz functions, then each of its derivatives is bounded in `Lᵖ(Ω)` by `∑ⱼ ‖Lⱼ‖ ‖Dᵃ Gⱼ‖_{Lᵖ}`. -/
private theorem lpNorm_iteratedFDeriv_restrict_le_sum {ι : Type*} [Fintype ι]
    {Ω : TopologicalSpace.Opens (CoordinateSpace n)} {f : CoordinateSpace n → ℝ}
    (G : ι → 𝓢(CoordinateSpace n, ℂ)) (L : ι → ℂ →L[ℝ] ℝ)
    (hf : EqOn f (fun y ↦ ∑ j, L j (G j y)) Ω) (a : ℕ) :
    lpNorm (iteratedFDeriv ℝ a f) p (volume.restrict Ω) ≤
      ∑ j, ‖L j‖ * lpNorm (iteratedFDeriv ℝ a (G j)) p volume := by
  have hcoe (j : ι) : ⇑(SchwartzMap.postcompCLM (L j) (G j)) = L j ∘ G j :=
    funext fun y ↦ SchwartzMap.postcompCLM_apply _ _ y
  have hmem (j : ι) : MemLp (iteratedFDeriv ℝ a (L j ∘ G j)) p volume := by
    rw [← hcoe]
    exact SchwartzMap.memLp_iteratedFDeriv _ a p volume
  have hD : iteratedFDeriv ℝ a (fun y ↦ ∑ j, (L j ∘ G j) y) = ∑ j, iteratedFDeriv ℝ a (L j ∘ G j) :=
    iteratedFDeriv_sum fun j _ ↦
      ((L j).contDiff.comp ((G j).smooth ⊤)).of_le (by exact_mod_cast le_top)
  -- On the open set `Ω` the derivatives of `f` are those of the combination.
  have hae : iteratedFDeriv ℝ a f =ᵐ[volume.restrict Ω]
      iteratedFDeriv ℝ a (fun y ↦ ∑ j, (L j ∘ G j) y) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact ((Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy) hf).iteratedFDeriv ℝ a).eq_of_nhds
  rw [lpNorm_congr_ae hae, hD]
  calc lpNorm (∑ j, iteratedFDeriv ℝ a (L j ∘ G j)) p (volume.restrict Ω)
      ≤ lpNorm (∑ j, iteratedFDeriv ℝ a (L j ∘ G j)) p volume :=
        lpNorm_mono_measure (memLp_finsetSum' _ fun j _ ↦ hmem j) Measure.restrict_le_self
    _ ≤ ∑ j, lpNorm (iteratedFDeriv ℝ a (L j ∘ G j)) p volume :=
        lpNorm_sum_le (fun j _ ↦ hmem j) Fact.out
    _ ≤ ∑ j, ‖L j‖ * lpNorm (iteratedFDeriv ℝ a (G j)) p volume :=
        Finset.sum_le_sum fun j _ ↦ lpNorm_le_mul_lpNorm_of_ae_le_mul (hmem j).aestronglyMeasurable
          (SchwartzMap.memLp_iteratedFDeriv (G j) a p volume) (ae_of_all _ fun y ↦
            (L j).norm_iteratedFDeriv_comp_left ((G j).smooth ⊤).contDiffAt
              (by exact_mod_cast le_top))

/-- **The `W^{k,p}` norm is bounded by cut-off chart readings.** Let `1 < p < ∞`, let `φᵢ` be
cutoffs in the charts of `A` equal to `1` on the chart images `A.image i`, `χᵢ` smooth functions
supported in the base sets of the trivializations of `A` and equal to `1` on the chart domains,
and `(b_j)` a basis of the model fibre over `ℂ`. There is a constant `C` such that every smooth
section `u` satisfies `‖u‖_{W^{k,p}} ≤ C ∑ᵢⱼ ‖φᵢ · (χᵢ b_j*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{k,p}}`, for the
charts `eᵢ` and trivializations `tᵢ` of `A`. -/
theorem exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM (k : ℕ)
    (φ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
    (hφ : ∀ i, ∀ y ∈ A.image i, φ i y = 1) (χ : Fin A.n → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ i, tsupport (χ i) ⊆ (A.triv i).baseSet) (hχ1 : ∀ i, ∀ x ∈ A.dom i, χ i x = 1)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖ofContMDiffSection A volume p k (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖ ≤
        C * ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM k p
          ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ i)
            ((A.triv i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap u))‖ := by
  obtain ⟨C₂, hC₂⟩ :=
    SchwartzMap.exists_lpNorm_iteratedFDeriv_le_norm_toBesselPotentialSpaceCLM
      (E := CoordinateSpace n) hp hp_top k
  set L : Fin (finrank ℝ V) → ι → ℂ →L[ℝ] ℝ := fun r j ↦
    LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord r) ∘L
      (ContinuousLinearMap.toSpanSingleton ℂ (b j)).restrictScalars ℝ
  set K := ∑ r, ∑ j, ‖L r j‖
  refine ⟨Fintype.card (Fin (finrank ℝ V)) * (k + 1) * (K * max C₂ 0), fun u ↦ ?_⟩
  set G : Fin A.n → ι → 𝓢(CoordinateSpace n, ℂ) := fun i j ↦
    (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ i)
      ((A.triv i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap u)
  -- Each real coordinate of the section, differentiated `a ≤ k` times, is bounded in `Lᵖ` on the
  -- chart image by the readings.
  have hbound (i : Fin A.n) (r : Fin (finrank ℝ V)) (a : ℕ) (ha : a ≤ k) :
      lpNorm (iteratedFDeriv ℝ a fun y ↦ (finBasis ℝ V).coord r (A.coord i u y)) p
          (volume.restrict (A.image i)) ≤
        K * max C₂ 0 * ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM k p (G i j)‖ := by
    have hLK (j : ι) : ‖L r j‖ ≤ K :=
      (Finset.single_le_sum (f := fun j ↦ ‖L r j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun r ↦ ∑ j, ‖L r j‖) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ r))
    refine (lpNorm_iteratedFDeriv_restrict_le_sum (G i) (L r) (fun y hy ↦ ?_) a).trans ?_
    · simp only [G, cutoffPushforwardSchwartz_cutoffFrameCoeff_apply_of_mem_image A (hφ i)
        (hχ1 i) hy]
      exact finBasis_coord_eq_sum b r _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul (hLK j) ((hC₂ (G i j) a ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) lpNorm_nonneg
      ((norm_nonneg _).trans (hLK j))
  calc ‖ofContMDiffSection A volume p k (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖
      ≤ ∑ i, ∑ r, ∑ a ∈ Finset.range (k + 1),
          lpNorm (iteratedFDeriv ℝ a fun y ↦ (finBasis ℝ V).coord r (A.coord i u y)) p
            (volume.restrict (A.image i)) := by
        simpa only [ContMDiffSection.coe_ofLE] using norm_ofContMDiffSection_le A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)
    _ ≤ ∑ i, ∑ _ : Fin (finrank ℝ V), ∑ _ ∈ Finset.range (k + 1),
          K * max C₂ 0 * ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM k p (G i j)‖ := by
        gcongr with i _ r _ a ha
        exact hbound i r a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring

end SobolevSection

end TauCeti
