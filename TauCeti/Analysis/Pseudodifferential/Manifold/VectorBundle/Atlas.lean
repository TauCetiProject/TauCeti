/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Pseudodifferential operators between bundles from the charts of one atlas

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. The class
`TauCeti.sectionClassicalPseudodifferentialOperators m` asks every matrix entry
`f ↦ χ · ℓ(t' (P (f · ψ t⁻¹ v)))` of an operator `P : Γ(E) → Γ(F)`, in all pairs of trivializations
`t`, `t'` and for cutoffs `ψ`, `χ` whose supports may lie far apart, to be a scalar classical
pseudodifferential operator of order `m`; and the scalar class in turn tests every chart of the
maximal atlas. This file shows that one family of trivializing charts covering `M` suffices once
the part of `P` between distant points is controlled separately, as in Hörmander (III,
Definition 18.1.20 and §18.1 for bundles) and Melrose (*Introduction to Microlocal Analysis*, §5.3,
Proposition 5.1).

Let `eᵢ` be charts of the maximal atlas whose sources cover `M`, each source lying in the base sets
of a trivialization `tᵢ` of `E` and a trivialization `t'ᵢ` of `F`. A properly supported operator
`P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` exactly when

* **(off the diagonal)** for compactly supported smooth functions `f`, `g` with disjoint supports,
  the operator `s ↦ f · P (g s)` has order `-∞`
  (`TauCeti.sectionSmoothingPseudodifferentialOperators`); and
* **(in the charts)** for every `i` and all cutoffs `φ`, `ψ` with compact supports in the target of
  `eᵢ`, the matrix-valued chart compression `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` agrees on
  Schwartz functions `u : ℝⁿ → V` with the quantization of a classical symbol of order `m` with
  values in `V →L[ℂ] W`

(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas`). When the charts have small
sources, such as coordinate balls, the second condition says nothing about `P` between distant
points; that part of `P` is what the first condition controls. This is the bundle version of
`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`.

The converse direction is pseudolocality
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`) together with the chart
symbols of an operator of order `m`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`). For the direct one, near a
compact set `K` write `∑ₖ ρₖ = 1` for a finite smooth partition of unity with each `ρₖ` supported
in the source of a chart `eᵢ₍ₖ₎` (`IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_source`), and
choose cutoffs `χₖ` in that chart equal to `1` near the support of `ρₖ`. Then

`(∑ₖ ρₖ) P = ∑ₖ ρₖ P χₖ + ∑ₖ ρₖ P (1 - χₖ)`.

Each `ρₖ P χₖ` is a chart quantization in `eᵢ₍ₖ₎` and the frames `tᵢ₍ₖ₎`, `t'ᵢ₍ₖ₎`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul`), hence has order `m`
(`OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators`),
and each `ρₖ P (1 - χₖ)` has order `-∞` by the off-diagonal condition. Since membership in the class
is local (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem`), `P` has
order `m`. The off-diagonal condition is only asked of compactly supported `f` and `g`: since `P` is
properly supported, `f P g = f P (θ g)` for a compactly supported `θ` equal to `1` where `f P` looks
at its input.

The off-diagonal condition holds in particular when each `s ↦ f · P (g s)` is the integral operator
of a compactly supported kernel `K(x, y) : E_y → F_x` that is smooth in trivializations, for a
measure with smooth densities in charts
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`).
Conversely, for a measure that has nonvanishing smooth chart densities and is finite on compact
sets, every operator of order `-∞` between the bundles, localized by compactly supported smooth
functions, is such an integral operator
(`TauCeti.exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport`), and the off-diagonal
pieces `s ↦ f · P (g s)` of a classical pseudodifferential operator have order `-∞`. This gives
Melrose's description of the class between bundles by a properly supported kernel that is smooth
off the diagonal and by the chart compressions in one covering family of trivializing charts
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`), the
bundle version of `TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`.

## Main results

* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_atlas`: a properly supported operator
  whose off-diagonal pieces have order `-∞` and whose chart compressions in a covering family of
  trivializing charts are quantizations of classical symbols of order `m` is a classical
  pseudodifferential operator of order `m` between the bundles.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas`: the corresponding
  characterization of the class.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`: a
  sufficient criterion with smooth kernels off the diagonal.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`: the
  characterization of the class by a properly supported kernel that is smooth off the diagonal and
  by the chart compressions in a covering family of trivializing charts.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1,
  Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- For a properly supported operator `P` between bundles, if `s ↦ f · P (g s)` has order `-∞`
whenever `f` and `g` are compactly supported with disjoint supports, then it has order `-∞` as soon
as `f` is compactly supported and the supports are disjoint: `f P g = f P (θ g)` for a compactly
supported `θ` equal to `1` where `f P` looks at its input. -/
private theorem smul_comp_smul_mem_sectionSmoothing_of_hasCompactSupport
    (hP : IsSectionProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  -- On `tsupport f`, the outputs of `P` only depend on the inputs near a compact set `K'`.
  obtain ⟨K', hK', -, hPK'⟩ := isSectionProperlySupported_iff.1 hP _ hf.isCompact
  obtain ⟨θ, hθc, hθ⟩ := hK'.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  set g' := ContMDiffMap.ofReal θ * g
  have hθc' : HasCompactSupport (ContMDiffMap.ofReal θ : M → ℂ) := by
    rw [HasCompactSupport, ContMDiffMap.tsupport_ofReal]
    exact hθc
  have hg'c : HasCompactSupport g' := by
    rw [HasCompactSupport, ContMDiffMap.coe_mul]
    exact hθc'.mul_right
  have hg' : tsupport g' ⊆ tsupport g := by
    rw [ContMDiffMap.coe_mul]
    exact tsupport_mul_subset_right
  convert hoff f g' hf hg'c (hfg.mono_right hg') using 1
  ext s x
  rw [smul_comp_comp_smul_apply, smul_comp_comp_smul_apply]
  by_cases hx : x ∈ tsupport f
  · -- `g s - g' s = (1 - θ) g s` vanishes near `K'`, so `P` sends it to `0` on `tsupport f`.
    have h0 := hPK' (g • s - g' • s) (hθ.mono fun y hy ↦ by
      simp [g', ContMDiffMap.ofReal_apply, hy]) x hx
    rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
    rw [h0]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

/-- **Pseudodifferential operators between bundles from one atlas.** Let `eᵢ` be charts of the
maximal atlas whose sources cover `M`, the source of each `eᵢ` lying in the base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, and let `P : Γ(E) → Γ(F)` be a properly supported
operator such that

* for compactly supported smooth `f`, `g` with disjoint supports, `s ↦ f · P (g s)` has order `-∞`;
* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the chart compression
  `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical symbol of
  order `m` with values in `V →L[ℂ] W`.

Then `P` is a classical pseudodifferential operator of order `m` between the bundles. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_atlas
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) (hP : IsSectionProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators)
    (hchart : ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
            (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y))) :
    P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_of_forall_smul_mem hP
    fun K hK ↦ ?_
  -- Finitely many cutoffs `rₖ` in the targets of charts `e_{jₖ}` whose pullbacks `ρₖ` add up to
  -- `1` on `K`.
  choose c hc using hcover
  obtain ⟨N, p, r, -, hr⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_source (fun x ↦ e (c x))
    (fun x ↦ he (c x)) (fun x _ ↦ hc x) (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  set j := fun k ↦ c (p k)
  -- Cutoffs `χₖ` equal to `1` near the supports of the `rₖ`, and `χ'ₖ` near those of the `χₖ`.
  choose χ hχ _ using fun k ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e (j k)).target, (e (j k)).open_target⟩) (r k).hasCompactSupport.isCompact
    (r k).tsupport_subset
  choose χ' hχ' _ using fun k ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e (j k)).target, (e (j k)).open_target⟩) (χ k).hasCompactSupport.isCompact
    (χ k).tsupport_subset
  refine ⟨∑ k, (e (j k)).complexCutoffPullback (he (j k)) (r k) 1, fun x hx ↦ ?_, ?_⟩
  · simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, j,
      hr x hx]
  -- `(∑ₖ ρₖ) P = ∑ₖ (ρₖ P χₖ + ρₖ P (1 - χₖ))`.
  have hsum : (∑ k, (e (j k)).complexCutoffPullback (he (j k)) (r k) 1) • P =
      ∑ k, ((e (j k)).complexCutoffPullback (he (j k)) (r k) 1 •
          (P ∘ₗ ((e (j k)).complexCutoffPullback (he (j k)) (χ k) 1 • LinearMap.id)) +
        (e (j k)).complexCutoffPullback (he (j k)) (r k) 1 •
          (P ∘ₗ ((1 - (e (j k)).complexCutoffPullback (he (j k)) (χ k) 1) • LinearMap.id))) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext s x
    simp [sub_smul, smul_sub]
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ ↦ add_mem ?_ ?_
  · -- `ρₖ P χₖ` is a chart quantization in `e_{jₖ}` and the frames `t_{jₖ}`, `t'_{jₖ}`.
    obtain ⟨a, ha⟩ := hchart (j k) (r k) (χ k)
    rw [← (e (j k)).sectionChartQuantization_eq_smul_comp_comp_smul (he (j k)) (t (j k))
      (t' (j k)) (hE (j k)) (hF (j k)) ha (fun y hy ↦ (hχ k).self_of_nhdsSet y hy)
      (fun y hy ↦ (hχ' k).self_of_nhdsSet y hy)]
    exact (e (j k)).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      (he (j k)) _ _ _ _ _ _ a
  · -- `ρₖ P (1 - χₖ)` has order `-∞`, since `χₖ = 1` near the support of `ρₖ`.
    refine
      sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
        (smul_comp_smul_mem_sectionSmoothing_of_hasCompactSupport hP hoff ?_
          ((e (j k)).disjoint_tsupport_complexCutoffPullback_one_sub (he (j k)) (hχ k)))
    exact ((e (j k)).isCompact_symm_image_tsupport (r k)).of_isClosed_subset (isClosed_tsupport _)
      ((e (j k)).tsupport_complexCutoffPullback_subset (he (j k)) _ _)

/-- **Pseudodifferential operators between bundles, through one atlas.** Let `eᵢ` be charts of the
maximal atlas whose sources cover `M`, the source of each `eᵢ` lying in the base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. An operator `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m` exactly when it is properly supported, `s ↦ f · P (g s)`
has order `-∞` for compactly supported smooth `f`, `g` with disjoint supports, and every chart
compression `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical
symbol of order `m` with values in `V →L[ℂ] W`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_iff_atlas
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔ IsSectionProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators) ∧
      ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y =
            φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
              (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y)) :=
  ⟨fun hP ↦ ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1,
      fun _ _ _ _ hfg ↦ smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP hfg,
      fun i φ ψ ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he i) (t i) (hE i) hP
        (t' i) (hF i) φ ψ⟩,
    fun ⟨hP, hoff, hchart⟩ ↦
      mem_sectionClassicalPseudodifferentialOperators_of_atlas he hE hF hcover hP hoff hchart⟩

/-- **Pseudodifferential operators between bundles from one atlas and smooth kernels off the
diagonal.** Let `μ` be a measure on `M` with a smooth density in every chart of the maximal atlas,
and let `eᵢ` be charts of the maximal atlas whose sources cover `M`, the source of each `eᵢ` lying
in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. A properly supported operator
`P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` if

* for compactly supported smooth `f`, `g` with disjoint supports, `s ↦ f · P (g s)` is the integral
  operator `s ↦ ∫ K(·, y) (s y) dμ(y)` of a kernel `K(x, y) : E_y → F_x` that vanishes off a compact
  subset of `M × M` and is smooth in all pairs of trivializations;
* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the chart compression
  `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical symbol of
  order `m` with values in `V →L[ℂ] W`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral
    [MeasurableSpace M] {μ : Measure M}
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) (hP : IsSectionProperlySupported P)
    (hker : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        ∃ K : ∀ x y : M, E y →L[ℂ] F x,
          (∀ (T : Trivialization V (π V E)) [MemTrivializationAtlas T]
            (T' : Trivialization W (π W F)) [MemTrivializationAtlas T'] (v : V),
              ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
                (fun p : M × M ↦ T'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (T.symmL ℂ p.2 v)))
                (T'.baseSet ×ˢ T.baseSet)) ∧
          (∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) ∧
          ∀ s x (φ : F x →L[ℂ] ℂ), φ (f x • P (g • s) x) = ∫ y, φ (K x y (s y)) ∂μ)
    (hchart : ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
            (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y))) :
    P ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_of_atlas he hE hF hcover hP
    (fun f g hf hg hfg ↦ ?_) hchart
  obtain ⟨K, hK, hKc, hfPg⟩ := hker f g hf hg hfg
  exact mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ hK hKc
    fun s x φ ↦ by
      rw [LinearMap.smul_apply, ContMDiffSection.smul_apply_of_normedAlgebra, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hfPg]

/-- **Pseudodifferential operators between bundles, through one atlas and smooth kernels off the
diagonal.** Let `M` be modelled on `ℝⁿ`, `n ≠ 0`, let `μ` be a measure on `M`, finite on compact
sets, with a smooth nonvanishing density in every chart of the maximal atlas, and let `eᵢ` be charts
of the maximal atlas whose sources cover `M`, the source of each `eᵢ` lying in the base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. An operator `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m` exactly when

* it is properly supported;
* for compactly supported smooth `f`, `g` with disjoint supports, `s ↦ f · P (g s)` is the integral
  operator `s ↦ ∫ K(·, y) (s y) dμ(y)` of a kernel `K(x, y) : E_y → F_x` that vanishes off a compact
  subset of `M × M` and is smooth in all pairs of trivializations;
* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the chart compression
  `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical symbol of
  order `m` with values in `V →L[ℂ] W`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral [NeZero n]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔ IsSectionProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          ∃ K : ∀ x y : M, E y →L[ℂ] F x,
            (∀ (T : Trivialization V (π V E)) [MemTrivializationAtlas T]
              (T' : Trivialization W (π W F)) [MemTrivializationAtlas T'] (v : V),
                ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
                  (fun p : M × M ↦ T'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (T.symmL ℂ p.2 v)))
                  (T'.baseSet ×ˢ T.baseSet)) ∧
            (∃ C : Set (M × M), IsCompact C ∧ ∀ x y, (x, y) ∉ C → K x y = 0) ∧
            ∀ s x (φ : F x →L[ℂ] ℂ), φ (f x • P (g • s) x) = ∫ y, φ (K x y (s y)) ∂μ) ∧
      ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y =
            φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
              (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y)) := by
  refine ⟨fun hP ↦ ?_, fun ⟨hP, hker, hchart⟩ ↦
    mem_sectionClassicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) he hE hF hcover hP hker hchart⟩
  obtain ⟨hP', -, hchart⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff_atlas he hE hF
    hcover).1 hP
  refine ⟨hP', fun f g hf hg hfg ↦ ?_, hchart⟩
  -- `s ↦ f · P (g s)` has order `-∞` by pseudolocality, and it is unchanged by compactly supported
  -- cutoffs `χ` and `χ'` equal to `1` on the supports of `f` and `g`.
  obtain ⟨χ, hχc, hχ⟩ :=
    hf.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨χ', hχ'c, hχ'⟩ :=
    hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨K, hK, hKc, hKs⟩ := exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport hμ
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP hfg)
    (f := ContMDiffMap.ofReal χ) (g := ContMDiffMap.ofReal χ')
    (ContMDiffMap.hasCompactSupport_ofReal.2 hχc) (ContMDiffMap.hasCompactSupport_ofReal.2 hχ'c)
  refine ⟨K, hK, hKc, fun s x φ ↦ ?_⟩
  -- `χ` and `χ'` disappear from `χ f P g χ'`, as they equal `1` on the supports of `f` and `g`.
  have hχf : ContMDiffMap.ofReal χ * f = f := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ.self_of_nhdsSet y (subset_tsupport _ hy)
  have hχ'g : ContMDiffMap.ofReal χ' * g = g := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ'.self_of_nhdsSet y (subset_tsupport _ hy)
  rw [← hKs s x φ, smul_comp_comp_smul_apply, smul_smul, ← mul_smul g, mul_comm g, hχ'g]
  conv_lhs => rw [← hχf]
  rw [ContMDiffMap.coe_mul, Pi.mul_apply]

end TauCeti
