/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Classical pseudodifferential operators from the charts of one atlas

Let `M` be a manifold modelled on `ℝⁿ`. The class `TauCeti.classicalPseudodifferentialOperators m`
asks every chart compression of an operator `P`, in every chart of the maximal smooth atlas, to be
the quantization of a classical symbol of order `m`. Charts of the maximal atlas may have a source
made of two distant coordinate balls, so this condition also controls `P` between distant points.
This file shows that one covering atlas suffices once that off-diagonal part is controlled
separately, as in Hörmander (III, Definition 18.1.20) and Melrose (*Introduction to Microlocal
Analysis*, §5.3, Proposition 5.1). Let `A` be a set of charts of the maximal atlas whose sources
cover `M`. A properly supported operator `P` is a classical pseudodifferential operator of order
`m` exactly when

* **(off the diagonal)** for compactly supported smooth `f`, `g` with disjoint supports, the
  operator `u ↦ f · P (g u)` has order `-∞` (`TauCeti.smoothingPseudodifferentialOperators`); and
* **(in the charts of `A`)** for every chart `e ∈ A` and all cutoffs `φ`, `ψ` with compact supports
  in its target, the chart compression `u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` is the quantization of a
  classical symbol of order `m`

(`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`). When the charts of `A` have small
sources, such as coordinate balls, the second condition says nothing about `P` between distant
points; that part of `P` is what the first condition controls.

The converse direction is pseudolocality
(`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`) and the definition.
For the direct one, near a compact set `K` write `∑ᵢ ρᵢ = 1` for a finite smooth partition of unity
with each `ρᵢ` supported in the source of a chart `eᵢ ∈ A`, and choose cutoffs `χᵢ` in `eᵢ` equal
to `1` near the support of `ρᵢ`. Then

`(∑ᵢ ρᵢ) P = ∑ᵢ ρᵢ P χᵢ + ∑ᵢ ρᵢ P (1 - χᵢ)`.

Each `ρᵢ P χᵢ` is a chart quantization in `eᵢ`
(`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`), hence of order `m`
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`), and each
`ρᵢ P (1 - χᵢ)` has order `-∞` by the off-diagonal condition. Since membership in the class is
local (`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`), `P` has
order `m`. The off-diagonal condition is only asked of compactly supported `f` and `g`: since `P`
is properly supported, `f P g = f P (θ g)` for a compactly supported `θ` equal to `1` where
`f P` looks at its input.

The atlas may be the atlas of the charted space `M` itself
(`TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`). The off-diagonal
condition holds in particular when each `f P g` is an integral operator with a smooth compactly
supported kernel, for a measure with smooth densities in charts
(`TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`): this is
Melrose's description of the class by a kernel that is smooth off the diagonal.

## Main results

* `TauCeti.mem_classicalPseudodifferentialOperators_of_atlas`: a properly supported operator whose
  off-diagonal pieces have order `-∞` and whose chart compressions in the charts of a covering
  atlas are quantizations of classical symbols of order `m` is a classical pseudodifferential
  operator of order `m`.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`: the corresponding
  characterization of the class.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`: the same with the atlas
  of `M`.
* `TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`: the version
  with smooth kernels off the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1,
  Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- For a properly supported operator `P`, if `f P g` has order `-∞` whenever `f` and `g` are
compactly supported with disjoint supports, then it has order `-∞` as soon as `f` is compactly
supported and the supports are disjoint: `f P g = f P (θ g)` for a compactly supported `θ` equal to
`1` where `f P` looks at its input. -/
private theorem mulLeft_comp_comp_mulLeft_mem_smoothing_of_hasCompactSupport
    (hP : IsProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators := by
  -- On `tsupport f`, the outputs of `P` only depend on the inputs on a compact set `K'`.
  obtain ⟨K', hK', hPK'⟩ := hP.exists_isCompact_forall_eqOn hf.isCompact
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
  ext u x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ tsupport f
  · congr 1
    refine hPK' _ _ (fun y hy ↦ ?_) hx
    simp [g', ContMDiffMap.ofReal_apply, hθ.self_of_nhdsSet y hy, mul_assoc]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- **Classical pseudodifferential operators from one atlas.** Let `A` be a set of charts of the
maximal atlas whose sources cover `M`, and `P` a properly supported operator such that

* for compactly supported smooth `f`, `g` with disjoint supports, `u ↦ f · P (g u)` has order `-∞`;
* for every chart `e ∈ A` and all cutoffs `φ`, `ψ` in its target, the chart compression of `P` by
  `φ` and `ψ` is the quantization of a classical symbol of order `m`.

Then `P` is a classical pseudodifferential operator of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_of_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) (hP : IsProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators)
    (hchart : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
        ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u x =
            e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem hP fun K hK ↦ ?_
  -- A finite smooth partition of unity `ρᵢ` on `K`, with `ρᵢ` supported in the source of a chart
  -- `eᵢ ∈ A`, read as cutoffs `rᵢ` in the targets of these charts.
  choose c hcA hc using hAM
  obtain ⟨ι, _, f, hf⟩ := hK.exists_smoothBumpCovering_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    (U := fun x ↦ (c x).source) fun x _ ↦ (c x).open_source.mem_nhds (hc x)
  set e := fun i ↦ c (f.c i)
  have he (i : ι) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := hA (hcA _)
  have hρ (i : ι) : tsupport (f.toSmoothPartitionOfUnity i) ⊆ tsupport (f i) :=
    closure_mono (f.support_toSmoothPartitionOfUnity_subset i)
  choose r hr using fun i ↦ (e i).exists_cutoffPullback_one_eq (he i)
    ((f i).hasCompactSupport.mono' ((subset_tsupport _).trans (hρ i))) ((hρ i).trans (hf i))
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `rᵢ`, and `χ'ᵢ` near those of the `χᵢ`.
  choose χ hχ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (r i).hasCompactSupport.isCompact (r i).tsupport_subset
  choose χ' hχ' _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (χ i).hasCompactSupport.isCompact (χ i).tsupport_subset
  have hρr (i : ι) : ContMDiffMap.ofReal (f.toSmoothPartitionOfUnity i) =
      (e i).complexCutoffPullback (he i) (r i) 1 := by
    ext x
    rw [ContMDiffMap.ofReal_apply, OpenPartialHomeomorph.complexCutoffPullback_one_apply, hr]
  refine ⟨∑ i, ContMDiffMap.ofReal (f.toSmoothPartitionOfUnity i), fun x hx ↦ ?_, ?_⟩
  · rw [ContMDiffMap.coe_sum, Finset.sum_apply, Pi.one_apply]
    simp_rw [ContMDiffMap.ofReal_apply]
    rw [← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype,
      f.toSmoothPartitionOfUnity.sum_eq_one hx, Complex.ofReal_one]
  -- `(∑ᵢ ρᵢ) P = ∑ᵢ (ρᵢ P χᵢ + ρᵢ P (1 - χᵢ))`.
  have hsum : LinearMap.mulLeft ℂ (∑ i, ContMDiffMap.ofReal (f.toSmoothPartitionOfUnity i)) ∘ₗ P =
      ∑ i, (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1) +
        LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (1 - (e i).complexCutoffPullback (he i) (χ i) 1)) := by
    ext u x
    simp [hρr, Finset.sum_mul, sub_mul, mul_sub]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ add_mem ?_ ?_
  · -- `ρᵢ P χᵢ` is a chart quantization in `eᵢ ∈ A`.
    obtain ⟨a, ha⟩ := hchart (e i) (hcA _) (r i) (χ i)
    rw [← (e i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he i) ha
      (fun y hy ↦ (hχ i).self_of_nhdsSet y hy) (fun y hy ↦ (hχ' i).self_of_nhdsSet y hy)]
    exact (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ a
  · -- `ρᵢ P (1 - χᵢ)` has order `-∞`, since `χᵢ = 1` near the support of `ρᵢ`.
    refine smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
      (mulLeft_comp_comp_mulLeft_mem_smoothing_of_hasCompactSupport hP hoff ?_
        ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i)))
    exact ((e i).isCompact_symm_image_tsupport (r i)).of_isClosed_subset (isClosed_tsupport _)
      ((e i).tsupport_complexCutoffPullback_subset (he i) _ _)

/-- **The classical pseudodifferential operators, through one atlas.** Let `A` be a set of charts
of the maximal atlas whose sources cover `M`. An operator `P` is a classical pseudodifferential
operator of order `m` exactly when it is properly supported, `u ↦ f · P (g u)` has order `-∞` for
compactly supported smooth `f`, `g` with disjoint supports, and every chart compression of `P` in a
chart of `A` is the quantization of a classical symbol of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
            smoothingPseudodifferentialOperators) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  ⟨fun hP ↦ ⟨(mem_classicalPseudodifferentialOperators_iff.1 hP).1,
      fun _ _ _ _ hfg ↦ mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hfg,
      fun e he φ ψ ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e (hA he) φ ψ⟩,
    fun ⟨hP, hoff, hchart⟩ ↦
      mem_classicalPseudodifferentialOperators_of_atlas hA hAM hP hoff hchart⟩

/-- **The classical pseudodifferential operators, through the atlas of `M`.** An operator `P` is a
classical pseudodifferential operator of order `m` exactly when it is properly supported,
`u ↦ f · P (g u)` has order `-∞` for compactly supported smooth `f`, `g` with disjoint supports,
and every chart compression of `P` in a chart of the atlas of the charted space `M` is the
quantization of a classical symbol of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
            smoothingPseudodifferentialOperators) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ atlas (CoordinateSpace n) M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (IsManifold.subset_maximalAtlas he) φ ψ P
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  mem_classicalPseudodifferentialOperators_iff_atlas IsManifold.subset_maximalAtlas
    fun x ↦ ⟨chartAt (CoordinateSpace n) x, chart_mem_atlas _ x, mem_chart_source _ x⟩

/-- **Classical pseudodifferential operators from one atlas and smooth kernels off the
diagonal.** Let `μ` be a measure on `M` with a smooth density in every chart of the maximal atlas,
and `A` a set of charts of the maximal atlas whose sources cover `M`. A properly supported operator
`P` is a classical pseudodifferential operator of order `m` if

* for compactly supported smooth `f`, `g` with disjoint supports, `u ↦ f · P (g u)` is the integral
  operator `u ↦ ∫ K(·, y) u(y) dμ(y)` of a smooth compactly supported kernel `K` on `M × M`;
* for every chart `e ∈ A` and all cutoffs `φ`, `ψ` in its target, the chart compression of `P` by
  `φ` and `ψ` is the quantization of a classical symbol of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral [MeasurableSpace M]
    {μ : Measure M}
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) (hP : IsProperlySupported P)
    (hker : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) → ∃ K : M × M → ℂ,
        ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
          HasCompactSupport K ∧ ∀ u x, f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ)
    (hchart : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
        ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u x =
            e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_of_atlas hA hAM hP (fun f g hf hg hfg ↦ ?_) hchart
  obtain ⟨K, hK, hKc, hfPg⟩ := hker f g hf hg hfg
  exact mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ hK hKc
    fun u x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hfPg]

end TauCeti
