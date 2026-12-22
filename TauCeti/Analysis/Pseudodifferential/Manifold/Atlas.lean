/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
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
with each `ρᵢ` supported in the source of a chart `eᵢ ∈ A`
(`IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_source`), and choose cutoffs `χᵢ` in `eᵢ`
equal to `1` near the support of `ρᵢ`. Then

`(∑ᵢ ρᵢ) P = ∑ᵢ ρᵢ P χᵢ + ∑ᵢ ρᵢ P (1 - χᵢ)`.

Each `ρᵢ P χᵢ` is a chart quantization in `eᵢ`
(`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`), hence of order `m`
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`), and each
`ρᵢ P (1 - χᵢ)` has order `-∞` by the off-diagonal condition. Since membership in the class is
local (`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`), `P` has
order `m`. The off-diagonal condition is only asked of compactly supported `f` and `g`: since `P`
is properly supported, `f P g = f P (θ g)` for a compactly supported `θ` equal to `1` where
`f P` looks at its input
(`TauCeti.IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq`).

The atlas may be the atlas of the charted space `M` itself
(`TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`). The off-diagonal
condition holds in particular when each `f P g` is an integral operator with a smooth compactly
supported kernel, for a measure with smooth densities in charts
(`TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`). Conversely,
for a measure that has nonvanishing smooth chart densities and is finite on compact sets, every
operator of order `-∞`, localized by compactly supported smooth functions, is such an integral
operator (`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport`), and the
off-diagonal pieces `f P g` of a classical pseudodifferential operator have order `-∞`. This gives
Melrose's description of the class by a properly supported kernel that is smooth off the diagonal
and by chart quantizations
(`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`).

## Main results

* `TauCeti.mem_classicalPseudodifferentialOperators_of_atlas`: a properly supported operator whose
  off-diagonal pieces have order `-∞` and whose chart compressions in the charts of a covering
  atlas are quantizations of classical symbols of order `m` is a classical pseudodifferential
  operator of order `m`.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`: the corresponding
  characterization of the class.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`: the same with the atlas
  of `M`.
* `TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`: a sufficient
  criterion with smooth kernels off the diagonal.
* `TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`: the
  characterization of the class by a properly supported kernel that is smooth off the diagonal and
  by the chart compressions in the charts of a covering atlas.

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
  -- `f P θ = f P` for a compactly supported `θ`, so `f P g = f P (θ g)`.
  obtain ⟨θ, hθc, hθ⟩ := hP.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hf
  convert hoff f (θ * g) hf (by rw [ContMDiffMap.coe_mul]; exact hθc.mul_right)
    (hfg.mono_right (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right)) using 1
  ext u x
  have h := congrArg (fun T ↦ T (g * u) x) hθ
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h ⊢
  rw [← h, mul_assoc]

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
  -- Finitely many cutoffs `rᵢ` in the targets of charts `eᵢ ∈ A` whose pullbacks `ρᵢ` add up to
  -- `1` on `K`.
  choose c hcA hc using hAM
  obtain ⟨N, p, r, -, hr⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_source c
    (fun x ↦ hA (hcA x)) (fun x _ ↦ hc x) (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  set e := fun i ↦ c (p i)
  have he (i : Fin N) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := hA (hcA _)
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `rᵢ`, and `χ'ᵢ` near those of the `χᵢ`.
  choose χ hχ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (r i).hasCompactSupport.isCompact (r i).tsupport_subset
  choose χ' hχ' _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (χ i).hasCompactSupport.isCompact (χ i).tsupport_subset
  refine ⟨∑ i, (e i).complexCutoffPullback (he i) (r i) 1, fun x hx ↦ ?_, ?_⟩
  · simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, e,
      hr x hx]
  -- `(∑ᵢ ρᵢ) P = ∑ᵢ (ρᵢ P χᵢ + ρᵢ P (1 - χᵢ))`.
  have hsum : LinearMap.mulLeft ℂ (∑ i, (e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P =
      ∑ i, (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1) +
        LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (1 - (e i).complexCutoffPullback (he i) (χ i) 1)) := by
    ext u x
    simp [Finset.sum_mul, sub_mul, mul_sub]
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


/-- **The classical pseudodifferential operators, through one atlas and smooth kernels off the
diagonal.** Let `M` be modelled on `ℝⁿ`, `n ≠ 0`, let `μ` be a measure on `M`, finite on compact
sets, with a smooth nonvanishing density in every chart of the maximal atlas, and let `A` be a set
of charts of the maximal atlas whose sources cover `M`. An operator `P` is a classical
pseudodifferential operator of order `m` exactly when

* it is properly supported;
* for compactly supported smooth `f`, `g` with disjoint supports, `u ↦ f · P (g u)` is the integral
  operator `u ↦ ∫ K(·, y) u(y) dμ(y)` of a smooth compactly supported kernel `K` on `M × M`;
* for every chart `e ∈ A` and all cutoffs `φ`, `ψ` in its target, the chart compression of `P` by
  `φ` and `ψ` is the quantization of a classical symbol of order `m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral [NeZero n]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) → ∃ K : M × M → ℂ,
          ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
            HasCompactSupport K ∧ ∀ u x, f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (hA he) φ ψ P
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  refine ⟨fun hP ↦ ?_, fun ⟨hP, hker, hchart⟩ ↦
    mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hA hAM hP hker hchart⟩
  obtain ⟨hP', -, hchart⟩ := (mem_classicalPseudodifferentialOperators_iff_atlas hA hAM).1 hP
  refine ⟨hP', fun f g hf hg hfg ↦ ?_, hchart⟩
  -- `f P g` has order `-∞` by pseudolocality, and it is unchanged by compactly supported cutoffs
  -- `χ` and `χ'` equal to `1` on the supports of `f` and `g`.
  obtain ⟨χ, hχc, hχ⟩ :=
    hf.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨χ', hχ'c, hχ'⟩ :=
    hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨K, hK, hKc, hKu⟩ := exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport
    hμ (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hfg)
    (f := ContMDiffMap.ofReal χ) (g := ContMDiffMap.ofReal χ')
    (ContMDiffMap.hasCompactSupport_ofReal.2 hχc) (ContMDiffMap.hasCompactSupport_ofReal.2 hχ'c)
  refine ⟨K, hK, hKc, fun u x ↦ ?_⟩
  -- `χ` and `χ'` disappear from `χ f P g χ'`, as they equal `1` on the supports of `f` and `g`.
  have hχf : ContMDiffMap.ofReal χ * f = f := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ.self_of_nhdsSet y (subset_tsupport _ hy)
  have hχ'g : ContMDiffMap.ofReal χ' * g = g := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ'.self_of_nhdsSet y (subset_tsupport _ hy)
  rw [← hKu u x, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, ← mul_assoc, mul_comm g (ContMDiffMap.ofReal χ'), hχ'g]
  conv_lhs => rw [← hχf]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]

end TauCeti
