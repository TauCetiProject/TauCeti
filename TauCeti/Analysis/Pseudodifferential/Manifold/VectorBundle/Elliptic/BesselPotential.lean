/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.BesselPotential

/-!
# The elliptic estimate between bundles on `H^{s,p}` without lower-order term

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres, the fibres of `E` carrying a Hermitian metric
`⟪v, u⟫_ℂ = ⟪v, u⟫ - i ⟪v, i u⟫` (`ContMDiffSection.complexInnerSection`) whose real part is smooth.
Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`). Its kernel `ker P` is a finite-dimensional space of smooth
sections.

For `1 < p < ∞` read the `H^{s,p}` norm of a smooth section `u` of `E` through finitely many
cutoffs `ψᵢ` in charts `eᵢ` whose readings on `M` add up to `1`, trivializations `tᵢ` with cutoffs
`ρᵢ` equal to `1` near the supports of the `ψᵢ`, and a basis `(b_k)` of the model fibre, as
`∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{s,p}}`, and likewise for sections of `F`. The elliptic
estimate in these norms
(`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`, in
the namespace `TauCeti`) carries a lower-order term `‖u‖_{H^{r,p}}`, which cannot be dropped on all
smooth sections: on the circle the Laplacian kills the constant function `1`. This file shows that
it can be dropped on the sections `L²(μ)`-orthogonal to the kernel: there is `C` with

`‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` if `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth `v` with `P v = 0`

(`exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). The `L²(μ)`-orthogonal projection of a smooth section `u`
onto `ker P` is the smooth `w ∈ ker P` with `u - w` orthogonal to the kernel, and it is bounded in
every `H^{σ,p}` norm: `‖w‖_{H^{σ,p}} ≤ C ‖u‖_{H^{σ,p}}`
(`TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`).
This holds for the orthogonal projection onto any finite-dimensional space of smooth sections
(`TauCeti.exists_projection_sum_norm_toBesselPotentialSpaceCLM_le`). By density the projection
would therefore extend to the `H^{σ,p}` completions, with the estimate above holding on its kernel;
this file proves only the bounds on smooth sections. For `W^{k,p}`, `k` a natural number, these are
the case `σ = k`.

The orthogonality is an `L²` condition, and the estimate without lower-order term is already known
on the `L²` Sobolev scale `H^s(M; E)` of the chart and frame readings, where `P` is Fredholm
(`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). It is transferred to the `Lᵖ` scale with a loss of orders,
which the lower-order term absorbs. The readings are supported in the fixed compact supports of the
cutoffs, so the `H^{σ,p}` norms of the readings and the `L²` Sobolev norms control each other at a
loss of `n |1 / p - 1 / 2|` orders
(`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace`,
`TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`). Let `u` be
orthogonal to the kernel and put `t = s + m - n`, `r = t - n`. Then

`‖u‖_{H^{r,p}} ≲ ‖u‖_{H^t} ≲ ‖P u‖_{H^{t - m}} = ‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`,

and inserted into the elliptic estimate with lower-order term of order `r`, this gives the
estimate. For the projection onto a finite-dimensional space `K` of smooth sections, `K` and the
sections orthogonal to it are topological complements in `H^{σ - n}(M; E)`, so the projection is
bounded there; on `K` all norms are equivalent (`LinearMap.exists_norm_le_mul_norm_of_injOn`), so
the `H^{σ,p}` norm of the projection is bounded by its `H^{σ - n}` norm, which is bounded by the
`H^{σ - n}` norm of `u`, hence by its `H^{σ,p}` norm.

This is the bundle form of the estimates
`IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero` and
`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le` for
operators on functions.

## Main results

* `TauCeti.exists_projection_sum_norm_toBesselPotentialSpaceCLM_le`: the `L²(μ)`-orthogonal
  projection onto a finite-dimensional space of smooth sections is bounded in every `H^{σ,p}`
  norm.
* `exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the estimate `‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` for
  smooth sections `u` orthogonal to the kernel.
* `TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`:
  the `L²(μ)`-orthogonal projection onto the kernel is bounded in every `H^{σ,p}` norm.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` elliptic estimates) and Lecture I, §8 (operators between bundles).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open ContMDiffSection (complexInnerSection)
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal
  RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {ν : Type*} [Fintype ν] {e'' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {τ : Type*} [Fintype τ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hE hψ hρψ

/-- **The `L²` projection onto a finite-dimensional space of smooth sections is bounded on
`H^{σ,p}`.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`E` carry a Hermitian metric whose real part is smooth, and `K` a finite-dimensional space of smooth
sections of `E`. Read sections through cutoffs `ψᵢ` in charts `eᵢ` whose readings on `M` add up to
`1`, trivializations `tᵢ` with cutoffs `ρᵢ` equal to `1` near the supports of the `ψᵢ`, and a basis
`(b_k)` of the model fibre. For finitely many readings `φⱼ · (χⱼ ℓₗ(t''ⱼ u) ∘ e''ⱼ⁻¹)`, `1 < p < ∞`
and real `σ` there is a constant `C` such that the `L²(μ)`-orthogonal projection `w` of every
smooth section `u` onto `K`, the `w ∈ K` with `∫ ⟪v, u - w⟫_ℂ dμ = 0` for every `v ∈ K`, satisfies

`∑ⱼ ∑ₗ ‖φⱼ · (χⱼ ℓₗ(t''ⱼ w) ∘ e''ⱼ⁻¹)‖_{H^{σ,p}} ≤ C ∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{σ,p}}`.

The projection `w` is unique: the difference of two such is an element of `K` orthogonal to
itself. -/
theorem exists_projection_sum_norm_toBesselPotentialSpaceCLM_le
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K]
    (he'' : ∀ j, e'' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e'' j).target, (e'' j).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t'' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t'' j).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∃ w ∈ K,
      (∀ v ∈ K, ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ j)
            ((t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) w))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  obtain ⟨-, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp
  set D := toSectionChartSobolevSpace he ψ t ρ hρ b (σ - n) with hD
  -- `K` and the sections orthogonal to it are topological complements in `H^{σ - n}(M; E)`.
  have hK : (K.map D).IsTopCompl
      (⨅ v : K, (sectionChartSobolevPairing μ he ψ t ρ hρ b v (σ - n)).ker) := by
    simpa using isTopCompl_map_iInf_ker (K := K) (D := D)
      (B := sectionChartSobolevPairingₛₗ hμ hψ hρψ hE (σ - n)) fun v _ hv ↦
        (sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff hμ hψ hρψ).1
          (by simpa using hv)
  set proj := (K.map D).projectionL _ hK
  -- On `K` the `H^{σ,p}` norms of the readings are bounded by the `H^{σ - n}` norm.
  choose A hA using fun (j : ν) (l : τ) ↦ LinearMap.exists_norm_le_mul_norm_of_injOn
    ((SchwartzMap.toBesselPotentialSpaceCLM σ p).toLinearMap ∘ₗ
      (e'' j).cutoffPushforwardSchwartz (he'' j) (φ j) ∘ₗ
        (t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l))
    ((toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ (σ - n)).injOn (s := K))
  -- `‖u‖_{H^{σ - n}} ≲ ‖u‖_{H^{σ,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he ψ t ρ hρ b hp hp_top (σ := σ) (τ := σ - n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)
  refine ⟨(∑ j, ∑ l, |A j l|) * ‖proj‖ * |G|, fun u ↦ ?_⟩
  obtain ⟨w, hwK, hw⟩ : proj (D u) ∈ K.map D := Submodule.projectionL_apply_mem hK _
  -- `u - w` is orthogonal to `K`.
  have huw : D u - proj (D u) ∈
      ⨅ v : K, (sectionChartSobolevPairing μ he ψ t ρ hρ b v (σ - n)).ker :=
    Submodule.sub_projection_mem hK.isCompl _
  refine ⟨w, hwK, fun v hv ↦ ?_, ?_⟩
  · have h := (Submodule.mem_iInf _).1 huw ⟨v, hv⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hw, ← map_sub, hD,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ] at h
    exact h
  set X := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
    ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
      ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hprojw : ‖D w‖ ≤ ‖proj‖ * (|G| * X) := by
    rw [hw]
    exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hG u).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) (norm_nonneg _))
  calc _ ≤ ∑ j, ∑ l, |A j l| * (‖proj‖ * (|G| * X)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hA j l w hwK).trans
          (mul_le_mul (le_abs_self _) hprojw (norm_nonneg _) (abs_nonneg _))
    _ = (∑ j, ∑ l, |A j l|) * ‖proj‖ * |G| * X := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Elliptic operators -/

namespace IsSectionClassicalElliptic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- **The elliptic estimate between bundles on `H^{s,p}` on the orthogonal complement of the
kernel.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth. Read sections of `E` through cutoffs `ψᵢ` in
charts `eᵢ` whose readings on `M` add up to `1`, trivializations `tᵢ` with cutoffs `ρᵢ` equal to `1`
near the supports of the `ψᵢ` and a basis `(b_k)` of its model fibre, and sections of `F` through
such data `φⱼ`, `e'ⱼ`, `t'ⱼ`, `χⱼ`, `(b'_k)`. For `1 < p < ∞` and real `s` there is a constant
`C` such that every smooth section `u` of `E` with `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth solution
`v` of `P v = 0` satisfies

`∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{s + m,p}} ≤`
`  C ∑ⱼ ∑ₖ ‖φⱼ · (χⱼ b'_k*(t'ⱼ (P u)) ∘ e'ⱼ⁻¹)‖_{H^{s,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero
    {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
    {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
    (b' : Module.Basis κ' ℂ W)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ ≤
        C * ∑ j, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' j).cutoffPushforwardSchwartz (he' j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord k).toContinuousLinearMap (P u)))‖ := by
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp
  -- A left parametrix `Q` with `Q P - 1` of order `-2n`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hQP : Q ∘ₗ P - LinearMap.id ∈
      sectionClassicalPseudodifferentialOperators (-((n + n : ℕ) : ℝ)) := (hN (n + n)).2
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    hQ hQP he ψ t ρ hρ (fun k ↦ (b.coord k).toContinuousLinearMap) he' φ hφ t' χ hχ hχφ b' he ψ hψ
    t ρ hρ hρψ b hp hp_top
    (s := s) (r := s + m - n - n) (by push_cast; linarith)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    he ψ t ρ hρ b hp hp_top (s := s + m - n) (τ := s + m - n - n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero (t := t)
      (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ
      hχφ hP (s + m - n)
  -- `‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he' φ t' χ hχ b' hp hp_top (σ := s) (τ := s + m - n - m)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  refine ⟨|A| * (1 + |B| * D * |G|), fun u hu ↦ ?_⟩
  set X := ∑ j, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
    ((e' j).cutoffPushforwardSchwartz (he' j) (φ j)
      ((t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord k).toContinuousLinearMap (P u)))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set R := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - n - n) p
    ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
      ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : R ≤ |B| * D * |G| * X := calc
    R ≤ |B| * ‖toSectionChartSobolevSpace he ψ t ρ hρ b (s + m - n) u‖ :=
        (hB u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))
    _ ≤ |B| * (D * (|G| * X)) := by
        gcongr
        exact (hD u hu).trans (mul_le_mul_of_nonneg_left
          ((hG (P u)).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) hD0.le)
    _ = |B| * D * |G| * X := by ring
  calc _ ≤ A * (X + R) := hA u
    _ ≤ |A| * (X + |B| * D * |G| * X) :=
        mul_le_mul (le_abs_self A) (add_le_add_right hR X) (add_nonneg hX hR0) (abs_nonneg A)
    _ = |A| * (1 + |B| * D * |G|) * X := by ring

/-- **The kernel projection of an elliptic operator between bundles is bounded on `H^{σ,p}`.** On a
compact manifold with a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)`
be an elliptic classical pseudodifferential operator of order `m`, with `E` carrying a Hermitian
metric whose real part is smooth. Read sections of `E` through cutoffs `ψᵢ` in charts `eᵢ` whose
readings on `M` add up to `1`, trivializations `tᵢ` with cutoffs `ρᵢ` equal to `1` near the supports
of the `ψᵢ` and a basis `(b_k)` of the model fibre. For finitely many readings
`φⱼ · (χⱼ ℓₗ(t''ⱼ u) ∘ e''ⱼ⁻¹)`, `1 < p < ∞` and real `σ` there is a constant `C` such that the
`L²(μ)`-orthogonal projection `w` of every smooth section `u` onto the kernel of `P`, the smooth
solution of `P w = 0` with `∫ ⟪v, u - w⟫_ℂ dμ = 0` for every smooth solution `v` of `P v = 0`,
satisfies

`∑ⱼ ∑ₗ ‖φⱼ · (χⱼ ℓₗ(t''ⱼ w) ∘ e''ⱼ⁻¹)‖_{H^{σ,p}} ≤ C ∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{σ,p}}`.
-/
theorem exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (he'' : ∀ j, e'' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e'' j).target, (e'' j).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t'' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t'' j).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∃ w, P w = 0 ∧
      (∀ v, P v = 0 → ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ j)
            ((t'' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) w))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  have := hPe.finiteDimensional_ker hP
  exact exists_projection_sum_norm_toBesselPotentialSpaceCLM_le hμ hE hψ hρψ (LinearMap.ker P) he''
    φ t'' χ hχ ℓ hp hp_top σ

end IsSectionClassicalElliptic

end TauCeti
