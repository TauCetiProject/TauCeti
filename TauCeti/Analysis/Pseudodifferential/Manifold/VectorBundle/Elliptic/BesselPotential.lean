/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Projection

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
estimate. The bound on the kernel projection is the case `K = ker P` of the bound on the
projection onto a finite-dimensional space `K` of smooth sections.

This is the bundle form of the estimates
`IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero` and
`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le` for
operators on functions.

## Main results

* `exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the estimate `‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` for
  smooth sections `u` orthogonal to the kernel. The left side may be read through any finite
  family of charts, trivializations and functionals.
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

include hμ hE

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
carrying a Hermitian metric whose real part is smooth. Read sections of `F` through cutoffs `φⱼ` in
charts `e'ⱼ` whose readings on `M` add up to `1`, trivializations `t'ⱼ` with cutoffs `χⱼ` equal to
`1` near the supports of the `φⱼ` and a basis `(b'_k)` of its model fibre. For finitely many
readings `φ'ᵢ · (χ'ᵢ ℓₗ(t''ᵢ u) ∘ e''ᵢ⁻¹)` of sections of `E`, `1 < p < ∞` and real `s` there is a
constant `C` such that every smooth section `u` of `E` with `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth
solution `v` of `P v = 0` satisfies

`∑ᵢ ∑ₗ ‖φ'ᵢ · (χ'ᵢ ℓₗ(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{H^{s + m,p}} ≤`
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
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
    [∀ i, MemTrivializationAtlas (t'' i)] (χ' : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ' : ∀ i, tsupport (χ' i) ⊆ (t'' i).baseSet) (ℓ : τ → V →L[ℂ] ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ∑ i, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e'' i).cutoffPushforwardSchwartz (he'' i) (φ' i)
            ((t'' i).cutoffFrameCoeff (χ' i) (hχ' i) (ℓ l) u))‖ ≤
        C * ∑ j, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' j).cutoffPushforwardSchwartz (he' j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord k).toContinuousLinearMap (P u)))‖ := by
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  -- A left parametrix `Q` with `Q P - 1` of order `-2n`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hQP : Q ∘ₗ P - LinearMap.id ∈
      sectionClassicalPseudodifferentialOperators (-((n + n : ℕ) : ℝ)) := (hN (n + n)).2
  -- Chart and frame data of `E`, through which the lower-order term is read.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he : ∀ i, chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := fun i ↦
    IsManifold.chart_mem_maximalAtlas (c i)
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    hQ hQP he'' φ' t'' χ' hχ' ℓ he' φ hφ t' χ hχ hχφ b' he ψ hψ _ ρ hρ hρψ
    (Module.finBasis ℂ V) hp hp_top (s := s) (r := s + m - n - n) (by push_cast; linarith)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    he ψ _ ρ hρ (Module.finBasis ℂ V) hp hp_top (s := s + m - n) (τ := s + m - n - n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
      (hρ := hρ) (b := Module.finBasis ℂ V) (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') hμ hE hψ hρψ hφ hχφ hP (s + m - n)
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
    ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i)
      ((trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
        ((Module.finBasis ℂ V).coord k).toContinuousLinearMap u))‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : R ≤ |B| * D * |G| * X := calc
    R ≤ |B| * ‖toSectionChartSobolevSpace he ψ _ ρ hρ (Module.finBasis ℂ V) (s + m - n) u‖ :=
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

include hψ hρψ in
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
