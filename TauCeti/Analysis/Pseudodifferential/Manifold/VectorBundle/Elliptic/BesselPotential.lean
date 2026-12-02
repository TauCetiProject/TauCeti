/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.BesselPotential

/-!
# The elliptic estimate between bundles on `H^{s,p}` without lower-order term

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), `E` a smooth complex vector bundle with
finite-dimensional model fibre whose fibres carry a Hermitian metric with smooth real part, and
`P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator of order `m` into the sections
of a second smooth complex bundle `F` (`TauCeti.IsSectionClassicalElliptic`). Its kernel `ker P`
is a finite-dimensional space of smooth sections. For `1 < p < ∞`, read the `H^{s,p}` norm of a
smooth section `u` through finitely many cutoffs `ψᵢ` in charts `eᵢ`, whose readings on `M` add up
to `1`, trivializations `tᵢ` and a basis `(b_k)` of the model fibre, as
`∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{s,p}}`. The elliptic estimate in these norms
(`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`, in
the namespace `TauCeti`) carries a lower-order term `‖u‖_{H^{r,p}}`, which cannot be dropped on all
smooth sections: on the circle the Laplacian kills the constant function `1`. This file shows that
it can be dropped on the sections `L²(μ)`-orthogonal to the kernel: there is `C` with

`‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` if `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth `v` with `P v = 0`

(`exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`), where `P u` is read through chart and frame data of `F` and
the left side may be read through any finite family of charts, trivializations and functionals on
the model fibre. The `L²(μ)`-orthogonal projection of a smooth
`u` onto `ker P` is the smooth `w ∈ ker P` with `u - w` orthogonal to the kernel, and it is bounded
in every `H^{σ,p}` norm: `‖w‖_{H^{σ,p}} ≤ C ‖u‖_{H^{σ,p}}`
(`TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`).
For `W^{k,p}`, `k` a natural number, these are the case `σ = k`. This is the bundle form of the
results of `TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.BesselPotential`, for operators
on functions.

The orthogonality is an `L²` condition, and the estimate without lower-order term is already known
on the `L²` Sobolev scale of sections, where `P` is Fredholm
(`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). It is transferred to the `Lᵖ` scale with a loss of orders,
which the lower-order term absorbs. The chart readings are supported in the fixed compact supports
of the cutoffs, so their `H^{σ,p}` norms and the `L²` Sobolev norms control each other at a loss of
`n` orders (`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace`,
`TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`). Let `u` be
orthogonal to the kernel and put `t = s + m - n`, `r = t - n`. Then

`‖u‖_{H^{r,p}} ≲ ‖u‖_{H^t} ≲ ‖P u‖_{H^{t - m}} = ‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`,

where `H^t` is the `L²` Sobolev space of the chart readings (`TauCeti.sectionChartSobolevSpace`);
inserted into the elliptic estimate with lower-order term of order `r`, this gives the estimate. The
bound on the projection is proved in the same way: `w` lies in the kernel, so its `H^{σ,p}` norm is
bounded by its `H^{σ - 2n,p}` norm, hence by its `L²` Sobolev norm of order `σ - n`, where the
projection is bounded
(`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`).

## Main results

* `exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the estimate `‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` for
  smooth sections `u` orthogonal to the kernel.
* `TauCeti.IsSectionClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`:
  the `L²(μ)`-orthogonal projection onto the kernel is bounded in every `H^{σ,p}` norm.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` elliptic estimates), and Lecture I, §8 (operators between bundles).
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
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {ν η : Type*} [Fintype ν] [Fintype η] {e'' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he'' : ∀ j, e'' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ' : ∀ j, 𝓓(⟨(e'' j).target, (e'' j).open_target⟩, ℝ)) (t'' : ν → Trivialization V (π V E))
  [∀ j, MemTrivializationAtlas (t'' j)] (χ' : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ' : ∀ j, tsupport (χ' j) ⊆ (t'' j).baseSet) (ℓ : η → V →L[ℂ] ℂ)
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

namespace IsSectionClassicalElliptic

section Estimate

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

include hμ hE hφ hχφ in
/-- **The elliptic estimate between bundles on `H^{s,p}` on the orthogonal complement of the
kernel.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth. Read sections of `F` through cutoffs `φᵢ`
in charts `e'ᵢ` adding up to `1` on `M`, trivializations `t'ᵢ` and a basis `(b'_k)`. For finitely
many target readings `φ'ⱼ · (χ'ⱼ ℓₗ(t''ⱼ u) ∘ e''ⱼ⁻¹)`, `1 < p < ∞` and real `s` there is a
constant `C` such that every smooth section `u` with `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth
solution `v` of `P v = 0` satisfies

`∑ⱼ ∑ₗ ‖φ'ⱼ · (χ'ⱼ ℓₗ(t''ⱼ u) ∘ e''ⱼ⁻¹)‖_{H^{s + m,p}} ≤`
`  C ∑ᵢ ∑ₖ ‖φᵢ · (χᵢ b'_k*(t'ᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ' j)
            ((t'' j).cutoffFrameCoeff (χ' j) (hχ' j) (ℓ l) u))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' i).cutoffPushforwardSchwartz (he' i) (φ i)
            ((t' i).cutoffFrameCoeff (χ i) (hχ i) (b'.coord k).toContinuousLinearMap (P u)))‖ := by
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  -- Chart and frame data of `E`, through which the lower-order term is read.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he : ∀ i, chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := fun i ↦
    IsManifold.chart_mem_maximalAtlas (c i)
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ
      (hQN (n + n)).2 he'' φ' t'' χ' hχ' ℓ he' φ hφ t' χ hχ hχφ b' he ψ hψ _ ρ hρ hρψ
      (Module.finBasis ℂ V) hp hp_top (s := s) (r := s + m - n - n) (by push_cast; linarith)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    he ψ _ ρ hρ (Module.finBasis ℂ V) hp hp_top (s := s + m - n) (τ := s + m - n - n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero (hρ := hρ)
      (b := Module.finBasis ℂ V) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP (s + m - n)
  -- `‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he' φ t' χ hχ b' hp hp_top (σ := s) (τ := s + m - n - m)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  refine ⟨|A| * (1 + |B| * D * |G|), fun u hu ↦ ?_⟩
  set X := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
    ((e' i).cutoffPushforwardSchwartz (he' i) (φ i)
      ((t' i).cutoffFrameCoeff (χ i) (hχ i) (b'.coord k).toContinuousLinearMap (P u)))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - n - n) p
      ((chartAt (CoordinateSpace n) (c i)).cutoffPushforwardSchwartz (he i) (ψ i)
        ((trivializationAt V E (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ V).coord k).toContinuousLinearMap u))‖ ≤
      |B| * D * |G| * X := calc
    _ ≤ |B| * ‖toSectionChartSobolevSpace he ψ _ ρ hρ (Module.finBasis ℂ V) (s + m - n) u‖ :=
        (hB u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))
    _ ≤ |B| * (D * (|G| * X)) := by
        gcongr
        exact (hD u hu).trans (mul_le_mul_of_nonneg_left
          ((hG (P u)).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) hD0.le)
    _ = |B| * D * |G| * X := by ring
  calc _ ≤ A * (X + _) := hA u
    _ ≤ |A| * (X + |B| * D * |G| * X) :=
        mul_le_mul (le_abs_self A) (add_le_add_right hR X)
          (add_nonneg hX (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (abs_nonneg A)
    _ = |A| * (1 + |B| * D * |G|) * X := by ring

end Estimate

include hμ hE hψ hρψ in
/-- **The kernel projection between bundles is bounded on `H^{σ,p}`.** On a compact manifold with
a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`, with `E` carrying a Hermitian metric whose real
part is smooth. Read sections of `E` through cutoffs `ψᵢ` in charts `eᵢ` adding up to `1` on `M`,
trivializations `tᵢ` and a basis `(b_k)`. For finitely many target readings
`φ'ⱼ · (χ'ⱼ ℓₗ(t''ⱼ u) ∘ e''ⱼ⁻¹)`, `1 < p < ∞` and real `σ` there is a constant `C` such that the
`L²(μ)`-orthogonal projection `w` of every smooth section `u` onto the kernel of `P`, the smooth
solution of `P w = 0` with `∫ ⟪v, u - w⟫_ℂ dμ = 0` for every smooth solution `v` of `P v = 0`,
satisfies

`∑ⱼ ∑ₗ ‖φ'ⱼ · (χ'ⱼ ℓₗ(t''ⱼ w) ∘ e''ⱼ⁻¹)‖_{H^{σ,p}} ≤`
`  C ∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖_{H^{σ,p}}`.

The projection `w` is unique: the difference of two such is a solution of `P v = 0` orthogonal to
itself. -/
theorem exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∃ w, P w = 0 ∧
      (∀ v, P v = 0 → ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e'' j).cutoffPushforwardSchwartz (he'' j) (φ' j)
            ((t'' j).cutoffFrameCoeff (χ' j) (hχ' j) (ℓ l) w))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  -- Chart and frame data of `F`, which the projection and the elliptic estimate are built from.
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  -- On the kernel the elliptic estimate bounds the `H^{σ,p}` norm by the `H^{σ - 2n,p}` norm.
  obtain ⟨A, hA⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ
      (hQN (n + n)).2 he'' φ' t'' χ' hχ' ℓ (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ hφ
      _ χ hχ hχφ (Module.finBasis ℂ W) he ψ hψ t ρ hρ hρψ b hp hp_top (s := σ - m)
      (r := σ - n - n) (by push_cast; linarith)
  rw [sub_add_cancel] at hA
  -- `‖w‖_{H^{σ - 2n,p}} ≲ ‖w‖_{H^{σ - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    he ψ t ρ hρ b hp hp_top (s := σ - n) (τ := σ - n - n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{σ - n}} ≲ ‖u‖_{H^{σ,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    he ψ t ρ hρ b hp hp_top (σ := σ) (τ := σ - n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)
  -- The projection onto the kernel along the orthogonal complement in `H^{σ - n}`.
  set pr := (sectionChartSobolevExtension he ψ t ρ hρ b
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ _ χ hχ (Module.finBasis ℂ W) P (σ - n)
    (σ - n - m)).ker.projectionL _
    (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP (σ - n))
  refine ⟨|A| * |B| * ‖pr‖ * |G|, fun u ↦ ?_⟩
  obtain ⟨w, hw, hwu, hπ⟩ := hPe.exists_projectionL_toSectionChartSobolevSpace_eq (t := t)
    (hρ := hρ) (b := b) (hχ := hχ) (b' := Module.finBasis ℂ W) hμ hE hψ hρψ hφ hχφ hP (σ - n) u
  refine ⟨w, hw, hwu, ?_⟩
  set X := ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
    ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
      ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hπw : ‖toSectionChartSobolevSpace he ψ t ρ hρ b (σ - n) w‖ ≤ ‖pr‖ * (|G| * X) := by
    rw [← hπ]
    exact (pr.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hG u).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) (norm_nonneg _))
  have hAw := hA w
  simp only [hw, map_zero, norm_zero, Finset.sum_const_zero, zero_add] at hAw
  calc _ ≤ A * _ := hAw
    _ ≤ |A| * (|B| * (‖pr‖ * (|G| * X))) :=
        mul_le_mul (le_abs_self A)
          ((hB w).trans (mul_le_mul (le_abs_self B) hπw (norm_nonneg _) (abs_nonneg B)))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (abs_nonneg A)
    _ = |A| * |B| * ‖pr‖ * |G| * X := by ring

end IsSectionClassicalElliptic

end TauCeti
