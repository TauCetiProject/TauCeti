/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# The Hodge decomposition of smooth sections for an elliptic complex

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F`, `G` smooth complex vector bundles over `M` with Hermitian fibres, that of
`F` smooth. Consider classical pseudodifferential operators of a common order `m > 0`

`Γ(E) --P--> Γ(F) --Q--> Γ(G)`

with formal adjoints `P' : Γ(F) → Γ(E)` and `Q' : Γ(G) → Γ(F)` for `μ` and the Hermitian metrics,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P' v⟫ dμ` and `∫ ⟪Q u, v⟫ dμ = ∫ ⟪u, Q' v⟫ dμ`, such that the Laplacian
`Δ = P P' + Q' Q` is elliptic of order `2m`. Its kernel on smooth sections is the space
`ℋ = ker P' ∩ ker Q` of **harmonic sections**. This file proves the Hodge theorem on smooth
sections, as opposed to the `L²` statements of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.HilbertComplex`.

* **Hodge decomposition.** Every smooth section of `F` is `P u + h + Q' w` with `u`, `w` smooth
  and `h` harmonic (`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`).
  If `Q ∘ P = 0` the three summands are independent, so

  `Γ(F) = P Γ(E) ⊕ ℋ ⊕ Q' Γ(G)`

  (`TauCeti.IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range`).
* **Cohomology.** If `Q ∘ P = 0`, the kernel of `Q` is `P Γ(E) ⊕ ℋ`
  (`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`), so the harmonic sections
  represent the smooth cohomology `ker Q ⧸ range P` of the complex
  (`TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`), which is finite
  dimensional (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`).

## The argument

Read `Δ` in `L²(F, μ)` through its realization `A` with domain `H^{2m}(M; F)`
(`TauCeti.sectionChartSobolevRealization`). Since `Δ` is elliptic and formally self-adjoint, `A`
is self-adjoint with compact resolvent
(`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`,
`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`), so its
range is the orthogonal complement of its kernel (`IsSelfAdjoint.range_eq_orthogonal_ker`). By
elliptic regularity
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`) an
element of the domain which `A` maps to a smooth section lies in every `H^s(M; F)`, hence is
smooth (`TauCeti.mem_range_toSectionChartSobolevSpace_iff`). So for a smooth `f`, the orthogonal
projection of `f` onto `ker A` is a smooth section `h` with `Δ h = 0`, which is harmonic since
`∫ ⟪Δ h, h⟫ dμ = ∫ ‖P' h‖² dμ + ∫ ‖Q h‖² dμ`, and `f - h = Δ w` for a smooth `w`. Then

`f = P (P' w) + h + Q' (Q w)`.

The independence of the summands and the description of `ker Q` only use formal adjointness:
if `P' (P u) = 0` then `∫ ‖P u‖² dμ = ∫ ⟪u, P' (P u)⟫ dμ = 0`, and `μ` charges every nonempty open
set.

## Main results

* `TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`: the Hodge
  decomposition `Γ(F) = P Γ(E) + ℋ + Q' Γ(G)`.
* `TauCeti.disjoint_range_ker_of_forall_integral_inner_eq`: the range of an operator meets the
  kernel of its formal adjoint only in `0`.
* `TauCeti.IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range`: the sum is direct.
* `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`: `ker Q = P Γ(E) ⊕ ℋ`.
* `TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`,
  `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`: harmonic sections
  represent the smooth cohomology, which is finite dimensional.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and harmonic sections).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5, Theorem 5.2 (the Hodge decomposition of an elliptic complex).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-! ### Formal adjoints -/

section FormalAdjoint

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContinuousFiberNorm V E] in
/-- **The range of an operator meets the kernel of its formal adjoint only in `0`.** If `P'` is a
formal adjoint of `P : Γ(E) → Γ(F)` for the Hermitian metrics and a measure `μ` positive on
nonempty open sets, then `P' (P u) = 0` forces `P u = 0`, since
`∫ ‖P u‖² dμ = ∫ ⟪u, P' (P u)⟫ dμ`. -/
theorem disjoint_range_ker_of_forall_integral_inner_eq [μ.IsOpenPosMeasure]
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    Disjoint (LinearMap.range P) (LinearMap.ker P') := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u, rfl⟩ hu
  refine ContMDiffSection.toLp_injective 2 μ ?_
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), ContMDiffSection.inner_toLp, hPP',
    LinearMap.mem_ker.1 hu]
  simp

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm X G] in
/-- The Laplacian `P P' + Q' Q` is formally self-adjoint. -/
private theorem integral_inner_comp_add_comp
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∫ x, ⟪(P ∘ₗ P' + Q' ∘ₗ Q) u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (P ∘ₗ P' + Q' ∘ₗ Q) v x⟫_ℂ ∂μ := by
  rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp, LinearMap.add_apply,
    LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ContMDiffSection.inner_toLp,
    ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, hPP',
    ← ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP',
    ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ', ← hQQ']

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- A smooth section killed by the Laplacian `P P' + Q' Q` is harmonic, killed by `P'` and by `Q`:
`∫ ⟪Δ h, h⟫ dμ = ∫ ‖P' h‖² dμ + ∫ ‖Q h‖² dμ`. -/
private theorem mem_ker_inf_ker_of_comp_add_comp_apply_eq_zero [μ.IsOpenPosMeasure]
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ)
    {h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hh : (P ∘ₗ P' + Q' ∘ₗ Q) h = 0) :
    h ∈ LinearMap.ker P' ⊓ LinearMap.ker Q := by
  have hsum : ⟪ContMDiffSection.toLp 2 μ (P' h), ContMDiffSection.toLp 2 μ (P' h)⟫_ℂ +
      ⟪ContMDiffSection.toLp 2 μ (Q h), ContMDiffSection.toLp 2 μ (Q h)⟫_ℂ = 0 := by
    have h0 : ⟪ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) h),
        ContMDiffSection.toLp 2 μ h⟫_ℂ = 0 := by
      rw [hh, map_zero, inner_zero_left]
    rwa [LinearMap.add_apply, map_add, inner_add_left, LinearMap.comp_apply, LinearMap.comp_apply,
      ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, hPP',
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ',
      ← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp] at h0
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hsum
  have hsum' : ‖ContMDiffSection.toLp 2 μ (P' h)‖ ^ 2 +
      ‖ContMDiffSection.toLp 2 μ (Q h)‖ ^ 2 = 0 :=
    Complex.ofReal_injective (by push_cast; exact hsum)
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hsum'
  refine ⟨LinearMap.mem_ker.2 (ContMDiffSection.toLp_injective 2 μ ?_),
    LinearMap.mem_ker.2 (ContMDiffSection.toLp_injective 2 μ ?_)⟩
  · rw [map_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hsum'.1]
  · rw [map_zero, ← norm_eq_zero, ← sq_eq_zero_iff, hsum'.2]

end FormalAdjoint

/-! ### Finiteness and regularity -/

variable [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ X] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] [ContinuousFiberNorm X G] in
/-- The harmonic sections `ker P' ∩ ker Q` of an elliptic Laplacian `P P' + Q' Q` on a compact
manifold form a finite-dimensional space: they lie in the kernel of the Laplacian, which has a
parametrix. -/
private theorem finiteDimensional_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  obtain ⟨R, -, hR⟩ := hΔ.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hR 1).2 (by norm_num)
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q))
    fun h hh ↦ ?_
  simp [LinearMap.mem_ker.1 hh.1, LinearMap.mem_ker.1 hh.2]

/-! ### Smooth regularity in `L²` -/

section Regularity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization W (π W F)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ W}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hψ hρψ

/-- A class in `L²(F, μ)` which lies in `H^s(M; F)` for every `s ≥ 0` is the class of a smooth
section. -/
private theorem exists_toLp_eq_of_forall_mem_range {f : LpSection ℂ W F 2 μ}
    (hf : ∀ s (hs : 0 ≤ s),
      f ∈ Set.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs)) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ContMDiffSection.toLp 2 μ u = f := by
  obtain ⟨x, rfl⟩ := hf 0 le_rfl
  obtain ⟨u, hu⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a ha ↦ by
    obtain ⟨y, hy⟩ := hf a ha
    exact ⟨y, sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ le_rfl
      ((sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ le_rfl
        ha y).trans hy)⟩
  exact ⟨u, by rw [← hu, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]⟩

/-- **Smooth regularity of an elliptic realization.** Let `D : Γ(F) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `k ≥ 0` on a compact manifold. If its realization in
`L²(F, μ)` maps an element `y` of its domain to the class of a smooth section, then `y` is the class
of a smooth section: `y` lies in `H^{s + k}(M; F)` for every `s ≥ 0`. -/
private theorem exists_toLp_eq_of_sectionChartSobolevRealization_eq
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {k : ℝ}
    (hk : 0 ≤ k) (hD : D ∈ sectionClassicalPseudodifferentialOperators k)
    (hDe : IsSectionClassicalElliptic k D)
    (y : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ D
      hk).domain) {g : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hy : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ D hk y =
      ContMDiffSection.toLp 2 μ g) :
    ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ContMDiffSection.toLp 2 μ w = (y : LpSection ℂ W F 2 μ) := by
  refine exists_toLp_eq_of_forall_mem_range hμ hψ hρψ fun s hs ↦
    range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs
      (le_add_of_nonneg_right hk) ?_
  refine (hDe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ hk hD hs y).1 ?_
  rw [hy]
  exact ⟨_, sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hs g⟩

include t hρ in
/-- **The Hodge splitting of a smooth section**, for chart and frame data of `F`: every smooth
section `f` of `F` is `h + Δ w` with `h` harmonic and `w` smooth, where `Δ = P P' + Q' Q`. -/
private theorem exists_mem_ker_inf_ker_comp_add_comp_apply_eq_sub
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h ∈ LinearMap.ker P' ⊓ LinearMap.ker Q, ∃ w, (P ∘ₗ P' + Q' ∘ₗ Q) w = f - h := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hm2 : 0 < 2 * m := by positivity
  -- A basis of the model fibre `W`.
  let b := Module.finBasis ℂ W
  have hΔm := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hΔΔ := integral_inner_comp_add_comp hPP' hQQ'
  -- The realization `A` of `Δ` in `L²(F, μ)`, self-adjoint with compact resolvent.
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (P ∘ₗ P' + Q' ∘ₗ Q) hm2.le
  have hA : IsSelfAdjoint A := hΔ.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ hm2.le hF hΔm hΔΔ
  have hres : A.HasCompactResolvent := hΔ.hasCompactResolvent_sectionChartSobolevRealization hμ he
    ψ t ρ hρ b hψ hρψ hF hΔm hm2 hΔΔ
  have := hres.hasOrthogonalProjection_ker
  -- On smooth sections `A` is `Δ`.
  have hAtoLp (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (z : A.domain)
      (hz : ContMDiffSection.toLp 2 μ u = z) : A z = ContMDiffSection.toLp 2 μ
        ((P ∘ₗ P' + Q' ∘ₗ Q) u) := by
    rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _
      hm2.le hΔm u]
    exact congrArg A (Subtype.ext hz.symm)
  -- The projection of `f` onto `ker A` is a smooth harmonic section `h`.
  obtain ⟨y, hy, hAy⟩ := LinearPMap.mem_ker_iff.1
    (A.ker.starProjection_apply_mem (ContMDiffSection.toLp 2 μ f))
  obtain ⟨h, hh⟩ := exists_toLp_eq_of_sectionChartSobolevRealization_eq hμ hψ hρψ hm2.le hΔm hΔ y
    (g := 0) (by rw [hAy, map_zero])
  refine ⟨h, mem_ker_inf_ker_of_comp_add_comp_apply_eq_zero hPP' hQQ'
    (ContMDiffSection.toLp_injective 2 μ ?_), ?_⟩
  · rw [← hAtoLp h y hh, hAy, map_zero]
  -- The rest `f - h` is orthogonal to `ker A`, hence `A z` for some smooth `z = w`.
  obtain ⟨z, hz⟩ := (hA.exists_apply_eq_iff_mem_orthogonal_ker hres).2
    (A.ker.sub_starProjection_mem_orthogonal (ContMDiffSection.toLp 2 μ f))
  have hz' : A z = ContMDiffSection.toLp 2 μ (f - h) := by rw [hz, hy, ← hh, map_sub]
  obtain ⟨w, hw⟩ := exists_toLp_eq_of_sectionChartSobolevRealization_eq hμ hψ hρψ hm2.le hΔm hΔ z
    hz'
  exact ⟨w, ContMDiffSection.toLp_injective 2 μ (by rw [← hAtoLp w z hw, hz'])⟩

end Regularity

/-! ### The Hodge decomposition -/

section Hodge

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
  (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
  (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m)

include hμ hΔ hF hP hP' hQ hQ' hPP' hQQ' hm

/-- **The Hodge decomposition of smooth sections.** On a compact manifold modelled on `ℝⁿ`, with a
finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles with Hermitian
fibres, that of `F` smooth. Let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical pseudodifferential
operators of order `m > 0`, with formal adjoints `P'` and `Q'` of order `m`, such that the
Laplacian `P P' + Q' Q` is elliptic of order `2m`. Then every smooth section of `F` is
`P u + h + Q' w` with `u`, `w` smooth and `h` harmonic, `P' h = 0` and `Q h = 0`.
No hypothesis on `Q ∘ P` is needed; when `Q ∘ P = 0` the sum is direct
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range`). -/
theorem IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top :
    LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔ LinearMap.range Q' = ⊤ := by
  -- Chart and frame data for `F`, with chart cutoffs adding up to `1`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨h, hh, w, hw⟩ := exists_mem_ker_inf_ker_comp_add_comp_apply_eq_sub
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i))
    (t := fun i ↦ trivializationAt W F (c i)) (hρ := hρ) hμ hψ hρψ hΔ
    hF hP hP' hQ hQ' hPP' hQQ' hm f
  have hf : f = P (P' w) + h + Q' (Q w) := by
    rw [← sub_add_cancel f h, ← hw, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    abel
  rw [hf]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, rfl⟩ hh) ⟨_, rfl⟩

/-- **The kernel of `Q` in an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` then
the smooth solutions of `Q f = 0` are the sums `P u + h` with `h` harmonic: the component `Q' w` of
the Hodge decomposition of `f` satisfies `Q (Q' w) = 0`, hence vanishes. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker (hQP : Q ∘ₗ P = 0) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right)
  have hmem : f ∈ LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔
      LinearMap.range Q' := by
    rw [hΔ.range_sup_ker_inf_ker_sup_range_eq_top hμ hF hP hP' hQ hQ' hPP' hQQ' hm]
    trivial
  obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hmem
  -- `Q (Q' w) = Q f - Q a = 0`, since `a` lies in `ker Q`.
  have hQa : Q a = 0 :=
    LinearMap.mem_ker.1 (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right ha)
  have hQw : Q (Q' w) = 0 := by
    rw [← LinearMap.mem_ker.1 hf, map_add, hQa, zero_add]
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [Submodule.disjoint_def.1 (disjoint_range_ker_of_forall_integral_inner_eq
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')) _ ⟨w, rfl⟩ hQw,
    add_zero]
  exact ha

/-- **The Hodge decomposition is direct.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
smooth sections of `F` are the direct sum of `P Γ(E) ⊕ ℋ` and `Q' Γ(G)`, where `ℋ = ker P' ∩ ker Q`
are the harmonic sections: `P Γ(E) ⊕ ℋ` lies in `ker Q`, which meets the range of `Q'` only in `0`.
The summands `P Γ(E)` and `ℋ` are independent since `P Γ(E)` meets `ker P'` only in `0`
(`TauCeti.disjoint_range_ker_of_forall_integral_inner_eq`). -/
theorem IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range (hQP : Q ∘ₗ P = 0) :
    IsCompl (LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q)) (LinearMap.range Q') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine ⟨Disjoint.mono_left (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right)
    (disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')).symm,
    codisjoint_iff.2 (hΔ.range_sup_ker_inf_ker_sup_range_eq_top hμ hF hP hP' hQ hQ' hPP' hQQ' hm)⟩

/-- **Harmonic sections represent the cohomology of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
quotient map sends the harmonic sections `ℋ = ker P' ∩ ker Q` isomorphically onto the smooth
cohomology `ker Q ⧸ range P` of the complex
`Γ(E) --P--> Γ(F) --Q--> Γ(G)`, since `ker Q = P Γ(E) ⊕ ℋ`
(`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`,
`TauCeti.disjoint_range_ker_of_forall_integral_inner_eq`). -/
def IsSectionClassicalElliptic.harmonicSectionsEquivCohomology (hQP : Q ∘ₗ P = 0) :
    ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) ≃ₗ[ℂ]
      ↥(LinearMap.ker Q) ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype :=
  LinearEquiv.ofBijective
    (((LinearMap.range P).comap (LinearMap.ker Q).subtype).mkQ ∘ₗ
      Submodule.inclusion inf_le_right) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun h hh ↦ ?_, fun c ↦ ?_⟩
    · -- A harmonic section in the range of `P` vanishes.
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap] at hh
      have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
      exact Subtype.ext ((Submodule.disjoint_def.1
        (disjoint_range_ker_of_forall_integral_inner_eq hPP')) _ hh h.property.1)
    · -- Every class has a harmonic representative.
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ c
      have hf : (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
          LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
        rw [← hΔ.ker_eq_range_sup_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP]
        exact f.property
      obtain ⟨_, ⟨u, rfl⟩, h, hh, hf⟩ := Submodule.mem_sup.1 hf
      refine ⟨⟨h, hh⟩, ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq, Submodule.mem_comap]
      exact ⟨-u, by simp [← hf]⟩

/-- The isomorphism `TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology` sends a
harmonic section to its cohomology class. -/
@[simp]
theorem IsSectionClassicalElliptic.harmonicSectionsEquivCohomology_apply (hQP : Q ∘ₗ P = 0)
    (h : ↥(LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    hΔ.harmonicSectionsEquivCohomology hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP h =
      Submodule.Quotient.mk ⟨h, h.property.2⟩ :=
  (rfl)

/-- **The cohomology of an elliptic complex is finite dimensional.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
smooth cohomology `ker Q ⧸ range P` of `Γ(E) --P--> Γ(F) --Q--> Γ(G)` is finite dimensional: it is
isomorphic to the harmonic sections
(`TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`), which lie in the kernel of
the elliptic Laplacian `P P' + Q' Q`. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range (hQP : Q ∘ₗ P = 0) :
    FiniteDimensional ℂ
      (↥(LinearMap.ker Q) ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) :=
  haveI := finiteDimensional_ker_inf_ker hΔ hP hP' hQ hQ'
  (hΔ.harmonicSectionsEquivCohomology hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP).finiteDimensional

end Hodge

end TauCeti
