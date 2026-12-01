/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Geometry.Manifold.Measure.PositiveDensity

/-!
# The Hodge decomposition of smooth sections for an elliptic complex

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F`, `G` smooth complex vector bundles over `M` with Hermitian fibres, that of
`F` smooth. Consider classical pseudodifferential operators of a common order `m > 0`

`Γ(E) --P--> Γ(F) --Q--> Γ(G)`

with formal adjoints `P' : Γ(F) → Γ(E)` and `Q' : Γ(G) → Γ(F)` for `μ` and the Hermitian metrics,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P' v⟫ dμ` and `∫ ⟪Q u, v⟫ dμ = ∫ ⟪u, Q' v⟫ dμ`, such that the Laplacian
`Δ = P P' + Q' Q` is elliptic of order `2m`. Its kernel on smooth sections is the space
`ℋ = ker P' ∩ ker Q` of **harmonic sections** (`TauCeti.ker_comp_add_comp_eq_inf_ker`), which is
finite dimensional (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`). This
file proves the Hodge theorem on smooth sections, as opposed to the `L²` statements of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.HilbertComplex`.

* **Fredholm alternative.** For any formally self-adjoint elliptic `L : Γ(F) → Γ(F)` of positive
  order, the smooth sections of `F` are the direct sum of the range and the kernel of `L`
  (`TauCeti.IsSectionClassicalElliptic.range_sup_ker_eq_top`,
  `TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`).
* **Hodge decomposition.** Applied to `L = Δ`, every smooth section of `F` is `h + Δ w` with `w`
  smooth and `h` harmonic
  (`TauCeti.IsSectionClassicalElliptic.range_comp_add_comp_sup_ker_inf_ker_eq_top`), hence
  `P u + h + Q' w` with `u`, `w` smooth
  (`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`).
  If `Q ∘ P = 0` the sum is direct: `P Γ(E) + ℋ` and `Q' Γ(G)` are complements
  (`TauCeti.IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range`), and `P Γ(E)` meets
  `ℋ ⊆ ker P'` only in `0` (`ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`), so

  `Γ(F) = P Γ(E) ⊕ ℋ ⊕ Q' Γ(G)`.
* **Cohomology.** If `Q ∘ P = 0`, the kernel of `Q` is `P Γ(E) + ℋ`
  (`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`), a direct sum by the same
  disjointness, so the harmonic sections represent the smooth cohomology `ker Q ⧸ range P` of the
  complex (`TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`), which is finite
  dimensional (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`).

## The argument

Let `L : Γ(F) → Γ(F)` be elliptic of order `k > 0` and formally self-adjoint, for instance
`L = Δ` with `k = 2m` (`TauCeti.forall_integral_inner_comp_add_comp_eq`). Read `L` in `L²(F, μ)`
through its realization `A` with domain `H^k(M; F)` (`TauCeti.sectionChartSobolevRealization`).
Then `A` is self-adjoint with compact resolvent
(`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`,
`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`), so its
range is the orthogonal complement of its kernel (`IsSelfAdjoint.range_eq_orthogonal_ker`). By
elliptic regularity
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`) an
element of the domain which `A` maps to a smooth section lies in every `H^s(M; F)`, hence is
smooth (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq`).
So for a smooth `f`, the orthogonal projection of `f` onto `ker A` is a smooth section `h` with
`L h = 0`, and `f - h = L w` for a smooth `w`. For `L = Δ`, `h` is harmonic since
`∫ ⟪Δ h, h⟫ dμ = ∫ ‖P' h‖² dμ + ∫ ‖Q h‖² dμ` (`TauCeti.ker_comp_add_comp_eq_inf_ker`), and

`f = P (P' w) + h + Q' (Q w)`.

The independence of the summands and the description of `ker Q` only use formal adjointness:
if `P' (P u) = 0` then `∫ ‖P u‖² dμ = ∫ ⟪u, P' (P u)⟫ dμ = 0`, and `μ` charges every nonempty open
set.

## Main results

* `TauCeti.IsSectionClassicalElliptic.range_sup_ker_eq_top`,
  `TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`: the range and the kernel of a formally
  self-adjoint elliptic operator of positive order are complements in the smooth sections.
* `TauCeti.IsSectionClassicalElliptic.range_comp_add_comp_sup_ker_inf_ker_eq_top`: every smooth
  section is a harmonic section plus an element of the range of the Laplacian.
* `TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`: the Hodge
  decomposition `Γ(F) = P Γ(E) + ℋ + Q' Γ(G)`.
* `TauCeti.IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range`: `P Γ(E) + ℋ` and
  `Q' Γ(G)` are complements.
* `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`: `ker Q = P Γ(E) + ℋ`.
* `TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`,
  `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`: harmonic sections
  represent the smooth cohomology, which is finite dimensional.
* `TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology_symm_mk_eq_iff`: the harmonic
  representative of the class of `k` is the harmonic `h` with `k - h ∈ range P`.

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

omit [ContinuousFiberNorm V E] in
/-- For a measure with a smooth positive density, which charges every nonempty open set, the range
of an operator meets the kernel of its formal adjoint only in `0`
(`ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`). -/
private theorem disjoint_range_ker_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    Disjoint (LinearMap.range P) (LinearMap.ker P') :=
  haveI := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPP'

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] [ContinuousFiberNorm X G] in
/-- If `Q ∘ P = 0`, the range of `P` and the harmonic sections `ker P' ∩ ker Q` lie in `ker Q`. -/
private theorem range_sup_ker_inf_ker_le_ker (hQP : Q ∘ₗ P = 0) :
    LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ≤ LinearMap.ker Q :=
  sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right

end FormalAdjoint

variable [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ X] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]

/-! ### Smooth regularity in `L²` -/

section Regularity

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization W (π W F)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hψ hρψ

include t hρ in
/-- **The Fredholm alternative for a smooth section**, for chart and frame data of `F`: if `L` is a
formally self-adjoint elliptic operator of order `k > 0` on `Γ(F)`, every smooth section `f` of `F`
is `h + L w` with `L h = 0` and `w` smooth. -/
private theorem exists_mem_ker_apply_eq_sub
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {k : ℝ}
    (hL : IsSectionClassicalElliptic k L)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hLk : L ∈ sectionClassicalPseudodifferentialOperators k)
    (hLL : ∀ u v, ∫ x, ⟪L u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, L v x⟫_ℂ ∂μ) (hk : 0 < k)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h ∈ LinearMap.ker L, ∃ w, L w = f - h := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- A basis of the model fibre `W`.
  let b := Module.finBasis ℂ W
  -- The realization `A` of `L` in `L²(F, μ)`, self-adjoint with compact resolvent.
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ L hk.le
  have hA : IsSelfAdjoint A := hL.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ hk.le hF hLk hLL
  have hres : A.HasCompactResolvent := hL.hasCompactResolvent_sectionChartSobolevRealization hμ he
    ψ t ρ hρ b hψ hρψ hF hLk hk hLL
  have := hres.hasOrthogonalProjection_ker
  -- On smooth sections `A` is `L`.
  have hAtoLp (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (z : A.domain)
      (hz : ContMDiffSection.toLp 2 μ u = z) : A z = ContMDiffSection.toLp 2 μ (L u) := by
    rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _
      hk.le hLk u]
    exact congrArg A (Subtype.ext hz.symm)
  -- The projection of `f` onto `ker A` is a smooth section `h` with `L h = 0`.
  obtain ⟨y, hy, hAy⟩ := LinearPMap.mem_ker_iff.1
    (A.ker.starProjection_apply_mem (ContMDiffSection.toLp 2 μ f))
  obtain ⟨h, hh⟩ := hL.exists_toLp_eq_of_sectionChartSobolevRealization_eq hμ he ψ t ρ hρ b hψ hρψ
    he ψ t ρ hρ b hψ hρψ hk.le hLk y (g := 0) (by rw [hAy, map_zero])
  refine ⟨h, LinearMap.mem_ker.2 (ContMDiffSection.toLp_injective 2 μ ?_), ?_⟩
  · rw [← hAtoLp h y hh, hAy, map_zero]
  -- The rest `f - h` is orthogonal to `ker A`, hence `A z` for some smooth `z = w`.
  obtain ⟨z, hz⟩ := (hA.exists_apply_eq_iff_mem_orthogonal_ker hres).2
    (A.ker.sub_starProjection_mem_orthogonal (ContMDiffSection.toLp 2 μ f))
  have hz' : A z = ContMDiffSection.toLp 2 μ (f - h) := by rw [hz, hy, ← hh, map_sub]
  obtain ⟨w, hw⟩ := hL.exists_toLp_eq_of_sectionChartSobolevRealization_eq hμ he ψ t ρ hρ b hψ hρψ
    he ψ t ρ hρ b hψ hρψ hk.le hLk z hz'
  exact ⟨w, ContMDiffSection.toLp_injective 2 μ (by rw [← hAtoLp w z hw, hz'])⟩

end Regularity

/-! ### Formally self-adjoint elliptic operators -/

section SelfAdjoint

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {k : ℝ}
  (hL : IsSectionClassicalElliptic k L)
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hLk : L ∈ sectionClassicalPseudodifferentialOperators k)
  (hLL : ∀ u v, ∫ x, ⟪L u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, L v x⟫_ℂ ∂μ) (hk : 0 < k)

include hμ hL hF hLk hLL hk

/-- **The Fredholm alternative on smooth sections.** On a compact manifold modelled on `ℝⁿ`, with a
finite measure `μ` that has a smooth positive density, let `F` be a bundle with a smooth Hermitian
metric and `L : Γ(F) → Γ(F)` a formally self-adjoint elliptic classical pseudodifferential operator
of order `k > 0`. Then every smooth section of `F` is `L w + h` with `w` smooth and `L h = 0`. -/
theorem IsSectionClassicalElliptic.range_sup_ker_eq_top :
    LinearMap.range L ⊔ LinearMap.ker L = ⊤ := by
  -- Chart and frame data for `F`, with chart cutoffs adding up to `1`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨h, hh, w, hw⟩ := exists_mem_ker_apply_eq_sub
    (he := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i))
    (t := fun i ↦ trivializationAt W F (c i)) (hρ := hρ) hμ hψ hρψ hL hF hLk hLL hk f
  rw [← sub_add_cancel f h, ← hw]
  exact Submodule.add_mem_sup ⟨w, rfl⟩ hh

/-- **The range and the kernel of a formally self-adjoint elliptic operator are complements.**
Under the hypotheses of `TauCeti.IsSectionClassicalElliptic.range_sup_ker_eq_top`, the smooth
sections of `F` are the direct sum of the range and the kernel of `L`: since `L` is its own formal
adjoint, its range meets its kernel only in `0`
(`ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`). -/
theorem IsSectionClassicalElliptic.isCompl_range_ker :
    IsCompl (LinearMap.range L) (LinearMap.ker L) :=
  ⟨disjoint_range_ker_of_hasSmoothPositiveDensity hμ hLL,
    codisjoint_iff.2 (hL.range_sup_ker_eq_top hμ hF hLk hLL hk)⟩

end SelfAdjoint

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

/-- **Smooth sections modulo the range of the Laplacian.** On a compact manifold modelled on
`ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles
with Hermitian fibres, that of `F` smooth. Let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be classical
pseudodifferential operators of order `m > 0`, with formal adjoints `P'` and `Q'` of order `m`,
such that the Laplacian `Δ = P P' + Q' Q` is elliptic of order `2m`. Then every smooth section of
`F` is `h + Δ w` with `w` smooth and `h` harmonic, `P' h = 0` and `Q h = 0`. This is
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_eq_top` for the formally self-adjoint `Δ`, whose
kernel is `ker P' ∩ ker Q` (`TauCeti.ker_comp_add_comp_eq_inf_ker`). -/
theorem IsSectionClassicalElliptic.range_comp_add_comp_sup_ker_inf_ker_eq_top :
    LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q) ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) = ⊤ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [← ker_comp_add_comp_eq_inf_ker hPP' hQQ']
  exact hΔ.range_sup_ker_eq_top hμ hF
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')
    (forall_integral_inner_comp_add_comp_eq hPP' hQQ') (by positivity)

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
  refine eq_top_iff.2 fun f _ ↦ ?_
  have hf : f ∈ LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q) ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
    rw [hΔ.range_comp_add_comp_sup_ker_inf_ker_eq_top hμ hF hP hP' hQ hQ' hPP' hQQ' hm]
    trivial
  obtain ⟨_, ⟨w, rfl⟩, h, hh, rfl⟩ := Submodule.mem_sup.1 hf
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, add_right_comm]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, rfl⟩ hh) ⟨_, rfl⟩

/-- **The kernel of `Q` in an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` then
the smooth solutions of `Q f = 0` are the sums `P u + h` with `h` harmonic: the component `Q' w` of
the Hodge decomposition of `f` satisfies `Q (Q' w) = 0`, hence vanishes. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker (hQP : Q ∘ₗ P = 0) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  refine le_antisymm (fun f hf ↦ ?_) (range_sup_ker_inf_ker_le_ker hQP)
  have hmem : f ∈ LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔
      LinearMap.range Q' := by
    rw [hΔ.range_sup_ker_inf_ker_sup_range_eq_top hμ hF hP hP' hQ hQ' hPP' hQQ' hm]
    trivial
  obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hmem
  -- `Q (Q' w) = Q f - Q a = 0`, since `a` lies in `ker Q`.
  have hQa : Q a = 0 := LinearMap.mem_ker.1 (range_sup_ker_inf_ker_le_ker hQP ha)
  have hQw : Q (Q' w) = 0 := by
    rw [← LinearMap.mem_ker.1 hf, map_add, hQa, zero_add]
  rw [Submodule.disjoint_def.1 (disjoint_range_ker_of_hasSmoothPositiveDensity hμ
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')) _ ⟨w, rfl⟩ hQw,
    add_zero]
  exact ha

/-- **The Hodge decomposition is direct.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
smooth sections of `F` are the direct sum of `P Γ(E) + ℋ` and `Q' Γ(G)`, where `ℋ = ker P' ∩ ker Q`
are the harmonic sections: `P Γ(E) + ℋ` lies in `ker Q`, which meets the range of `Q'` only in `0`.
The summands `P Γ(E)` and `ℋ` are moreover independent since `P Γ(E)` meets `ker P'` only in `0`
(`ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`). -/
theorem IsSectionClassicalElliptic.isCompl_range_sup_ker_inf_ker_range (hQP : Q ∘ₗ P = 0) :
    IsCompl (LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q)) (LinearMap.range Q') := by
  refine ⟨Disjoint.mono_left (range_sup_ker_inf_ker_le_ker hQP)
    (disjoint_range_ker_of_hasSmoothPositiveDensity hμ
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')).symm,
    codisjoint_iff.2 (hΔ.range_sup_ker_inf_ker_sup_range_eq_top hμ hF hP hP' hQ hQ' hPP' hQQ' hm)⟩

/-- **Harmonic sections represent the cohomology of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
quotient map sends the harmonic sections `ℋ = ker P' ∩ ker Q` isomorphically onto the smooth
cohomology `ker Q ⧸ range P` of the complex
`Γ(E) --P--> Γ(F) --Q--> Γ(G)`, since `ker Q = P Γ(E) + ℋ`
(`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`) and `P Γ(E)` meets `ℋ` only in
`0` (`ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`). -/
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
      exact Subtype.ext ((Submodule.disjoint_def.1
        (disjoint_range_ker_of_hasSmoothPositiveDensity hμ hPP')) _ hh h.property.1)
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

/-- **The harmonic representative of a cohomology class.** The inverse of
`TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology` sends the class of `k ∈ ker Q`
to the harmonic section `h` exactly when `k - h` lies in the range of `P`. -/
theorem IsSectionClassicalElliptic.harmonicSectionsEquivCohomology_symm_mk_eq_iff
    (hQP : Q ∘ₗ P = 0) (k : ↥(LinearMap.ker Q)) (h : ↥(LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    (hΔ.harmonicSectionsEquivCohomology hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP).symm
        (Submodule.Quotient.mk k) = h ↔
      (k : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) - h ∈ LinearMap.range P := by
  rw [LinearEquiv.symm_apply_eq, harmonicSectionsEquivCohomology_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]

/-- The harmonic representative
`(TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology …).symm` of the class of
`k ∈ ker Q` differs from `k` by an element of the range of `P`. -/
theorem IsSectionClassicalElliptic.sub_harmonicSectionsEquivCohomology_symm_mk_mem_range
    (hQP : Q ∘ₗ P = 0) (k : ↥(LinearMap.ker Q)) :
    (k : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) -
        ↑((hΔ.harmonicSectionsEquivCohomology hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP).symm
          (Submodule.Quotient.mk k)) ∈ LinearMap.range P :=
  (hΔ.harmonicSectionsEquivCohomology_symm_mk_eq_iff hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP k
    _).1 rfl

/-- **The cohomology of an elliptic complex is finite dimensional.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`, if `Q ∘ P = 0` the
smooth cohomology `ker Q ⧸ range P` of `Γ(E) --P--> Γ(F) --Q--> Γ(G)` is finite dimensional: it is
isomorphic to the harmonic sections
(`TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`), which lie in the kernel of
the elliptic Laplacian `P P' + Q' Q`. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range (hQP : Q ∘ₗ P = 0) :
    FiniteDimensional ℂ
      (↥(LinearMap.ker Q) ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) :=
  haveI := hΔ.finiteDimensional_ker_inf_ker hP hP' hQ hQ'
  (hΔ.harmonicSectionsEquivCohomology hμ hF hP hP' hQ hQ' hPP' hQQ' hm hQP).finiteDimensional

end Hodge

end TauCeti
