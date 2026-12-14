/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex

/-!
# The index of the folded operator of an elliptic complex

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F` smooth complex vector bundles over `M` with smooth Hermitian metrics.
Consider classical pseudodifferential operators `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` of a
common order `m > 0` with `Q ∘ P = 0` and `P ∘ Q = 0`, a *two-periodic complex*

`Γ(E) --P--> Γ(F) --Q--> Γ(E) --P--> Γ(F) --Q--> ⋯`,

and let `P'`, `Q'` be formal adjoints of `P`, `Q` for `μ` and the Hermitian metrics. Every finite
complex `Γ(E₀) → Γ(E₁) → ⋯ → Γ(E_N)` folds into one, with `E` the sum of the bundles of even
degree, `F` the sum of those of odd degree, `P` the differential on even degrees and `Q` the
differential on odd degrees; for the de Rham complex this is `d : Ω^even → Ω^odd` together with
`d : Ω^odd → Ω^even`. The two cohomology groups of the folded complex of smooth sections,

`H⁰ = ker P ⧸ range Q` and `H¹ = ker Q ⧸ range P`,

are the even and the odd part of the cohomology of the original complex.

The **folded operator** of the complex is `D = P + Q' : Γ(E) → Γ(F)`, with formal adjoint
`D' = P' + Q` (`ContMDiffSection.forall_integral_inner_add_eq`). This file proves the statement of
Atiyah and Singer (I, §7) that its index is the Euler characteristic of the complex.

* **Ellipticity.** Since `Q ∘ P = 0` forces `P' ∘ Q' = 0`
  (`ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq`), and likewise `P ∘ Q = 0` forces
  `Q' ∘ P' = 0`, the products `D' D` and `D D'` are the Laplacians `Q Q' + P' P` and `P P' + Q' Q`
  of the complex at `E` and at `F`. So `D` is elliptic of order `m` exactly when both Laplacians
  are elliptic of order `2m` (`TauCeti.isSectionClassicalElliptic_add_iff_comp_add_comp`): the
  principal symbol of `D` is injective wherever that of `D' D` is bijective, and surjective
  wherever that of `D D'` is bijective. By the ellipticity
  criterion for Laplacians (`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`), this happens
  exactly when the symbol sequences of the complex are exact at every nonzero covector, at `E` and
  at `F` (`TauCeti.isSectionClassicalElliptic_add_iff_exact`).
* **Kernels.** The smooth solutions of `D u = 0` are the harmonic sections `P u = 0`, `Q' u = 0`
  of the complex at `E` (`ContMDiffSection.ker_add_eq_inf_ker`): if `P u = -Q' u`, this section
  lies both in the range of `Q'` and in the kernel of `Q`, which meet only in `0`. Likewise the
  smooth solutions of `D' v = 0` are the harmonic sections `P' v = 0`, `Q v = 0` at `F`.
* **The index.** The index of the extension `D : H^s(M; E) → H^{s - m}(M; F)` is
  `dim ker D - dim ker D'`
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`),
  and by the smooth Hodge theorem the harmonic sections at `E` and at `F` represent `H⁰` and `H¹`
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range`). So

  `index D = dim H⁰ - dim H¹`

  (`index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`).

## Main results

* `TauCeti.isSectionClassicalElliptic_add_iff_comp_add_comp`,
  `TauCeti.isSectionClassicalElliptic_add_iff_exact`: the folded operator is elliptic exactly when
  the Laplacians of the complex at `E` and at `F` are, and exactly when its symbol complex is
  exact.
* `index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: the index of the folded operator is the Euler
  characteristic `dim H⁰ - dim H¹` of the complex.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the Euler characteristic as the index of the folded
  operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

/-! ### Ellipticity of the folded operator -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- **The folded operator is elliptic exactly when the complex is.** On a compact manifold, let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be classical pseudodifferential operators of order `m`
with `Q ∘ P = 0` and `P ∘ Q = 0`, and `P'`, `Q'` formal adjoints of `P`, `Q` for a measure with a
smooth positive density and smooth Hermitian metrics. The folded operator `P + Q'` is elliptic of
order `m` exactly when the Laplacians `Q Q' + P' P` at `E` and `P P' + Q' Q` at `F` are elliptic of
order `2m`, which are its products with its formal adjoint `P' + Q`. -/
theorem isSectionClassicalElliptic_add_iff_comp_add_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hPQ : P ∘ₗ Q = 0) :
    IsSectionClassicalElliptic m (P + Q') ↔
      IsSectionClassicalElliptic (2 * m) (Q ∘ₗ Q' + P' ∘ₗ P) ∧
        IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hF hE
    hQ hQQ'
  have hD : P + Q' ∈ sectionClassicalPseudodifferentialOperators m := add_mem hP hQ'
  have hD' : P' + Q ∈ sectionClassicalPseudodifferentialOperators m := add_mem hP' hQ
  have hDD' := ContMDiffSection.forall_integral_inner_add_eq hPP' hQQ'
  -- The two products of `P + Q'` and `P' + Q` are the two Laplacians.
  have h₁ : (P' + Q) ∘ₗ (P + Q') = Q ∘ₗ Q' + P' ∘ₗ P := by
    rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp, hQP,
      ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq hPP' hQQ' hQP]
    abel
  have h₂ : (P + Q') ∘ₗ (P' + Q) = P ∘ₗ P' + Q' ∘ₗ Q := by
    rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp, hPQ,
      ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq hQQ' hPP' hPQ]
    abel
  rw [two_mul, ← h₁, ← h₂]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h' := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hD hDD').2 h
    exact ⟨h'.comp hD' hD h, h.comp hD hD' h'⟩
  · -- The principal symbol of `P + Q'` has a left inverse and a right inverse.
    refine isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
    have hl := isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 h₁ x) ξ hξ
    have hr := isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 h₂ x) ξ hξ
    rw [sectionClassicalPrincipalSymbol_comp hD' hD, LinearMap.coe_comp] at hl
    rw [sectionClassicalPrincipalSymbol_comp hD hD', LinearMap.coe_comp] at hr
    exact ⟨hl.1.of_comp, hr.2.of_comp⟩

/-- **The folded operator is elliptic exactly when the symbol complex is exact.** Under the
hypotheses of `TauCeti.isSectionClassicalElliptic_add_iff_comp_add_comp`, the folded operator
`P + Q'` is elliptic of order `m` exactly when, at every nonzero covector `ξ ∈ T*ₓM`, the symbol
sequences `σ_m(Q)(x, ξ)`, `σ_m(P)(x, ξ)` at `E_x` and `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` at `F_x` are
exact. -/
theorem isSectionClassicalElliptic_add_iff_exact
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hPQ : P ∘ₗ Q = 0) :
    IsSectionClassicalElliptic m (P + Q') ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m Q x ξ)
            (sectionClassicalPrincipalSymbol m P x ξ) ∧
          Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
            (sectionClassicalPrincipalSymbol m Q x ξ) := by
  have hPP'r := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hE hF).2 hPP'
  have hQQ'r := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hF hE).2 hQQ'
  -- Put the real fibre metrics `Re ⟪·, ·⟫_ℂ` in scope, for which multiplication by `i` is an
  -- isometry.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  have hIE (x : M) (v w : E x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ :=
    real_inner_smul_smul_of_norm_eq_one Complex.norm_I v w
  have hIF (x : M) (v w : F x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ :=
    real_inner_smul_smul_of_norm_eq_one Complex.norm_I v w
  rw [isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hF hP hQ hPP' hQQ' hQP hPQ,
    isSectionClassicalElliptic_comp_add_comp_iff hμ hIF hIE hIF hQ hP (.of_compactSpace Q')
      (.of_compactSpace P') hQQ'r hPP'r (by rw [hPQ]; exact zero_mem _),
    isSectionClassicalElliptic_comp_add_comp_iff hμ hIE hIF hIE hP hQ (.of_compactSpace P')
      (.of_compactSpace Q') hPP'r hQQ'r (by rw [hQP]; exact zero_mem _)]
  exact ⟨fun h x ξ hξ ↦ ⟨h.1 x ξ hξ, h.2 x ξ hξ⟩,
    fun h ↦ ⟨fun x ξ hξ ↦ (h x ξ hξ).1, fun x ξ hξ ↦ (h x ξ hξ).2⟩⟩

/-! ### The index of the folded operator -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}

namespace IsSectionClassicalElliptic

/-- **The index of the folded operator is the Euler characteristic.** On a compact manifold, let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be classical pseudodifferential operators of order `m > 0`
with `Q ∘ P = 0` and `P ∘ Q = 0`, between bundles with smooth Hermitian metrics, and `P'`, `Q'`
formal adjoints of `P`, `Q` for a measure `μ` with a smooth positive density. If the folded
operator `P + Q'` is elliptic, then for every real `s` the index of its extension
`H^s(M; E) → H^{s - m}(M; F)` is the Euler characteristic

`dim (ker P ⧸ range Q) - dim (ker Q ⧸ range P)`

of the complex of smooth sections `Γ(E) --P--> Γ(F) --Q--> Γ(E)`. -/
theorem index_sectionChartSobolevExtension_add_eq_finrank_quotient_sub_finrank_quotient
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hPQ : P ∘ₗ Q = 0) (hD : IsSectionClassicalElliptic m (P + Q')) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + Q') s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker P ⧸ (LinearMap.range Q).comap (LinearMap.ker P).subtype) -
        Module.finrank ℂ
          (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hF hE
    hQ hQQ'
  obtain ⟨hΔE, hΔF⟩ :=
    (isSectionClassicalElliptic_add_iff_comp_add_comp hμ hE hF hP hQ hPP' hQQ' hQP hPQ).1 hD
  -- The kernels of `P + Q'` and of its formal adjoint `P' + Q` are the harmonic sections.
  have hker : LinearMap.ker (P + Q') = LinearMap.ker Q' ⊓ LinearMap.ker P :=
    (ContMDiffSection.ker_add_eq_inf_ker hQQ' hQP).trans (inf_comm _ _)
  have hker' : LinearMap.ker (P' + Q) = LinearMap.ker P' ⊓ LinearMap.ker Q :=
    ContMDiffSection.ker_add_eq_inf_ker
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')
      (ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq hQQ' hPP' hPQ)
  rw [hD.index_sectionChartSobolevExtension_eq_finrank_sub_finrank hμ hE hF (add_mem hP hQ')
      (ContMDiffSection.forall_integral_inner_add_eq hPP' hQQ') hψ hρψ hφ hχφ s, hker, hker',
    hΔE.finrank_ker_quotient_range hμ hE hQ hQ' hP hP' hQQ' hPP' hPQ hm,
    hΔF.finrank_ker_quotient_range hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm]

end IsSectionClassicalElliptic

end TauCeti
