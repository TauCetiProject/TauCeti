/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# Solvability of elliptic equations between vector bundles on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `E`, `F` smooth
complex vector bundles with finite-dimensional model fibres whose fibres carry Hermitian inner
products, smooth in the sense that their real parts `Re ⟪·, ·⟫_ℂ` form smooth Riemannian metrics
(`IsContMDiffRiemannianBundle`); the fibre norms of `F` are continuous
(`TauCeti.ContinuousFiberNorm`), so that `L²(F, μ)` is defined. Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`) and `Q : Γ(F) → Γ(E)` a formal adjoint of `P` for `μ` and
the Hermitian metrics, `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth sections `u` and `v`. This
file proves that the equation `P u = f` is solvable exactly when `f` satisfies the finitely many
**compatibility conditions** given by the smooth solutions of `Q v = 0`:

* for a smooth section `f` of `F`, there is a smooth section `u` of `E` with `P u = f` exactly when
  `∫ ⟪v, f⟫ dμ = 0` for every smooth `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`);
* for every real `s` and every `f` in the Sobolev space `H^{s - m}(M; F)` of chart and frame data
  (`TauCeti.sectionChartSobolevSpace`), there is `u ∈ H^s(M; E)` with `P u = f` exactly when the
  pairing `⟨v, f⟩` of `f` with `v` (`TauCeti.sectionChartSobolevPairing`) vanishes for every smooth
  `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff`), also when
  `s - m` is negative and `f` is not a section.

So the cokernel of `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the kernel of `Q`
(`TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension`), and the
index of `P` is `dim ker P - dim ker Q`
(`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`).
These are the bundle forms of the statements for operators on functions, such as
`TauCeti.IsClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`.

Both rest on the regularity of the kernel: the Sobolev solutions of `P x = 0`, in any order `s`, are
the smooth solutions (`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`). By
elliptic regularity on the Sobolev scale
(`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`) such an `x` lies in
every `H^u(M; E)`, and an element of every Sobolev space is a smooth section
(`TauCeti.mem_range_toSectionChartSobolevSpace_iff`). This needs no metric.

## The argument

That the conditions are necessary is
`TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`, read for the real parts of the
Hermitian metrics, for which `Q` is a formal adjoint of `P` in the sense of
`LinearMap.IsFormalAdjoint`; so `Q` is also an elliptic classical pseudodifferential
operator of order `m` (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`,
`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`). For the converse, first let `f` be
smooth, and work in `L²(F, μ) ≃ H⁰(M; F)` (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`).
If `g ∈ L²(F, μ)` is orthogonal to `P u` for every smooth `u`, then pairing the extension
`Q g ∈ H^{-m}(M; E)` with a smooth section `w` gives `⟨w, Q g⟩ = ⟨P w, g⟩ = ⟪P w, g⟫ = 0`
(`TauCeti.sectionChartSobolevPairing_comp_of_isFormalAdjoint`), since the pairing of order `0` is
the `L²` inner product
(`TauCeti.sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection`).
The pairings with smooth sections determine the
elements of `H^{-m}(M; E)` (`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`), so `Q g = 0`, and
`g` is a smooth solution of `Q g = 0` by the regularity of the kernel. So a smooth `f` satisfying
the compatibility conditions is orthogonal to the orthogonal complement of the range of `P` on
smooth sections, hence lies in the closure of that range in `L²`. Read in
`H^{m - m}(M; F) ⊇ H⁰(M; F)`, this closure lies in the range of
`P : H^m(M; E) → H^{m - m}(M; F)`, which is closed by the Fredholm property
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`).
By elliptic regularity the solution is smooth.

For `f ∈ H^{s - m}(M; F)`, let `v₁, …, v_d` be a basis of the kernel of `Q`, and
`Ψ f = (⟨vᵢ, f⟩)ᵢ`. The map `v ↦ Ψ v` on the kernel of `Q` is injective, since `μ` is positive on
nonempty open sets, so it is bijective. With `σ` its inverse, `Π = 1 - σ ∘ Ψ` is a continuous
projection of `H^{s - m}(M; F)` onto the kernel of `Ψ`. It maps smooth sections to smooth sections
satisfying the compatibility conditions, which lie in the closed range of `P` by the smooth case, so
by density it maps `H^{s - m}(M; F)` into that range. An `f` with `Ψ f = 0` is `Π f`. So the range
of `P` is the kernel of `Ψ`, and `Ψ`, which is onto, identifies the cokernel of `P` with `ℂᵈ`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`: the Sobolev solutions of
  `P x = 0` are the smooth ones.
* `TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`: `P u = f` has a
  smooth solution exactly when `f` is `L²`-orthogonal to the kernel of the formal adjoint.
* `TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff`: the same on the
  whole Sobolev scale, with the compatibility conditions read through the pairings with smooth
  sections.
* `TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension`: the
  cokernel of `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the kernel of the formal
  adjoint.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`:
  the index of `P` is `dim ker P - dim ker Q`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §11
  (solvability of elliptic equations on compact manifolds).
-/

public section

noncomputable section

open Bundle Set MeasureTheory OpenPartialHomeomorph ComplexConjugate
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {m : ℝ}
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {b' : Module.Basis κ' ℂ W}

/-! ### Regularity of the kernel -/

section Kernel

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}

/-- **Sobolev solutions of `P x = 0` are smooth.** On a compact manifold, the kernel of the
extension `H^s(M; E) → H^{s - m}(M; F)` of an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` consists of the smooth sections `u` with `P u = 0`, for every
real `s`. -/
theorem IsSectionClassicalElliptic.ker_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    LinearMap.ker
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap =
      (LinearMap.ker P).map (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
    (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ (le_refl (s - m))
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    -- `P x = 0` lies in every `H^{u - m}(M; F)`, so `x` lies in every `H^u(M; E)`.
    have hxu (u : ℝ) (hu : s ≤ u) : x ∈ range (sectionChartSobolevInclusion he ψ t ρ hρ b hu) :=
      hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ hu (y := 0)
        (by rw [hx, map_zero])
    obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 hxu
    refine ⟨u, ?_, rfl⟩
    -- The element of `H^{s - m}(M; F)` of `P u` vanishes, so `P u = 0`.
    refine toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (s - m) ?_
    rw [← hT, hx, map_zero]
  · rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hT, LinearMap.mem_ker.1 hu, map_zero]

/-- On a compact manifold, the kernel of the extension `H^s(M; E) → H^{s - m}(M; F)` of an
elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has the dimension of
the space of smooth solutions of `P u = 0`, for every real `s`. -/
theorem IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    Module.finrank ℂ (LinearMap.ker
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker P) := by
  rw [hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s]
  exact (Submodule.equivMapOfInjective _ (toSectionChartSobolevSpace_injective he ψ t ρ hρ b hψ hρψ
    s) _).finrank_eq.symm

end Kernel

/-! ### Solvability -/

section Solvability

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] in
/-- A formal adjoint for the Hermitian metrics is a formal adjoint for their real parts, in the
sense of `LinearMap.IsFormalAdjoint`. -/
private theorem isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  refine LinearMap.isFormalAdjoint_iff_forall_integral_complexInnerSection_eq.2 fun u v ↦ ?_
  simpa only [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_eq_inner]
    using hPQ u v

omit [ContinuousFiberNorm W F] in
/-- **The formal adjoint of an elliptic operator.** A formal adjoint `Q : Γ(F) → Γ(E)`, for the
Hermitian metrics, of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m` is again an elliptic classical pseudodifferential operator of order `m`. -/
private theorem IsSectionClassicalElliptic.mem_and_isSectionClassicalElliptic_of_forall_integral
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q := by
  have hPQ' := isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  -- Multiplication by `i` preserves the real parts of the Hermitian metrics.
  have hIE (x : M) (v w : E x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ := by
    simpa using real_inner_smul_smul Complex.I v w
  have hIF (x : M) (v w : F x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ := by
    simpa using real_inner_smul_smul Complex.I v w
  exact ⟨mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hIE hIF hP
    (IsSectionProperlySupported.of_compactSpace Q) hPQ',
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hIE hIF hP
      (IsSectionProperlySupported.of_compactSpace Q) hPQ').2 hPe⟩

/-- **Weak solutions of the adjoint equation are smooth.** An element `g` of `H⁰(M; F)` whose image
in `L²(F, μ)` is orthogonal to `P u` for every smooth `u` is a smooth solution of `Q g = 0`. -/
private theorem IsSectionClassicalElliptic.exists_eq_toSectionChartSobolevSpace_of_forall_inner
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {g : sectionChartSobolevSpace he' φ t' χ hχ b' 0}
    (hg : ∀ u, ⟪ContMDiffSection.toLp 2 μ (P u),
      sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ g⟫_ℂ = 0) :
    ∃ v, Q v = 0 ∧ toSectionChartSobolevSpace he' φ t' χ hχ b' 0 v = g := by
  obtain ⟨hQ, hQe⟩ := hPe.mem_and_isSectionClassicalElliptic_of_forall_integral hμ hE hF hP hPQ
  have hPQ' := isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ
  -- Chart and frame data of `E` to read `Q g` in `H^{-m}(M; E)`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set b := Module.finBasis ℂ V
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  -- The extension `Q g ∈ H^{-m}(M; E)` pairs with every smooth `w` as `g` pairs with `P w`, and the
  -- pairing of order `0` is the `L²` inner product.
  have hg0 : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m) g = 0 := by
    refine eq_of_forall_sectionChartSobolevPairing_eq hμ hψ hρψ fun w ↦ ?_
    rw [map_zero, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevPairing_comp_of_isFormalAdjoint hμ hφ hχφ hψ hρψ hPQ'.symm
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ le_rfl),
      sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection hμ hφ hχφ
        hF, hg]
  have hker : g ∈ LinearMap.ker
      (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m)).toLinearMap :=
    LinearMap.mem_ker.2 hg0
  rw [hQe.ker_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ 0] at hker
  obtain ⟨v, hv, rfl⟩ := hker
  exact ⟨v, hv, rfl⟩

/-- **The smooth case, in `H^{m - m}(M; F)`.** A smooth section `f` that is `L²`-orthogonal to every
smooth solution of `Q v = 0` is, read in `H^{m - m}(M; F)`, in the range of the extension
`H^m(M; E) → H^{m - m}(M; F)` of `P`. -/
private theorem IsSectionClassicalElliptic.toSectionChartSobolevSpace_mem_range_of_forall_integral
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hf : ∀ v, Q v = 0 → ∫ x, ⟪v x, f x⟫_ℂ ∂μ = 0) :
    toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) f ∈ LinearMap.range
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m (m - m)).toLinearMap := by
  set e₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- The range `R` of `P` on smooth sections, in `L²`.
  set R : Submodule ℂ (LpSection ℂ W F 2 μ) :=
    LinearMap.range (ContMDiffSection.toLp 2 μ ∘ₗ P)
  -- `f` is orthogonal to `Rᗮ`, whose elements are the smooth solutions of `Q v = 0`.
  have hfR : ContMDiffSection.toLp 2 μ f ∈ Rᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_
    obtain ⟨v, hv, hvg⟩ :=
      hPe.exists_eq_toSectionChartSobolevSpace_of_forall_inner hμ hE hF hP hPQ hφ hχφ
        (g := e₀.symm g) fun u ↦ by
          rw [e₀.apply_symm_apply]
          exact (Submodule.mem_orthogonal _ _).1 hg _ ⟨u, rfl⟩
    have hg' : g = ContMDiffSection.toLp 2 μ v := by
      rw [← e₀.apply_symm_apply g, ← hvg,
        sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
    rw [hg', ContMDiffSection.inner_toLp, hf v hv]
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hfR
  -- Read in `H^{m - m}(M; F)`, the closure of `R` lies in the closed range of `P` on `H^m(M; E)`.
  set J : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' (m - m) :=
    sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_self m).le ∘L
      (e₀.symm : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' 0)
  set S := LinearMap.range
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m (m - m)).toLinearMap
  have hS : IsClosed (S : Set (sectionChartSobolevSpace he' φ t' χ hχ b' (m - m))) :=
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ m).isClosed_range
  have hJ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      J (ContMDiffSection.toLp 2 μ u) = toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) u := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp,
      LinearMap.rangeClosureMap_toRangeClosure]
  have hRS : R.topologicalClosure ≤ S.comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hS.preimage J.continuous)
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ]
    exact ⟨toSectionChartSobolevSpace he ψ t ρ hρ b m u,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl u⟩
  have h := hRS hfR
  rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hJ] at h

/-- **Solvability in smooth sections.** Let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` between bundles with smooth Hermitian metrics on a compact
manifold, with formal adjoint `Q : Γ(F) → Γ(E)` for a finite measure `μ` with a smooth positive
density. For a smooth section `f` of `F`, the equation `P u = f` has a smooth solution `u` exactly
when `∫ ⟪v, f⟫ dμ = 0` for every smooth solution `v` of `Q v = 0`. -/
theorem IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (∃ u, P u = f) ↔ ∀ v, Q v = 0 → ∫ x, ⟪v x, f x⟫_ℂ ∂μ = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ v hv
    have h := hPQ u v
    rw [hv] at h
    calc ∫ x, ⟪v x, P u x⟫_ℂ ∂μ = ∫ x, conj ⟪P u x, v x⟫_ℂ ∂μ := by simp_rw [inner_conj_symm]
      _ = conj (∫ x, ⟪P u x, v x⟫_ℂ ∂μ) := integral_conj
      _ = 0 := by simp [h]
  -- Read the equation through chart and frame data of `E` and `F`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  obtain ⟨x, hx⟩ := hPe.toSectionChartSobolevSpace_mem_range_of_forall_integral (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hE hF hP hPQ hψ hρψ hφ hχφ hf
  rw [ContinuousLinearMap.coe_coe] at hx
  -- The solution `x ∈ H^m(M; E)` is smooth, by elliptic regularity.
  have hxa (a : ℝ) (ha : m ≤ a) : x ∈ range (sectionChartSobolevInclusion he ψ t ρ hρ b ha) :=
    hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ ha
      (y := toSectionChartSobolevSpace he' φ t' χ hχ b' (a - m) f)
      (by rw [hx, LinearMap.rangeClosureMap_toRangeClosure])
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 hxa
  refine ⟨u, toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (m - m) ?_⟩
  rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ le_rfl]
  exact hx

omit [ContinuousFiberNorm W F] in
/-- The smooth solutions of `Q v = 0` form a finite-dimensional space, as `Q` is elliptic. -/
private theorem IsSectionClassicalElliptic.finiteDimensional_ker_of_forall_integral
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    FiniteDimensional ℂ (LinearMap.ker Q) := by
  obtain ⟨hQ, hQe⟩ := hPe.mem_and_isSectionClassicalElliptic_of_forall_integral hμ hE hF hP hPQ
  obtain ⟨S, -, hN⟩ := hQe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hQ
  exact finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hN 1).2 (by norm_num)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [SecondCountableTopology M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
variable (μ) in
/-- The compatibility functionals `f ↦ (⟨vᵢ, f⟩)ᵢ` on `H^r(M; F)`, for a basis `vᵢ` of the smooth
solutions of `Q v = 0`, with the pairing of the real parts of the Hermitian metrics. -/
private def compatibilityCLM
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {d : Type*} (b₀ : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    sectionChartSobolevSpace he' φ t' χ hχ b' r →L[ℂ] (d → ℂ) :=
  letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  haveI := hF
  ContinuousLinearMap.pi fun i ↦ sectionChartSobolevPairing μ he' φ t' χ hχ b' (b₀ i) r

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [SecondCountableTopology M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
private theorem compatibilityCLM_apply
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {d : Type*} (b₀ : Module.Basis d ℂ (LinearMap.ker Q))
    {r : ℝ} (f : sectionChartSobolevSpace he' φ t' χ hχ b' r) (i : d) :
    compatibilityCLM μ hF b₀ r f i =
      letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      sectionChartSobolevPairing μ he' φ t' χ hχ b' (b₀ i) r f :=
  rfl

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [SecondCountableTopology M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
/-- The compatibility functionals of `f` vanish exactly when the pairing of `f` with every smooth
solution of `Q v = 0` vanishes. -/
private theorem compatibilityCLM_eq_zero_iff {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (b₀ : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {f : sectionChartSobolevSpace he' φ t' χ hχ b' r} :
    compatibilityCLM μ hF b₀ r f = 0 ↔ ∀ v, Q v = 0 →
      (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x);
        sectionChartSobolevPairing μ he' φ t' χ hχ b' v r f) = 0 := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  refine ⟨fun hf v hv ↦ ?_, fun hf ↦ funext fun i ↦ ?_⟩
  · -- The conjugate-linear functional `w ↦ ⟨w, f⟩` on the kernel of `Q` vanishes on the basis.
    have hIF (x : M) (v w : F x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ := by
      simpa using real_inner_smul_smul Complex.I v w
    have h : (ContinuousLinearMap.apply ℂ ℂ f).toLinearMap ∘ₛₗ
        sectionChartSobolevPairingₛₗ hμ hφ hχφ hIF r ∘ₛₗ
        (LinearMap.ker Q).subtype = 0 :=
      b₀.ext fun i ↦ by simpa [compatibilityCLM_apply hF] using congr_fun hf i
    simpa using LinearMap.congr_fun h ⟨v, hv⟩
  · rw [compatibilityCLM_apply hF, Pi.zero_apply]
    exact hf _ (b₀ i).property

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [ContinuousFiberNorm W F] in
/-- On smooth sections, the pairing of order `r` with a smooth section `v` is `∫ ⟪v, u⟫ dμ`, for the
Hermitian metrics. -/
private theorem sectionChartSobolevPairing_toSectionChartSobolevSpace_rclikeToReal
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (v u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (r : ℝ) :
    (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x);
      sectionChartSobolevPairing μ he' φ t' χ hχ b' v r
        (toSectionChartSobolevSpace he' φ t' χ hχ b' r u)) = ∫ x, ⟪v x, u x⟫_ℂ ∂μ := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ]
  simp only [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_eq_inner]

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The compatibility functionals restricted to the smooth solutions of `Q v = 0` form an
isomorphism onto `ℂᵈ`, as `μ` is positive on nonempty open sets. -/
private theorem bijective_compatibilityCLM_toSectionChartSobolevSpace {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (b₀ : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    Function.Bijective ((compatibilityCLM μ hF (he' := he') (φ := φ) (t' := t')
      (hχ := hχ) (b' := b') b₀ r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
  have := Fintype.ofFinite d
  have : FiniteDimensional ℂ (LinearMap.ker Q) := b₀.finiteDimensional_of_finite
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj : Function.Injective ((compatibilityCLM μ hF (he' := he') (φ := φ) (t' := t')
      (hχ := hχ) (b' := b') b₀ r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.subtype_apply] at hv
    -- `v` is orthogonal to the kernel of `Q`, in particular to itself.
    have h := (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ b₀).1 hv _ v.property
    rw [sectionChartSobolevPairing_toSectionChartSobolevSpace_rclikeToReal hμ hF hφ hχφ,
      ← ContMDiffSection.inner_toLp, inner_self_eq_zero,
      ← map_zero (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ)] at h
    exact Subtype.ext (ContMDiffSection.toLp_injective 2 μ h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_eq_card_basis b₀])).1 hinj⟩

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The compatibility functionals have a linear right inverse with values in the readings of the
smooth solutions of `Q v = 0`. -/
private theorem exists_rightInverse_compatibilityCLM {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (b₀ : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    ∃ σ : (d → ℂ) →ₗ[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r,
      (∀ z, compatibilityCLM μ hF b₀ r (σ z) = z) ∧
        ∀ z, ∃ v, Q v = 0 ∧ σ z = toSectionChartSobolevSpace he' φ t' χ hχ b' r v := by
  set E₀ := LinearEquiv.ofBijective _
    (bijective_compatibilityCLM_toSectionChartSobolevSpace (t' := t') (hχ := hχ) (b' := b') hμ hF
      hφ hχφ b₀ r)
  refine ⟨toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ (LinearMap.ker Q).subtype ∘ₗ
    E₀.symm.toLinearMap, fun z ↦ ?_, fun z ↦ ⟨_, (E₀.symm z).property, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
  have h := E₀.apply_symm_apply z
  simpa only [E₀, LinearEquiv.ofBijective_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.subtype_apply] using h

/-- **Solvability on the Sobolev scale.** Let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` between bundles with smooth Hermitian metrics on a compact
manifold, with formal adjoint `Q : Γ(F) → Γ(E)` for a finite measure `μ` with a smooth positive
density. For every real `s`, an element `f` of `H^{s - m}(M; F)` is `P u` for some
`u ∈ H^s(M; E)` exactly when its pairing `⟨v, f⟩` with every smooth solution `v` of `Q v = 0`
vanishes. -/
theorem IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) :
    f ∈ LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap ↔
      ∀ v, Q v = 0 → (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
        sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m) f) = 0 := by
  have hPQ' := isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ
  refine ⟨fun ⟨x, hx⟩ v hv ↦ ?_, fun hf ↦ ?_⟩
  · let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
    exact sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ hPQ'
      (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl) ⟨x, hx⟩ hv
  have := hPe.finiteDimensional_ker_of_forall_integral hμ hE hF hP hPQ
  set b₀ := Module.finBasis ℂ (LinearMap.ker Q)
  -- The compatibility functionals `Ψ`, and a linear right inverse `σ` of `Ψ` with values in the
  -- smooth solutions of `Q v = 0`, continuous as its domain `ℂᵈ` is finite-dimensional.
  set Ψ := compatibilityCLM μ hF (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') b₀
    (s - m)
  obtain ⟨σ, hΨσ, hσ⟩ := exists_rightInverse_compatibilityCLM (t' := t') (hχ := hχ) (b' := b') hμ
    hF hφ hχφ b₀ (s - m)
  set R := LinearMap.range
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap
  have hR : IsClosed (R : Set (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))) :=
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).isClosed_range
  -- The projection `1 - σ Ψ` maps `H^{s - m}(M; F)` into the range of `P`: by density, it suffices
  -- to check it on smooth sections, which it maps to smooth sections orthogonal to `ker Q`.
  have hproj (y : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) : y - σ (Ψ y) ∈ R := by
    refine (sectionChartReading he' φ t' χ hχ b' (s - m)).denseRange_toRangeClosure.induction_on y
      (hR.preimage (continuous_id.sub
        (σ.continuous_of_finiteDimensional.comp Ψ.continuous))) fun g ↦ ?_
    obtain ⟨w, -, hw⟩ := hσ (Ψ (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) g))
    have hΨ : Ψ (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) (g - w)) = 0 := by
      rw [map_sub, map_sub, ← hw, hΨσ, sub_self]
    have hgw : ∀ v, Q v = 0 → ∫ x, ⟪v x, (g - w) x⟫_ℂ ∂μ = 0 := fun v hv ↦ by
      rw [← sectionChartSobolevPairing_toSectionChartSobolevSpace_rclikeToReal (t' := t') (hχ := hχ)
        (b' := b') hμ hF hφ hχφ v _ (s - m)]
      exact (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ b₀).1 hΨ v hv
    obtain ⟨u, hu⟩ := (hPe.exists_eq_iff_forall_integral_inner_eq_zero hμ hE hF hP hPQ _).2 hgw
    refine ⟨toSectionChartSobolevSpace he ψ t ρ hρ b s u, ?_⟩
    rw [ContinuousLinearMap.coe_coe,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl, hu, hw,
      map_sub]
  have hΨf : Ψ f = 0 := (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ b₀).2 hf
  simpa [hΨf] using hproj f

/-- **The cokernel of an elliptic operator is the kernel of its formal adjoint.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` between bundles
with smooth Hermitian metrics on a compact manifold, with formal adjoint `Q : Γ(F) → Γ(E)` for a
finite measure `μ` with a smooth positive density. For every real `s`, the cokernel of the
extension `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the space of smooth solutions of
`Q v = 0`. -/
theorem IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    Module.finrank ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ⧸ LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker Q) := by
  have := hPe.finiteDimensional_ker_of_forall_integral hμ hE hF hP hPQ
  set b₀ := Module.finBasis ℂ (LinearMap.ker Q)
  set Ψ := compatibilityCLM μ hF (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') b₀
    (s - m)
  -- The range of `P` is the kernel of the compatibility functionals, which are onto `ℂᵈ`.
  have hrange : LinearMap.range
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap =
        LinearMap.ker Ψ.toLinearMap := by
    ext f
    rw [hPe.mem_range_sectionChartSobolevExtension_iff hμ hE hF hP hPQ hψ hρψ hφ hχφ s,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compatibilityCLM_eq_zero_iff hμ hF hφ hχφ b₀]
  have hsurj : Function.Surjective Ψ.toLinearMap := fun z ↦
    have ⟨w, hw⟩ := (bijective_compatibilityCLM_toSectionChartSobolevSpace hμ hF hφ hχφ b₀
      (s - m)).2 z
    ⟨_, hw⟩
  rw [hrange, (Ψ.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq]
  simp

/-- **The index of an elliptic operator is `dim ker P - dim ker Q`.** Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` between bundles with smooth Hermitian
metrics on a compact manifold, with formal adjoint `Q : Γ(F) → Γ(E)` for a finite measure `μ` with
a smooth positive density. For every real `s`, the index of the extension
`P : H^s(M; E) → H^{s - m}(M; F)` is the dimension of the space of smooth solutions of `P u = 0`
minus that of the smooth solutions of `Q v = 0`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker P) - Module.finrank ℂ (LinearMap.ker Q) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    hPe.finrank_quotient_range_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) hμ hE hF
      hP hPQ hψ hρψ hφ hχφ s,
    ← hPe.finrank_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
      (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s]

end Solvability

end TauCeti
