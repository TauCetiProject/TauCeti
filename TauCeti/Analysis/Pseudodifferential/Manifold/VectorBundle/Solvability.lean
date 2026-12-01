/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.FormalAdjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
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
(`TauCeti.mem_range_toSectionChartSobolevSpace_iff`,
`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`). This needs no metric.

## The argument

That the conditions are necessary is
`TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`, read for the real parts of the
Hermitian metrics, for which `Q` is a formal adjoint of `P` in the sense of
`LinearMap.IsFormalAdjoint`
(`LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq`); so `Q` is also an
elliptic classical pseudodifferential operator of order `m`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`,
`TauCeti.isSectionClassicalElliptic_iff_of_forall_integral_inner_eq`). For the converse, first let
`f` be smooth, and work in `L²(F, μ) ≃ H⁰(M; F)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). If `g ∈ L²(F, μ)` is orthogonal to `P u`
for every smooth `u`, then pairing the extension
`Q g ∈ H^{-m}(M; E)` with a smooth section `w` gives `⟨w, Q g⟩ = ⟨P w, g⟩ = ⟪P w, g⟫ = 0`
(`TauCeti.sectionChartSobolevPairing_comp_of_isFormalAdjoint`), since the pairing of order `0` is
the `L²` inner product
(`TauCeti.sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection`).
The pairings with smooth sections determine the
elements of `H^{-m}(M; E)` (`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`), so `Q g = 0`, and
`g` is a smooth solution of `Q g = 0` by the regularity of the kernel
(`IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_forall_inner_toLp_eq_zero`),
for every real `m`. So a smooth `f` satisfying the compatibility conditions is orthogonal to the
orthogonal complement of the range of `P` on smooth sections, hence lies in the closure of that
range in `L²`. Read in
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
This step holds for any closed subspace and pairing
(`TauCeti.mem_of_forall_apply_eq_zero_of_denseRange`,
`TauCeti.finrank_quotient_eq_finrank_of_forall_mem_iff`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`: the Sobolev solutions of
  `P x = 0` are the smooth ones.
* `TauCeti.IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero`: for an elliptic
  `Q` of any real order and any formal adjoint `P` of `Q`, an element of `L²(F, μ)` orthogonal to
  the range of `P` on smooth sections is a smooth solution of `Q v = 0`; only the metric of `E`
  needs to be smooth.
* `IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_forall_inner_toLp_eq_zero`:
  the same for an elliptic `P` and its formal adjoint `Q`, read in `H⁰(M; F)`.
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
* `TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero`
  and the `_of_isFormalAdjoint` forms of the last three statements in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the same for fibres with real inner products invariant
  under multiplication by `i` and a formal adjoint in the sense of `LinearMap.IsFormalAdjoint`,
  with the Hermitian pairing `ContMDiffSection.complexInnerSection`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §11
  (solvability of elliptic equations on compact manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 19.2.1.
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
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    -- `P x = 0` is a smooth section, so `x` is a smooth solution of `P u = 0`.
    obtain ⟨u, hu, hPu⟩ := hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ
      (hx.trans (map_zero _).symm)
    exact ⟨u, LinearMap.mem_ker.2 hPu, hu⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl,
      LinearMap.mem_ker.1 hu, map_zero]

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

include hρ hχ in
/-- **Weak solutions of the adjoint equation are smooth, for given chart data.** The statement of
`TauCeti.IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero`, proved with given
charts, cutoffs and trivializations of `E` and `F`, the chart cutoffs adding up to `1`. -/
private theorem
    IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero_of_sum_eq_one
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {f : LpSection ℂ W F 2 μ} (hf : ∀ u, ⟪ContMDiffSection.toLp 2 μ (P u), f⟫_ℂ = 0) :
    ∃ v, Q v = 0 ∧ ContMDiffSection.toLp 2 μ v = f := by
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  set J₀' := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- The extension `Q f ∈ H^{-m}(M; E)` pairs with every smooth `w` as `f` pairs with `P w`.
  have hQf : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m)
      (J₀'.symm f) = 0 := by
    refine eq_of_forall_sectionChartSobolevPairing_eq hμ hψ hρψ fun w ↦ ?_
    rw [map_zero, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevPairing_comp_sectionChartSobolevExtension hμ he ψ t ρ hρ b hψ hρψ he' φ t'
        χ hχ b' hφ hχφ hE hQ hPQ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, hf]
  -- So `f` lies in the kernel of the extension of `Q`, which consists of smooth sections.
  have hker : J₀'.symm f ∈ LinearMap.ker
      (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m)).toLinearMap :=
    LinearMap.mem_ker.2 hQf
  rw [hQe.ker_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ 0] at hker
  obtain ⟨v, hv, hvf⟩ := hker
  refine ⟨v, hv, ?_⟩
  rw [← sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace he' φ t' χ hχ b' hμ
    hφ hχφ, hvf, ContinuousLinearEquiv.apply_symm_apply]

/-- **Weak solutions of the adjoint equation are smooth.** On a compact manifold with a finite
measure `μ` with a smooth positive density, let `E` be a bundle with a smooth Hermitian metric, `F`
a bundle with a continuous Hermitian metric, `Q : Γ(F) → Γ(E)` an elliptic classical
pseudodifferential operator of order `m` and `P` a formal adjoint of `Q`. A section
`f ∈ L²(F, μ)` orthogonal to `P u` for every smooth `u`, that is a weak solution of `Q f = 0`, is
the class of a smooth section `v` with `Q v = 0`. -/
theorem IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    {f : LpSection ℂ W F 2 μ} (hf : ∀ u, ⟪ContMDiffSection.toLp 2 μ (P u), f⟫_ℂ = 0) :
    ∃ v, Q v = 0 ∧ ContMDiffSection.toLp 2 μ v = f := by
  -- Chart and frame data of `E` and `F`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  exact hQe.exists_eq_toLp_of_forall_inner_eq_zero_of_sum_eq_one (hρ := hρ)
    (hχ := hχ) hμ hE hQ hPQ hψ hρψ hφ hχφ hf

/-- **Weak solutions of the adjoint equation are smooth.** Let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`, for any real `m`, between bundles with smooth
Hermitian metrics on a compact manifold, with formal adjoint `Q : Γ(F) → Γ(E)` for a finite measure
`μ` with a smooth positive density. An element `g` of `H⁰(M; F)` whose image in `L²(F, μ)` is
orthogonal to `P u` for every smooth `u` is a smooth solution of `Q g = 0`. -/
theorem IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq_of_forall_inner_toLp_eq_zero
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
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF hP
    hPQ
  have hQe := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hP hPQ).2 hPe
  obtain ⟨v, hv, hvg⟩ := hQe.exists_eq_toLp_of_forall_inner_eq_zero hμ hE hQ hPQ hg
  refine ⟨v, hv, (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ).injective
    ?_⟩
  rw [sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace, hvg]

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
      hPe.exists_toSectionChartSobolevSpace_eq_of_forall_inner_toLp_eq_zero hμ hE hF hP hPQ hφ hχφ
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
  have hPQ' := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hE hF).2 hPQ
  refine ⟨fun ⟨x, hx⟩ v hv ↦ ?_, fun hf ↦ ?_⟩
  · let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
    exact sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ hPQ'
      (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl) ⟨x, hx⟩ hv
  have := hPe.finiteDimensional_ker_of_forall_integral_inner_eq hμ hE hF hP hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  have hIF (x : M) (v w : F x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ :=
    real_inner_smul_smul_of_norm_eq_one Complex.norm_I v w
  -- The range of `P` is closed, and a smooth `g` satisfying the compatibility conditions is in it
  -- by the smooth case.
  refine mem_of_forall_apply_eq_zero_of_denseRange
    (B := sectionChartSobolevPairingₛₗ hμ hφ hχφ hIF (s - m)) (K := LinearMap.ker Q)
    (sectionChartReading he' φ t' χ hχ b' (s - m)).denseRange_toRangeClosure
    (fun v _ hv ↦ eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero hμ
      hφ hχφ hF (by simpa using hv))
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).isClosed_range
    (fun g hg ↦ ?_) fun v hv ↦ by simpa using hf v hv
  obtain ⟨u, hu⟩ := (hPe.exists_eq_iff_forall_integral_inner_eq_zero hμ hE hF hP hPQ g).2
    fun v hv ↦ by
      rw [← sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner (t := t')
        (hρ := hχ) (b := b') hμ hφ hχφ hF v g (s - m)]
      simpa using hg v hv
  refine ⟨toSectionChartSobolevSpace he ψ t ρ hρ b s u, ?_⟩
  rw [ContinuousLinearMap.coe_coe,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl, hu]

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
  have := hPe.finiteDimensional_ker_of_forall_integral_inner_eq hμ hE hF hP hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  have hIF (x : M) (v w : F x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ :=
    real_inner_smul_smul_of_norm_eq_one Complex.norm_I v w
  exact finrank_quotient_eq_finrank_of_forall_mem_iff
    (D := toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m))
    (B := sectionChartSobolevPairingₛₗ hμ hφ hχφ hIF (s - m))
    (fun v _ hv ↦ eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero hμ
      hφ hχφ hF (by simpa using hv))
    fun f ↦ by
      simpa using hPe.mem_range_sectionChartSobolevExtension_iff hμ hE hF hP hPQ hψ hρψ hφ hχφ s f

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

/-! ### Fibres with real inner products invariant under `i`

The same results for bundles whose fibres carry real inner products invariant under multiplication
by `i`, with the formal adjoint `Q` of `P` in the sense of `LinearMap.IsFormalAdjoint` and the
compatibility conditions read through `ContMDiffSection.complexInnerSection`. They are proved by a
dimension count instead of `L²` realizations: the compatibility functionals
`Ψ f = (⟨vᵢ, f⟩)ᵢ`, for a basis `vᵢ` of the kernel of `Q`, are onto `ℂᵈ` and vanish on the range
of `P`, so `dim coker P ≥ dim ker Q`; with the roles of `P` and `Q` exchanged,
`dim coker Q ≥ dim ker P`; and `index Q = -index P`
(`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint`)
makes both bounds equalities. -/

section IsFormalAdjoint

open scoped RealInnerProductSpace

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}

namespace IsSectionClassicalElliptic

variable (μ) in
/-- The compatibility functionals `f ↦ (⟨vᵢ, f⟩)ᵢ` on `H^r(M; F)`, for a basis `vᵢ` of the smooth
solutions of `Q v = 0`. -/
private def compatibilityCLM {d : Type*} (c : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    sectionChartSobolevSpace he' φ t' χ hχ b' r →L[ℂ] (d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ sectionChartSobolevPairing μ he' φ t' χ hχ b' (c i) r

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
private theorem compatibilityCLM_apply {d : Type*} (c : Module.Basis d ℂ (LinearMap.ker Q))
    {r : ℝ} (f : sectionChartSobolevSpace he' φ t' χ hχ b' r) (i : d) :
    compatibilityCLM μ c r f i = sectionChartSobolevPairing μ he' φ t' χ hχ b' (c i) r f :=
  rfl

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- The compatibility functionals of `f` vanish exactly when the pairing of `f` with every smooth
solution of `Q v = 0` vanishes. -/
private theorem compatibilityCLM_eq_zero_iff {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {f : sectionChartSobolevSpace he' φ t' χ hχ b' r} :
    compatibilityCLM μ c r f = 0 ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v r f = 0 := by
  refine ⟨fun hf v hv ↦ ?_, fun hf ↦ funext fun i ↦ ?_⟩
  · -- The conjugate-linear functional `w ↦ ⟨w, f⟩` on the kernel of `Q` vanishes on the basis.
    have h : (ContinuousLinearMap.apply ℂ ℂ f).toLinearMap ∘ₛₗ
        sectionChartSobolevPairingₛₗ hμ hφ hχφ hF r ∘ₛₗ (LinearMap.ker Q).subtype = 0 :=
      c.ext fun i ↦ by simpa [compatibilityCLM_apply] using congr_fun hf i
    simpa using LinearMap.congr_fun h ⟨v, hv⟩
  · rw [compatibilityCLM_apply, Pi.zero_apply]
    exact hf _ (c i).property

omit [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- The compatibility functionals restricted to the smooth solutions of `Q v = 0` form an
isomorphism onto `ℂᵈ`, as `μ` is positive on nonempty open sets. -/
private theorem bijective_compatibilityCLM_toSectionChartSobolevSpace {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    Function.Bijective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
      c r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
  have := Fintype.ofFinite d
  have : FiniteDimensional ℂ (LinearMap.ker Q) := c.finiteDimensional_of_finite
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hinj : Function.Injective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') c r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.subtype_apply] at hv
    -- `v` is orthogonal to the kernel of `Q`, in particular to itself.
    have h := (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).1 hv _ v.property
    rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ] at h
    exact Subtype.ext (ContMDiffSection.eq_zero_of_integral_complexInnerSection_self_eq_zero
      (ContMDiffSection.isClosed_tsupport _).isCompact h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_eq_card_basis c])).1 hinj⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The compatibility functionals vanish on the range of any continuous extension
`L : H^s(M; E) → H^r(M; F)` of `P`. -/
private theorem range_le_ker_compatibilityCLM {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {s r : ℝ}
    {L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u)) :
    LinearMap.range L.toLinearMap ≤ LinearMap.ker (compatibilityCLM μ c r).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).2 fun v hv ↦
    sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ hPQ hL ⟨x, rfl⟩ hv

omit [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- On the quotient by a subspace on which they vanish, the compatibility functionals are onto
`ℂᵈ`. -/
private theorem surjective_liftQ_compatibilityCLM {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {R : Submodule ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' r)}
    (hle : R ≤ LinearMap.ker (compatibilityCLM μ c r).toLinearMap) :
    Function.Surjective (R.liftQ (compatibilityCLM μ c r).toLinearMap hle) := fun z ↦
  have ⟨_, hw⟩ := (bijective_compatibilityCLM_toSectionChartSobolevSpace hμ hF hφ hχφ c r).2 z
  ⟨Submodule.Quotient.mk _, hw⟩

/-- **The cokernel is at least as large as the kernel of the formal adjoint.** Let `Q : Γ(F) → Γ(E)`
be a formal adjoint of `P : Γ(E) → Γ(F)` with a finite-dimensional kernel, and
`L : H^s(M; E) → H^r(M; F)` a continuous extension of `P` whose range has finite codimension. Then
the smooth solutions of `Q v = 0` give independent linear conditions on the range of `L`, so its
codimension is at least the dimension of the kernel of `Q`. -/
private theorem finrank_ker_le_finrank_quotient_range
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    [FiniteDimensional ℂ (LinearMap.ker Q)] {s r : ℝ}
    {L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u))
    [FiniteDimensional ℂ
      (sectionChartSobolevSpace he' φ t' χ hχ b' r ⧸ LinearMap.range L.toLinearMap)] :
    Module.finrank ℂ (LinearMap.ker Q) ≤ Module.finrank ℂ
      (sectionChartSobolevSpace he' φ t' χ hχ b' r ⧸ LinearMap.range L.toLinearMap) := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (surjective_liftQ_compatibilityCLM hμ hF
    hφ hχφ (Module.finBasis ℂ (LinearMap.ker Q))
    (range_le_ker_compatibilityCLM hμ hF hPQ hψ hρψ hφ hχφ _ hL))

/-- **The cokernel of an elliptic operator between bundles has the dimension of the kernel of its
formal adjoint.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` with a formal adjoint `Q` for a measure `μ` with a smooth
positive density and fibre inner products invariant under multiplication by `i`. For every real
`s`, the cokernel of the extension `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the
space of smooth solutions of `Q v = 0`. -/
theorem finrank_quotient_range_sectionChartSobolevExtension_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    Module.finrank ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ⧸
      LinearMap.range (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).toLinearMap) = Module.finrank ℂ (LinearMap.ker Q) := by
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  -- The extensions `P : H^s(M; E) → H^{s - m}(M; F)` and `Q : H^s(M; F) → H^{s - m}(M; E)`.
  have hLP : (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).IsFredholm :=
    hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  have hLQ : (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m)).IsFredholm :=
    hQe.isFredholm_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ s
  have := hLP.finite_coker
  have := hLQ.finite_coker
  have := hPe.finiteDimensional_ker hP
  have := hQe.finiteDimensional_ker hQ
  -- Each kernel bounds the cokernel of the other operator from below.
  have h₁ := finrank_ker_le_finrank_quotient_range hμ hF hPQ hψ hρψ hφ hχφ
    (L := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl)
  have h₂ := finrank_ker_le_finrank_quotient_range hμ hE hPQ.symm hφ hχφ hψ hρψ
    (L := sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ le_rfl)
  -- Their indices are opposite, so both bounds are equalities.
  have hind := hPe.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') (t₂ := t') (hρ₂ := hχ) (b₂ := b')
    (t₂' := t) (hχ₂ := hρ) (b₂' := b) hμ hE hF hP hPQ hψ hρψ hφ hχφ hφ hχφ hψ hρψ s s
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    hQe.finrank_ker_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ s,
    hPe.finrank_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s] at hind
  omega

/-- **Solvability on the Sobolev scale.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` with a formal adjoint `Q` for a measure
`μ` with a smooth positive density and fibre inner products invariant under multiplication by `i`.
For every real `s`, an element `f` of `H^{s - m}(M; F)` is `P u` for some `u ∈ H^s(M; E)` exactly
when its pairing `⟨v, f⟩` with every smooth solution `v` of `Q v = 0` vanishes. -/
theorem mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) :
    f ∈ LinearMap.range (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).toLinearMap ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m) f = 0 := by
  set LP := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ (le_refl (s - m))
  refine ⟨fun ⟨x, hx⟩ v hv ↦ sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ
    hPQ hT ⟨x, hx⟩ hv, fun hf ↦ ?_⟩
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  have := hQe.finiteDimensional_ker hQ
  have hLP : LP.IsFredholm := hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  have := hLP.finite_coker
  set c := Module.finBasis ℂ (LinearMap.ker Q)
  set R := LinearMap.range LP.toLinearMap
  -- The compatibility functionals vanish on the range `R` of `P`, so they factor through the
  -- cokernel `H^{s - m}(M; F) ⧸ R`. That factorization is onto `ℂᵈ`, and the cokernel has dimension
  -- `d`, so it is injective: an `f` satisfying the compatibility conditions lies in `R`.
  have hle := range_le_ker_compatibilityCLM hμ hF hPQ hψ hρψ hφ hχφ c hT
  have hsurj := surjective_liftQ_compatibilityCLM hμ hF hφ hχφ c hle
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hPe.finrank_quotient_range_sectionChartSobolevExtension_of_isFormalAdjoint hμ hE hF hP hPQ
      hψ hρψ hφ hχφ s, Module.finrank_fin_fun])).2 hsurj
  have hΨf : R.liftQ _ hle (Submodule.Quotient.mk f) = 0 := by
    simpa using (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).2 hf
  exact (Submodule.Quotient.mk_eq_zero R).1 (hinj (hΨf.trans (map_zero _).symm))

/-- **The index of an elliptic operator between bundles is `dim ker P - dim ker Q`.** On a compact
manifold, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
with a formal adjoint `Q` for a measure `μ` with a smooth positive density and fibre inner products
invariant under multiplication by `i`. For every real `s`, the index of the extension
`P : H^s(M; E) → H^{s - m}(M; F)` is the dimension of the space of smooth solutions of `P u = 0`
minus that of the smooth solutions of `Q v = 0`. -/
theorem index_sectionChartSobolevExtension_eq_finrank_sub_finrank_of_isFormalAdjoint
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker P) - Module.finrank ℂ (LinearMap.ker Q) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    hPe.finrank_quotient_range_sectionChartSobolevExtension_of_isFormalAdjoint hμ hE hF hP hPQ hψ
      hρψ hφ hχφ s,
    hPe.finrank_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s]

/-- **Solvability in smooth sections.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` with a formal adjoint `Q` for a measure `μ` with
a smooth positive density and fibre inner products invariant under multiplication by `i`. For a
smooth section `f` of `F`, the equation `P u = f` has a smooth solution `u` exactly when
`∫ ⟪v, f⟫_ℂ dμ = 0` for every smooth solution `v` of `Q v = 0`, for the Hermitian metric
`⟪v, f⟫_ℂ = ⟪v, f⟫ - i ⟪v, i f⟫` (`ContMDiffSection.complexInnerSection`). -/
theorem exists_eq_iff_forall_integral_complexInnerSection_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (∃ u, P u = f) ↔ ∀ v, Q v = 0 → ∫ x, ContMDiffSection.complexInnerSection v f x ∂μ = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ v hv
    rw [← hPQ.symm.integral_complexInnerSection_eq (ContMDiffSection.isClosed_tsupport v).isCompact
      (ContMDiffSection.isClosed_tsupport u).isCompact, hv]
    simp [ContMDiffSection.complexInnerSection_apply, Module.Dual.extendRCLike_apply]
  -- Read the equation through chart and frame data of `E` and `F`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  -- A solution `x ∈ H^m(M; E)` of `P x = f`.
  obtain ⟨x, hx⟩ := (hPe.mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint (he := he)
    (t := t) (hρ := hρ) (b := b) hμ hE hF hP hPQ hψ hρψ hφ hχφ m
      (toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) f)).2 fun v hv ↦ by
      rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ]
      exact hf v hv
  rw [ContinuousLinearMap.coe_coe] at hx
  -- By elliptic regularity `x` is a smooth solution.
  obtain ⟨u, -, hu⟩ := hPe.exists_toSectionChartSobolevSpace_eq hP hψ hρψ hφ hχφ hx
  exact ⟨u, hu⟩

end IsSectionClassicalElliptic

end IsFormalAdjoint

end TauCeti
