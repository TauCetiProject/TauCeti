/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# Solvability of elliptic equations between vector bundles on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `E`, `F` smooth
complex vector bundles of finite rank with smooth Hermitian metrics. Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`)
and `Q : Γ(F) → Γ(E)` its formal adjoint for `μ` and the Hermitian metrics,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth `u` and `v`. This file proves that the equation
`P u = f` is solvable exactly when `f` satisfies the finitely many **compatibility conditions**
given by the smooth solutions of `Q v = 0`:

* for a smooth section `f` of `F`, there is a smooth section `u` of `E` with `P u = f` exactly when
  `∫ ⟪v, f⟫ dμ = 0` for every smooth `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`);
* for every real `s` and every `f` in the Sobolev space `H^{s - m}(M; F)`, there is
  `u ∈ H^s(M; E)` with `P u = f` exactly when the pairing `⟨v, f⟩` of `f` with `v`
  (`TauCeti.sectionChartSobolevPairing`) vanishes for every smooth `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff`), also when
  `s - m` is negative and `f` is not a section.

So the cokernel of `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the kernel of `Q`
(`TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension`), and the
index of `P` is `dim ker P - dim ker Q`
(`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`).
This is the bundle form of `TauCeti.Analysis.Pseudodifferential.Manifold.Solvability`, for
operators on functions.

On the way, the `L²` sections orthogonal to `P u` for every smooth `u`, the weak solutions of
`Q v = 0`, are smooth solutions of `Q v = 0`
(`TauCeti.IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero`). The formal
adjoint `Q` is itself elliptic of order `m`
(`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`), since the formal adjoint identity
for the Hermitian metrics is formal adjunction for their real parts
(`LinearMap.isFormalAdjoint_iff_forall_integral_complexInnerSection_eq`).

## The argument

That the conditions are necessary is
`TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`. For the converse, first let `f` be
smooth, and work in `L²(F, μ) ≃ H⁰(M; F)` (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`).
If `g ∈ L²(F, μ)` is orthogonal to `P u` for every smooth `u`, then pairing the extension
`Q g ∈ H^{-m}(M; E)` with a smooth section `w` gives `⟨w, Q g⟩ = ⟨P w, g⟩ = 0`
(`TauCeti.sectionChartSobolevPairing_comp_of_isFormalAdjoint`), so `Q g = 0`, since the pairings
with smooth sections determine the elements of `H^{-m}(M; E)`
(`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`). As `Q` is elliptic, `g` is a smooth solution
of `Q g = 0` (`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`). So a smooth
`f` satisfying the compatibility conditions is orthogonal to the orthogonal complement of the range
of `P` on smooth sections, hence lies in the closure of that range in `L²`. Read in
`H^{m - m}(M; F) ⊇ H⁰(M; F)`, this closure lies in the range of `P : H^m(M; E) → H^{m - m}(M; F)`,
which is closed by the Fredholm property
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`). By elliptic
regularity (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`) and the
recognition of smooth sections (`TauCeti.mem_range_toSectionChartSobolevSpace_iff`), the solution is
smooth.

For `f ∈ H^{s - m}(M; F)`, let `v₁, …, v_d` be a basis of the kernel of `Q`, and
`Ψ f = (⟨vᵢ, f⟩)ᵢ`. The map `v ↦ Ψ v` on the kernel of `Q` is injective, since `μ` is positive on
nonempty open sets, so it is bijective. With `σ` its inverse, `Π = 1 - σ ∘ Ψ` is a continuous
projection of `H^{s - m}(M; F)` onto the kernel of `Ψ`. It maps smooth sections to smooth sections
satisfying the compatibility conditions, which lie in the closed range of `P` by the smooth case,
so by density it maps `H^{s - m}(M; F)` into that range. An `f` with `Ψ f = 0` is `Π f`. So the
range of `P` is the kernel of `Ψ`, and `Ψ`, which is onto, identifies the cokernel of `P` with
`ℂᵈ`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero`: weak `L²`
  solutions of `Q v = 0` are smooth.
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
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 19.2.1.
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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
/-- The formal adjoint identity for the Hermitian metrics is formal adjunction
(`LinearMap.IsFormalAdjoint`) for their real parts `Re ⟪·, ·⟫_ℂ`. -/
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
  exact LinearMap.isFormalAdjoint_iff_forall_integral_complexInnerSection_eq.2 fun u v ↦ by
    simpa [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_eq_inner] using hPQ u v

/-- Multiplication by `i` preserves the real part `Re ⟪·, ·⟫_ℂ` of a Hermitian inner product. -/
private theorem re_inner_I_smul_I_smul {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (v w : G) :
    letI := InnerProductSpace.rclikeToReal ℂ G
    ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp [real_inner_eq_re_inner, inner_smul_left, inner_smul_right, ← mul_assoc]

omit [ContinuousFiberNorm W F] in
/-- **The formal adjoint of an elliptic operator is elliptic.** On a compact manifold with a
measure `μ` with a smooth positive density, if `Q` is a formal adjoint of an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` for the Hermitian metrics, then `Q` is an
elliptic classical pseudodifferential operator of order `m`. -/
private theorem
    IsSectionClassicalElliptic.mem_and_isSectionClassicalElliptic_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  have hPQ' := isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ
  have hEI (x : M) (v w : E x) := re_inner_I_smul_I_smul v w
  have hFI (x : M) (v w : F x) := re_inner_I_smul_I_smul v w
  exact ⟨mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hEI hFI hP
      (.of_compactSpace Q) hPQ',
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hEI hFI hP (.of_compactSpace Q)
      hPQ').2 hPe⟩

/-- **Weak solutions of the adjoint equation are smooth.** On a compact manifold with a finite
measure `μ` with a smooth positive density, let `E`, `F` be bundles with smooth Hermitian metrics,
`Q : Γ(F) → Γ(E)` an elliptic classical pseudodifferential operator of order `m` and `P` a formal
adjoint of `Q`. A section `f ∈ L²(F, μ)` orthogonal to `P u` for every smooth `u`, that is a weak
solution of `Q f = 0`, is the class of a smooth section `v` with `Q v = 0`. -/
theorem IsSectionClassicalElliptic.exists_eq_toLp_of_forall_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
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
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  -- Put the real fibre metrics `Re ⟪·, ·⟫_ℂ` in scope so that `hE` and `hF` can be used as
  -- instances.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  set J₀' := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- The extension `Q f ∈ H^{-m}(M; E)` pairs with every smooth `w` as `f` pairs with `P w`.
  have hQf : sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0 (0 - m)
      (J₀'.symm f) = 0 := by
    refine eq_of_forall_sectionChartSobolevPairing_eq hμ hψ hρψ fun w ↦ ?_
    rw [map_zero, ← ContinuousLinearMap.comp_apply,
      sectionChartSobolevPairing_comp_of_isFormalAdjoint hμ hφ hχφ hψ hρψ
        (isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ).symm
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ le_rfl),
      sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection hμ hφ
        hχφ hF, ContinuousLinearEquiv.apply_symm_apply, hf]
  -- So `f` lies in the kernel of the extension of `Q`, which consists of smooth sections.
  have hker : J₀'.symm f ∈ (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q 0
      (0 - m)).ker := LinearMap.mem_ker.2 hQf
  rw [hQe.ker_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ 0] at hker
  obtain ⟨v, hv, hvf⟩ := hker
  refine ⟨v, hv, ?_⟩
  rw [← sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace he' φ t' χ hχ b' hμ
    hφ hχφ, hvf, ContinuousLinearEquiv.apply_symm_apply]

/-- **The smooth case, in `H^{m - m}(M; F)`.** A smooth section `f` of `F` that is `L²`-orthogonal
to every smooth solution of `Q v = 0` is, read in `H^{m - m}(M; F)`, in the range of the extension
`H^m(M; E) → H^{m - m}(M; F)` of `P`. -/
private theorem
    IsSectionClassicalElliptic.toSectionChartSobolevSpace_mem_range_of_forall_integral_inner_eq_zero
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
    toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) f ∈
      LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m (m - m)).toLinearMap := by
  obtain ⟨hQ, hQe⟩ := hPe.mem_and_isSectionClassicalElliptic_of_forall_integral_inner_eq hμ hE hF hP
    hPQ
  set J₀' := sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ
  -- The range `V` of `P` on smooth sections, in `L²`.
  set V : Submodule ℂ (LpSection ℂ W F 2 μ) := LinearMap.range (ContMDiffSection.toLp 2 μ ∘ₗ P)
  -- `f` is orthogonal to `Vᗮ`, whose elements are the smooth solutions of `Q v = 0`.
  have hfV : ContMDiffSection.toLp 2 μ f ∈ Vᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hQe.exists_eq_toLp_of_forall_inner_eq_zero hμ hE hF hQ hPQ fun u ↦
      (Submodule.mem_orthogonal _ _).1 hg _ ⟨u, rfl⟩
    rw [ContMDiffSection.inner_toLp, hf v hv]
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hfV
  -- Read in `H^{m - m}(M; F)`, the closure of `V` lies in the closed range of `P` on `H^m(M; E)`.
  set J : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' (m - m) :=
    sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_self m).le ∘L
      (J₀'.symm : LpSection ℂ W F 2 μ →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' 0)
  set R := LinearMap.range
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P m (m - m)).toLinearMap
  have hR : IsClosed (R : Set (sectionChartSobolevSpace he' φ t' χ hχ b' (m - m))) :=
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ m).isClosed_range
  have hJ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      J (ContMDiffSection.toLp 2 μ u) = toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) u := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp,
      LinearMap.rangeClosureMap_toRangeClosure]
  have hVR : V.topologicalClosure ≤ R.comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hR.preimage J.continuous)
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ]
    exact ⟨toSectionChartSobolevSpace he ψ t ρ hρ b m u,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl u⟩
  have h := hVR hfV
  rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hJ] at h

/-- **Solvability in smooth sections.** On a compact manifold with a finite measure `μ` with a
smooth positive density, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an
elliptic classical pseudodifferential operator of order `m` and `Q : Γ(F) → Γ(E)` its formal
adjoint. For a smooth section `f` of `F`, the equation `P u = f` has a smooth solution `u` exactly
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
    rw [← ContMDiffSection.inner_toLp, ← inner_conj_symm, ContMDiffSection.inner_toLp, hPQ, hv]
    simp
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
  obtain ⟨x, hx⟩ :=
    hPe.toSectionChartSobolevSpace_mem_range_of_forall_integral_inner_eq_zero (he := he) (ψ := ψ)
      (t := t) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE
      hF hP hPQ hψ hρψ hφ hχφ hf
  -- The solution `x ∈ H^m(M; E)` lies in every `H^a(M; E)` by elliptic regularity, so it is
  -- smooth.
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff (t := t) (hρ := hρ) (b := b) hψ hρψ
    x).2 fun a ha ↦
    hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ ha
      (y := toSectionChartSobolevSpace he' φ t' χ hχ b' (a - m) f)
      (by rw [LinearMap.rangeClosureMap_toRangeClosure]; exact hx)
  refine ⟨u, toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (m - m) ?_⟩
  rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ le_rfl]
  exact hx

/-! ### The compatibility conditions on the Sobolev scale -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [ContinuousFiberNorm W F] in
/-- On smooth sections, the pairing of `H^r(M; F)` with a smooth section `v` is the `L²` pairing
`∫ ⟪v, u⟫_ℂ dμ` for the Hermitian metric. -/
private theorem sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (v u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (r : ℝ) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    sectionChartSobolevPairing μ he' φ t' χ hχ b' v r
        (toSectionChartSobolevSpace he' φ t' χ hχ b' r u) = ∫ x, ⟪v x, u x⟫_ℂ ∂μ := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ]
  simp [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_eq_inner]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
variable (μ) in
/-- The compatibility functionals `f ↦ (⟨vᵢ, f⟩)ᵢ` on `H^r(M; F)`, for a basis `vᵢ` of the smooth
solutions of `Q v = 0`. -/
private def compatibilityCLM
    (_hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) {d : Type*}
    (bQ : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    sectionChartSobolevSpace he' φ t' χ hχ b' r →L[ℂ] (d → ℂ) :=
  letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  ContinuousLinearMap.pi fun i ↦ sectionChartSobolevPairing μ he' φ t' χ hχ b' (bQ i) r

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
private theorem compatibilityCLM_apply
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) {d : Type*}
    (bQ : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    (f : sectionChartSobolevSpace he' φ t' χ hχ b' r) (i : d) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    compatibilityCLM μ hF bQ r f i =
      sectionChartSobolevPairing μ he' φ t' χ hχ b' (bQ i) r f :=
  rfl

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] in
/-- The compatibility functionals of `f` vanish exactly when the pairing of `f` with every smooth
solution of `Q v = 0` vanishes. -/
private theorem compatibilityCLM_eq_zero_iff {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (bQ : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {f : sectionChartSobolevSpace he' φ t' χ hχ b' r} :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    compatibilityCLM μ hF bQ r f = 0 ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v r f = 0 := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have hFI (x : M) (v w : F x) := re_inner_I_smul_I_smul v w
  refine ⟨fun hf v hv ↦ ?_, fun hf ↦ funext fun i ↦ ?_⟩
  · -- The conjugate-linear functional `w ↦ ⟨w, f⟩` on the kernel of `Q` vanishes on the basis.
    have h : (ContinuousLinearMap.apply ℂ ℂ f).toLinearMap ∘ₛₗ
        sectionChartSobolevPairingₛₗ hμ hφ hχφ hFI r ∘ₛₗ (LinearMap.ker Q).subtype = 0 :=
      bQ.ext fun i ↦ by simpa [compatibilityCLM_apply] using congr_fun hf i
    simpa using LinearMap.congr_fun h ⟨v, hv⟩
  · rw [compatibilityCLM_apply, Pi.zero_apply]
    exact hf _ (bQ i).property

/-- **Positivity of the pairing.** A smooth section `v` of `F` whose pairing with its own element
of `H^r(M; F)` vanishes is zero, as `μ` is positive on nonempty open sets. -/
private theorem eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {r : ℝ}
    (h : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      sectionChartSobolevPairing μ he' φ t' χ hχ b' v r
        (toSectionChartSobolevSpace he' φ t' χ hχ b' r v) = 0) :
    v = 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner hμ hF hφ hχφ,
    ← ContMDiffSection.inner_toLp, inner_self_eq_zero,
    ← map_zero (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (E := F) 2 μ)] at h
  exact ContMDiffSection.toLp_injective 2 μ h

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The compatibility functionals restricted to the smooth solutions of `Q v = 0` form an
isomorphism onto `ℂᵈ`, as `μ` is positive on nonempty open sets. -/
private theorem bijective_compatibilityCLM_toSectionChartSobolevSpace {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (bQ : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    Function.Bijective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
      hF bQ r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
  have := Fintype.ofFinite d
  have : FiniteDimensional ℂ (LinearMap.ker Q) := bQ.finiteDimensional_of_finite
  have hinj : Function.Injective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') hF bQ r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.subtype_apply] at hv
    -- `v` is orthogonal to the kernel of `Q`, in particular to itself.
    exact Subtype.ext (eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero
      hμ hF hφ hχφ ((compatibilityCLM_eq_zero_iff hμ hF hφ hχφ bQ).1 hv _ v.property))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_eq_card_basis bQ])).1 hinj⟩

/-- **The range of `P` up to the kernel of `Q`.** Every element of `H^{s - m}(M; F)` differs from an
element of the range of `P : H^s(M; E) → H^{s - m}(M; F)` by a smooth solution of `Q v = 0`. -/
private theorem IsSectionClassicalElliptic.exists_sub_mem_range_sectionChartSobolevExtension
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
    (y : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) :
    ∃ v, Q v = 0 ∧ y - toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) v ∈ LinearMap.range
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap := by
  obtain ⟨hQ, hQe⟩ := hPe.mem_and_isSectionClassicalElliptic_of_forall_integral_inner_eq hμ hE hF hP
    hPQ
  obtain ⟨R, -, hN⟩ := hQe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hQ
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hN 1).2 (by norm_num)
  set bQ := Module.finBasis ℂ (LinearMap.ker Q)
  -- The compatibility functionals `Ψ`, and a linear right inverse `σ` of `Ψ` with values in the
  -- smooth solutions of `Q v = 0`, continuous as its domain `ℂᵈ` is finite-dimensional.
  set Ψ := compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hF bQ (s - m)
  set E₀ := LinearEquiv.ofBijective _
    (bijective_compatibilityCLM_toSectionChartSobolevSpace (t' := t') (hχ := hχ) (b' := b') hμ hF hφ
      hχφ bQ (s - m))
  set σ := toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ∘ₗ (LinearMap.ker Q).subtype ∘ₗ
    E₀.symm.toLinearMap
  have hσ (z) : σ z =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) (E₀.symm z : LinearMap.ker Q) := by
    simp [σ]
  have hΨσ (z) : Ψ (σ z) = z := by
    have h := E₀.apply_symm_apply z
    simp only [E₀, LinearEquiv.ofBijective_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply] at h
    rw [hσ]
    exact h
  set R' := LinearMap.range
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap
  have hR : IsClosed (R' : Set (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m))) :=
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).isClosed_range
  -- The projection `1 - σ Ψ` maps `H^{s - m}(M; F)` into the range of `P`: by density, it suffices
  -- to check it on smooth sections, which it maps to smooth sections orthogonal to `ker Q`.
  have hproj (y : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) : y - σ (Ψ y) ∈ R' := by
    refine (sectionChartReading he' φ t' χ hχ b' (s - m)).denseRange_toRangeClosure.induction_on y
      (hR.preimage (continuous_id.sub
        (σ.continuous_of_finiteDimensional.comp Ψ.continuous))) fun g ↦ ?_
    set w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
      ↑(E₀.symm (Ψ (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) g)))
    have hΨ : Ψ (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) (g - w)) = 0 := by
      rw [map_sub, map_sub, ← hσ, hΨσ, sub_self]
    have hgw : ∀ v, Q v = 0 → ∫ x, ⟪v x, (g - w) x⟫_ℂ ∂μ = 0 := fun v hv ↦ by
      rw [← sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner (t' := t')
        (hχ := hχ) (b' := b') hμ hF hφ hχφ v (g - w) (s - m)]
      exact (compatibilityCLM_eq_zero_iff (t' := t') (hχ := hχ) (b' := b') hμ hF hφ hχφ bQ).1 hΨ
        v hv
    obtain ⟨u, hu⟩ := (hPe.exists_eq_iff_forall_integral_inner_eq_zero hμ hE hF hP hPQ _).2 hgw
    refine ⟨toSectionChartSobolevSpace he ψ t ρ hρ b s u, ?_⟩
    rw [ContinuousLinearMap.coe_coe,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl, hu, hσ,
      map_sub]
  exact ⟨E₀.symm (Ψ y), (E₀.symm (Ψ y)).property, by rw [← hσ]; exact hproj y⟩

/-- **Solvability on the Sobolev scale.** On a compact manifold with a finite measure `μ` with a
smooth positive density, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an
elliptic classical pseudodifferential operator of order `m` and `Q : Γ(F) → Γ(E)` its formal
adjoint. For every real `s`, an element `f` of `H^{s - m}(M; F)` is `P u` for some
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
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    f ∈ LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m) f = 0 := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F := hF
  -- The elements of the range pair to zero with the smooth solutions of `Q v = 0`.
  have hnec (g) (hg : g ∈ LinearMap.range
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap) (v)
      (hv : Q v = 0) : sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m) g = 0 :=
    sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ
      (isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hE hF hPQ)
      (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl) hg hv
  refine ⟨hnec f, fun hf ↦ ?_⟩
  -- Write `f - v ∈ range P` for a smooth solution `v` of `Q v = 0`. Then `v` pairs to zero with
  -- itself, so `v = 0`.
  obtain ⟨v, hv, hfv⟩ :=
    hPe.exists_sub_mem_range_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) hμ hE hF hP
      hPQ hψ hρψ hφ hχφ s f
  have hvv := hnec _ hfv v hv
  rw [map_sub, hf v hv, zero_sub, neg_eq_zero] at hvv
  rwa [eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero hμ hF hφ hχφ
    hvv, map_zero, sub_zero] at hfv

/-- **The cokernel of an elliptic operator between bundles is the kernel of its formal adjoint.** On
a compact manifold with a finite measure `μ` with a smooth positive density, let `E`, `F` be bundles
with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator
of order `m` and `Q : Γ(F) → Γ(E)` its formal adjoint. For every real `s`, the cokernel of the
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
    Module.finrank ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ⧸
      LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker Q) := by
  obtain ⟨hQ, hQe⟩ := hPe.mem_and_isSectionClassicalElliptic_of_forall_integral_inner_eq hμ hE hF hP
    hPQ
  obtain ⟨R, -, hN⟩ := hQe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hQ
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hN 1).2 (by norm_num)
  set bQ := Module.finBasis ℂ (LinearMap.ker Q)
  set Ψ := compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hF bQ (s - m)
  -- The range of `P` is the kernel of the compatibility functionals, which are onto `ℂᵈ`.
  have hrange : LinearMap.range
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap =
        LinearMap.ker Ψ.toLinearMap := by
    ext f
    rw [hPe.mem_range_sectionChartSobolevExtension_iff hμ hE hF hP hPQ hψ hρψ hφ hχφ s,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compatibilityCLM_eq_zero_iff hμ hF hφ hχφ bQ]
  have hsurj : Function.Surjective Ψ.toLinearMap := fun z ↦
    have ⟨w, hw⟩ := (bijective_compatibilityCLM_toSectionChartSobolevSpace (t' := t') (hχ := hχ)
      (b' := b') hμ hF hφ hχφ bQ (s - m)).2 z
    ⟨_, hw⟩
  rw [hrange, (Ψ.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq]
  simp

/-- **The index of an elliptic operator between bundles is `dim ker P - dim ker Q`.** On a compact
manifold with a finite measure `μ` with a smooth positive density, let `E`, `F` be bundles with
smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator of
order `m` and `Q : Γ(F) → Γ(E)` its formal adjoint. For every real `s`, the index of the extension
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
    hPe.finrank_quotient_range_sectionChartSobolevExtension hμ hE hF hP hPQ hψ hρψ hφ hχφ s,
    ← hPe.finrank_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
      (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s]

end TauCeti
