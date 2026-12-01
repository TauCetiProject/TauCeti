/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.LinearAlgebra.Projection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The kernel projection of an elliptic operator between bundles on the Sobolev scale

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `E` a smooth complex
vector bundle with finite-dimensional model fibre whose fibres carry real inner products forming a
smooth Riemannian metric, preserved by multiplication by `i`, so that
`⟪v, u⟫_ℂ = ⟪v, u⟫ - i ⟪v, i u⟫` (`ContMDiffSection.complexInnerSection`) is a Hermitian metric.
Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
(`TauCeti.IsSectionClassicalElliptic`) into the sections of a second smooth complex bundle `F`, and
`P_s : H^s(M; E) → H^{s - m}(M; F)` its extension to the Sobolev spaces of chart and frame data
(`TauCeti.sectionChartSobolevExtension`). The kernel of `P_s` is the finite-dimensional space
`ker P` of smooth solutions of `P u = 0`, for every real `s`
(`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`).

Every smooth section `v` pairs with `H^s(M; E)` through the continuous extension `⟨v, x⟩` of the
`L²` pairing `∫ ⟪v, u⟫_ℂ dμ` (`TauCeti.sectionChartSobolevPairing`), also when `s` is negative and
the elements of `H^s(M; E)` are not sections. This file shows that the elements `L²`-orthogonal to
the kernel,

`ker P^⊥ = {x ∈ H^s(M; E) | ⟨v, x⟩ = 0 for every smooth v with P v = 0}`,

form a **topological complement of the kernel** of `P_s` in `H^s(M; E)`, for every real `s`
(`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`). Indeed, for a
basis `bⱼ` of `ker P`, the pairings `x ↦ ⟨bⱼ, x⟩` restrict to an isomorphism of `ker P_s` onto
`ℂᵈ`, since a smooth section `u` with `∫ ⟪u, u⟫_ℂ dμ = 0` vanishes
(`TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff`), and the
kernel of a continuous linear map which is invertible on a submodule complements that submodule
(`ContinuousLinearMap.isTopCompl_range_ker_of_isInvertible_comp`, applied to the inclusion of the
submodule). The Hermitian condition on the fibres makes the pairing conjugate-linear in `v`
(`TauCeti.sectionChartSobolevPairing_smul`), so that the pairings with a basis of `ker P` cut out
the same subspace as the pairings with all of `ker P`.

So the `L²`-orthogonal projection onto the kernel extends to a continuous projection of every
`H^s(M; E)` onto `ker P_s` along `ker P^⊥` (`Submodule.projectionL` of that complement): on a
smooth section `u` it is the smooth `w` with `P w = 0` and `∫ ⟪v, u - w⟫_ℂ dμ = 0` for every smooth
`v` with `P v = 0`
(`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`). These
projections agree along the inclusions `H^s(M; E) ⊆ H^r(M; E)`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevInclusion_projectionL`). On the complement
the elliptic estimate holds without lower-order term:

`‖x‖_{H^s} ≤ C ‖P_s x‖_{H^{s - m}}` whenever `⟨v, x⟩ = 0` for every smooth `v` with `P v = 0`

(`exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`), because `P_s` has closed range
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`) and is therefore
bounded below on every topological complement of its kernel
(`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). For smooth sections the condition reads
`∫ ⟪v, u⟫_ℂ dμ = 0`
(`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). Without the orthogonality the estimate fails as soon as the
kernel is nonzero: on the circle the Laplacian kills the constant function `1`.

The orthogonality is read through the pairing with the smooth kernel rather than through an
injection of `H^s(M; E)` into a Hilbert space; for `s < 0` there is no injection into `L²(E, μ)` to
read the `L²` orthogonality through. This is the bundle form of
`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension` and the estimates that follow it,
for operators on functions.

## Main results

* `TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`: the kernel of
  `P_s` and the elements of `H^s(M; E)` orthogonal to the smooth kernel are topological complements.
* `TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`: on smooth
  sections the resulting kernel projection is the `L²`-orthogonal projection onto the smooth kernel.
* `TauCeti.IsSectionClassicalElliptic.sectionChartSobolevInclusion_projectionL`: the kernel
  projections commute with the inclusions `H^s(M; E) ⊆ H^r(M; E)`.
* `exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the elliptic estimate without lower-order term on the
  orthogonal complement of the kernel.
* `exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: the same estimate for smooth sections.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate and the orthogonal complement of the kernel on a compact manifold).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519.
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph ComplexConjugate
open ContMDiffSection (complexInnerSection complexInnerSection_apply integrable_complexInnerSection)
open scoped ContDiff Manifold Distributions RealInnerProductSpace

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
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

include hμ hE hψ hρψ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- An element of `H^s(M; E)` pairing to zero with a basis `bⱼ` of `ker P` pairs to zero with all of
`ker P`: for Hermitian fibres the pairing is conjugate-linear in the smooth section, so for
`v = ∑ⱼ vⱼ bⱼ`, `⟨v, x⟩ = ∑ⱼ conj (vⱼ) ⟨bⱼ, x⟩`. -/
private theorem sectionChartSobolevPairing_eq_zero_of_basis {d : Type*} [Finite d]
    (B : Module.Basis d ℂ (LinearMap.ker P)) {s : ℝ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hx : ∀ j, sectionChartSobolevPairing μ he ψ t ρ hρ b (B j) s x = 0) (v : LinearMap.ker P) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b v s x = 0 := by
  have := Fintype.ofFinite d
  have hv : (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) =
      ∑ j, B.repr v j • (B j : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) := by
    have h := congrArg (LinearMap.ker P).subtype (B.sum_repr v)
    rw [map_sum] at h
    simp only [map_smul, Submodule.subtype_apply] at h
    exact h.symm
  rw [← sectionChartSobolevPairingₛₗ_apply hμ hψ hρψ hE, hv, map_sum]
  simp [map_smulₛₗ, hx]

include hφ hχφ

namespace IsSectionClassicalElliptic

/-- **The kernel of an elliptic operator between bundles and its orthogonal complement.** On a
compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and `P_s : H^s(M; E) → H^{s - m}(M; F)` its
extension. For every real `s`, the kernel of `P_s` and the elements `x` of `H^s(M; E)` with
`⟨v, x⟩ = 0` for every smooth solution `v` of `P v = 0` are topological complements in
`H^s(M; E)`. So there is a continuous projection of `H^s(M; E)` onto the kernel of `P_s`
(`Submodule.projectionL`) vanishing exactly on the elements orthogonal to the smooth kernel; on
smooth sections it is the `L²`-orthogonal projection onto the smooth kernel
(`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`). -/
theorem isTopCompl_ker_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.IsTopCompl
      (⨅ v : LinearMap.ker P, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker) := by
  set L := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)
  -- The kernel of `P_s` is the image of the finite-dimensional smooth kernel.
  have hker : L.ker = (LinearMap.ker P).map (toSectionChartSobolevSpace he ψ t ρ hρ b s) :=
    hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  obtain ⟨Q, -, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hN 1).2 (by norm_num)
  -- The pairings with a basis `bⱼ` of the smooth kernel cut out the complement.
  let B := Module.finBasis ℂ (LinearMap.ker P)
  let Λ : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      (Fin (Module.finrank ℂ (LinearMap.ker P)) → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ sectionChartSobolevPairing μ he ψ t ρ hρ b (B j) s
  have hΛ :
      Λ.ker = ⨅ v : LinearMap.ker P, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, ContinuousLinearMap.coe_coe]
    exact ⟨fun hx ↦ sectionChartSobolevPairing_eq_zero_of_basis hμ hE hψ hρψ B
      fun j ↦ congr_fun hx j, fun hx ↦ funext fun j ↦ hx (B j)⟩
  rw [← hΛ, ← Submodule.range_subtype L.ker]
  refine ContinuousLinearMap.isTopCompl_range_ker_of_isInvertible_comp (L := L.ker.subtypeL)
    ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq ?_).2 ?_)
  · rw [Module.finrank_fin_fun]
    exact hPe.finrank_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  -- On the kernel, `Λ k = 0` forces `k = u` smooth with `∫ ⟪u, u⟫_ℂ dμ = 0`, hence `k = 0`.
  refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
  have hk' : (k : sectionChartSobolevSpace he ψ t ρ hρ b s) ∈
      (LinearMap.ker P).map (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
    rw [← hker]
    exact k.property
  obtain ⟨u, hu, hku⟩ := hk'
  have h0 : sectionChartSobolevPairing μ he ψ t ρ hρ b u s
      (k : sectionChartSobolevSpace he ψ t ρ hρ b s) = 0 :=
    sectionChartSobolevPairing_eq_zero_of_basis hμ hE hψ hρψ B (fun j ↦ congr_fun hk j) ⟨u, hu⟩
  rw [← hku] at h0
  have hu0 := (sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff hμ hψ
    hρψ).1 h0
  rw [Subtype.ext_iff, ← hku, hu0, map_zero, ZeroMemClass.coe_zero]

/-- **The kernel projection on smooth sections is the `L²`-orthogonal projection.** On a compact
manifold with a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`, with `E` carrying a Hermitian metric
whose real part is smooth. For every real `s` and smooth section `u`, the projection of
`u ∈ H^s(M; E)` onto the kernel of `P_s` along the elements orthogonal to the smooth kernel is a
smooth `w` with `P w = 0` and `∫ ⟪v, u - w⟫_ℂ dμ = 0` for every smooth solution `v` of `P v = 0`. -/
theorem exists_projectionL_toSectionChartSobolevSpace_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w, P w = 0 ∧ (∀ v, P v = 0 → ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s)
          (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b s w := by
  set hs := hPe.isTopCompl_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP s
  set k := (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.projectionL
    _ hs (toSectionChartSobolevSpace he ψ t ρ hρ b s u)
  -- `k` lies in the kernel of `P_s`, which consists of smooth solutions.
  have hk : k ∈ (LinearMap.ker P).map (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
    rw [← hPe.ker_sectionChartSobolevExtension (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s]
    exact Submodule.projectionL_apply_mem hs _
  obtain ⟨w, hw, hkw⟩ := hk
  -- `u - k` is orthogonal to the smooth kernel.
  have huk : toSectionChartSobolevSpace he ψ t ρ hρ b s u - k ∈
      ⨅ v : LinearMap.ker P, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker :=
    Submodule.sub_projection_mem hs.isCompl _
  refine ⟨w, hw, fun v hv ↦ ?_, hkw.symm⟩
  have h := (Submodule.mem_iInf _).1 huk ⟨v, hv⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hkw, ← map_sub,
    sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ] at h
  exact h

/-- **The kernel projections agree along the Sobolev scale.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and `r ≤ s`. The projection of `H^s(M; E)`
onto the kernel of `P_s` along the elements orthogonal to the smooth kernel, followed by the
inclusion `H^s(M; E) ⊆ H^r(M; E)`, is the inclusion followed by the corresponding projection of
`H^r(M; E)`. -/
theorem sectionChartSobolevInclusion_projectionL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {r s : ℝ} (hrs : r ≤ s) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b hrs
        ((sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s) x) =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r (r - m)).ker.projectionL _
        (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP r)
        (sectionChartSobolevInclusion he ψ t ρ hρ b hrs x) := by
  set hs := hPe.isTopCompl_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP s
  set hr := hPe.isTopCompl_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP r
  -- The inclusion maps the kernel into the kernel, and the orthogonal elements to orthogonal ones.
  refine (Submodule.projection_map_apply_of_mem hs.isCompl hr.isCompl
    (sectionChartSobolevInclusion he ψ t ρ hρ b hrs).toLinearMap.toAddMonoidHom (fun k hk ↦ ?_)
    (fun y hy ↦ ?_) x).symm
  · rw [hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s] at hk
    obtain ⟨u, hu, hku⟩ := hk
    rw [← hku, LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
      hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ r,
      LinearMap.rangeClosureMap_toRangeClosure]
    exact ⟨u, hu, rfl⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.toAddMonoidHom_coe] at hy ⊢
    intro v
    rw [← ContinuousLinearMap.comp_apply,
      sectionChartSobolevPairing_comp_sectionChartSobolevInclusion hμ hψ hρψ, hy v]

/-- **The elliptic estimate between bundles on the orthogonal complement of the kernel, in every
Sobolev order.** On a compact manifold with a finite measure `μ` having a smooth positive density,
let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and `s` real. There is `C > 0` with
`‖x‖_{H^s} ≤ C ‖P_s x‖_{H^{s - m}}` for every `x ∈ H^s(M; E)` such that `⟨v, x⟩ = 0` for every
smooth solution `v` of `P v = 0`. -/
theorem exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    ∃ C > 0, ∀ x, (∀ v, P v = 0 → sectionChartSobolevPairing μ he ψ t ρ hρ b v s x = 0) →
      ‖x‖ ≤ C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x‖ := by
  obtain ⟨C, hC, h⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))
      (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).isClosed_range
      (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s)
  exact ⟨C, hC, fun x hx ↦ h x (Submodule.mem_iInf _ |>.2 fun v ↦ hx v v.property)⟩

/-- **The elliptic estimate between bundles on the orthogonal complement of the kernel, for smooth
sections.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and `s` real. There is `C > 0` with
`‖u‖_{H^s} ≤ C ‖P u‖_{H^{s - m}}`, in the norms of the chart and frame readings, for every smooth
section `u` with `∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth solution `v` of `P v = 0`. -/
theorem exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    ∃ C > 0, ∀ u, (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b s u‖ ≤
        C * ‖toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) (P u)‖ := by
  obtain ⟨C, hC, h⟩ :=
    hPe.exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero (t := t)
      (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ
      hχφ hP s
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ le_rfl u]
  exact h _ fun v hv ↦ by rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ,
    hu v hv]

end IsSectionClassicalElliptic

end TauCeti
