/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
public import TauCeti.Geometry.Manifold.Sobolev.Pairing
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The kernel projection of an elliptic operator on the Sobolev scale

Let `M` be a compact manifold modelled on `ℝⁿ`, with the Sobolev spaces `H^s(M)` of a chart
partition (`TauCeti.chartSobolevSpace`), and `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume. Let `P` be an elliptic
classical pseudodifferential operator of order `m` on `M` and `P_s : H^s(M) → H^{s - m}(M)` its
extension (`TauCeti.chartSobolevExtension`). The kernel of `P_s` is the finite-dimensional space
`ker P` of smooth solutions of `P u = 0`, for every real `s`
(`TauCeti.IsClassicalElliptic.ker_chartSobolevExtension`).

Every smooth `v` pairs with `H^s(M)` through the continuous extension `⟨v, x⟩` of the `L²` pairing
`∫ ⟪v, u⟫ dμ` (`TauCeti.chartSobolevPairing`), also when `s` is negative and the elements of
`H^s(M)` are not functions. This file shows that the elements `L²`-orthogonal to the kernel,

`ker P^⊥ = {x ∈ H^s(M) | ⟨v, x⟩ = 0 for every smooth v with P v = 0}`,

form a **topological complement of the kernel** of `P_s` in `H^s(M)`, for every real `s`
(`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`). Indeed, for a basis `bⱼ` of
`ker P`, the pairings `x ↦ ⟨bⱼ, x⟩` restrict to an isomorphism of `ker P_s` onto `ℂᵈ`, since a
smooth `u` with `∫ ⟪u, u⟫ dμ = 0` vanishes (`Continuous.eq_zero_of_integral_inner_self_eq_zero`),
and the kernel of a continuous linear map which is invertible on a submodule complements that
submodule (`ContinuousLinearMap.isTopCompl_ker_of_isInvertible_comp_subtypeL`).

So the `L²`-orthogonal projection onto the kernel extends to a continuous projection of every
`H^s(M)` onto `ker P_s` along `ker P^⊥` (`Submodule.projectionL` of that complement): on a smooth
`u` it is the smooth `w` with `P w = 0` and `∫ ⟪v, u - w⟫ dμ = 0` for every smooth `v` with
`P v = 0` (`TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`). These
projections agree along the inclusions `H^s(M) ⊆ H^r(M)`
(`TauCeti.IsClassicalElliptic.chartSobolevInclusion_projectionL`). On the complement the elliptic
estimate holds without lower-order term:

`‖x‖_{H^s} ≤ C ‖P_s x‖_{H^{s - m}}` whenever `⟨v, x⟩ = 0` for every smooth `v` with `P v = 0`

(`IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero`, in the
namespace `TauCeti`),
because `P_s` has closed range (`TauCeti.IsClassicalElliptic.isFredholm_chartSobolevExtension`) and
is therefore bounded below on every topological complement of its kernel
(`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). In particular
`‖x - π x‖_{H^s} ≤ C ‖P_s x‖_{H^{s - m}}` for the projection `π`. For smooth `u` the condition reads
`∫ ⟪v, u⟫ dμ = 0`
(`IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in
the namespace `TauCeti`).
Without the orthogonality the estimate fails as soon as the kernel is nonzero: on the circle the
Laplacian kills the constant function `1`.

The orthogonality is read through the pairing with the smooth kernel rather than through an
injection of `H^s(M)` into a Hilbert space, as in
`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension`; for `s < 0` there is
no injection into `L²(M, μ)` to read the `L²` orthogonality through.

## Main results

* `TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`: the kernel of `P_s` and the
  elements of `H^s(M)` orthogonal to the smooth kernel are topological complements.
* `TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`: on smooth functions the
  resulting kernel projection is the `L²`-orthogonal projection onto the smooth kernel.
* `TauCeti.IsClassicalElliptic.chartSobolevInclusion_projectionL`: the resulting kernel
  projections commute with the inclusions `H^s(M) ⊆ H^r(M)`.
* `IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero`: the
  elliptic estimate without lower-order term on the orthogonal complement of the kernel.
* `IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`: the
  same estimate for smooth functions.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate and the orthogonal complement of the kernel on a compact manifold).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519.
-/

public section

noncomputable section

open MeasureTheory OpenPartialHomeomorph ComplexConjugate
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1)

include hμ hψ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- An element of `H^s(M)` pairing to zero with a basis `bⱼ` of `ker P` pairs to zero with all of
`ker P`: the pairing is conjugate-linear in the smooth function, so for `v = ∑ⱼ vⱼ bⱼ`,
`⟨v, x⟩ = ∑ⱼ conj (vⱼ) ⟨bⱼ, x⟩`. -/
private theorem chartSobolevPairing_eq_zero_of_basis {d : Type*} [Finite d]
    (b : Module.Basis d ℂ (LinearMap.ker P)) {s : ℝ} {x : chartSobolevSpace hc ψ s}
    (hx : ∀ j, chartSobolevPairing μ hc ψ (b j) s x = 0) (v : LinearMap.ker P) :
    chartSobolevPairing μ hc ψ v s x = 0 := by
  have := Fintype.ofFinite d
  let A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →+ (chartSobolevSpace hc ψ s →L[ℂ] ℂ) :=
    AddMonoidHom.mk' (chartSobolevPairing μ hc ψ · s) fun v w ↦ chartSobolevPairing_add hμ hψ v w s
  have hv : (v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) =
      ∑ j, b.repr v j • (b j : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) := by
    have h := congrArg (LinearMap.ker P).subtype (b.sum_repr v)
    rw [map_sum] at h
    simp only [map_smul, Submodule.subtype_apply] at h
    exact h.symm
  have hA : chartSobolevPairing μ hc ψ v s = A v := rfl
  rw [hA, hv, map_sum]
  simp [A, chartSobolevPairing_smul hμ hψ, hx]

include hφ

/-- **The kernel of an elliptic operator and its orthogonal complement.** On a compact manifold
with a finite measure `μ` having a smooth positive density, let `P` be an elliptic classical
pseudodifferential operator of order `m` and `P_s : H^s(M) → H^{s - m}(M)` its extension. For every
real `s`, the kernel of `P_s` and the elements `x` of `H^s(M)` with `⟨v, x⟩ = 0` for every smooth
solution `v` of `P v = 0` are topological complements in `H^s(M)`. So there is a continuous
projection of `H^s(M)` onto the kernel of `P_s` (`Submodule.projectionL`) vanishing exactly on the
elements orthogonal to the smooth kernel; on smooth functions it is the `L²`-orthogonal projection
onto the smooth kernel (`TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`).
-/
theorem IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension (hPe : IsClassicalElliptic m P)
    (s : ℝ) :
    (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.IsTopCompl
      (⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  set L := chartSobolevExtension hc ψ hc' φ P s (s - m)
  have := (hPe.isFredholm_chartSobolevExtension hP hψ hφ s).finite_ker
  -- The kernel of `P_s` is the image of the smooth kernel, which is therefore finite-dimensional.
  have hker : L.ker = (LinearMap.ker P).map (toChartSobolevSpace hc ψ s) :=
    hPe.ker_chartSobolevExtension hψ hφ s
  let eK := Submodule.equivMapOfInjective _ (toChartSobolevSpace_injective hc ψ hψ s)
    (LinearMap.ker P)
  have : FiniteDimensional ℂ (LinearMap.ker P) :=
    (eK.trans (LinearEquiv.ofEq _ _ hker.symm)).symm.finiteDimensional
  -- The pairings with a basis `bⱼ` of the smooth kernel cut out the complement.
  let b := Module.finBasis ℂ (LinearMap.ker P)
  let Λ : chartSobolevSpace hc ψ s →L[ℂ] (Fin (Module.finrank ℂ (LinearMap.ker P)) → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ chartSobolevPairing μ hc ψ (b j) s
  have hΛ : Λ.ker = ⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx ↦ chartSobolevPairing_eq_zero_of_basis hμ hψ b fun j ↦ congr_fun hx j,
      fun hx ↦ funext fun j ↦ hx (b j)⟩
  rw [← hΛ]
  refine ContinuousLinearMap.isTopCompl_ker_of_isInvertible_comp_subtypeL
    ((ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq ?_).2 ?_)
  · rw [Module.finrank_fin_fun, ← LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hker.symm),
      ← LinearEquiv.finrank_eq eK]
  -- On the kernel, `Λ k = 0` forces `k = u` smooth with `∫ ⟪u, u⟫ dμ = 0`, hence `k = 0`.
  refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
  have hk' : (k : chartSobolevSpace hc ψ s) ∈
      (LinearMap.ker P).map (toChartSobolevSpace hc ψ s) := by
    rw [← hker]
    exact k.property
  obtain ⟨u, hu, hku⟩ := hk'
  have h0 : chartSobolevPairing μ hc ψ u s (k : chartSobolevSpace hc ψ s) = 0 :=
    chartSobolevPairing_eq_zero_of_basis hμ hψ b (fun j ↦ congr_fun hk j) ⟨u, hu⟩
  rw [← hku, chartSobolevPairing_toChartSobolevSpace hμ hψ] at h0
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hu0 : u = 0 :=
    DFunLike.coe_injective (u.contMDiff.continuous.eq_zero_of_integral_inner_self_eq_zero h0)
  rw [Subtype.ext_iff, ← hku, hu0, map_zero, ZeroMemClass.coe_zero]

/-- **The kernel projection on smooth functions is the `L²`-orthogonal projection.** On a compact
manifold with a finite measure `μ` having a smooth positive density, let `P` be an elliptic
classical pseudodifferential operator of order `m`. For every real `s` and smooth `u`, the
projection of `u ∈ H^s(M)` onto the kernel of `P_s` along the elements orthogonal to the smooth
kernel is a smooth `w` with `P w = 0` and `∫ ⟪v, u - w⟫ dμ = 0` for every smooth solution `v` of
`P v = 0`. -/
theorem IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq
    (hPe : IsClassicalElliptic m P) (s : ℝ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ w, P w = 0 ∧ (∀ v, P v = 0 → ∫ x, ⟪v x, u x - w x⟫_ℂ ∂μ = 0) ∧
      (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s) (toChartSobolevSpace hc ψ s u) =
        toChartSobolevSpace hc ψ s w := by
  set hs := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ s
  set k := (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _ hs
    (toChartSobolevSpace hc ψ s u)
  -- `k` lies in the kernel of `P_s`, which consists of smooth solutions.
  have hk : k ∈ (LinearMap.ker P).map (toChartSobolevSpace hc ψ s) := by
    rw [← hPe.ker_chartSobolevExtension hψ hφ s]
    exact Submodule.projectionL_apply_mem hs _
  obtain ⟨w, hw, hkw⟩ := hk
  -- `u - k` is orthogonal to the smooth kernel.
  have huk : toChartSobolevSpace hc ψ s u - k ∈
      ⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker := by
    rw [← Submodule.projectionL_apply_eq_zero_iff hs, map_sub,
      Submodule.projectionL_apply_left hs ⟨k, Submodule.projectionL_apply_mem hs _⟩, sub_self]
  refine ⟨w, hw, fun v hv ↦ ?_, hkw.symm⟩
  have h := (Submodule.mem_iInf _).1 huk ⟨v, hv⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hkw, ← map_sub,
    chartSobolevPairing_toChartSobolevSpace hμ hψ] at h
  simpa using h

/-- **The kernel projections agree along the Sobolev scale.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m` and `r ≤ s`. The projection of `H^s(M)`
onto the kernel of `P_s` along the elements orthogonal to the smooth kernel, followed by the
inclusion `H^s(M) ⊆ H^r(M)`, is the inclusion followed by the corresponding projection of
`H^r(M)`. -/
theorem IsClassicalElliptic.chartSobolevInclusion_projectionL (hPe : IsClassicalElliptic m P)
    {r s : ℝ} (hrs : r ≤ s) (x : chartSobolevSpace hc ψ s) :
    chartSobolevInclusion hc ψ hrs
        ((chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s) x) =
      (chartSobolevExtension hc ψ hc' φ P r (r - m)).ker.projectionL _
        (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ r)
        (chartSobolevInclusion hc ψ hrs x) := by
  set hs := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ s
  set hr := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ r
  set k := (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _ hs x
  -- `x = k + (x - k)`, with `k` in the kernel and `x - k` orthogonal to the smooth kernel.
  have hk : k ∈ (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker :=
    Submodule.projectionL_apply_mem hs x
  have hxk : x - k ∈ ⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker := by
    rw [← Submodule.projectionL_apply_eq_zero_iff hs, map_sub,
      Submodule.projectionL_apply_left hs ⟨k, hk⟩, sub_self]
  -- The inclusion maps the kernel into the kernel, and the orthogonal elements to orthogonal ones.
  have hk' : chartSobolevInclusion hc ψ hrs k ∈
      (chartSobolevExtension hc ψ hc' φ P r (r - m)).ker := by
    rw [hPe.ker_chartSobolevExtension hψ hφ s] at hk
    obtain ⟨u, hu, hku⟩ := hk
    rw [← hku, hPe.ker_chartSobolevExtension hψ hφ r, chartSobolevInclusion_toChartSobolevSpace]
    exact ⟨u, hu, rfl⟩
  have hxk' : chartSobolevInclusion hc ψ hrs (x - k) ∈
      ⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v r).ker := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hxk ⊢
    intro v
    rw [← ContinuousLinearMap.comp_apply, chartSobolevPairing_comp_chartSobolevInclusion hμ hψ,
      hxk v]
  have hx : chartSobolevInclusion hc ψ hrs x =
      chartSobolevInclusion hc ψ hrs k + chartSobolevInclusion hc ψ hrs (x - k) := by
    rw [← map_add, add_sub_cancel]
  rw [hx, map_add, Submodule.projectionL_apply_left hr ⟨_, hk'⟩,
    (Submodule.projectionL_apply_eq_zero_iff hr).2 hxk', add_zero]

/-- **The elliptic estimate on the orthogonal complement of the kernel, in every Sobolev order.** On
a compact manifold with a finite measure `μ` having a smooth positive density, let `P` be an
elliptic classical pseudodifferential operator of order `m`, and `s` real. There is `C > 0` with
`‖x‖_{H^s} ≤ C ‖P_s x‖_{H^{s - m}}` for every `x ∈ H^s(M)` such that `⟨v, x⟩ = 0` for every smooth
solution `v` of `P v = 0`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero
    (hPe : IsClassicalElliptic m P) (s : ℝ) :
    ∃ C > 0, ∀ x, (∀ v, P v = 0 → chartSobolevPairing μ hc ψ v s x = 0) →
      ‖x‖ ≤ C * ‖chartSobolevExtension hc ψ hc' φ P s (s - m) x‖ := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨C, hC, h⟩ := (chartSobolevExtension hc ψ hc' φ P s (s - m)).exists_norm_le_mul_norm_of_mem
    (hPe.isFredholm_chartSobolevExtension hP hψ hφ s).isClosed_range
    (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s)
  exact ⟨C, hC, fun x hx ↦ h x (Submodule.mem_iInf _ |>.2 fun v ↦ hx v v.property)⟩

/-- **The elliptic estimate on the orthogonal complement of the kernel, for smooth functions.** On
a compact manifold with a finite measure `μ` having a smooth positive density, let `P` be an
elliptic classical pseudodifferential operator of order `m`, and `s` real. There is `C > 0` with
`‖u‖_{H^s} ≤ C ‖P u‖_{H^{s - m}}`, in the norms of the chart readings, for every smooth `u` with
`∫ ⟪v, u⟫ dμ = 0` for every smooth solution `v` of `P v = 0`. -/
theorem IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
    (hPe : IsClassicalElliptic m P) (s : ℝ) :
    ∃ C > 0, ∀ u, (∀ v, P v = 0 → ∫ x, ⟪v x, u x⟫_ℂ ∂μ = 0) →
      ‖toChartSobolevSpace hc ψ s u‖ ≤ C * ‖toChartSobolevSpace hc' φ (s - m) (P u)‖ := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨C, hC, h⟩ :=
    hPe.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero
      (hc' := hc') (φ := φ) hμ hψ hφ s
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl u]
  exact h _ fun v hv ↦ by rw [chartSobolevPairing_toChartSobolevSpace hμ hψ, hu v hv]

end TauCeti
