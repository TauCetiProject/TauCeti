/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
public import TauCeti.Geometry.Manifold.Sobolev.Pairing
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.Rellich
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.Sobolev.Smooth

/-!
# Solvability of elliptic equations on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `P` an elliptic
classical pseudodifferential operator of order `m` on the complex-valued smooth functions of `M`
(`TauCeti.IsClassicalElliptic`). Let `Q` be its formal adjoint for `μ`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all smooth `u` and `v`. This file proves that the equation
`P u = f` is solvable exactly when `f` satisfies the finitely many **compatibility conditions**
given by the smooth solutions of `Q v = 0`:

* for a smooth `f`, there is a smooth `u` with `P u = f` exactly when `∫ ⟪v, f⟫ dμ = 0` for every
  smooth `v` with `Q v = 0`
  (`TauCeti.IsClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`);
* for every real `s` and every `f` in the Sobolev space `H^{s - m}(M)`, there is `u ∈ H^s(M)` with
  `P u = f` exactly when the pairing `⟨v, f⟩` of `f` with `v` (`TauCeti.chartSobolevPairing`)
  vanishes for every smooth `v` with `Q v = 0`
  (`TauCeti.IsClassicalElliptic.mem_range_chartSobolevExtension_iff`), also when `s - m` is
  negative and `f` is not a function.

So the cokernel of `P : H^s(M) → H^{s - m}(M)` has the dimension of the kernel of `Q`
(`TauCeti.IsClassicalElliptic.finrank_quotient_range_chartSobolevExtension`), and the index of `P`
is `dim ker P - dim ker Q`
(`TauCeti.IsClassicalElliptic.index_chartSobolevExtension_eq_finrank_sub_finrank`). In particular a
formally self-adjoint elliptic operator has index `0`
(`TauCeti.IsClassicalElliptic.index_chartSobolevExtension_eq_zero`).

## The argument

That the conditions are necessary is `TauCeti.chartSobolevPairing_apply_eq_zero_of_mem_range`. For
the converse, first let `f` be smooth, and work in `L²(M, μ) ≃ H⁰(M)`
(`TauCeti.chartSobolevSpaceZeroEquivLp`), where the pairing of order `0` is the inner product
(`TauCeti.chartSobolevPairing_apply_eq_inner_chartSobolevSpaceZeroEquivLp`). If `g ∈ L²` is
orthogonal to `P u` for every smooth `u`, then pairing the extension `Q g ∈ H^{-m}(M)` with a
smooth `w` gives `⟨w, Q g⟩ = ⟪P w, g⟫ = 0`
(`TauCeti.chartSobolevPairing_comp_of_forall_integral_inner_eq`), so `Q g = 0`, since the pairings
with smooth functions determine the elements of `H^{-m}(M)`
(`TauCeti.eq_of_forall_chartSobolevPairing_eq`). As `Q` is elliptic
(`TauCeti.isClassicalElliptic_iff_of_forall_integral_inner_eq`), `g` is a smooth solution of
`Q g = 0` (`TauCeti.IsClassicalElliptic.ker_chartSobolevExtension`). So a smooth `f` satisfying the
compatibility conditions is orthogonal to the orthogonal complement of the range of `P` on smooth
functions, hence lies in the closure of that range in `L²`. Read in `H^{m - m}(M) ⊇ H⁰(M)`, this
closure lies in the range of `P : H^m(M) → H^{m - m}(M)`, which is closed by the Fredholm property
(`TauCeti.IsClassicalElliptic.isFredholm_chartSobolevExtension`). By elliptic regularity
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`), the solution is smooth.

For `f ∈ H^{s - m}(M)`, let `v₁, …, v_d` be a basis of the kernel of `Q`, and `Ψ f = (⟨vᵢ, f⟩)ᵢ`.
The map `v ↦ Ψ v` on the kernel of `Q` is injective, since `μ` is positive on nonempty open sets,
so it is bijective. With `σ` its inverse, `Π = 1 - σ ∘ Ψ` is a continuous projection of
`H^{s - m}(M)` onto the kernel of `Ψ`. It maps smooth functions to smooth functions satisfying the
compatibility conditions, which lie in the closed range of `P` by the smooth case, so by density it
maps `H^{s - m}(M)` into that range. An `f` with `Ψ f = 0` is `Π f`. So the range of `P` is the
kernel of `Ψ`, and `Ψ`, which is onto, identifies the cokernel of `P` with `ℂᵈ`.
This step holds for any closed subspace and pairing
(`TauCeti.mem_of_forall_apply_eq_zero_of_denseRange`,
`TauCeti.finrank_quotient_eq_finrank_of_forall_mem_iff`).

## Main results

* `TauCeti.IsClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`: `P u = f` has a
  smooth solution exactly when `f` is `L²`-orthogonal to the kernel of the formal adjoint.
* `TauCeti.IsClassicalElliptic.mem_range_chartSobolevExtension_iff`: the same on the whole
  Sobolev scale, with the compatibility conditions read through the pairings with smooth functions.
* `TauCeti.IsClassicalElliptic.finrank_quotient_range_chartSobolevExtension`: the cokernel of
  `P : H^s(M) → H^{s - m}(M)` has the dimension of the kernel of the formal adjoint.
* `TauCeti.IsClassicalElliptic.index_chartSobolevExtension_eq_finrank_sub_finrank`: the index of
  `P` is `dim ker P - dim ker Q`.
* `TauCeti.IsClassicalElliptic.index_chartSobolevExtension_eq_zero`: formally self-adjoint
  elliptic operators have index `0`.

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

open Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}

/-- **Weak solutions of the adjoint equation are smooth.** An element `g` of `H⁰(M) ≃ L²(M, μ)`
whose pairings with `P u` vanish for every smooth `u` is a smooth solution of `Q g = 0`. -/
private theorem IsClassicalElliptic.exists_eq_toChartSobolevSpace_of_forall_chartSobolevPairing
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1)
    {g : chartSobolevSpace hc' φ 0} (hg : ∀ u, chartSobolevPairing μ hc' φ (P u) 0 g = 0) :
    ∃ v, Q v = 0 ∧ toChartSobolevSpace hc' φ 0 v = g := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hQ : Q ∈ classicalPseudodifferentialOperators m :=
    mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hP
      (isProperlySupported_of_compactSpace Q) fun u v _ _ ↦ hPQ u v
  have hQe : IsClassicalElliptic m Q :=
    (isClassicalElliptic_iff_of_forall_integral_inner_eq hμ hP
      (isProperlySupported_of_compactSpace Q) fun u v _ _ ↦ hPQ u v).2 hPe
  -- The extension `Q g ∈ H^{-m}(M)` pairs with every smooth `w` as `g` pairs with `P w`.
  have hg0 : chartSobolevExtension hc' φ hc ψ Q 0 (0 - m) g = 0 := by
    refine eq_of_forall_chartSobolevPairing_eq hμ hψ fun w ↦ ?_
    rw [map_zero, ← ContinuousLinearMap.comp_apply,
      chartSobolevPairing_comp_of_forall_integral_inner_eq hμ hφ hψ
        (integral_inner_symm_of_forall_integral_inner_eq hPQ)
        (chartSobolevExtension_toChartSobolevSpace_of_mem hQ hφ le_rfl), hg]
  have hker : g ∈ (chartSobolevExtension hc' φ hc ψ Q 0 (0 - m)).ker := LinearMap.mem_ker.2 hg0
  rw [hQe.ker_chartSobolevExtension hφ hψ 0] at hker
  obtain ⟨v, hv, rfl⟩ := hker
  exact ⟨v, hv, rfl⟩

/-- **The smooth case, in `H^{m - m}(M)`.** A smooth `f` that is `L²`-orthogonal to every smooth
solution of `Q v = 0` is, read in `H^{m - m}(M)`, in the range of the extension
`H^m(M) → H^{m - m}(M)` of `P`. -/
private theorem IsClassicalElliptic.toChartSobolevSpace_mem_range_of_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1)
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : ∀ v, Q v = 0 → ∫ x, ⟪v x, f x⟫_ℂ ∂μ = 0) :
    toChartSobolevSpace hc' φ (m - m) f ∈
      LinearMap.range (chartSobolevExtension hc ψ hc' φ P m (m - m)).toLinearMap := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  set e := chartSobolevSpaceZeroEquivLp μ hc' φ hμ hφ
  -- The range `V` of `P` on smooth functions, in `L²`.
  set V : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range (ContMDiffMap.toL2 μ ∘ₗ P)
  -- `f` is orthogonal to `Vᗮ`, whose elements are the smooth solutions of `Q v = 0`.
  have hfV : ContMDiffMap.toL2 μ f ∈ Vᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_
    obtain ⟨v, hv, hvg⟩ :=
      hPe.exists_eq_toChartSobolevSpace_of_forall_chartSobolevPairing hμ hPQ hψ hφ
        (g := e.symm g) fun u ↦ by
          rw [chartSobolevPairing_apply_eq_inner_chartSobolevSpaceZeroEquivLp hμ hφ,
            e.apply_symm_apply]
          exact (Submodule.mem_orthogonal _ _).1 hg _ ⟨u, rfl⟩
    have hg' : g = ContMDiffMap.toL2 μ v := by
      rw [← e.apply_symm_apply g, ← hvg, chartSobolevSpaceZeroEquivLp_toChartSobolevSpace,
        ContMDiffMap.toL2_apply]
    rw [hg', ContMDiffMap.inner_toL2, hf v hv]
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hfV
  -- Read in `H^{m - m}(M)`, the closure of `V` lies in the closed range of `P` on `H^m(M)`.
  set J : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc' φ (m - m) :=
    chartSobolevInclusion hc' φ (sub_self m).le ∘L
      (e.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc' φ 0)
  set R := LinearMap.range (chartSobolevExtension hc ψ hc' φ P m (m - m)).toLinearMap
  have hR : IsClosed (R : Set (chartSobolevSpace hc' φ (m - m))) :=
    (hPe.isFredholm_chartSobolevExtension hψ hφ m).isClosed_range
  have hJ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      J (ContMDiffMap.toL2 μ u) = toChartSobolevSpace hc' φ (m - m) u := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContMDiffMap.toL2_apply,
      chartSobolevSpaceZeroEquivLp_symm_toLp, LinearMap.rangeClosureMap_toRangeClosure]
  have hVR : V.topologicalClosure ≤ R.comap J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hR.preimage J.continuous)
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ]
    exact ⟨toChartSobolevSpace hc ψ m u, chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ
      le_rfl u⟩
  have h := hVR hfV
  rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hJ] at h

/-- **Solvability in smooth functions.** Let `P` be an elliptic classical pseudodifferential
operator of order `m` on a compact manifold, with formal adjoint `Q` for a finite measure `μ` with a
smooth positive density. For a smooth `f`, the equation `P u = f` has a smooth solution `u` exactly
when `∫ ⟪v, f⟫ dμ = 0` for every smooth solution `v` of `Q v = 0`. -/
theorem IsClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (∃ u, P u = f) ↔ ∀ v, Q v = 0 → ∫ x, ⟪v x, f x⟫_ℂ ∂μ = 0 := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ v hv
    rw [← integral_inner_symm_of_forall_integral_inner_eq hPQ, hv]
    simp
  -- Read the equation through a chart partition of `M`.
  obtain ⟨N, c, ψ, hψ⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_sum_cutoffPullback_eq_one
      (E := CoordinateSpace n)
  have hψ' (x : M) := hψ x (mem_univ x)
  have hc (i : Fin N) : chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (c i)
  obtain ⟨x, hx⟩ :=
    hPe.toChartSobolevSpace_mem_range_of_forall_integral_inner_eq_zero hμ hPQ hψ' hψ' hf
  -- The solution `x ∈ H^m(M)` is smooth, by elliptic regularity.
  have hxt (t : ℝ) (ht : m ≤ t) : x ∈ range (chartSobolevInclusion hc ψ ht) :=
    hPe.exists_chartSobolevInclusion_eq hψ' hψ' ht (y := toChartSobolevSpace hc ψ (t - m) f)
      (by rw [LinearMap.rangeClosureMap_toRangeClosure]; exact hx)
  obtain ⟨u, rfl⟩ := (mem_range_toChartSobolevSpace_iff hc ψ hψ' x).2 hxt
  refine ⟨u, toChartSobolevSpace_injective hc ψ hψ' (m - m) ?_⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ' le_rfl]
  exact hx

/-- The pairing of order `t` of a smooth `v` with its own element of `H^t(M)` vanishes only for
`v = 0`, as `μ` is positive on nonempty open sets. -/
private theorem eq_zero_of_chartSobolevPairing_toChartSobolevSpace_self_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) {t : ℝ}
    {v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hv : chartSobolevPairing μ hc' φ v t (toChartSobolevSpace hc' φ t v) = 0) : v = 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [chartSobolevPairing_toChartSobolevSpace hμ hφ, ← ContMDiffMap.inner_toL2,
    inner_self_eq_zero, ← map_zero (ContMDiffMap.toL2 (I := 𝓘(ℝ, CoordinateSpace n)) μ)] at hv
  exact ContMDiffMap.toL2_injective μ hv

/-- **Solvability on the Sobolev scale.** Let `P` be an elliptic classical pseudodifferential
operator of order `m` on a compact manifold, with formal adjoint `Q` for a finite measure `μ` with a
smooth positive density. For every real `s`, an element `f` of `H^{s - m}(M)` is `P u` for some
`u ∈ H^s(M)` exactly when its pairing `⟨v, f⟩` with every smooth solution `v` of `Q v = 0`
vanishes. -/
theorem IsClassicalElliptic.mem_range_chartSobolevExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (s : ℝ)
    (f : chartSobolevSpace hc' φ (s - m)) :
    f ∈ LinearMap.range (chartSobolevExtension hc ψ hc' φ P s (s - m)).toLinearMap ↔
      ∀ v, Q v = 0 → chartSobolevPairing μ hc' φ v (s - m) f = 0 := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  refine ⟨fun ⟨x, hx⟩ v hv ↦ chartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hφ hPQ
    (chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl) ⟨x, hx⟩ hv, fun hf ↦ ?_⟩
  have := hPe.finiteDimensional_ker_of_forall_integral_inner_eq hμ hP
    (isProperlySupported_of_compactSpace Q) fun u v _ _ ↦ hPQ u v
  -- The range of `P` is closed, and a smooth `g` satisfying the compatibility conditions is in it
  -- by the smooth case.
  refine mem_of_forall_apply_eq_zero_of_denseRange (B := chartSobolevPairingₛₗ hμ hφ (s - m))
    (K := LinearMap.ker Q) (chartReading hc' φ (s - m)).denseRange_toRangeClosure
    (fun v _ hv ↦ eq_zero_of_chartSobolevPairing_toChartSobolevSpace_self_eq_zero hμ hφ
      (by simpa using hv))
    (hPe.isFredholm_chartSobolevExtension hψ hφ s).isClosed_range (fun g hg ↦ ?_)
    fun v hv ↦ by simpa using hf v hv
  obtain ⟨u, hu⟩ := (hPe.exists_eq_iff_forall_integral_inner_eq_zero hμ hPQ g).2 fun v hv ↦ by
    rw [← chartSobolevPairing_toChartSobolevSpace hμ hφ v (s - m)]
    simpa using hg v hv
  refine ⟨toChartSobolevSpace hc ψ s u, ?_⟩
  rw [ContinuousLinearMap.coe_coe, chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl,
    hu]

/-- **The cokernel of an elliptic operator is the kernel of its formal adjoint.** Let `P` be an
elliptic classical pseudodifferential operator of order `m` on a compact manifold, with formal
adjoint `Q` for a finite measure `μ` with a smooth positive density. For every real `s`, the
cokernel of the extension `P : H^s(M) → H^{s - m}(M)` has the dimension of the space of smooth
solutions of `Q v = 0`. -/
theorem IsClassicalElliptic.finrank_quotient_range_chartSobolevExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (s : ℝ) :
    Module.finrank ℂ (chartSobolevSpace hc' φ (s - m) ⧸
      LinearMap.range (chartSobolevExtension hc ψ hc' φ P s (s - m)).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker Q) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have := hPe.finiteDimensional_ker_of_forall_integral_inner_eq hμ hP
    (isProperlySupported_of_compactSpace Q) fun u v _ _ ↦ hPQ u v
  exact finrank_quotient_eq_finrank_of_forall_mem_iff (D := toChartSobolevSpace hc' φ (s - m))
    (B := chartSobolevPairingₛₗ hμ hφ (s - m))
    (fun v _ hv ↦ eq_zero_of_chartSobolevPairing_toChartSobolevSpace_self_eq_zero hμ hφ
      (by simpa using hv))
    fun f ↦ by simpa using hPe.mem_range_chartSobolevExtension_iff hμ hPQ hψ hφ s f

omit [CompactSpace M] in
/-- **The index of an elliptic operator is `dim ker P - dim ker Q`.** Let `P` be an elliptic
classical pseudodifferential operator of order `m` on a compact manifold, with formal adjoint `Q`
for a finite measure `μ` with a smooth positive density. For every real `s`, the index of the
extension `P : H^s(M) → H^{s - m}(M)` is the dimension of the space of smooth solutions of
`P u = 0` minus that of the smooth solutions of `Q v = 0`. -/
theorem IsClassicalElliptic.index_chartSobolevExtension_eq_finrank_sub_finrank
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (s : ℝ) :
    (chartSobolevExtension hc ψ hc' φ P s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker P) - Module.finrank ℂ (LinearMap.ker Q) := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc ψ hψ
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    hPe.finrank_quotient_range_chartSobolevExtension hμ hPQ hψ hφ s,
    ← hPe.finrank_ker_chartSobolevExtension hψ hφ s]

omit [CompactSpace M] in
/-- **Formally self-adjoint elliptic operators have index `0`.** If an elliptic classical
pseudodifferential operator `P` of order `m` on a compact manifold is formally self-adjoint for a
finite measure `μ` with a smooth positive density, then its extension `H^s(M) → H^{s - m}(M)` has
index `0`, for every real `s`. -/
theorem IsClassicalElliptic.index_chartSobolevExtension_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (s : ℝ) :
    (chartSobolevExtension hc ψ hc' φ P s (s - m)).index = 0 := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc ψ hψ
  rw [hPe.index_chartSobolevExtension_eq_finrank_sub_finrank hμ hPP hψ hφ s, sub_self]

end TauCeti
