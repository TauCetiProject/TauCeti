/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Green
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family.FrameTopology
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Continuity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothCurve

/-!
# Continuity of the Green operator and of the primitive selector

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ` with `n > 0`,
of dimension `m`, and let `0 < k + 1 < m`. The Green operator `G` of the Hodge Laplacian on smooth
`(k + 1)`-forms (`TauCeti.greenOperatorSection`) and the primitive selector `S = d* ∘ G`
(`TauCeti.primitiveSelectorSection`), which sends an exact `(k + 1)`-form `η` to a `k`-form `S η`
with `d (S η) = η`, are continuous linear maps for the `C^∞` topologies
`ContMDiffSection.frameTopology` of the smooth forms, computed in any covering families of smooth
frames of the form bundles (`TauCeti.continuous_greenOperatorSection`,
`TauCeti.continuous_primitiveSelectorSection`). So for every `j` there are `r` and `C` with
`‖S η‖_{C^j} ≤ C ‖η‖_{C^{j + r}}` in the `C^j` norms of finite chart-frame atlases
(`TauCeti.exists_finiteAtlasSeminorm_primitiveSelectorSection_le`). Moser's argument needs
primitives of a family of exact forms depending smoothly on a parameter. For a smooth form `η` on
`ℝ × M`, representing the family of its slices `η_t`, the difference quotients of the slices
converge to the slice `(∂_t η)_t` of the time derivative in the `C^∞` topology
(`TauCeti.SmoothForm.tendsto_slope_toContMDiffSection_mpullback_prodMk`), so by continuity the
difference quotients of the primitives `S η_u` converge to `S (∂_t η)_t` in the `C^∞` topology
(`TauCeti.tendsto_slope_primitiveSelectorSection_mpullback_prodMk`). Since `∂_t η` is again a smooth
form on `ℝ × M`, this applies to it as well, and so on to every order of time derivative. A curve
of sections that is differentiable to all orders in the `C^∞` topology is a jointly smooth family
(`ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope`), so the primitives `S η_t` form a
jointly smooth family of `k`-forms on `ℝ × M`
(`TauCeti.contMDiff_primitiveSelectorSection_mpullback_prodMk`).

The complexifications of `G` and `S` are classical pseudodifferential operators of orders `-2` and
`-1` (`complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators`
and
`complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators`, in
the namespace `TauCeti`), hence continuous on smooth sections of the compact manifold `M`
(`TauCeti.continuous_of_mem_sectionClassicalPseudodifferentialOperators`), and a real operator is
continuous when its complexification is (`ContMDiffSection.continuous_complexifyLinearMap_iff`).

## Main results

* `TauCeti.continuous_greenOperatorSection`: the Green operator is continuous in the `C^∞`
  topology.
* `TauCeti.continuous_primitiveSelectorSection`: the primitive selector is continuous in the `C^∞`
  topology.
* `TauCeti.exists_finiteAtlasSeminorm_primitiveSelectorSection_le`: the primitive selector loses
  finitely many derivatives, `‖S η‖_{C^j} ≤ C ‖η‖_{C^{j + r}}`.
* `TauCeti.tendsto_slope_primitiveSelectorSection_mpullback_prodMk`: the difference quotients of
  the primitive selector of a smooth family of forms converge, in the `C^∞` topology, to the
  primitive selector of the velocity.
* `TauCeti.contMDiff_primitiveSelectorSection_mpullback_prodMk`: the primitive selector of a
  smooth family of forms is a jointly smooth family.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem and the Green operator).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press,
  2017, §3.2 (Moser's argument, which needs primitives depending smoothly on a parameter).
-/

public noncomputable section

open Bundle Filter TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {k l m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)
  {ι : Type*}
  (e : ι → Trivialization (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
  (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
  {κ : Type*}
  (e' : κ → Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
  [∀ j, MemTrivializationAtlas (e' j)] (U' : κ → Opens M)
  (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet) (hcover' : ∀ x, ∃ j, x ∈ U' j)

include hcover in
/-- **The Green operator is continuous in the `C^∞` topology.** On a compact oriented Riemannian
manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, the Green operator of smooth
`(k + 1)`-forms is continuous for the `C^∞` topology `ContMDiffSection.frameTopology` of any
covering family of smooth frames of `Λᵏ⁺¹ T*M`. -/
theorem continuous_greenOperatorSection :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous (greenOperatorSection o hkl hkl') :=
  (continuous_complexifyLinearMap_iff e U hU e U hU).1
    (continuous_of_mem_sectionClassicalPseudodifferentialOperators
      (complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators o
        hkl hkl')
      (fun i ↦ (e i).complexification) U (Trivialization.subset_baseSet_complexification e hU)
      hcover (fun i ↦ (e i).complexification) U
      (Trivialization.subset_baseSet_complexification e hU) hcover)

include hcover hcover' in
/-- **The primitive selector is continuous in the `C^∞` topology.** On a compact oriented
Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, the primitive
selector `S = d* ∘ G` from smooth `(k + 1)`-forms to smooth `k`-forms is continuous for the `C^∞`
topologies `ContMDiffSection.frameTopology` of any covering families of smooth frames of
`Λᵏ⁺¹ T*M` and of `Λᵏ T*M`. -/
theorem continuous_primitiveSelectorSection :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
    Continuous (primitiveSelectorSection o hkl hkl') :=
  (continuous_complexifyLinearMap_iff e U hU e' U' hU').1
    (continuous_of_mem_sectionClassicalPseudodifferentialOperators
      (complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators
        o hkl hkl')
      (fun i ↦ (e i).complexification) U (Trivialization.subset_baseSet_complexification e hU)
      hcover (fun j ↦ (e' j).complexification) U'
      (Trivialization.subset_baseSet_complexification e' hU') hcover')

/-- **The primitive selector loses finitely many derivatives.** On a compact oriented Riemannian
manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, measure smooth forms by the
`C^j` seminorms `ContMDiffSection.finiteAtlasSeminorm` of finite chart-frame atlases of `Λᵏ⁺¹ T*M`
and of `Λᵏ T*M` whose compact pieces have relative interiors covering `M`. For every `j` there are
`r` and `C` such that `‖S η‖_{C^j} ≤ C ‖η‖_{C^{j + r}}` for every smooth `(k + 1)`-form `η`. -/
theorem exists_finiteAtlasSeminorm_primitiveSelectorSection_le [Fintype ι] [Fintype κ]
    {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt 𝓘(ℝ, CoordinateSpace n) (c i)).target}
    (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ, CoordinateSpace n) (c i)).source,
        (⟨extChartAt 𝓘(ℝ, CoordinateSpace n) (c i) ⟨y, hyU⟩,
          (extChartAt 𝓘(ℝ, CoordinateSpace n) (c i)).map_source hy⟩ :
            (extChartAt 𝓘(ℝ, CoordinateSpace n) (c i)).target) ∈
          interior (K i : Set (extChartAt 𝓘(ℝ, CoordinateSpace n) (c i)).target))
    {c' : ∀ j, U' j} {K' : ∀ j, Compacts (extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j)).target}
    (hK' : ∀ y : M, ∃ j, ∃ hyU : y ∈ U' j,
      ∃ hy : (⟨y, hyU⟩ : U' j) ∈ (extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j)).source,
        (⟨extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j) ⟨y, hyU⟩,
          (extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j)).map_source hy⟩ :
            (extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j)).target) ∈
          interior (K' j : Set (extChartAt 𝓘(ℝ, CoordinateSpace n) (c' j)).target))
    (j : ℕ) :
    ∃ r : ℕ, ∃ C : ℝ, ∀ η,
      finiteAtlasSeminorm e' U' hU' c' K' j (by simp) (primitiveSelectorSection o hkl hkl' η) ≤
        C * finiteAtlasSeminorm e U hU c K (j + r) (by simp) η :=
  exists_finiteAtlasSeminorm_le_of_continuous e U hU hK e' U' hU' c' K' _
    (continuous_primitiveSelectorSection o hkl hkl' e U hU (cover_of_extChartAt_cover hK) e' U' hU'
      (cover_of_extChartAt_cover hK')) j

include hcover' in
/-- **The primitive selector of a smooth family of forms is differentiable in time.** On a
compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`,
let `η` be a smooth `(k + 1)`-form on `ℝ × M`, representing the family of its slices `η_u`. Then
the difference quotients `(S η_u - S η_t) / (u - t)` of the primitive selectors of the slices
converge, as `u → t`, to the primitive selector `S (∂_t η)_t` of the velocity, in the `C^∞`
topology of any covering family of frames of `Λᵏ T*M`. -/
theorem tendsto_slope_primitiveSelectorSection_mpullback_prodMk
    (η : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) (t : ℝ) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
    Tendsto (slope (fun u : ℝ ↦ primitiveSelectorSection o hkl hkl'
        (SmoothBundleForm.toContMDiffSection
          (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) η))) t)
      (𝓝[≠] t)
      (𝓝 (primitiveSelectorSection o hkl hkl' (SmoothBundleForm.toContMDiffSection
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) η.timeDeriv)))) :=
  let _ := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e' U' hU'
  -- Any covering family of frames of `Λᵏ⁺¹ T*M` computes the topology of the source; take the
  -- trivializations of the atlas, each over its base set.
  let e₀ (x : M) := trivializationAt (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x) x
  SmoothForm.tendsto_slope_comp_toContMDiffSection_mpullback_prodMk e₀
    (fun x ↦ ⟨(e₀ x).baseSet, (e₀ x).open_baseSet⟩) (fun _ ↦ subset_rfl) _
    (continuous_primitiveSelectorSection o hkl hkl' e₀ _ (fun _ ↦ subset_rfl)
      (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩) e' U' hU' hcover') η t

/-- **The primitive selector of a smooth family of forms is a smooth family.** On a compact
oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, let `η` be
a smooth `(k + 1)`-form on `ℝ × M`, representing the family of its slices `η_t`. Then the
primitives `S η_t` given by the primitive selector `S = d* ∘ G` form a jointly smooth family of
`k`-forms: `(t, x) ↦ (S η_t)ₓ` is smooth from `ℝ × M` to the bundle `Λᵏ T*M`. -/
theorem contMDiff_primitiveSelectorSection_mpullback_prodMk
    (η : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) (ℝ × M) ℝ (k + 1)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
      fun z : ℝ × M ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) z.2
        (primitiveSelectorSection o hkl hkl' (SmoothBundleForm.toContMDiffSection
          (SmoothForm.mpullback (Prod.mk z.1) (contMDiff_const.prodMk contMDiff_id) η)) z.2) := by
  -- Read the curves in the frames of the atlas of `Λᵏ T*M`, each over its base set. The time
  -- derivatives of all orders of the curve are the primitives of the iterated time derivatives.
  let e₀ (x : M) := trivializationAt (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) x
  have hcover₀ (x : M) : ∃ y, x ∈ (⟨(e₀ y).baseSet, (e₀ y).open_baseSet⟩ : Opens M) :=
    ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  exact contMDiff_totalSpace_of_tendsto_slope e₀ (fun x ↦ ⟨(e₀ x).baseSet, (e₀ x).open_baseSet⟩)
    (fun _ ↦ subset_rfl) hcover₀ (c := fun j t ↦ primitiveSelectorSection o hkl hkl'
      (SmoothBundleForm.toContMDiffSection (SmoothForm.mpullback (Prod.mk t)
        (contMDiff_const.prodMk contMDiff_id) ((fun β ↦ β.timeDeriv)^[j] η))))
    fun j t ↦ by
      simpa only [Function.iterate_succ_apply'] using
        tendsto_slope_primitiveSelectorSection_mpullback_prodMk o hkl hkl' e₀ _
          (fun _ ↦ subset_rfl) hcover₀ ((fun β ↦ β.timeDeriv)^[j] η) t

end TauCeti
