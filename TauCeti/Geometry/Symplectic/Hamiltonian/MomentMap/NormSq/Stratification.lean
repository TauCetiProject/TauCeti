/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.GradientFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Critical

/-!
# The norm-square stratification of a torus moment map

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a compact
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ : M → 𝔤*`. Let `T : 𝔤* → V` be an injective linear map into a real inner product space, for
instance an isometry for an inner product on `𝔤*`, put `f = ‖T ∘ μ‖²`, and equip `M` with a `C¹`
Riemannian metric. This file assembles **Kirwan's stratification** of `M` by the negative gradient
flow of `f`.

The strata are indexed by the values `ν = μ(p) ∈ 𝔤*` of the moment map at critical points `p` of
`f`, which form a finite set `B`
(`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_norm_apply_sq`, proved in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Critical` and deduced from
Kirwan's finiteness theorem
`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq` for the symmetric
positive definite `K : 𝔤* → 𝔤` with `⟨ν', K ν⟩ = ⟪T ν', T ν⟫`). The critical set of index `ν` is
`C_ν = μ⁻¹(ν) ∩ Crit f`, a compact set on which `f = ‖T ν‖²`, and its stratum `S_ν` is its stable
set for the negative gradient flow of `f` (`TauCeti.negGradientStableSet`), the set of points
whose trajectory converges into `C_ν`.

* The strata partition `M`: every point lies in exactly one stratum
  (`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_mem_negGradientStableSet`), and the strata with
  index in the finite set `B` cover `M`
  (`TauCeti.SmoothTwoForm.IsMomentMap.biUnion_negGradientStableSet_eq_univ`), since every
  trajectory converges to a critical point
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_tendsto_maximalIntegralCurve_neg_mgradient`).
* The closure of a stratum lies in the union of the strata of no smaller norm:
  `closure S_ν ⊆ ⋃ {S_ν' | ν' ∈ B, ‖T ν‖ ≤ ‖T ν'‖}`
  (`TauCeti.SmoothTwoForm.IsMomentMap.closure_negGradientStableSet_subset`). Indeed `f` decreases
  along trajectories, so it stays at least `‖T ν‖²` along trajectories starting in `S_ν`, and by
  continuity of the flow also along those starting in its closure
  (`TauCeti.le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet`).
* Consequently, for every `c`, the union of the strata with `‖T ν‖ ≤ c` is open
  (`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_biUnion_negGradientStableSet`): its complement is a
  finite union of strata, closed under taking closures. For `c = 0` this is the **openness of the
  semistable set**, the stable set of the zero level `μ⁻¹(0)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.isOpen_negGradientStableSet_preimage_zero`).

Each stratum strong deformation retracts onto its critical set, by
`TauCeti.SmoothTwoForm.IsMomentMap.exists_strong_deformation_retraction_negGradientStableSet`
applied to the compact set `C_ν` on which `f` is constant.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_mem_criticalPoints_mem_negGradientStableSet`: every point lies in the stratum of the
  value of `μ` at the limit of its trajectory.
* `existsUnique_mem_negGradientStableSet`, `biUnion_negGradientStableSet_eq_univ`: the strata
  partition `M`.
* `closure_negGradientStableSet_subset`: the closure of a stratum lies in the union of the strata of
  no smaller norm.
* `isOpen_biUnion_negGradientStableSet`: the union of the strata of norm at most `c` is open.
* `isOpen_negGradientStableSet_preimage_zero`: the semistable stratum is open.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3–5 (the indexing set, the strata `S_β`
  and their closures).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow and the strata as stable sets).
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V)
include h hσ hG

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

/-- **Every point lies in the stratum of the limit of its trajectory.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the trajectory of `-grad f` through `x`, for
`f = ‖T ∘ μ‖²`, converges to a critical point `p` of `f`, and `x` lies in the stratum of `μ p`:
the stable set of `μ⁻¹(μ p) ∩ Crit f`. -/
theorem exists_mem_criticalPoints_mem_negGradientStableSet (x : M) :
    ∃ p ∈ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2),
      x ∈ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {μ p} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) ∧
      Tendsto (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x) atTop (𝓝 p) := by
  obtain ⟨p, hp, hxp⟩ := h.exists_tendsto_maximalIntegralCurve_neg_mgradient hσ hG T x
  exact ⟨p, hp,
    mem_negGradientStableSet_of_tendsto ⟨mem_preimage.2 (mem_singleton _), hp⟩ hp hxp, hxp⟩

/-- **The strata of the norm square of a torus moment map partition the manifold.** In the setting
of `exists_tendsto_maximalIntegralCurve_neg_mgradient`, every point lies in the stratum of exactly
one `ν ∈ 𝔤*`: the stable set, for the negative gradient flow of `f = ‖T ∘ μ‖²`, of the critical set
`μ⁻¹(ν) ∩ Crit f`. -/
theorem existsUnique_mem_negGradientStableSet (x : M) :
    ∃! ν, x ∈ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
      (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) := by
  obtain ⟨p, -, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  refine ⟨μ p, hx, fun ν hν ↦ ?_⟩
  by_contra hne
  refine Set.disjoint_left.1 (disjoint_negGradientStableSet ?_) hν hx
  exact Set.disjoint_left.2 fun y hy hy' ↦
    hne ((mem_singleton_iff.1 (mem_preimage.1 hy.1)).symm.trans (mem_preimage.1 hy'.1))

/-- **The strata of the norm square of a torus moment map cover the manifold.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the strata whose index `ν` is a value of `μ`
at a critical point of `f = ‖T ∘ μ‖²` cover `M`. When `T` is injective, these indices form a
finite set (`finite_image_criticalPoints_norm_apply_sq`). -/
theorem biUnion_negGradientStableSet_eq_univ :
    ⋃ ν ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2),
      negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, hp, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  exact mem_biUnion (mem_image_of_mem μ hp) hx

/-- **The closure of a stratum of the norm square of a torus moment map.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the closure of the stratum of `ν`, the stable
set of `μ⁻¹(ν) ∩ Crit f` for `f = ‖T ∘ μ‖²`, lies in the union of the strata whose index `ν'` is a
value of `μ` on `Crit f` with `‖T ν‖ ≤ ‖T ν'‖`. -/
theorem closure_negGradientStableSet_subset (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    closure (negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))) ⊆
      ⋃ ν' ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2), ⋃ (_ : ‖T ν‖ ≤ ‖T ν'‖),
        negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
          (μ ⁻¹' {ν'} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) := by
  intro x hx
  obtain ⟨p, hp, hxS, hxp⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG T x
  have hxI := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hp hxp
  -- Along the trajectory through `x`, `f` stays at least its value `‖T ν‖²` on `μ⁻¹(ν)`.
  have hle : ‖T ν‖ ^ 2 ≤ ‖T (μ p)‖ ^ 2 :=
    le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet
      (h.contMDiff_two_norm_apply_sq T)
      (fun q hq ↦ by rw [mem_singleton_iff.1 (mem_preimage.1 hq.1)]) hx hxI hxp.mapClusterPt
  refine mem_biUnion (mem_image_of_mem μ hp) (mem_iUnion.2 ⟨?_, hxS⟩)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- **The union of the strata of bounded norm is open.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let `T` be injective. For every `c`, the union
of the strata of the indices `ν ∈ μ(Crit f)` with `‖T ν‖ ≤ c`, for `f = ‖T ∘ μ‖²`, is open: its
complement is the finite union of the strata of norm greater than `c`, which contains the
closures of these strata (`closure_negGradientStableSet_subset`). -/
theorem isOpen_biUnion_negGradientStableSet [T2Space G] (hT : Injective T) (c : ℝ) :
    IsOpen (⋃ ν ∈ μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2), ⋃ (_ : ‖T ν‖ ≤ c),
      negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
        (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))) := by
  set B := μ '' criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)
  set S : Module.Dual ℝ (GroupLieAlgebra I G) → Set M := fun ν ↦
    negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2)
      (μ ⁻¹' {ν} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2))
  -- The complement of the union is the union of the strata of norm greater than `c`.
  have hcompl : (⋃ ν ∈ B, ⋃ (_ : ‖T ν‖ ≤ c), S ν)ᶜ = ⋃ ν ∈ {ν ∈ B | c < ‖T ν‖}, S ν := by
    ext x
    obtain ⟨ν₀, hx₀, huniq⟩ := h.existsUnique_mem_negGradientStableSet hσ hG T x
    have hν₀ : ν₀ ∈ B := by
      obtain ⟨-, p, hp, -⟩ := mem_negGradientStableSet.1 hx₀
      exact ⟨p, hp.2, mem_singleton_iff.1 (mem_preimage.1 hp.1)⟩
    simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_sep_iff, not_exists, not_and]
    refine ⟨fun hx ↦ ⟨ν₀, ⟨hν₀, lt_of_not_ge fun hle ↦ hx ν₀ hν₀ hle hx₀⟩, hx₀⟩, ?_⟩
    rintro ⟨ν, ⟨-, hν⟩, hx⟩ ν' - hν' hx'
    obtain rfl := (huniq ν hx).trans (huniq ν' hx').symm
    exact hν.not_ge hν'
  rw [← isClosed_compl_iff, hcompl, ← closure_subset_iff_isClosed,
    ((h.finite_image_criticalPoints_norm_apply_sq hσ hG T hT).subset
      (sep_subset _ _)).closure_biUnion]
  refine iUnion₂_subset fun ν hν ↦ (h.closure_negGradientStableSet_subset hσ hG T ν).trans ?_
  exact iUnion₂_subset fun ν' hν' ↦ iUnion_subset fun hle ↦
    subset_biUnion_of_mem (u := S) ⟨hν', hν.2.trans_le hle⟩

/-- **The semistable stratum is open.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let `T` be injective. The set of points whose
trajectory of `-grad f`, for `f = ‖T ∘ μ‖²`, converges into the zero level `μ⁻¹(0)` is open. -/
theorem isOpen_negGradientStableSet_preimage_zero [T2Space G] (hT : Injective T) :
    IsOpen (negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) (μ ⁻¹' {0})) := by
  -- The zero level consists of minima of `f`, hence of critical points.
  have hzero : μ ⁻¹' {0} ∩ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2) = μ ⁻¹' {0} := by
    refine inter_eq_left.2 fun p hp ↦ IsMinOn.mem_criticalPoints
      (isMinOn_univ_iff.2 fun y ↦ ?_) BoundarylessManifold.isInteriorPoint
    rw [mem_singleton_iff.1 (mem_preimage.1 hp), map_zero, norm_zero]
    gcongr
    exact norm_nonneg _
  convert h.isOpen_biUnion_negGradientStableSet hσ hG T hT 0 using 1
  ext x
  simp only [mem_iUnion, exists_prop, norm_le_zero_iff, map_eq_zero_iff T hT]
  constructor
  · intro hx
    obtain ⟨-, p, hp, -⟩ := mem_negGradientStableSet.1 hx
    rw [← hzero] at hp hx
    have hp0 : μ p = 0 := mem_singleton_iff.1 (mem_preimage.1 hp.1)
    exact ⟨μ p, mem_image_of_mem μ hp.2, hp0, hp0 ▸ hx⟩
  · rintro ⟨ν, -, rfl, hx⟩
    rwa [← hzero]

end TauCeti.SmoothTwoForm.IsMomentMap
