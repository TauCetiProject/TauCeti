/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners.Support
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Collar
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological

/-!
# The twisted fundamental class of a manifold with boundary

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a real normed space
`E` of finite dimension `d`, such as a manifold with boundary modelled on the half-space `𝓡∂ d`,
orientable or not, and let `or_M` be its orientation local system
(`ModelWithCorners.orientationLocalSystem`). The interior `M° = I.interior M` is a manifold without
boundary, whose orientation local system `or_{M°}` carries the canonical twisted fundamental
classes `[M°]_K ∈ H_d(M°, M° ∖ K; or_{M°})` along compact sets
(`TauCeti.twistedFundamentalClassOn`), defined without choosing an orientation. For a compact
subset `K` of the interior, the support isomorphism
`H_d(M°, M° ∖ K; or_{M°}) ≅ H_d(M, M ∖ K; or_M)`
(`ModelWithCorners.orientationLocalSystemSupportIso`) carries `[M°]_K` to the **twisted
fundamental class of `M` along `K`** (`ModelWithCorners.twistedFundamentalClassOn`). These classes
are compatible with shrinking `K`, and a class of `H_d(M, M ∖ K; or_M)` is the twisted fundamental
class along `K` exactly when it restricts to the twisted fundamental class of each point of `K`
(`ModelWithCorners.eq_twistedFundamentalClassOn`). Over the interior the classes of the points form
a locally represented section of the local homology of `M` with coefficients in `or_M`
(`ModelWithCorners.isLocallyRepresentedSection_twistedFundamentalClassOn`).

For a compact Hausdorff manifold `M` modelled on the half-space `𝓡∂ (n + 1)`, the boundary is
collared (`TauCeti.isCollared_subtypeVal_boundary_of_compactSpace`), and this section glues to
exactly one class
(`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_interior_eq`), the
**twisted fundamental class of `M` relative to its boundary**

`[M, ∂M] ∈ H_{n+1}(M, ∂M; or_M)`

(`TauCeti.twistedFundamentalClassRel`). It is written as the local homology
`H_{n+1}(M, M ∖ M°; or_M)` along the interior, since `M ∖ M° = ∂M`
(`ModelWithCorners.compl_interior`). Its image in `H_{n+1}(M, M ∖ K; or_M)` is the twisted
fundamental class along `K` for every compact subset `K` of the interior
(`TauCeti.twistedHomologyComplRestriction_twistedFundamentalClassRel`), and these interior local
images characterize it (`TauCeti.eq_twistedFundamentalClassRel`). It exists whether or not `M` is
orientable.

## Main definitions

* `ModelWithCorners.twistedFundamentalClassOn`: the twisted fundamental class of `M` along a compact
  subset of its interior.
* `TauCeti.twistedFundamentalClassRel`: the twisted fundamental class `[M, ∂M]` of a compact
  manifold with boundary.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (Lemma 3.27, the discussion of manifolds with
  boundary and the proof of Theorem 3.43) and Section 3.H (local coefficients; the twisted
  fundamental class of a nonorientable manifold).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology TauCeti
open scoped Manifold

namespace ModelWithCorners

open LocalCoefficientSystem

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] {d : ℕ}

/-- **The twisted fundamental class along a compact subset of the interior.** For a compact subset
`K` of the interior `M°` of `M`, the class of `H_d(M, M ∖ K; or_M)`, with coefficients in the
orientation local system of `M`, carried by the support isomorphism
`H_d(M°, M° ∖ K; or_{M°}) ≅ H_d(M, M ∖ K; or_M)` from the twisted fundamental class of the interior
along `K`. It is characterized by its restrictions to the points of `K`
(`ModelWithCorners.eq_twistedFundamentalClassOn`). -/
def twistedFundamentalClassOn (hd : finrank ℝ E = d) {K : Set M} (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) : (I.orientationLocalSystem M d).twistedLocalHomology K d :=
  (I.orientationLocalSystemSupportIso M d (by rwa [hK.isClosed.closure_eq]) d).hom
    (TauCeti.twistedFundamentalClassOn hd
      (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])))

/-- The twisted fundamental class of `M` along a compact subset `K` of the interior is the image of
the twisted fundamental class of the interior along `K` under the support isomorphism. -/
theorem twistedFundamentalClassOn_def (hd : finrank ℝ E = d) {K : Set M} (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) :
    I.twistedFundamentalClassOn M hd hK hKI =
      (I.orientationLocalSystemSupportIso M d (by rwa [hK.isClosed.closure_eq]) d).hom
        (TauCeti.twistedFundamentalClassOn hd
          (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))) :=
  (rfl)

/-- The twisted fundamental classes along compact subsets of the interior are compatible with
restriction: for compact `K' ⊆ K`, the class along `K` restricts to the class along `K'`. -/
@[simp]
theorem twistedHomologyComplRestriction_twistedFundamentalClassOn_of_subset
    (hd : finrank ℝ E = d) {K K' : Set M} (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (hK' : IsCompact K') (h : K' ⊆ K) :
    (I.orientationLocalSystem M d).twistedHomologyComplRestriction h d
        (I.twistedFundamentalClassOn M hd hK hKI) =
      I.twistedFundamentalClassOn M hd hK' (h.trans hKI) := by
  have hKc : closure K ⊆ I.interior M := by rwa [hK.isClosed.closure_eq]
  have := ConcreteCategory.congr_hom
    (I.twistedHomologyComplRestriction_comp_orientationLocalSystemSupportIso_hom M d hKc h d)
    (TauCeti.twistedFundamentalClassOn hd
      (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TauCeti.twistedHomologyComplRestriction_twistedFundamentalClassOn_of_subset] at this
  exact this.symm

/-- **Uniqueness of the twisted fundamental class along `K`**: a class of `H_d(M, M ∖ K; or_M)`,
for a compact subset `K` of the interior, which restricts to the twisted fundamental class of
every point of `K` is the twisted fundamental class along `K`. -/
theorem eq_twistedFundamentalClassOn (hd : finrank ℝ E = d) {K : Set M} (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) {γ : (I.orientationLocalSystem M d).twistedLocalHomology K d}
    (hγ : ∀ x (hx : x ∈ K),
      (I.orientationLocalSystem M d).twistedHomologyComplRestriction (singleton_subset_iff.2 hx) d
        γ =
          I.twistedFundamentalClassOn M hd isCompact_singleton (singleton_subset_iff.2 (hKI hx))) :
    γ = I.twistedFundamentalClassOn M hd hK hKI :=
  twistedLocalHomology_ext_of_subset_interior I _ hd hK hKI fun x hx ↦ by
    rw [hγ x hx, twistedHomologyComplRestriction_twistedFundamentalClassOn_of_subset]

/-- **The twisted fundamental classes of the interior points form a locally represented section**
of the local homology of `M` with coefficients in `or_M` over the interior: near each interior
point they are the local images of the twisted fundamental class along a compact neighbourhood. -/
theorem isLocallyRepresentedSection_twistedFundamentalClassOn (hd : finrank ℝ E = d) :
    (I.orientationLocalSystem M d).IsLocallyRepresentedSection d (I.interior M) fun x ↦
      I.twistedFundamentalClassOn M hd isCompact_singleton (singleton_subset_iff.2 x.property) := by
  refine (isLocallyRepresentedSection_def _).2 fun x ↦ ?_
  -- A compact neighbourhood of `x` in the interior, a manifold without boundary.
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  obtain ⟨C, hC, -, hCc⟩ := local_compact_nhds (x := x) Filter.univ_mem
  have hCI : Subtype.val '' C ⊆ I.interior M :=
    (image_subset_range _ _).trans Subtype.range_coe.subset
  exact ⟨Subtype.val '' C,
    (I.isOpen_interior_of_finiteDimensional M).isOpenMap_subtypeVal.image_mem_nhds hC, hCI,
    I.twistedFundamentalClassOn M hd (hCc.image continuous_subtypeVal) hCI, fun y hy ↦
      twistedHomologyComplRestriction_twistedFundamentalClassOn_of_subset I M hd _ hCI
        isCompact_singleton _⟩

end ModelWithCorners

namespace TauCeti

open LocalCoefficientSystem

variable {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [T2Space M] [CompactSpace M]

private theorem existsUnique_twistedFundamentalClassRel :
    ∃! γ : ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedLocalHomology
        ((𝓡∂ (n + 1)).interior M) (n + 1),
      ∀ x : (𝓡∂ (n + 1)).interior M,
        ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedHomologyComplRestriction
            (singleton_subset_iff.2 x.property) (n + 1) γ =
          (𝓡∂ (n + 1)).twistedFundamentalClassOn M finrank_euclideanSpace_fin isCompact_singleton
            (singleton_subset_iff.2 x.property) :=
  existsUnique_twistedHomologyComplRestriction_interior_eq (𝓡∂ (n + 1)) _
    finrank_euclideanSpace_fin isCollared_subtypeVal_boundary_of_compactSpace
    ((𝓡∂ (n + 1)).isLocallyRepresentedSection_twistedFundamentalClassOn M
      finrank_euclideanSpace_fin)

/-- **The twisted fundamental class of a compact manifold relative to its boundary.** For a compact
Hausdorff manifold `M` modelled on the half-space `𝓡∂ (n + 1)`, orientable or not, the unique class
`[M, ∂M]` of `H_{n+1}(M, ∂M; or_M)`, with coefficients in the orientation local system of `M`,
whose restriction to `H_{n+1}(M, M ∖ {x}; or_M)` is the twisted fundamental class of `x` at every
interior point `x`. It is written as the local homology `H_{n+1}(M, M ∖ M°; or_M)` along the
interior `M°`, since `M ∖ M° = ∂M` (`ModelWithCorners.compl_interior`). -/
def twistedFundamentalClassRel :
    ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedLocalHomology
      ((𝓡∂ (n + 1)).interior M) (n + 1) :=
  (existsUnique_twistedFundamentalClassRel M).exists.choose

/-- **The twisted fundamental class relative to the boundary restricts to the twisted fundamental
classes along compact subsets of the interior**: for a compact subset `K` of the interior, the
image of `[M, ∂M]` in `H_{n+1}(M, M ∖ K; or_M)` is the twisted fundamental class along `K`. -/
@[simp]
theorem twistedHomologyComplRestriction_twistedFundamentalClassRel {K : Set M}
    (hK : IsCompact K) (hKI : K ⊆ (𝓡∂ (n + 1)).interior M) :
    ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedHomologyComplRestriction hKI (n + 1)
        (twistedFundamentalClassRel M) =
      (𝓡∂ (n + 1)).twistedFundamentalClassOn M finrank_euclideanSpace_fin hK hKI := by
  refine (𝓡∂ (n + 1)).eq_twistedFundamentalClassOn M finrank_euclideanSpace_fin hK hKI
    fun x hx ↦ ?_
  rw [twistedHomologyComplRestriction_comp_apply]
  exact (existsUnique_twistedFundamentalClassRel M).exists.choose_spec ⟨x, hKI hx⟩

/-- **Uniqueness of the twisted fundamental class relative to the boundary**: a class of
`H_{n+1}(M, ∂M; or_M)` which restricts to the twisted fundamental class of every interior point is
`[M, ∂M]`. -/
theorem eq_twistedFundamentalClassRel
    {γ : ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedLocalHomology
      ((𝓡∂ (n + 1)).interior M) (n + 1)}
    (hγ : ∀ x : (𝓡∂ (n + 1)).interior M,
      ((𝓡∂ (n + 1)).orientationLocalSystem M (n + 1)).twistedHomologyComplRestriction
          (singleton_subset_iff.2 x.property) (n + 1) γ =
        (𝓡∂ (n + 1)).twistedFundamentalClassOn M finrank_euclideanSpace_fin isCompact_singleton
          (singleton_subset_iff.2 x.property)) :
    γ = twistedFundamentalClassRel M :=
  (existsUnique_twistedFundamentalClassRel M).unique hγ fun x ↦ by
    rw [twistedHomologyComplRestriction_twistedFundamentalClassRel]

end TauCeti
