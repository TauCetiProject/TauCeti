/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian

/-!
# Cohomology of a Hilbert complex and the Green operator of its Laplacian

Let `d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G` be one segment of a Hilbert complex: densely defined
partial linear maps between Hilbert spaces, with `d₁` closed and `range d₀ ≤ ker d₁`. Its
**cohomology** at `F` is the quotient `ker d₁ ⧸ range d₀`, and its **reduced cohomology** is
`ker d₁ ⧸ closure (range d₀)`. Both are written here as quotients of the subspace `ker d₁` by the
pullback of `range d₀`, respectively of its closure, along the inclusion `ker d₁ → F`.

This file shows that each class has exactly one representative in the harmonic space
`LinearPMap.harmonicSpace d₀ d₁ = ker d₁ ⊓ ker d₀†`, the orthogonal projection onto the harmonic
space of any representative:

* `LinearPMap.harmonicSpaceEquivReducedCohomology`: the class map from the harmonic space to the
  reduced cohomology is a linear equivalence, whose inverse sends the class of `k ∈ ker d₁` to the
  orthogonal projection of `k` onto the harmonic space
  (`LinearPMap.coe_harmonicSpaceEquivReducedCohomology_symm_mk`). This is the weak Hodge
  decomposition `ker d₁ = closure (range d₀) ⊕ harmonicSpace d₀ d₁`
  (`LinearPMap.topologicalClosure_range_sup_harmonicSpace`) read on the quotient.
* `LinearPMap.harmonicSpaceEquivCohomology`: when `range d₀` is closed, the reduced cohomology is
  the cohomology, so the harmonic space represents the cohomology itself.
* `LinearPMap.CompactProperty.finiteDimensional_cohomology`: under the compactness property
  `LinearPMap.CompactProperty` at `ε = id`, with `d₀` closed, the cohomology is finite
  dimensional, since the range of `d₀` is then closed and the harmonic space finite dimensional.

When the ranges of `d₀` and `d₁` are closed, the Hodge decomposition holds without closures:
`ker d₁ = range d₀ ⊕ harmonicSpace d₀ d₁` and `F = range d₀ ⊕ harmonicSpace d₀ d₁ ⊕ range d₁†`
(`LinearPMap.range_sup_harmonicSpace_of_isClosed` and
`LinearPMap.range_sup_harmonicSpace_sup_range_adjoint_of_isClosed`). The range of `d₁†` is closed
along with that of `d₁` by the closed range theorem `LinearPMap.isClosed_range_adjoint_iff`.

Over `ℂ`, when the Laplacian `Δ = d₀ d₀† + d₁† d₁` (`LinearPMap.hodgeLaplacian`, with `d₀ d₀†`
written `d₀†† d₀†`) has compact resolvent, as it does under the compactness property
(`LinearPMap.CompactProperty.hasCompactResolvent_hodgeLaplacian`), its Green operator `G`
(`LinearPMap.greenOperator`) **gives the Hodge splitting**. For every `f ∈ F`,

`f = Π f + d₀ d₀† G f + d₁† d₁ G f`,

with `Π` the orthogonal projection onto the harmonic space
(`LinearPMap.starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator`). The
second and third summands are the orthogonal projections of `f` onto the closures of the ranges of
`d₀` and of `d₁†`
(`LinearPMap.starProjection_topologicalClosure_range_eq_adjointComp_greenOperator` and
`LinearPMap.starProjection_topologicalClosure_range_adjoint_eq_adjointComp_greenOperator`).

For the `L²` realization of an elliptic complex on a closed manifold, where the compactness
property comes from the elliptic estimate for the Laplacian and Rellich's theorem, these give the
finite dimensionality of its cohomology, its representation by harmonic sections, and the Hodge
decomposition by the Green operator.

## References

* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §2.
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §3.1.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes and the Green operator).
-/

public section

noncomputable section

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-! ### Harmonic representatives of cohomology classes -/

section Cohomology

variable {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- Sending a harmonic vector to its class in `ker d₁ ⧸ closure (range d₀)` is bijective. -/
private theorem bijective_mkQ_comp_inclusion_harmonicSpace (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    Function.Bijective
      (((LinearMap.range d₀.toFun).topologicalClosure.comap d₁.ker.subtype).mkQ ∘ₗ
        Submodule.inclusion (harmonicSpace_le_ker (d₀ := d₀))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun h hh ↦ ?_, fun c ↦ ?_⟩
  · -- A harmonic vector in the closure of `range d₀` is orthogonal to itself.
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
    exact Subtype.ext <| Submodule.disjoint_def.1
      (isOrtho_topologicalClosure_range_harmonicSpace hd₀).disjoint _ hh h.property
  · -- Split a representative `k = a + b` of `c` with `a ∈ closure (range d₀)` and `b` harmonic.
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      ((topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex).ge k.property)
    refine ⟨⟨b, hb⟩, (Submodule.Quotient.eq _).2 ?_⟩
    simpa [← hab] using neg_mem ha

/-- **Harmonic representatives of reduced cohomology.** For `d₀` densely defined, `d₁` closed and
`range d₀ ≤ ker d₁`, sending a harmonic vector to its class is a linear equivalence from the
harmonic space `ker d₁ ⊓ ker d₀†` onto the reduced cohomology `ker d₁ ⧸ closure (range d₀)`. -/
def harmonicSpaceEquivReducedCohomology (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    harmonicSpace d₀ d₁ ≃ₗ[𝕜]
      d₁.ker ⧸ (LinearMap.range d₀.toFun).topologicalClosure.comap d₁.ker.subtype :=
  .ofBijective _ (bijective_mkQ_comp_inclusion_harmonicSpace hd₀ hc₁ hcomplex)

@[simp]
theorem harmonicSpaceEquivReducedCohomology_apply (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (h : harmonicSpace d₀ d₁) :
    harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex h =
      Submodule.Quotient.mk ⟨h, harmonicSpace_le_ker h.property⟩ :=
  (rfl)

/-- **The harmonic representative of a reduced cohomology class** is the orthogonal projection onto
the harmonic space of any of its representatives. -/
@[simp]
theorem coe_harmonicSpaceEquivReducedCohomology_symm_mk (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    [(harmonicSpace d₀ d₁).HasOrthogonalProjection] (k : d₁.ker) :
    ((harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).symm (Submodule.Quotient.mk k) : F) =
      (harmonicSpace d₀ d₁).starProjection k := by
  -- Split `k = a + b` with `a ∈ closure (range d₀)`, orthogonal to the harmonic space, and `b`
  -- harmonic: both sides are `b`.
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    ((topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex).ge k.property)
  have ha' : a ∈ (harmonicSpace d₀ d₁)ᗮ :=
    Submodule.isOrtho_iff_le.1 (isOrtho_topologicalClosure_range_harmonicSpace hd₀) ha
  rw [Submodule.eq_starProjection_of_mem_orthogonal' hb ha' (by rw [← hab, add_comm])]
  have hsymm : (harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).symm
      (Submodule.Quotient.mk k) = ⟨b, hb⟩ := by
    rw [LinearEquiv.symm_apply_eq, harmonicSpaceEquivReducedCohomology_apply,
      Submodule.Quotient.eq]
    simpa [← hab] using ha
  rw [hsymm]

/-- **Harmonic representatives of cohomology.** For `d₀` densely defined with closed range, `d₁`
closed and `range d₀ ≤ ker d₁`, sending a harmonic vector to its class is a linear equivalence from
the harmonic space `ker d₁ ⊓ ker d₀†` onto the cohomology `ker d₁ ⧸ range d₀`. -/
def harmonicSpaceEquivCohomology (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F)) :
    harmonicSpace d₀ d₁ ≃ₗ[𝕜] d₁.ker ⧸ (LinearMap.range d₀.toFun).comap d₁.ker.subtype :=
  (harmonicSpaceEquivReducedCohomology hd₀ hc₁ hcomplex).trans
    (Submodule.quotEquivOfEq _ _ (by rw [hR.submodule_topologicalClosure_eq]))

@[simp]
theorem harmonicSpaceEquivCohomology_apply (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F)) (h : harmonicSpace d₀ d₁) :
    harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex hR h =
      Submodule.Quotient.mk ⟨h, harmonicSpace_le_ker h.property⟩ :=
  (rfl)

/-- **The harmonic representative of a cohomology class** is the orthogonal projection onto the
harmonic space of any of its representatives. -/
@[simp]
theorem coe_harmonicSpaceEquivCohomology_symm_mk (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F))
    [(harmonicSpace d₀ d₁).HasOrthogonalProjection] (k : d₁.ker) :
    ((harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex hR).symm (Submodule.Quotient.mk k) : F) =
      (harmonicSpace d₀ d₁).starProjection k :=
  coe_harmonicSpaceEquivReducedCohomology_symm_mk hd₀ hc₁ hcomplex k

/-- **The cohomology is finite dimensional.** If `d₀` and `d₁` have the compactness property at
`ε = id`, with `d₀` closed and densely defined, `d₁` closed and `range d₀ ≤ ker d₁`, the
cohomology `ker d₁ ⧸ range d₀` is finite dimensional. -/
theorem CompactProperty.finiteDimensional_cohomology
    (h : CompactProperty d₀ d₁ (ContinuousLinearMap.id 𝕜 F)) (hc₀ : d₀.IsClosed)
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed)
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    FiniteDimensional 𝕜 (d₁.ker ⧸ (LinearMap.range d₀.toFun).comap d₁.ker.subtype) :=
  have := h.finiteDimensional_harmonicSpace hd₀ hc₁
  (harmonicSpaceEquivCohomology hd₀ hc₁ hcomplex
    (h.isClosed_range_left hc₀ hd₀ hc₁ hcomplex)).finiteDimensional

end Cohomology

/-! ### The Hodge decomposition for closed ranges -/

section ClosedRange

variable {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- **The Hodge decomposition of the closed vectors, for closed range.** In a complex
`range d₀ ≤ ker d₁`, with `d₀` densely defined with closed range and `d₁` closed, the kernel of
`d₁` is the sum of the range of `d₀` and the harmonic space. -/
theorem range_sup_harmonicSpace_of_isClosed (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range d₀.toFun : Set F)) :
    LinearMap.range d₀.toFun ⊔ harmonicSpace d₀ d₁ = d₁.ker := by
  have := topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex
  rwa [hR.submodule_topologicalClosure_eq] at this

/-- **The Hodge decomposition, for closed ranges.** In a complex `range d₀ ≤ ker d₁`, with `d₀`
densely defined and `d₁` closed and densely defined, both with closed range, `F` is the sum of the
range of `d₀`, the harmonic space and the range of `d₁†`. The three summands are pairwise
orthogonal. -/
theorem range_sup_harmonicSpace_sup_range_adjoint_of_isClosed [CompleteSpace G]
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR₀ : _root_.IsClosed (LinearMap.range d₀.toFun : Set F))
    (hR₁ : _root_.IsClosed (LinearMap.range d₁.toFun : Set G)) :
    LinearMap.range d₀.toFun ⊔ harmonicSpace d₀ d₁ ⊔ LinearMap.range d₁†.toFun = ⊤ := by
  have := topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint hd₀ hc₁
    hd₁ hcomplex
  rwa [hR₀.submodule_topologicalClosure_eq,
    ((isClosed_range_adjoint_iff hc₁ hd₁).2 hR₁).submodule_topologicalClosure_eq] at this

end ClosedRange

/-! ### The Hodge splitting by the Green operator of the Laplacian -/

section Green

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {d₀ : E →ₗ.[ℂ] F} {d₁ : F →ₗ.[ℂ] G}

/-- **The Hodge splitting by the Green operator.** If the Laplacian `Δ = d₀ d₀† + d₁† d₁` of a pair
with `d₀` closable and `d₁` densely defined is self-adjoint with compact resolvent, its Green
operator `G` splits every `f ∈ F` as `f = Π f + d₀†† d₀† G f + d₁† d₁ G f`, where `Π` is the
orthogonal projection onto the harmonic space. -/
theorem starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator
    (hc₀ : d₀.IsClosable) (hd₁ : Dense (d₁.domain : Set F))
    (hA : IsSelfAdjoint (hodgeLaplacian d₀ d₁)) (hres : (hodgeLaplacian d₀ d₁).HasCompactResolvent)
    [(harmonicSpace d₀ d₁).HasOrthogonalProjection] (f : F) :
    (harmonicSpace d₀ d₁).starProjection f +
        d₀†.adjointComp ⟨greenOperator _ hA hres f,
          hodgeLaplacian_domain_le_adjointComp_adjoint_domain
            (greenOperator_mem_domain hA hres f)⟩ +
        d₁.adjointComp ⟨greenOperator _ hA hres f,
          hodgeLaplacian_domain_le_adjointComp_domain (greenOperator_mem_domain hA hres f)⟩ =
      f := by
  have := hres.hasOrthogonalProjection_ker
  have hker := ker_hodgeLaplacian hc₀ hd₁
  -- The two projections onto `ker Δ = harmonicSpace d₀ d₁` agree.
  have hproj :
      (hodgeLaplacian d₀ d₁).ker.starProjection f = (harmonicSpace d₀ d₁).starProjection f :=
    Submodule.eq_starProjection_of_mem_orthogonal
      (by rw [hker]; exact Submodule.starProjection_apply_mem _ f)
      (by rw [hker]; exact Submodule.sub_starProjection_mem_orthogonal f)
  have hG := apply_greenOperator hA hres f
  rw [hodgeLaplacian_apply, hproj] at hG
  rw [add_assoc, hG, add_sub_cancel]

/-- **The exact component of the Hodge splitting.** In a complex `range d₀ ≤ ker d₁`, with `d₀`
densely defined and closable and `d₁` densely defined, if the Laplacian `Δ` is self-adjoint with
compact resolvent, the orthogonal projection of `f` onto the closure of the range of `d₀` is
`d₀†† d₀† G f`, for the Green operator `G` of `Δ`. -/
theorem starProjection_topologicalClosure_range_eq_adjointComp_greenOperator
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hA : IsSelfAdjoint (hodgeLaplacian d₀ d₁)) (hres : (hodgeLaplacian d₀ d₁).HasCompactResolvent)
    [(LinearMap.range d₀.toFun).topologicalClosure.HasOrthogonalProjection] (f : F) :
    (LinearMap.range d₀.toFun).topologicalClosure.starProjection f =
      d₀†.adjointComp ⟨greenOperator _ hA hres f,
        hodgeLaplacian_domain_le_adjointComp_adjoint_domain
          (greenOperator_mem_domain hA hres f)⟩ := by
  have : (harmonicSpace d₀ d₁).HasOrthogonalProjection :=
    ker_hodgeLaplacian hc₀ hd₁ ▸ hres.hasOrthogonalProjection_ker
  have hsplit :=
    starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator hc₀ hd₁ hA hres f
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · -- `d₀†† d₀† G f` lies in the range of `d₀††`, orthogonal to `ker d₀†`.
    rw [topologicalClosure_range_eq_orthogonal_ker_adjoint hd₀, adjointComp_apply]
    exact (adjoint_isFormalAdjoint (dense_adjoint_domain hc₀)).apply_mem_orthogonal_ker _
  -- The other two summands of the Hodge splitting are orthogonal to `closure (range d₀)`.
  rw [← eq_sub_of_add_eq ((add_right_comm _ _ _).trans hsplit)]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.isOrtho_iff_le.1 (isOrtho_topologicalClosure_range_harmonicSpace hd₀).symm
      (Submodule.starProjection_apply_mem _ f)
  · refine Submodule.isOrtho_iff_le.1
      (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex).symm
      (Submodule.le_topologicalClosure _ ?_)
    rw [adjointComp_apply]
    exact LinearMap.mem_range_self _ _

/-- **The coexact component of the Hodge splitting.** In a complex `range d₀ ≤ ker d₁`, with `d₀`
densely defined and closable and `d₁` densely defined, if the Laplacian `Δ` is self-adjoint with
compact resolvent, the orthogonal projection of `f` onto the closure of the range of `d₁†` is
`d₁† d₁ G f`, for the Green operator `G` of `Δ`. -/
theorem starProjection_topologicalClosure_range_adjoint_eq_adjointComp_greenOperator
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hA : IsSelfAdjoint (hodgeLaplacian d₀ d₁)) (hres : (hodgeLaplacian d₀ d₁).HasCompactResolvent)
    [(LinearMap.range d₁†.toFun).topologicalClosure.HasOrthogonalProjection] (f : F) :
    (LinearMap.range d₁†.toFun).topologicalClosure.starProjection f =
      d₁.adjointComp ⟨greenOperator _ hA hres f,
        hodgeLaplacian_domain_le_adjointComp_domain (greenOperator_mem_domain hA hres f)⟩ := by
  have : (harmonicSpace d₀ d₁).HasOrthogonalProjection :=
    ker_hodgeLaplacian hc₀ hd₁ ▸ hres.hasOrthogonalProjection_ker
  have hsplit :=
    starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator hc₀ hd₁ hA hres f
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · -- `d₁† d₁ G f` lies in the range of `d₁†`.
    refine Submodule.le_topologicalClosure _ ?_
    rw [adjointComp_apply]
    exact LinearMap.mem_range_self _ _
  -- The other two summands of the Hodge splitting are orthogonal to `closure (range d₁†)`.
  rw [← eq_sub_of_add_eq hsplit]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.isOrtho_iff_le.1 (isOrtho_harmonicSpace_topologicalClosure_range_adjoint hd₁)
      (Submodule.starProjection_apply_mem _ f)
  · -- `d₀†† d₀† G f` lies in the closure of the range of `d₀`, as in the exact component.
    refine Submodule.isOrtho_iff_le.1
      (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex) ?_
    rw [topologicalClosure_range_eq_orthogonal_ker_adjoint hd₀, adjointComp_apply]
    exact (adjoint_isFormalAdjoint (dense_adjoint_domain hc₀)).apply_mem_orthogonal_ker _

end Green

end LinearPMap
