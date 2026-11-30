/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic

/-!
# Cohomology of a Hilbert complex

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

When the range of `d₀` is closed, the weak Hodge decomposition holds without closure,
`ker d₁ = range d₀ ⊕ harmonicSpace d₀ d₁` (`LinearPMap.range_sup_harmonicSpace_of_isClosed`). The
Hodge splitting by the Green operator of the Laplacian is
`LinearPMap.starProjection_harmonicSpace_add_adjointComp_add_adjointComp_greenOperator`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian`.

For the `L²` realization of an elliptic complex on a closed manifold, where the compactness
property comes from the elliptic estimate for the Laplacian and Rellich's theorem, these give the
finite dimensionality of its cohomology and its representation by harmonic sections.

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
      Submodule.Quotient.mk ⟨h, harmonicSpace_le_ker h.property⟩ := by
  rw [harmonicSpaceEquivCohomology, LinearEquiv.trans_apply,
    harmonicSpaceEquivReducedCohomology_apply, Submodule.quotEquivOfEq_mk]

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

end LinearPMap
