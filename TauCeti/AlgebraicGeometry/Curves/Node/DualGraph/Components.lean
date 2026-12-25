/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# The degree of the branch points on the components of the normalization of a prestable curve

Let `X` be a prestable curve over a separably closed field `K` and `ν : X^ν ⟶ X` the blowup of its
singular subscheme `Σ`, the normalization of `X`. The irreducible components `X^ν_v` of `X^ν` are
the vertices `v` of the dual graph of `X` (`AlgebraicGeometry.Scheme.dualGraph`), and the points of
`X^ν` over the nodes, the branch points, are its half-edges
(`AlgebraicGeometry.Scheme.dualGraphHalfEdgeEquiv`).

The inverse image `J` of the ideal of `Σ` on `X^ν` is the ideal of an effective Cartier divisor,
the divisor of the branch points. It is étale over `K`, hence reduced, so its degree on `X^ν_v` is
the number of its points there, the valence of `v`
(`AlgebraicGeometry.Scheme.natCard_inter_preimage_compl_smoothLocus_eq_valence`). This file proves
the resulting formula `deg (J|_{X^ν_v}) = - val(v)`.

With `deg Ω_{X^ν_v} = 2 g(v) - 2` this is the reason why a line bundle on `X` whose pullback to
`X^ν` is `Ω_{X^ν}` twisted by the branch points has degree `2 g(v) - 2 + val(v)` on `X^ν_v`, the
log-canonical degree `TauCeti.DualGraph.logCanonicalDegree` without markings.

## Main results

* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_comap_singularLocus`: over a
  separably closed field, the ideal of the branch points has degree `- val(v)` on the component
  `v`.

## References

* [The Stacks Project, Section 53.19, Nodal curves, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46):
  the normalization of a nodal curve, with two points over each split node.
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*,
  Chapter X: the dual graph of a nodal curve, the number `l_v` of half-edges at a
  vertex and the degree `2 g_v - 2 + l_v` of the dualizing sheaf on a component.
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), §1: the restriction of the dualizing sheaf to a
  component is the canonical sheaf twisted by the points over the nodes; the resulting degree is
  used in the proof of Theorem 1.2, p. 77.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 10.3.1: the normalization
  and the dual graph of a semistable curve over an algebraically closed field.

The sources count branch points over the complex numbers or an algebraically closed field. Here the
degree is computed over a separably closed field, the generality in which the dual graph is defined.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] [IsSepClosed K]
  {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- **The degree of the ideal of the branch points.** Let `X` be a prestable curve over a
separably closed field `K`, `ν : X^ν ⟶ X` the blowup of its singular subscheme `Σ`, and `J` the
inverse image on `X^ν` of the ideal of `Σ`, an invertible ideal. On the component `v` of `X^ν`
the line bundle `J` has degree `- val(v)`, minus the valence of `v` in the dual graph: the divisor
of `J` is reduced, and its points on `v` are the half-edges at `v`. -/
theorem intersectionNumber_blowupComponent_comap_singularLocus
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    LineBundleClass.intersectionNumber K (X.blowupComponent v).ι
        (LineBundleClass.mk
          (X.singularLocus K).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) =
      -((X.dualGraph p).valence ((X.dualGraphVertexEquiv p).symm v) : ℤ) := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  let J := (X.singularLocus K).comap (X.singularLocus K).blowupToBase
  have hJ : J.IsEffectiveCartier := (X.singularLocus K).isEffectiveCartier_comap_blowupToBase
  have hJ' : (J.comap (X.blowupComponent v).ι).IsEffectiveCartier := hJ.comap _
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [LineBundleClass.intersectionNumber_mk_toInvertibleSheaf K _ hJ hJ' s,
    ← X.natCard_inter_preimage_compl_smoothLocus_eq_valence p v]
  have : IsFinite ((J.comap (X.blowupComponent v).ι).subschemeι ≫
      (X.blowupComponent v).toScheme ↘ Spec (.of K)) := hJ'.isFinite_subschemeι_comp
  -- The divisor of `J` on the component is an open subscheme of the scheme of branch points.
  have hpb := J.isPullback_comap_subschemeι (X.blowupComponent v).ι
  have : IsOpenImmersion (IdealSheafData.subschemeMap (J.comap (X.blowupComponent v).ι) J
      (X.blowupComponent v).ι (J.le_map_comap _)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : Etale ((J.comap (X.blowupComponent v).ι).subschemeι ≫
      (X.blowupComponent v).toScheme ↘ Spec (.of K)) := by
    have := X.etale_comap_blowupToBase_singularLocus_subschemeι_comp hnodal
    rw [blowupComponent_over, hpb.w_assoc]
    infer_instance
  -- So its degree is the number of its points, the points of `v` over the nodes.
  have hrange : Set.range ((J.comap (X.blowupComponent v).ι).subschemeι ≫
      (X.blowupComponent v).ι) = (v : Set (X.singularLocus K).blowup) ∩
        (X.singularLocus K).blowupToBase ⁻¹' ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ := by
    rw [IdealSheafData.range_subschemeι_comp]
    simp only [J, IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      X.support_singularLocus_eq_compl_smoothLocus]
    rw [Set.image_preimage_eq_inter_range, Opens.range_ι, coe_blowupComponent, Set.inter_comm]
  rw [← Scheme.Hom.natCard_source_eq_finrank_of_etale, neg_inj, Nat.cast_inj,
    ← Nat.card_range_of_injective ((J.comap (X.blowupComponent v).ι).subschemeι ≫
      (X.blowupComponent v).ι).isEmbedding.injective, hrange]

end AlgebraicGeometry.Scheme
