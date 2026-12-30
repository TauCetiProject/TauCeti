/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Cotangent
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.Blowup
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Degrees of ideals of points on the components of the normalization of a prestable curve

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

* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_ker_fromSpecResidueField` and
  `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_ker_fromSpecResidueField_eq_zero`:
  over any field, if the ideal of a point `x` is invertible, it has degree minus the residue degree
  of the point over `x` on the component through that point, and degree zero on a component whose
  image does not contain `x`. Such an `x` is closed and lies in the smooth locus.
* `AlgebraicGeometry.Scheme.neg_one_le_intersectionNumber_blowupComponent_ker_fromSpecResidueField`:
  over an algebraically closed field, an invertible ideal of a point has degree at least `-1` on
  every component.
* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_comap_singularLocus`: over a
  separably closed field, the ideal of the branch points has degree `- val(v)` on the component
  `v`.
* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_blowupExceptionalClass`: over a
  separably closed field, the divisor of the branch points has degree their number on the
  component `v`.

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

The Stacks Project counts the two points over a split node over an arbitrary field. The dual graph
and the degree formulas in the other sources are for curves over the complex numbers or an
algebraically closed field. Here the degree of the ideal of a point is computed over any field, and
the degree of the branch points over a separably closed field, where the dual graph is defined.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-! ### The ideal of a point on the components -/

/-- **The degree of the ideal of a point on its component.** Let `X` be a prestable curve over a
field `K` with normalization `ν : X^ν ⟶ X`, and let `q` be a point of a component `v` of `X^ν`
whose image `x = ν q` has invertible ideal `𝔪ₓ`. Then `𝔪ₓ` has degree `- [κ(q) : K]` on `v`: its
inverse image on `v` is the ideal of the reduced point `q`. -/
theorem intersectionNumber_blowupComponent_ker_fromSpecResidueField
    (v : irreducibleComponents (X.singularLocus K).blowup) (q : X.blowupComponent v)
    (hI : (X.fromSpecResidueField
      ((X.singularLocus K).blowupToBase ((X.blowupComponent v).ι q))).ker.IsEffectiveCartier) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk hI.toInvertibleSheaf) =
      -(((X.blowupComponent v).toScheme ↘ Spec (.of K)).residueDegree q : ℤ) := by
  have hdim := (X.isCurveOver_blowupComponent v).topologicalKrullDim_eq_one
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hx := isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField
    (X.topologicalKrullDim_le_one_of_atWorstNodal hnodal) hI
  have hxs := hnodal.mem_smoothLocus_of_isEffectiveCartier_ker hI
  have hq := X.isClosed_singleton_blowupComponent v q hx
  have hker : (X.fromSpecResidueField
        ((X.singularLocus K).blowupToBase ((X.blowupComponent v).ι q))).ker.comap
      ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) =
      ((X.blowupComponent v).toScheme.fromSpecResidueField q).ker := by
    rw [IdealSheafData.comap_comp, Scheme.Hom.comap_ker_fromSpecResidueField_of_mem_isoLocus _ hx
      (X.range_smoothLocus_ι_subset_isoLocus_blowupToBase (by rwa [Opens.range_ι]))]
    exact (X.blowupComponent v).ι.comap_ker_fromSpecResidueField_apply q
  have hI' := (X.blowupComponent v).toScheme
    |>.isEffectiveCartier_ker_fromSpecResidueField_of_topologicalKrullDim_eq_one hdim hq
  -- The ideal of the reduced point `q` of the curve `v` has degree minus its residue degree.
  have hdeg :=
    LineBundleClass.intersectionNumber_id_inv_mk_ker_fromSpecResidueField_eq_residueDegree K hq hI'
  rw [LineBundleClass.intersectionNumber_inv_of_isIntegral, LineBundleClass.intersectionNumber_def,
    LineBundleClass.pullback_id] at hdeg
  rw [← hdeg, neg_neg, LineBundleClass.intersectionNumber_def,
    hI.pullback_mk_toInvertibleSheaf (hker ▸ hI'),
    LineBundleClass.mk_toInvertibleSheaf_congr _ hI' hker]

/-- **The degree of the ideal of a point on the components missing it.** Let `x` be a point of a
prestable curve `X` over a field, with invertible ideal `𝔪ₓ`. On a component of the normalization
whose image in `X` does not contain `x`, the ideal `𝔪ₓ` has degree zero. -/
theorem intersectionNumber_blowupComponent_ker_fromSpecResidueField_eq_zero
    (v : irreducibleComponents (X.singularLocus K).blowup) {x : X}
    (hv : x ∉ Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase))
    (hI : (X.fromSpecResidueField x).ker.IsEffectiveCartier) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk hI.toInvertibleSheaf) = 0 :=
  LineBundleClass.intersectionNumber_mk_toInvertibleSheaf_eq_zero_of_comap_eq_top K _ hI
    ((Scheme.Hom.comap_ker_fromSpecResidueField_eq_top_iff _
      (isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField
        (X.topologicalKrullDim_le_one_of_atWorstNodal (K := K)
          PrestableFamily.atWorstNodalOfRelativeDimensionOne) hI)).mpr hv)

/-- On a prestable curve over an algebraically closed field, an invertible ideal of a point `x` has
degree at least `-1` on every component of the normalization: `-1` on the component through the
point over `x`, and `0` on the others. -/
theorem neg_one_le_intersectionNumber_blowupComponent_ker_fromSpecResidueField [IsAlgClosed K]
    (v : irreducibleComponents (X.singularLocus K).blowup) {x : X}
    (hI : (X.fromSpecResidueField x).ker.IsEffectiveCartier) :
    -1 ≤ LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk hI.toInvertibleSheaf) := by
  by_cases hv : x ∈ Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)
  · obtain ⟨q, rfl⟩ := hv
    have hq := X.isClosed_singleton_blowupComponent v q
      (isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField
        (X.topologicalKrullDim_le_one_of_atWorstNodal (K := K)
          PrestableFamily.atWorstNodalOfRelativeDimensionOne) hI)
    have h := X.intersectionNumber_blowupComponent_ker_fromSpecResidueField v q hI
    -- Over an algebraically closed field the closed point `q` is rational.
    rw [((X.blowupComponent v).toScheme ↘ Spec (.of K)).residueDegree_eq_one_of_isClosed hq,
      Nat.cast_one] at h
    exact h.ge
  · rw [X.intersectionNumber_blowupComponent_ker_fromSpecResidueField_eq_zero v hv hI]
    exact neg_nonpos.mpr zero_le_one

/-! ### The degree of the ideal of the branch points -/

variable [IsSepClosed K] {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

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
  have himage : (X.blowupComponent v).ι '' ((X.blowupComponent v).ι ⁻¹' (J.support : Set _)) =
      (v : Set (X.singularLocus K).blowup) ∩
        (X.singularLocus K).blowupToBase ⁻¹' ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ := by
    simp [J, Set.image_preimage_eq_inter_range, Set.inter_comm,
      X.support_singularLocus_eq_compl_smoothLocus]
  rw [LineBundleClass.intersectionNumber_mk_toInvertibleSheaf_eq_neg_natCard_of_etale K _ hJ hJ',
    ← X.natCard_inter_preimage_compl_smoothLocus_eq_valence p v, ← himage,
    Nat.card_image_of_injective (X.blowupComponent v).ι.isEmbedding.injective]

/-- **The degree of the divisor of the points over the nodes.** For a prestable curve `X` over a
separably closed field with normalization `ν : X^ν ⟶ X` and exceptional divisor `D`, the divisor
of the points of `X^ν` over the nodes of `X`, the line bundle `𝒪(D)` has degree on a component
`v` of `X^ν` the number of points of `v` over the nodes. -/
@[simp]
theorem intersectionNumber_blowupComponent_blowupExceptionalClass
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    LineBundleClass.intersectionNumber K (X.blowupComponent v).ι
        (X.singularLocus K).blowupExceptionalClass =
      Nat.card ↥((v : Set (X.singularLocus K).blowup) ∩
        (X.singularLocus K).blowupToBase ⁻¹' ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
  rw [IdealSheafData.blowupExceptionalClass_def,
    LineBundleClass.intersectionNumber_inv_of_isIntegral,
    X.intersectionNumber_blowupComponent_comap_singularLocus (fun i : PEmpty.{1} ↦ i.elim) v,
    neg_neg, X.natCard_inter_preimage_compl_smoothLocus_eq_valence]

end AlgebraicGeometry.Scheme
