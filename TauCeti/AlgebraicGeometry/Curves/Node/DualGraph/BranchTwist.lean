/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Components
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.PeakedSection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.AlgebraicGeometry.Morphisms.Etale.SeparablyClosedPoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.Data.Fin.Rev

/-!
# The twist of a line bundle by the branch points on a component of a prestable curve

Let `X` be a prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, the blowup of its
singular subscheme, and let `J` be the ideal of the points of `X^ν` over the nodes. For a line
bundle `L` on `X` and a component `v` of `X^ν` the *branch twist* of `L` at `v` is the restriction
of `ν^* L ⊗ J` to `v`, that is `ν^* L (-D)` on `v` for the sum `D` of the points of `v` over the
nodes. If the branch twists of `L` at all components have no `Hⁱ`, neither has `ν^* L ⊗ J`.

Over a separably closed field, let `g(v)` be the genus of `v` and `val(v)` the number of its
points over the nodes, and `deg_v L` the degree of `ν^* L` on `v`. The branch twist has degree
`deg_v L - val(v)`, so its `H¹` vanishes if `deg_v L > 2 g(v) - 2 + val(v)`. In the case of equality
it may be the canonical bundle of `v`, and `H¹` vanishes if `L` has a section that is nonzero at one
node `e` on `v`, only one branch of which lies on `v`, and zero at all other nodes on `v`.

## Main definition

* `AlgebraicGeometry.Scheme.branchTwist`: the branch twist.

## Main results

* `AlgebraicGeometry.Scheme.eulerDegree_branchTwist`: its degree is `deg_v L - val(v)`.
* `AlgebraicGeometry.Scheme.mk_branchTwist_eq_of_disjoint_range`: twisting `L` by an invertible
  ideal whose support does not meet the image of `v` does not change it, and
  `AlgebraicGeometry.Scheme.mk_branchTwist_eq_of_notMem_range`: the case of the ideal of a point.
* `AlgebraicGeometry.Scheme.subsingleton_cohomology_pullback_tensor_of_branchTwist`: if the
  branch twists at all components have no `Hⁱ`, neither has `ν^* L ⊗ J`.
* `AlgebraicGeometry.Scheme.subsingleton_cohomology_one_branchTwist_of_lt` and
  `AlgebraicGeometry.Scheme.subsingleton_cohomology_one_branchTwist_of_mem_nonvanishingLocus`: the
  vanishing above the degree `2 g(v) - 2 + val(v)`, and in this degree with such a section.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), Theorem 1.2, pp. 77–78: the cohomology of line bundles on a stable
  curve computed on the components of the normalization.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- Let `X` be a prestable curve over a field with normalization `ν : X^ν ⟶ X`, and `J` the ideal of
the points of `X^ν` over the nodes. The branch twist of a line bundle `L` on `X` at a component `v`
of `X^ν` is the restriction of `ν^* L ⊗ J` to `v`. -/
def branchTwist (L : InvertibleSheaf X) (v : irreducibleComponents (X.singularLocus K).blowup) :
    InvertibleSheaf (X.blowupComponent v).toScheme :=
  (InvertibleSheaf.pullback (X.blowupComponent v).ι).obj
    (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).tensorProduct
      (X.singularLocus K).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)

/-- The defining formula of the branch twist: the restriction to `v` of `ν^* L ⊗ J`. -/
theorem branchTwist_def (L : InvertibleSheaf X)
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    X.branchTwist L v = (InvertibleSheaf.pullback (X.blowupComponent v).ι).obj
      (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).tensorProduct
        (X.singularLocus K).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) :=
  (rfl)

/-- The class of the branch twist of `L` at `v` is the product of the inverse images on `v` of the
classes of `L` and of the ideal of the points over the nodes. -/
theorem mk_branchTwist (L : InvertibleSheaf X)
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    LineBundleClass.mk (X.branchTwist L v) =
      LineBundleClass.pullback ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk L) *
        LineBundleClass.pullback (X.blowupComponent v).ι (LineBundleClass.mk
          (X.singularLocus K).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) := by
  rw [branchTwist, ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.pullback_mul, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]

variable {X} in
/-- Let `I` be an invertible ideal on a prestable curve `X`, and let `L ≅ M ⊗ I`. The branch twists
of `L` and `M` agree at every component of the normalization whose image in `X` does not meet the
support of `I`. -/
theorem mk_branchTwist_eq_of_disjoint_range {L M : InvertibleSheaf X} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf)
    {v : irreducibleComponents (X.singularLocus K).blowup}
    (hv : Disjoint (I.support : Set X)
      (Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase))) :
    LineBundleClass.mk (X.branchTwist L v) = LineBundleClass.mk (X.branchTwist M v) := by
  -- The inverse image of `I` on `v` is the unit ideal.
  have htop : I.comap ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) = ⊤ := by
    rwa [← IdealSheafData.support_eq_bot_iff, ← Closeds.coe_eq_empty, IdealSheafData.support_comap,
      Closeds.coe_preimage, Set.preimage_eq_empty_iff]
  rw [mk_branchTwist, mk_branchTwist, hL, LineBundleClass.pullback_mul,
    hI.pullback_mk_toInvertibleSheaf_eq_one htop, mul_one]

variable {X} in
/-- Let `x` be a point with invertible ideal `𝔪ₓ` on a prestable curve `X`, and `L ≅ M ⊗ 𝔪ₓ`. The
branch twists of `L` and `M` agree at a component of the normalization with no point over `x`. -/
theorem mk_branchTwist_eq_of_notMem_range {L M : InvertibleSheaf X} {x : X}
    (hI : (X.fromSpecResidueField x).ker.IsEffectiveCartier)
    (hL : LineBundleClass.mk L = LineBundleClass.mk M * LineBundleClass.mk hI.toInvertibleSheaf)
    {v : irreducibleComponents (X.singularLocus K).blowup}
    (hv : x ∉ Set.range ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase)) :
    LineBundleClass.mk (X.branchTwist L v) = LineBundleClass.mk (X.branchTwist M v) :=
  mk_branchTwist_eq_of_disjoint_range hI hL <| by
    rwa [support_ker_fromSpecResidueField_of_isClosed
      (isClosed_singleton_of_isEffectiveCartier_ker_fromSpecResidueField
        (X.topologicalKrullDim_le_one_of_atWorstNodal (K := K)
          PrestableFamily.atWorstNodalOfRelativeDimensionOne) hI), Set.disjoint_singleton_left]

/-- Let `X` be a prestable curve over a field with normalization `ν : X^ν ⟶ X`, and `J` the ideal of
the points of `X^ν` over the nodes. If the branch twists of a line bundle `L` at all components of
`X^ν` have no `Hⁱ`, then `Hⁱ(X^ν, ν^* L ⊗ J) = 0`. -/
theorem subsingleton_cohomology_pullback_tensor_of_branchTwist (L : InvertibleSheaf X) (i : ℕ)
    (h : ∀ v : irreducibleComponents (X.singularLocus K).blowup,
      Subsingleton (Cohomology (X.branchTwist L v).obj i)) :
    Subsingleton (Cohomology
      (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).obj ⊗
        ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) i) := by
  rw [← (X.singularLocus K).isEffectiveCartier_comap_blowupToBase
    |>.subsingleton_cohomology_tensor_sheaf_iff]
  refine X.subsingleton_cohomology_blowup_of_blowupComponent _ i fun v ↦ ?_
  simpa only [branchTwist, InvertibleSheaf.pullback_obj_obj] using h v

variable [IsSepClosed K] {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- **The degree of the branch twist.** Let `X` be a prestable curve over a separably closed field.
The branch twist of a line bundle `L` at the component at the vertex `w` of the dual graph has the
degree of `L` on this component less the valence of `w`. -/
@[simp]
theorem eulerDegree_branchTwist (L : InvertibleSheaf X) (w : (X.dualGraph p).Vertex) :
    (X.branchTwist L (X.dualGraphVertexEquiv p w)).eulerDegree K =
      LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk L) - (X.dualGraph p).valence w := by
  rw [branchTwist, ← LineBundleClass.intersectionNumber_mk, LineBundleClass.mk_tensorProduct,
    LineBundleClass.intersectionNumber_mul_of_isIntegral, ← LineBundleClass.pullback_mk,
    LineBundleClass.intersectionNumber_pullback,
    X.intersectionNumber_blowupComponent_comap_singularLocus p, Equiv.symm_apply_apply,
    sub_eq_add_neg]

/-- Let `X` be a prestable curve over a separably closed field and `L` a line bundle on `X`. If
the degree of `L` on the component at the vertex `w` of the dual graph is larger than
`2 g(w) - 2 + val(w)`, then the branch twist of `L` at this component has no `H¹`. -/
theorem subsingleton_cohomology_one_branchTwist_of_lt (L : InvertibleSheaf X)
    (w : (X.dualGraph p).Vertex)
    (h : 2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w <
      LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk L)) :
    Subsingleton (Cohomology (X.branchTwist L (X.dualGraphVertexEquiv p w)).obj 1) := by
  refine
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      (k := K) _ ?_
  rw [← Scheme.genus_def, ← X.dualGraph_genus p w, X.eulerDegree_branchTwist p]
  linarith

/-- **Vanishing of `H¹` for the branch twist in the boundary degree.** Let `X` be a prestable curve
over a separably closed field and `L` a line bundle on `X`, whose degree on the component at
the vertex `w` of the dual graph is at least `2 g(w) - 2 + val(w)`. Let `e` be a node exactly one of
whose two branches lies on this component. Suppose that `L` has a section that does not vanish at
`e` and vanishes at all other nodes on the component. Then the branch twist of `L` at the component
has no `H¹`. -/
theorem subsingleton_cohomology_one_branchTwist_of_mem_nonvanishingLocus {L : InvertibleSheaf X}
    {w : (X.dualGraph p).Vertex}
    (h : 2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w ≤
      LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        (LineBundleClass.mk L))
    {e : (X.dualGraph p).Edge} {i : Fin 2} (hi : (X.dualGraph p).endpoint e i = w)
    (hi' : (X.dualGraph p).endpoint e i.rev ≠ w) {s : Γ(L.obj, ⊤)}
    (hes : (X.dualGraphEdgeEquiv p e : X) ∈ L.obj.nonvanishingLocus s)
    (hs : ∀ d ≠ e, ∀ j, (X.dualGraph p).endpoint d j = w →
      (X.dualGraphEdgeEquiv p d : X) ∉ L.obj.nonvanishingLocus s) :
    Subsingleton (Cohomology (X.branchTwist L (X.dualGraphVertexEquiv p w)).obj 1) := by
  let C := X.blowupComponent (X.dualGraphVertexEquiv p w)
  let ν := (X.singularLocus K).blowupToBase
  have hJ := (X.singularLocus K).isEffectiveCartier_comap_blowupToBase
  have hJ' : (((X.singularLocus K).comap ν).comap C.ι).IsEffectiveCartier := hJ.comap _
  have := X.etale_comap_ι_comap_blowupToBase_subschemeι_comp
    PrestableFamily.atWorstNodalOfRelativeDimensionOne C
  have : IsReduced (((X.singularLocus K).comap ν).comap C.ι).subscheme :=
    (IdealSheafData.subschemeι _ ≫ C.ι ≫ ν ≫ X ↘ Spec (.of K)).isReduced_of_smooth
  have hsupp := X.mem_support_comap_ι_comap_blowupToBase_iff C
  -- `Φ s` is the restriction of `s` to the component, a section of the restriction `L'` of `L`.
  let L' := (InvertibleSheaf.pullback (C.ι ≫ ν)).obj L
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, (C.ι ≫ ν).IsSectionLift L.obj L'.obj Φ :=
    exists_isSectionLift_iff.2 (LineBundleClass.pullback_mk (C.ι ≫ ν) L).symm
  have ht (z : C.toScheme) :
      z ∈ L'.obj.nonvanishingLocus (Φ s) ↔ ν (C.ι z) ∈ L.obj.nonvanishingLocus s := by
    rw [hΦ.nonvanishingLocus_apply s, Hom.mem_preimage, Hom.comp_apply]
  -- The point `q` of the component over `e`.
  let q : C.toScheme := ⟨X.branchPointEquiv (X.dualGraphEdgeEquiv p e) i,
    (X.mem_blowupComponent _).mpr (hi ▸ X.branchPointEquiv_mem_dualGraph_endpoint p e i)⟩
  have hq : ν (C.ι q) = X.dualGraphEdgeEquiv p e :=
    (congrArg ν (Scheme.Opens.ι_apply C q)).trans (X.blowupToBase_branchPointEquiv _ i)
  have hqJ := (hsupp q).mpr (hq ▸ (X.dualGraphEdgeEquiv p e).property)
  refine InvertibleSheaf.subsingleton_cohomology_one_of_twist_of_mem_nonvanishingLocus
    (k := K) (L := L') hJ' ?_ ?_ (s := Φ s) hqJ ?_ ((ht q).mpr (hq ▸ hes)) fun z hz hzq htz ↦ ?_
  · rw [mk_branchTwist, hJ.pullback_mk_toInvertibleSheaf hJ', LineBundleClass.pullback_mk]
  · rw [← Scheme.genus_def, ← X.dualGraph_genus p w, X.eulerDegree_branchTwist p]
    linarith
  · obtain ⟨q', hq'⟩ := (IdealSheafData.range_subschemeι _).ge hqJ
    rw [blowupComponent_over, ← hq']
    exact Scheme.Hom.residueDegree_eq_one_of_etale_comp _ _ q'
  · obtain ⟨⟨d, j⟩, hdj⟩ := (X.dualGraphHalfEdgeEquiv p).surjective ⟨C.ι z, (hsupp z).mp hz⟩
    have hdj' := (X.coe_dualGraphHalfEdgeEquiv p (d, j)).symm.trans <|
      (congrArg Subtype.val hdj).trans (Scheme.Opens.ι_apply C z)
    have hend := (X.dualGraphVertexEquiv p).injective <|
      (X.dualGraphVertexEquiv_endpoint_eq_iff p d j _).mpr
        (hdj' ▸ (X.mem_blowupComponent _).mp z.property)
    have hnode := X.blowupToBase_branchPointEquiv (X.dualGraphEdgeEquiv p d) j
    rw [hdj', ← Scheme.Opens.ι_apply C z] at hnode
    refine hs d ?_ j hend (hnode ▸ (ht z).mp htz)
    rintro rfl
    obtain rfl | rfl := Fin.fin_two_eq_or_eq_rev i j
    exacts [hzq (Subtype.ext hdj'.symm), hi' hend]

end AlgebraicGeometry.Scheme
