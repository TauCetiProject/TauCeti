/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Boundary

/-!
# The boundary orientation is outward first

Let `X` be a compact Hausdorff space containing an oriented `(m + 1)`-manifold `M` as an open
subset, whose complement `∂X` is a collared `m`-manifold. The boundary orientation of `∂X`
(`TauCeti.HomologicalOrientation.boundary`) is defined by the connecting morphism, so that
`[∂X] = ∂[X, ∂X]`. This file proves that it is outward first at the level of classes of paths: along
a collar, the orientation of `M` is the cross product `[−∂r] × o_∂` of the class `[−∂r]` in
`H₁(ℝ, ℝ ∖ {0})` of a path running along the normal interval towards the boundary with the boundary
orientation (`TauCeti.HomologicalOrientation.localHomologyMap_coe_apply_eq_crossLeft_boundary`). The
sign is `+1` in every dimension.

**The sign convention.** The class `[−∂r]` is `TauCeti.realLocalOrientation 0`, the local
orientation which Tau Ceti assigns to the orientation of `ℝ` in which `1` is positive, although it
is the class of a path running in the decreasing direction
(`TauCeti.coe_realLocalOrientation_eq_pathPairHom`). In the chart of the collar the depth increases
with the coordinate of `ℝ`. So for orientations given by coordinates the boundary signs are the
opposite of those of the usual outward-normal-first rule; they are computed for one-manifolds in
`TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Coordinate`.

For a manifold `M` modelled on the half-space `𝓡∂ (n + 1)`, the outward-first cross product is also
the isomorphism `or_∂M ≅ (or_M)|_∂M` between the orientation local system of the boundary and the
restriction of that of `M` (`TauCeti.IsCollar.orientationLocalSystemBoundaryIso`). So this
isomorphism inverts the collar suspension, through which the connecting morphism of `(M, ∂M)` is
read at a boundary point: it sends the collar suspension of a local class of the interior at a point
of the collar to the transport of that class to the boundary along the collar ray
(`TauCeti.IsCollar.orientationLocalSystemBoundaryIso_hom_app_localHomologySuccIso`). No orientation
of `M` is chosen. This is the local comparison behind `∂[M, ∂M] = [∂M]` for fundamental classes with
coefficients in the orientation local systems.

Both results follow from `TauCeti.IsCollar.localHomologySuccIso_hom_crossLeft`: the collar
suspension sends `[−∂r] × a` to `a`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (fundamental
  classes of manifolds with boundary) and Section 3.B (the cross product and its boundary formula).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped Manifold

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
  (o : HomologicalOrientation M E (m + 1)) (hn : finrank ℝ E = m + 1)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)]

/-- **The boundary orientation is outward first, for classes of paths.** Let `c` be a collar of the
boundary `∂X = X ∖ ι(M)` and `z ∈ ∂X`, and let `x ∈ M` be the interior point with
`ι x = c (z, 1 / 2)`. The local orientation of `M` at `x`, read in `X`, is the cross product
`[−∂r] × o_∂(z)` of the class `TauCeti.realLocalOrientation 0` of a path running along the normal
interval towards the boundary with the boundary orientation at `z`, read in the chart
`(s, y) ↦ c (y, Real.sigmoid s)`. Since the cross product with `[−∂r]` is injective, this determines
the boundary orientation, which is defined by the connecting morphism of `(X, ∂X)`.

In Tau Ceti `[−∂r]` is the *positive* local orientation of `ℝ`, that of the coordinate `s`, which
increases away from the boundary. So for orientations given by coordinates the boundary signs are
the opposite of the usual ones
(`TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Coordinate`). -/
theorem localHomologyMap_coe_apply_eq_crossLeft_boundary
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c) (z : ↥((range ι)ᶜ : Set X))
    {x : M} (hx : ι x = c (z, CollarModel.half)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
        (by rintro y (hy : ι y = _); exact hι.injective (hy.trans hx.symm)) (m + 1) (o x).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((⟨c, hc.isOpenEmbedding.continuous⟩ : C(↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1, X)).comp
          (CollarModel.cylinderChart _)) (hc.preimage_comp_cylinderChart_apply_half z).subset
          (m + 1)
        (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
            {((0 : ℝ), z)}) (Nat.add_comm 1 m))
          (localHomologyCrossLeft (0 : ℝ) (realLocalOrientation 0).val m z
            (o.boundary (F := F) hn hι hιf hf rfl z).val)) := by
  refine (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z m).toLinearEquiv.injective ?_
  exact (o.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx).symm.trans
    (hc.localHomologySuccIso_hom_crossLeft z m _).symm

end HomologicalOrientation

namespace IsCollar

/-- The inclusion of the interior carries only the point `(0, y)` of the product chart to
`c (y, 1 / 2)`. -/
lemma preimage_subtypeVal_apply_half {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {c : I.boundary M × Ico (0 : ℝ) 1 → M}
    (hc : IsCollar (Subtype.val : I.boundary M → M) c) (y : I.boundary M) :
    ContinuousMap.subtypeVal (I.interior M) ⁻¹' {c (y, CollarModel.half)} =
      {hc.productChart ((0 : ℝ), y)} := by
  ext x
  rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, Subtype.ext_iff, coe_productChart_apply,
    sigmoidDepth_zero]
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {c : (𝓡∂ (n + 1)).boundary M × Ico (0 : ℝ) 1 → M}
  (hc : IsCollar (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) c) [T2Space M]
include hc

/-- The product chart of a collar on local homology, followed by the inclusion of the interior, is
the chart `(s, y) ↦ c (y, Real.sigmoid s)` of `M`. -/
private lemma localHomologyIsoOfIsLocalHomeomorph_productChart_hom_comp_localHomologyMap
    (y : (𝓡∂ (n + 1)).boundary M) (k : ℕ) :
    (localHomologyIsoOfIsLocalHomeomorph (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        hc.isOpenEmbedding_productChart.isLocalHomeomorph ((0 : ℝ), y) k).hom ≫
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal _)
        (hc.preimage_subtypeVal_apply_half y).subset k =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((⟨c, hc.isOpenEmbedding.continuous⟩ : C(_, M)).comp (CollarModel.cylinderChart _))
        (hc.preimage_comp_cylinderChart_apply_half y).subset k := by
  rw [localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _
    hc.isOpenEmbedding_productChart, localHomologyIsoOfIsOpenEmbedding_hom]
  have h : (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).interior M)).comp
      ⟨hc.productChart, hc.isOpenEmbedding_productChart.continuous⟩ =
      (⟨c, hc.isOpenEmbedding.continuous⟩ : C(_, M)).comp (CollarModel.cylinderChart _) :=
    ContinuousMap.ext fun p ↦ (hc.coe_productChart_apply p).trans
      (congrArg c (CollarModel.cylinderChart_apply p).symm)
  exact (localHomologyMap_comp _ _ _ _ _ _).trans (localHomologyMap_congr _ h _ _)

/-- **The isomorphism `or_∂M ≅ (or_M)|_∂M` inverts the collar suspension.** Let `y` be a boundary
point and `b` a local class of the interior `M°` at the point `c (y, 1 / 2)` of the collar. The
collar suspension of `b`, a local class of `∂M` at `y`, is carried by the isomorphism
`TauCeti.IsCollar.orientationLocalSystemBoundaryIso` to the class `b`, read in the fibre of the
orientation local system `or_M` at `c (y, 1 / 2)` and transported along the collar ray to `y`.

The collar suspension computes the local images of the connecting morphism of `(M, ∂M)`
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`), so under this isomorphism the
connecting morphism is transport to the boundary, without a sign. -/
theorem orientationLocalSystemBoundaryIso_hom_app_localHomologySuccIso (k : ℕ)
    (y : FundamentalGroupoid ((𝓡∂ (n + 1)).boundary M))
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      {hc.productChart ((0 : ℝ), y.as)} (k + 1)) :
    (hc.orientationLocalSystemBoundaryIso k).hom.app y
        ((hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) y.as k).hom
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.subtypeVal _)
            (hc.preimage_subtypeVal_apply_half y.as).subset (k + 1) b)) =
      ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).map
        (Path.Homotopic.Quotient.mk (hc.collarRay y.as) :
          FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk (y.as : M))
        (eqToHom (congrArg ((𝓡∂ (n + 1)).orientationLocalSystem M (k + 1)).obj
            ((𝓡∂ (n + 1)).interiorFundamentalGroupoidEquivalence_functor_obj_mk
              (hc.productChart ((0 : ℝ), y.as))))
          (((𝓡∂ (n + 1)).orientationLocalSystemInteriorIso M (k + 1)).inv.app
            (FundamentalGroupoid.mk (hc.productChart ((0 : ℝ), y.as))) b)) := by
  let J := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ))
    hc.isOpenEmbedding_productChart.isLocalHomeomorph ((0 : ℝ), y.as) (k + 1)
  -- Write `b` as the cross product of the outward class with a local class `a` of the boundary.
  obtain ⟨a, rfl⟩ : ∃ a, J.hom (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) {((0 : ℝ), y.as)}) (Nat.add_comm 1 k))
      (localHomologyCrossLeft (0 : ℝ) (realLocalOrientation 0).val k y.as a)) = b :=
    ((ConcreteCategory.bijective_of_isIso J.hom).comp
      ((ConcreteCategory.bijective_of_isIso (eqToHom _)).comp
        (bijective_localHomologyCrossLeft (E := ℝ) (0 : ℝ) (by simp)
          (realLocalOrientation 0).property (chartAt (EuclideanSpace ℝ (Fin n)) y.as)
          (mem_chart_source _ y.as) k))).2 b
  -- Its image in `M` is the outward-first cross product, which the collar suspension sends to `a`.
  have hJ := ConcreteCategory.congr_hom
    (hc.localHomologyIsoOfIsLocalHomeomorph_productChart_hom_comp_localHomologyMap y.as (k + 1))
    (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      {((0 : ℝ), y.as)}) (Nat.add_comm 1 k))
      (localHomologyCrossLeft (0 : ℝ) (realLocalOrientation 0).val k y.as a))
  rw [ConcreteCategory.comp_apply] at hJ
  rw [hJ, hc.localHomologySuccIso_hom_crossLeft y.as k a,
    hc.orientationLocalSystemBoundaryIso_hom_app_apply k y a, localHomologyCrossLeft_apply]

end IsCollar

end TauCeti
