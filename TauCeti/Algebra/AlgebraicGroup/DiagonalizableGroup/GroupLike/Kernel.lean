/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GroupLikeEvaluation

/-!
# Kernels in intrinsic character coordinates

For diagonalizable coordinate Hopf algebras, the coordinate algebra of the kernel of a
homomorphism is the group algebra of its character cokernel. Here the characters are the
intrinsic group-like elements, so no presentation of either group as `D(M)` is chosen.
The source coordinate algebra only needs to be spanned by group-like elements, while the
target needs a group-like basis.
The comparison commutes with the ambient quotient maps. It therefore retains the closed
subgroup structure, including infinitesimal kernels in positive characteristic.

This extends the group-algebra calculation in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel` using the natural evaluation
isomorphisms of `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GroupLikeEvaluation`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9(b).
-/

public section

open CategoryTheory

namespace TauCeti.DiagonalizableGroup

universe u v

variable {k : Type u} [CommRing k] {H K : CommHopfAlgCat.{max u v} k}
variable (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
variable (hKl : LinearIndependent k (GroupLike.val (R := k) (A := K)))
variable (hK : Submodule.span k (Set.range (GroupLike.val (R := k) (A := K))) = ⊤)
variable (f : H ⟶ K)

include hH in
private theorem kernelHopfIdeal_comap_evaluationIso :
    (CommHopfAlgCat.kernelHopfIdeal f).comapOfSurjective
        (CommHopfAlgCat.evaluationIso hKl hK).hom.hom
        (ConcreteCategory.bijective_of_isIso (CommHopfAlgCat.evaluationIso hKl hK).hom).2 =
      CommHopfAlgCat.kernelHopfIdeal
        (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k f.hom.mapGroupLike)) := by
  have h := congrArg (fun g ↦ CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.ofHom g))
    f.hom.comp_liftGroupLikeBialgHom
  rw [CommHopfAlgCat.ofHom_comp, CommHopfAlgCat.ofHom_hom, CommHopfAlgCat.ofHom_comp,
    ← CommHopfAlgCat.evaluationIso_hom hKl hK,
    CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective _
      ((GroupLike.liftGroupLikeBialgHom_surjective_iff_span_eq_top k H).mpr hH),
    CommHopfAlgCat.kernelHopfIdeal_comp] at h
  rw [h, HopfIdeal.comapOfSurjective_map_of_bijective _ _
    (ConcreteCategory.bijective_of_isIso (CommHopfAlgCat.evaluationIso hKl hK).hom)]

/-- The kernel coordinate algebra of a morphism of diagonalizable groups is the group
algebra of the cokernel of its intrinsic character map. -/
noncomputable def kernelGroupLikeCoordinateIso :
    CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f) ≅
      CommHopfAlgCat.of k
        (MonoidAlgebra k (GroupLike k K ⧸ f.hom.mapGroupLike.range)) :=
  (CommHopfAlgCat.quotientIsoOfIso (CommHopfAlgCat.evaluationIso hKl hK)
      (CommHopfAlgCat.kernelHopfIdeal f)).symm ≪≫
    eqToIso (congrArg (CommHopfAlgCat.quotient _)
      (kernelHopfIdeal_comap_evaluationIso hH hKl hK f)) ≪≫
    kernelCoordinateIso k f.hom.mapGroupLike

/-- The intrinsic kernel comparison commutes with the quotient coordinate maps. The
ambient element is first expressed in its intrinsic character coordinates. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelGroupLikeCoordinateIso_hom :
    CommHopfAlgCat.mkQuotient K (CommHopfAlgCat.kernelHopfIdeal f) ≫
        (kernelGroupLikeCoordinateIso hH hKl hK f).hom =
      (CommHopfAlgCat.evaluationIso hKl hK).inv ≫
        CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
          (QuotientGroup.mk' f.hom.mapGroupLike.range)) := by
  simp only [kernelGroupLikeCoordinateIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  simp only [← Category.assoc, CommHopfAlgCat.mkQuotient_comp_quotientIsoOfIso_inv]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, CommHopfAlgCat.mkQuotient_comp_eqToHom
    (kernelHopfIdeal_comap_evaluationIso hH hKl hK f).symm]
  exact mkQuotient_comp_kernelCoordinateIso_hom k f.hom.mapGroupLike

end TauCeti.DiagonalizableGroup
