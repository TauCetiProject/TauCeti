/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints

/-!
# Geometric points of affine group images

The geometric points of the scheme-theoretic image of a homomorphism of affine groups of
finite type are exactly its pointwise image. This allows closed subgroups constructed as
images, such as projective stabilizers, to be recognized on geometric points. The assertion
requires algebraically closed value fields; it does not assert surjectivity on points over
arbitrary rings or fields.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, homomorphism theorems.
-/

public section

open CategoryTheory WithConv

open TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

universe u v w

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k K]

/-- The geometric points of the scheme-theoretic image of an affine group homomorphism
form the range of its homomorphism on geometric points. -/
theorem quotientPointsSubgroup_ker_eq_range (f : H ⟶ K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (HopfIdeal.ker f.hom) (CommAlgCat.of k L) =
      (BialgHom.mapDomain (A := L) f.hom).range := by
  apply SetLike.coe_injective
  rw [← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient, MonoidHom.coe_range]
  conv_rhs => rw [← mkImage_comp_imageι f, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.coe_comp]
  exact ((mapDomain_surjective_of_injective L (imageι f) (imageι_injective f)).range_comp
    (BialgHom.mapDomain (A := L) (mkImage f).hom)).symm

/-- The geometric points of the closed image of a closed subgroup are its pointwise image
under the ambient homomorphism. -/
theorem quotientPointsSubgroup_comap_eq_map_of_isAlgClosed (f : H ⟶ K) (I : HopfIdeal k K)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    quotientPointsSubgroup H (I.comap f.hom) (CommAlgCat.of k L) =
      (quotientPointsSubgroup K I (CommAlgCat.of k L)).map (BialgHom.mapDomain f.hom) := by
  rw [HopfIdeal.map_quotientPointsSubgroup]
  have hker : HopfIdeal.ker (f ≫ K.mkQuotient I).hom = I.comap f.hom := by
    simp only [_root_.CommHopfAlgCat.hom_comp, HopfIdeal.ker_comp,
      hom_mkQuotient, HopfIdeal.ker_mkBialgHom]
  rw [← hker]
  exact (f ≫ K.mkQuotient I).quotientPointsSubgroup_ker_eq_range L

end CommHopfAlgCat.Hom
