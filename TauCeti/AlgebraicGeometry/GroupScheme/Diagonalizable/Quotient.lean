/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Field
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.CategoryTheory.Comma.Over

/-!
# Quotients of diagonalizable group schemes

`TauCeti.GroupScheme.IsDiagonalizable.of_isSchemeTheoreticallyDominant` shows that over a
field, a schematically dominant homomorphism from a diagonalizable group scheme to an affine
group scheme has diagonalizable target. The Hopf algebra argument uses
`TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.of_injective`.

## References

* J. S. Milne, *Algebraic Groups*, Theorem 12.9(c).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- Over a field `k`, an affine group scheme `Q` is diagonalizable if it admits a schematically
dominant homomorphism `q : G ⟶ Q` from a diagonalizable group scheme `G`
(Milne, Theorem 12.9(c)). In particular, a faithfully flat quotient projection suffices. -/
theorem IsDiagonalizable.of_isSchemeTheoreticallyDominant {k : Type u} [Field k]
    {G Q : Grp (Over (Spec (CommRingCat.of k)))} (hG : IsDiagonalizable G)
    (q : G ⟶ Q) [IsAffine Q.X.left] [IsSchemeTheoreticallyDominant q.hom.hom.left] :
    IsDiagonalizable Q := by
  rw [isDiagonalizable_iff_diagonalizableGroupSchemeProperty,
    DiagonalizableGroup.diagonalizableGroupSchemeProperty_iff] at hG ⊢
  obtain ⟨K, hK, ⟨i⟩⟩ := hG
  let F := hopfSpec (CommRingCat.of k)
  obtain ⟨A, ⟨j⟩⟩ := essImage_hopfSpec.mpr (inferInstance : IsAffine Q.X.left)
  let f : A.unop ⟶ K.obj := (hopfSpec.fullyFaithful.preimage (i.hom ≫ q ≫ j.inv)).unop
  have hf : Function.Injective f.hom := by
    apply (CommHopfAlgCat.isSchemeTheoreticallyDominant_hopfSpec_map_iff (f := f)).mp
    have hmap : F.map f.op = i.hom ≫ q ≫ j.inv := hopfSpec.fullyFaithful.map_preimage _
    rw [hmap]
    simp only [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hspan : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤ :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k K).mp hK
  let H : FiniteTypeCommHopfAlgCat.{u, u} k := ⟨A.unop,
    (finiteTypeCommHopfAlgProperty_iff _).mpr
      (f.hom.finiteType_of_injective_of_groupLikeSetSpan_eq_top hf hspan)⟩
  have hH : DiagonalizableGroup.groupLikeSpannedProperty k H :=
    DiagonalizableGroup.groupLikeSpannedProperty.of_injective k H K
      (ObjectProperty.homMk f) hf hK
  exact ⟨H, hH, ⟨j⟩⟩

end TauCeti.GroupScheme
