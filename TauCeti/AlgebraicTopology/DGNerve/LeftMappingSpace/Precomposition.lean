/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.LeftMappingSpace.Basic
public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace.Postcomposition

/-!
# Geometric precomposition on dg-nerve left mapping spaces

A closed degree-zero morphism `f : X' ⟶ X` determines a map from the left mapping space out of `X`
to the one out of `X'`. We construct it geometrically using `SSet.rightMappingSpace.postcomp`:
pass to the opposite dg nerve, postcompose in its right mapping space, and transport back through
`leftMappingSpaceOpIso`. Strict precomposition is obtained by the same reflection of strict DG
postcomposition. It is homotopic to the geometric map and, in the normalized-chain model of the
left mapping spaces, acts on every face value by precomposition with the closed morphism.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti

universe v u

open DGNerve

namespace dgNerve

variable {R : Type v} [CommRing R]
variable {D : Type u} [DGCategory R D]

/-- Geometric precomposition on left mapping spaces, obtained from right-mapping-space
postcomposition in the opposite dg nerve. -/
noncomputable def geometricLeftPrecomp
    (X' X Y : D) (f : dgCycles R X' X) :
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X) ((dgNerveEquiv R D).symm Y) : SSet) ⟶
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X') ((dgNerveEquiv R D).symm Y) : SSet) :=
  (leftMappingSpaceOpIso X Y).symm.homCongr (leftMappingSpaceOpIso X' Y).symm
    (SSet.opFunctor.map
      (SSet.rightMappingSpace.postcomp
        ((dgNerveEquiv R Dᵒᵖ).symm (op Y)) (edgeMk R Dᵒᵖ (opDGCycle f))))

/-- The geometric map is precisely transported right-mapping-space postcomposition on the
opposite side. -/
@[reassoc (attr := simp)]
theorem geometricLeftPrecomp_comp_leftMappingSpaceOpIso_hom
    (X' X Y : D) (f : dgCycles R X' X) :
    geometricLeftPrecomp X' X Y f ≫ (leftMappingSpaceOpIso X' Y).hom =
      (leftMappingSpaceOpIso X Y).hom ≫
        SSet.opFunctor.map
          (SSet.rightMappingSpace.postcomp
            ((dgNerveEquiv R Dᵒᵖ).symm (op Y)) (edgeMk R Dᵒᵖ (opDGCycle f))) := by
  simp [geometricLeftPrecomp, Category.assoc]

/-- Strict precomposition on the dg-nerve left mapping spaces, obtained by reflecting the
strict right postcomposition in the opposite dg nerve. -/
noncomputable def leftPrecomp
    (X' X Y : D) (f : dgCycles R X' X) :
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X) ((dgNerveEquiv R D).symm Y) : SSet) ⟶
    ((dgNerve R D).leftMappingSpace
      ((dgNerveEquiv R D).symm X') ((dgNerveEquiv R D).symm Y) : SSet) :=
  (leftMappingSpaceOpIso X Y).symm.homCongr (leftMappingSpaceOpIso X' Y).symm
    (SSet.opFunctor.map (rightPostcomp (op Y) (opDGCycle f)))

/-- Strict precomposition is transported right postcomposition in the opposite dg nerve. -/
@[reassoc (attr := simp)]
theorem leftPrecomp_comp_leftMappingSpaceOpIso_hom (X' X Y : D) (f : dgCycles R X' X) :
    leftPrecomp X' X Y f ≫ (leftMappingSpaceOpIso X' Y).hom =
      (leftMappingSpaceOpIso X Y).hom ≫
        SSet.opFunctor.map (rightPostcomp (op Y) (opDGCycle f)) := by
  simp [leftPrecomp, Category.assoc]

/-- Strict precomposition and geometric precomposition on the native left mapping spaces
are homotopic. -/
theorem nonempty_homotopy_leftPrecomp (X' X Y : D) (f : dgCycles R X' X) :
    Nonempty (SSet.Homotopy (geometricLeftPrecomp X' X Y f) (leftPrecomp X' X Y f)) := by
  obtain ⟨H⟩ := nonempty_homotopy_rightPostcomp (op Y) (opDGCycle f)
  exact ⟨(H.op.precomp (leftMappingSpaceOpIso X Y).hom).postcomp
    (leftMappingSpaceOpIso X' Y).inv⟩

/-- The normalized-chain comparison sends strict precomposition to precomposition by the
closed morphism on the Hom complex, on every face and in every degree. -/
theorem leftMappingSpaceEquiv_leftPrecomp_val (X' X Y : D) (f : dgCycles R X' X) {n : ℕ}
    (s : ((dgNerve R D).leftMappingSpace ((dgNerveEquiv R D).symm X)
      ((dgNerveEquiv R D).symm Y) : SSet) _⦋n⦌) (J : Finset (Fin (n + 1))) (d : ℤ) :
    (leftMappingSpaceEquiv X' Y n ((leftPrecomp X' X Y f).app _ s)).val J d =
      dgComp R f.val ((leftMappingSpaceEquiv X Y n s).val J d) (zero_add d) := by
  rw [leftMappingSpaceEquiv_apply, leftMappingSpaceEquiv_apply,
    CochainComplex.SimplexChainMap.reverse_val, CochainComplex.SimplexChainMap.reverse_val]
  have h : SSet.opObjEquiv ((leftMappingSpaceOpIso X' Y).hom.app _
      ((leftPrecomp X' X Y f).app _ s)) =
      (rightPostcomp (op Y) (opDGCycle f)).app _
        (SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app _ s)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (leftPrecomp_comp_leftMappingSpaceOpIso_hom X' X Y f) (op ⦋n⦌)) s
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply,
      SSet.opFunctor_map] at h
    exact SSet.opObjEquiv.eq_symm_apply.1 h
  rw [h, rightMappingSpaceEquiv_rightPostcomp_val]
  let a := (rightMappingSpaceEquiv (R := R) (op Y) (op X) n
    (SSet.opObjEquiv ((leftMappingSpaceOpIso X Y).hom.app _ s))).val (J.image Fin.rev) d
  have he := dgComp_op (R := R) (C := D) (X := Y) (Y := X) (Z := X') a
    (opDGCycle f).val (add_zero d)
  rw [he, opDGCycle_val]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, dgComp_units_smul, a]

end dgNerve

end TauCeti
