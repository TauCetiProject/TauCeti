/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence

/-!
# The Borel subgroup of `SO_l` transported from `SO_l^J`

Let `R` be a commutative ring in which `2` is invertible and which contains a square root `i` of
`-1`. The congruence isomorphism `O(SO_l^J) ≅ O(SO_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSpecialOrthogonal`) identifies the
antidiagonal model `SO_l^J` with the special orthogonal group `SO_l` of the identity form
(`TauCeti.SpecialOrthogonal`); inside `GL_l` it is conjugation by the congruence matrix `P`. This
file transports the Borel statements for the upper triangular subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`) along it, giving a
Borel subgroup of `SO_l` over `R`: the subgroup of points `M` with `P⁻¹ M P` upper triangular.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `specialOrthogonalBorelHopfIdeal`: the Hopf ideal of `O(SO_l)` cutting out the image of the
  upper triangular subgroup of `SO_l^J`.
* `mem_quotientPointsSubgroup_specialOrthogonalBorelHopfIdeal_iff`: a point of `SO_l` with matrix
  `M` lies in it exactly when `P⁻¹ M P` is upper triangular.
* `isBorelOver_specialOrthogonalBorelHopfIdeal`: it is a Borel subgroup of `SO_l` over every
  commutative ring containing `1/2` and a square root of `-1`.
* `isBorel_specialOrthogonalBorelHopfIdeal`: the same over fields.
* `isBorelOverAlgClosed_specialOrthogonal_iff_exists_eq_conjugate`: over an algebraically closed
  field of characteristic not two, the Borel subgroups of `SO_l` are exactly its conjugates.

That any two Borel subgroups of `SO_l` are conjugate is the general
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq`; the conjugate characterization
specializes `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_exists_eq_conjugate`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.1.
* J. S. Milne, *Algebraic Groups* (2017), 2.10, for groups preserving a constant bilinear form.
* The argument follows the symplectic case in
  `TauCeti.Algebra.AlgebraicGroup.Symplectic.Pinning.Congruence`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

section Ring

variable {R : Type u} [CommRing R] [Invertible (2 : R)] (l : ℕ) {i : R}

/-- **The transported Borel subgroup of `SO_l`.** Over a ring containing `1/2` and a square root
`i` of `-1`, the Hopf ideal of `O(SO_l)` obtained by pulling the upper triangular Hopf ideal of
`O(SO_l^J)` back along the inverse of the congruence isomorphism `O(SO_l^J) ≅ O(SO_l)`. -/
noncomputable def specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal R (SpecialOrthogonal.coordinateHopfAlgebra R l) :=
  (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
    (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv.hom
    (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv).2

/-- The transported Borel subgroup is the pullback of the upper triangular subgroup of `SO_l^J`
along the inverse of the congruence isomorphism. -/
theorem specialOrthogonalBorelHopfIdeal_def (hi : i * i = -1) :
    specialOrthogonalBorelHopfIdeal l hi =
      (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
        (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv.hom
        (ConcreteCategory.bijective_of_isIso
          (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv).2 :=
  (rfl)

/-- Pulling the transported Borel subgroup of `SO_l` back along the congruence isomorphism
recovers the upper triangular subgroup of `SO_l^J`. -/
@[simp]
theorem comapOfSurjective_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    (specialOrthogonalBorelHopfIdeal l hi).comapOfSurjective
        (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).hom).2 =
      UpperTriangular.orthogonalHopfIdeal R l :=
  CommHopfAlgCat.comapOfSurjective_inv_hom _ _

/-- **The transported Borel subgroup on points.** A point of `SO_l` with matrix `M` lies in the
transported Borel subgroup exactly when `P⁻¹ M P`, with the congruence matrix `P` read in `A`, is
upper triangular. -/
theorem mem_quotientPointsSubgroup_specialOrthogonalBorelHopfIdeal_iff (hi : i * i = -1)
    (A : Type v) [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := SpecialOrthogonal.coordinateHopfAlgebra R l)
      (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (SpecialOrthogonal.coordinateHopfAlgebra R l)
        (specialOrthogonalBorelHopfIdeal l hi) (CommAlgCat.of R A) ↔
      GeneralLinearGroup.map (algebraMap R A) (congrUnit l hi)⁻¹ *
          GeneralLinear.pointsMulEquiv l
            ((CommHopfAlgCat.Hom.mapPointsFunctor (SpecialOrthogonal.coordinateMap R l)).app
              (CommAlgCat.of R A) f) *
          (GeneralLinearGroup.map (algebraMap R A) (congrUnit l hi)⁻¹)⁻¹ ∈
        upperTriangularGroup (Fin l) A := by
  set e := coordinateHopfAlgebraIsoSpecialOrthogonal l hi
  -- Every point of `SO_l` is the image of a point of `SO_l^J` along the congruence isomorphism.
  obtain ⟨g, rfl⟩ : ∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l)
      (CommAlgCat.of R A),
      (CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g = f :=
    (CommHopfAlgCat.mapPointsFunctor_app_bijective_of_isIso e.inv (CommAlgCat.of R A)).2 f
  refine (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff e.inv.hom _ _ _
    g).trans ?_
  have h := pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraIsoSpecialOrthogonal_hom l hi
    (CommAlgCat.of R A) ((CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g)
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, e.hom_inv_id,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply (coordinateMap R l),
    Category.comp_id] at h
  rw [UpperTriangular.mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff, ← h,
    mapPointsFunctor_coordinateMap_app, pointsMulEquiv_coe]

variable (R) in
/-- **`SO_l` has a Borel subgroup over every commutative ring containing `1/2` and a square root
of `-1`**: the image of the upper triangular subgroup of `SO_l^J` under the congruence
isomorphism. -/
theorem isBorelOver_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal.IsBorelOver R (SpecialOrthogonal.coordinateHopfAlgebra R l)
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (UpperTriangular.isBorelOver_orthogonalHopfIdeal R l).comapOfIso
    (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).symm

end Ring

section Field

variable {k : Type u} [Field k] [Invertible (2 : k)] (l : ℕ) {i : k}

/-- The congruence isomorphism `O(SO_l^J) ≅ O(SO_l)` as an isomorphism of finite-type
commutative Hopf algebras. -/
private noncomputable def isoSpecialOrthogonal (hi : i * i = -1) :
    FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k l) ≅
      FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l) :=
  ObjectProperty.isoMk _ (coordinateHopfAlgebraIsoSpecialOrthogonal l hi)

/-- **`SO_l` has a Borel subgroup over every field of characteristic not two containing a square
root of `-1`**: the image of the upper triangular subgroup of `SO_l^J`. -/
theorem isBorel_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal.IsBorel k (SpecialOrthogonal.coordinateHopfAlgebra k l)
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (isBorelOver_specialOrthogonalBorelHopfIdeal k l hi).isBorel

/-- **The transported Borel subgroup of `SO_l` is a Borel subgroup over an algebraically closed
field of characteristic not two.** -/
theorem isBorelOverAlgClosed_specialOrthogonalBorelHopfIdeal [IsAlgClosed k] (hi : i * i = -1) :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l))
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (UpperTriangular.isBorelOverAlgClosed_orthogonalHopfIdeal k l).comapOfIso
    (isoSpecialOrthogonal l hi).symm

/-- **The Borel subgroups of `SO_l` over an algebraically closed field of characteristic not two
are exactly the conjugates of the transported upper triangular subgroup** by rational points of
`SO_l`. -/
theorem isBorelOverAlgClosed_specialOrthogonal_iff_exists_eq_conjugate [IsAlgClosed k]
    (hi : i * i = -1) (I : HopfIdeal k (SpecialOrthogonal.coordinateHopfAlgebra k l)) :
    HopfIdeal.IsBorelOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l)) I ↔
      ∃ g : WithConv (SpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
        I = (specialOrthogonalBorelHopfIdeal l hi).conjugate g :=
  HopfIdeal.IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_exists_eq_conjugate
    (isBorelOverAlgClosed_specialOrthogonalBorelHopfIdeal l hi) I

end Field

end TauCeti.AntidiagonalSpecialOrthogonal
