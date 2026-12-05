/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.AlgebraicGroup.Solvable.UpperTriangular

/-!
# Borel subgroups of `GLₙ`

Over an algebraically closed field `k`, every smooth (indeed every reduced), connected, solvable
closed subgroup of `GLₙ` is conjugate, by a rational point, into the upper-triangular subgroup.
In Hopf coordinates containment of closed subgroups is reversed, so the conclusion reads
`(UpperTriangular.definingHopfIdeal k n).conjugate g ≤ I`.

The proof restricts the standard representation of `GLₙ` to the subgroup and applies the
Lie--Kolchin theorem: the restricted comodule has a basis `b` in which its coefficient matrix `C`
is upper triangular. If `P` is the matrix with columns `bⱼ` and `M` is the generic point of the
subgroup, the change of basis formula for the action of `M` on `kⁿ` reads `P⁻¹ M P = C`. Hence
conjugating the generic point by `P⁻¹` lands in the upper-triangular subgroup, which is the
inclusion of closed subgroups to be proved.

Since the upper-triangular subgroup is itself smooth, connected, and solvable, the generic
conjugacy results for Borel subgroups then show that it is a Borel subgroup, that the Borel
subgroups of `GLₙ` over an algebraically closed field are exactly its conjugates, and that any
two of them are conjugate. Its defining ideal commutes with arbitrary base change. Together
with smoothness over the base, this makes it a Borel subgroup of `GLₙ` over every commutative
ring.

## Main declarations

* `TauCeti.GeneralLinear.exists_map_inv_mul_mul_map_mem_upperTriangularGroup`: a point of `GLₙ`
  with values in the coordinate algebra of a reduced connected solvable group is triangularized
  by a rational matrix.
* `TauCeti.GeneralLinear.UpperTriangular.exists_conjugate_definingHopfIdeal_le`: a reduced,
  connected, solvable closed subgroup of `GLₙ` is contained in a conjugate of the
  upper-triangular subgroup.
* `TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal` and
  `TauCeti.GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal`: the upper-triangular
  subgroup is a Borel subgroup of `GLₙ`, over an algebraically closed field and over every field.
* `TauCeti.GeneralLinear.UpperTriangular.isBorelOver_definingHopfIdeal`: the upper-triangular
  subgroup is a Borel subgroup over every commutative ring.
* `TauCeti.GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate`: over an
  algebraically closed field, the Borel subgroups of `GLₙ` are exactly the conjugates of the
  upper-triangular subgroup.
* `TauCeti.GeneralLinear.UpperTriangular.exists_conjugate_eq_of_isBorelOverAlgClosed`: any two
  Borel subgroups of `GLₙ` over an algebraically closed field are conjugate.
* `TauCeti.GeneralLinear.UpperTriangular.image_definingRelationSet_baseChange` and
  `TauCeti.GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal`: scalar
  extension preserves the coordinates strictly below the diagonal, and hence the upper-triangular
  defining ideal, under the coordinate isomorphism.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 10.5 and Theorem 11.1.
* J. E. Humphreys, *Linear Algebraic Groups*, Sections 17.6 and 21.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.30 and Section 17.a.
* `TauCeti/Algebra/AlgebraicGroup/GeneralLinear/DiagonalTorus/Conjugacy.lean`, for the
  analogous Hopf-coordinate proof of conjugacy in `GLₙ`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

noncomputable section

variable {k : Type u} [Field k] {n : ℕ}

attribute [local instance] standardComodule

/-- **Lie--Kolchin for `GLₙ`-valued points.**

Let `Q` be the coordinate algebra of a reduced, geometrically connected, geometrically solvable
affine group of finite type over an algebraically closed field `k`. For every bialgebra morphism
`π : O(GLₙ) → Q` some rational matrix `P` triangularizes the `Q`-valued point `π`: the matrix
`P⁻¹ π P` is upper triangular. The columns of `P` form a Lie--Kolchin basis of the standard
comodule corestricted along `π`. -/
theorem exists_map_inv_mul_mul_map_mem_upperTriangularGroup [IsAlgClosed k]
    {Q : Type v} [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q] [IsReduced Q]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k Q))
    (π : coordinateHopfAlgebra k n →ₐc[k] Q) :
    ∃ P : GL (Fin n) k,
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P⁻¹ *
          pointsMulEquiv n (toConv (π : coordinateHopfAlgebra k n →ₐ[k] Q)) *
          Matrix.GeneralLinearGroup.map (algebraMap k Q) P ∈
        upperTriangularGroup (Fin n) Q := by
  let _ := corestrictStandardComodule k n π
  obtain ⟨m, b, hb, -⟩ :=
    Comodule.exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable
      (k := k) (H := Q) (M := Fin n → k) hconn hsolv
  have hm : m = n := by
    simpa using (Module.finrank_eq_card_basis b).symm
  subst m
  let _ := (Pi.basisFun k (Fin n)).invertibleToMatrix b
  let P : GL (Fin n) k := unitOfInvertible ((Pi.basisFun k (Fin n)).toMatrix b)
  let U := Matrix.GeneralLinearGroup.mk'' (Comodule.coefficientMatrix (C := Q) b)
    (Comodule.isUnit_det_coefficientMatrix b)
  have hmat : pointsMulEquiv n (toConv π.toAlgHom) *
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P =
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P * U := by
    ext : 1
    simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.val_map_apply,
      val_unitOfInvertible, Matrix.GeneralLinearGroup.val_mk'', P, U, pointsMulEquiv_apply] using
      pointToGeneralLinear_mul_map_toMatrix k n π b
  refine ⟨P, ?_⟩
  rw [map_inv, mul_assoc, hmat, inv_mul_cancel_left]
  exact UpperTriangularGroup.mem_iff.mpr hb

namespace UpperTriangular

/-- **A reduced connected solvable closed subgroup of `GLₙ` is conjugate into the
upper-triangular subgroup.**

Over an algebraically closed field, if the quotient coordinate Hopf algebra of `I` is reduced,
geometrically connected, and geometrically solvable, then some rational point `g` conjugates the
upper-triangular subgroup to a closed subgroup containing the one cut out by `I`. Containment of
closed subgroups is the reversed inequality of Hopf ideals. -/
theorem exists_conjugate_definingHopfIdeal_le [IsAlgClosed k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k n))
    [IsReduced (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k n) I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k n) I))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k n) I)) :
    ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k),
      (definingHopfIdeal k n).conjugate g ≤ I := by
  let Q := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k n) I
  let π : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] Q :=
    (CommHopfAlgCat.mkQuotient _ I).hom
  obtain ⟨P, hP⟩ := exists_map_inv_mul_mul_map_mem_upperTriangularGroup hconn hsolv π
  let g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k) :=
    (GeneralLinear.pointsMulEquiv (R := k) (A := k) n).symm P⁻¹
  have hkey : GeneralLinear.pointsMulEquiv n
      (toConv ((π : GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] Q).comp
        (HopfAlgebra.pointConjugationAlgHom g))) =
      Matrix.GeneralLinearGroup.map (algebraMap k Q) P⁻¹ *
        GeneralLinear.pointsMulEquiv n
          (toConv (π : GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] Q)) *
        Matrix.GeneralLinearGroup.map (algebraMap k Q) P := by
    rw [GeneralLinear.pointsMulEquiv_toConv_comp_pointConjugationAlgHom, map_inv, inv_inv]
  exact ⟨g⁻¹, HopfIdeal.conjugate_inv_le_of_mem_quotientPointsSubgroup_mkQuotient
    I (definingHopfIdeal k n) g
    ((mem_definingPointsSubgroup_iff k n _).mpr (by rw [hkey]; exact hP))⟩

variable (k n)

/-- The upper-triangular subgroup of `GLₙ` is a Borel candidate over every field: it is smooth,
geometrically connected, and geometrically solvable. -/
theorem isBorelCandidate_definingHopfIdeal :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n))
      (definingHopfIdeal k n) :=
  HopfIdeal.IsBorelCandidate.mk (smoothCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (geometricallySolvablePointsCommHopfAlgProperty_coordinateHopfAlgebra k n)

variable {k n}

/-- Over an algebraically closed field, every Borel subgroup of `GLₙ` is contained in a
conjugate of the upper-triangular subgroup. -/
private theorem exists_conjugate_definingHopfIdeal_le_of_isBorelOverAlgClosed [IsAlgClosed k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k n))
    (hI : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)) I) :
    ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k),
      (definingHopfIdeal k n).conjugate g ≤ I := by
  have hIcandidate := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hI).2.prop
  let _ : IsReduced (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k n) I) :=
    ((smoothCommHopfAlgProperty_iff_geometricallyReduced k _).mp hIcandidate.smooth).isReduced
  exact exists_conjugate_definingHopfIdeal_le I hIcandidate.geometricallyConnected
    hIcandidate.geometricallySolvable

variable (k n) in
/-- **The upper-triangular subgroup of `GLₙ` is a Borel subgroup over an algebraically closed
field**: it is maximal among smooth, connected, solvable closed subgroups. -/
theorem isBorelOverAlgClosed_definingHopfIdeal [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n))
      (definingHopfIdeal k n) :=
  HopfIdeal.isBorelOverAlgClosed_of_forall_exists_conjugate_le _
    (isBorelCandidate_definingHopfIdeal k n)
    exists_conjugate_definingHopfIdeal_le_of_isBorelOverAlgClosed

/-- **The Borel subgroups of `GLₙ` over an algebraically closed field are exactly the conjugates
of the upper-triangular subgroup.** The equality is an equality of defining Hopf ideals, hence of
closed subgroup schemes, rather than only of their rational points. -/
theorem isBorelOverAlgClosed_iff_exists_eq_conjugate [IsAlgClosed k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k n)) :
    HopfIdeal.IsBorelOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)) I ↔
      ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k),
        I = (definingHopfIdeal k n).conjugate g :=
  HopfIdeal.isBorelOverAlgClosed_iff_exists_eq_conjugate _
    (isBorelCandidate_definingHopfIdeal k n)
    exists_conjugate_definingHopfIdeal_le_of_isBorelOverAlgClosed I

/-- **Any two Borel subgroups of `GLₙ` over an algebraically closed field are conjugate** by a
rational point of `GLₙ`. -/
theorem exists_conjugate_eq_of_isBorelOverAlgClosed
    {I J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k n)}
    (hI : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)) I)
    (hJ : HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n)) J) :
    ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] k), I.conjugate g = J := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hI).1
  exact HopfIdeal.exists_conjugate_eq_of_isBorelOverAlgClosed _
    (isBorelCandidate_definingHopfIdeal k n)
    exists_conjugate_definingHopfIdeal_le_of_isBorelOverAlgClosed hI hJ

/-- The general-linear base-change isomorphism carries the scalar-extended coordinates strictly
below the diagonal onto the coordinates strictly below the diagonal over the new base ring. -/
theorem image_definingRelationSet_baseChange
    (k : Type u) (K : Type max u v) [CommRing k] [CommRing K] [Algebra k K] :
    (fun x : GeneralLinear.coordinateHopfAlgebra k n ↦
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n).hom.hom (1 ⊗ₜ[k] x)) ''
        definingRelationSet k n =
      definingRelationSet K n := by
  have hentry (i j : Fin n) :
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n).hom.hom
          (1 ⊗ₜ[k] GeneralLinear.coordinateHopfAlgebraAlgEquiv k n
            (GeneralLinear.coordinateRingMap k n (MvPolynomial.X (i, j)))) =
        GeneralLinear.coordinateHopfAlgebraAlgEquiv K n
          (GeneralLinear.coordinateRingMap K n (MvPolynomial.X (i, j))) := by
    simpa using GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_apply.{u, v}
      k K n 1 (MvPolynomial.X (i, j))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, j, hji, rfl⟩ := (mem_definingRelationSet_iff k n y).mp hy
    exact (mem_definingRelationSet_iff K n _).mpr ⟨i, j, hji, hentry i j⟩
  · intro hx
    obtain ⟨i, j, hji, rfl⟩ := (mem_definingRelationSet_iff K n x).mp hx
    exact ⟨_, (mem_definingRelationSet_iff k n _).mpr ⟨i, j, hji, rfl⟩, hentry i j⟩

/-- The general-linear base-change isomorphism carries the scalar extension of the
upper-triangular defining ideal to the upper-triangular defining ideal over the new base ring. -/
@[simp]
theorem map_baseChangeHopfIdeal_definingHopfIdeal
    (k : Type u) (K : Type max u v) [CommRing k] [CommRing K] [Algebra k K] :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal k n)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n).hom.hom =
      definingHopfIdeal K n :=
  CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (definingHopfIdeal k n) (definingHopfIdeal K n)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K n)
    (definingHopfIdeal_toIdeal k n) (definingHopfIdeal_toIdeal K n)
    (image_definingRelationSet_baseChange k K)

/-- The upper-triangular subgroup of `GLₙ` is a Borel subgroup over every commutative
ring: it is smooth over the base and has Borel geometric fibers. -/
theorem isBorelOver_definingHopfIdeal (R : Type u) [CommRing R] (n : ℕ) :
    HopfIdeal.IsBorelOver R (GeneralLinear.coordinateHopfAlgebra R n) (definingHopfIdeal R n) := by
  refine HopfIdeal.IsBorelOver.mk ?_ fun k _ _ _ ↦ ?_
  · exact (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_coordinateHopfAlgebra n R)
  · let e : FiniteTypeCommHopfAlgCat.baseChange (K := k)
          (FiniteTypeCommHopfAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R n)) ≅
        FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n) :=
      ObjectProperty.isoMk _ (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R k n)
    exact HopfIdeal.IsBorelOverAlgClosed.of_map_eq e
      (map_baseChangeHopfIdeal_definingHopfIdeal R k)
      (isBorelOverAlgClosed_definingHopfIdeal k n)

variable (k n) in
/-- **The upper-triangular subgroup of `GLₙ` is a Borel subgroup over every field.** Its base
change to an algebraic closure is smooth, connected, solvable, and maximal among closed
subgroups with those properties. -/
theorem isBorel_definingHopfIdeal :
    HopfIdeal.IsBorel k (GeneralLinear.coordinateHopfAlgebra k n) (definingHopfIdeal k n) :=
  (isBorelOver_definingHopfIdeal k n).isBorel

end UpperTriangular

end

end TauCeti.GeneralLinear
