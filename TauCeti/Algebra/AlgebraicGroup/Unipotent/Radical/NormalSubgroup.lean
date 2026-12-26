/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Unipotent radicals of normal closed subgroups

Over an algebraically closed field, the unipotent radical of a normal closed subgroup of a
reduced finite-type affine group is normal in the ambient group. Consequently it lies in the
ambient unipotent radical. In particular, triviality of the ambient radical implies triviality
of the subgroup's radical, without any smoothness or connectedness assumption on that subgroup.
Over an arbitrary field, the same holds for the geometric unipotent radicals, because the quotient
by a Hopf ideal commutes with base change.

Conjugation restricts to an automorphism of the normal subgroup, and isomorphism invariance of
the unipotent radical makes its radical stable under that automorphism. Reducedness of the
ambient group and smoothness of the radical allow rational-point stability to detect
scheme-theoretic normality. The argument uses the quotient-isomorphism interface in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic` and the radical invariance in
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism`.

## References

* A. Borel, *Linear Algebraic Groups*, §11.21.
* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46 and 19.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H]
variable (I : HopfIdeal k H)

/-- The unipotent radical of a normal closed subgroup of a reduced finite-type affine group
over an algebraically closed field is normal in the ambient group. -/
theorem isNormal_unipotentRadical_of_isNormal (hI : I.IsNormal) :
    I.unipotentRadical.IsNormal := by
  let N := quotient H I
  let q := CommHopfAlgCat.mkQuotient H.obj I
  let R := unipotentRadicalDefiningIdeal N
  let J := I.unipotentRadical
  -- The ambient presentation of the radical is smooth.
  let _ : Algebra.Smooth k (CommHopfAlgCat.quotient H.obj J) :=
    ((smoothUnipotentCommHopfAlgProperty_iff k (quotient H J)).mp
      (HopfIdeal.smoothUnipotent_unipotentRadical I)).1
  let _ : IsReduced (CommHopfAlgCat.quotient H.obj J) := isReduced_of_smooth k _
  apply HopfIdeal.isNormal_of_forall_le_conjugate
  intro g x hx
  -- Restrict ambient conjugation to the normal subgroup, then use invariance of its radical.
  let e := _root_.CommHopfAlgCat.isoMk (HopfAlgebra.pointConjugationBialgEquiv g)
  have hstable : I.comapOfSurjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).2 = I := by
    have hconj : I.conjugate g = I := by
      apply le_antisymm
      · have hle := HopfIdeal.conjugate_mono g (hI.le_conjugate g⁻¹)
        simpa using hle
      · exact hI.le_conjugate g
    exact (HopfIdeal.conjugate_eq_comapOfSurjective I g).symm.trans hconj
  let eN : N ≅ N := ObjectProperty.isoMk _
    (CommHopfAlgCat.quotientIsoOfComapEq e I hstable)
  have hR := comapOfSurjective_unipotentRadicalDefiningIdeal eN
  have hpres : toBialgHom eN.hom (q.hom x) ∈ R := by
    have hmem : q.hom x ∈ R.comapOfSurjective (toBialgHom eN.hom)
        (ConcreteCategory.bijective_of_isIso eN.hom).2 := by
      rw [hR]
      exact (HopfIdeal.mem_unipotentRadical I x).mp hx
    exact HopfIdeal.mem_comapOfSurjective.mp hmem
  have hcomm := congrArg (fun f ↦ f.hom x)
    (CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom e I hstable)
  rw [CommHopfAlgCat.comp_apply, CommHopfAlgCat.comp_apply] at hcomm
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_unipotentRadical]
  -- The quotient automorphism is induced by point conjugation; its public commuting equation
  -- identifies the underlying bialgebra map without unfolding either quotient construction.
  have hc : e.hom.hom x = HopfAlgebra.pointConjugationAlgHom g x :=
    DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) x
  rw [← hc, ← hcomm]
  exact hpres

/-- The unipotent radical of a normal closed subgroup lies in the ambient unipotent radical.
The inclusion is reversed on defining Hopf ideals. -/
theorem unipotentRadicalDefiningIdeal_le_unipotentRadical (hI : I.IsNormal) :
    unipotentRadicalDefiningIdeal H ≤ I.unipotentRadical := by
  apply unipotentRadicalDefiningIdeal_le
  exact .mk (isNormal_unipotentRadical_of_isNormal H I hI)
    (HopfIdeal.geometricallyConnected_unipotentRadical I)
    (HopfIdeal.smoothUnipotent_unipotentRadical I)

/-- A normal closed subgroup of a reduced finite-type affine group with trivial unipotent
radical also has trivial unipotent radical, over an algebraically closed field. -/
theorem unipotentRadicalDefiningIdeal_quotient_eq_augmentation_of_isNormal (hI : I.IsNormal)
    (hH : unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H) :
    unipotentRadicalDefiningIdeal (quotient H I) = HopfIdeal.augmentation k (quotient H I) := by
  apply le_antisymm (HopfIdeal.le_augmentation k _ _)
  rw [← HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff
    (CommHopfAlgCat.mkQuotient H.obj I).hom
    (CommHopfAlgCat.mkQuotient_surjective H.obj I), HopfIdeal.comapOfSurjective_augmentation]
  rw [← hH]
  intro x hx
  exact HopfIdeal.mem_comapOfSurjective.mpr
    ((HopfIdeal.mem_unipotentRadical I x).mp
      (unipotentRadicalDefiningIdeal_le_unipotentRadical H I hI hx))

omit [IsAlgClosed k] [IsReduced H] in
/-- Over any field, a normal closed subgroup of a geometrically reduced finite-type affine group
with trivial geometric unipotent radical also has trivial geometric unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_baseChange_quotient_eq_augmentation_of_isNormal
    [IsReduced (baseChange (K := AlgebraicClosure k) H)] (hI : I.IsNormal)
    (hH : unipotentRadicalDefiningIdeal (baseChange (K := AlgebraicClosure k) H) =
      HopfIdeal.augmentation (AlgebraicClosure k) (baseChange (K := AlgebraicClosure k) H)) :
    unipotentRadicalDefiningIdeal (baseChange (K := AlgebraicClosure k) (quotient H I)) =
      HopfIdeal.augmentation (AlgebraicClosure k)
        (baseChange (K := AlgebraicClosure k) (quotient H I)) := by
  let K := AlgebraicClosure k
  let J := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  let e : quotient (baseChange (K := K) H) J ≅ baseChange (K := K) (quotient H I) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)
  rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff
    (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2,
    comapOfSurjective_unipotentRadicalDefiningIdeal, HopfIdeal.comapOfSurjective_augmentation]
  exact unipotentRadicalDefiningIdeal_quotient_eq_augmentation_of_isNormal
    (baseChange (K := K) H) J (CommHopfAlgCat.isNormal_baseChangeHopfIdeal hI) hH

end

end TauCeti.FiniteTypeCommHopfAlgCat
