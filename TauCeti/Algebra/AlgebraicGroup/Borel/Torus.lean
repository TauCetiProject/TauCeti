/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Torus
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Tori contained in Borel subgroups

Every torus in a finite-type affine group over an algebraically closed field is contained in a
Borel subgroup. The coordinate-ring order is contravariant: if `I` defines the torus and `J`
defines the Borel, containment is the inequality `J ≤ I`.

Over an arbitrary field, a Borel containing a given torus need not descend to the ground field.
The geometric form therefore base-changes both the ambient group and the torus ideal to an
algebraic closure, then constructs a Borel there.

Conversely, a Borel subgroup that happens to be a torus is a maximal torus, over every field: a
torus containing it is smooth, geometrically connected and geometrically solvable.

In an affine group all of whose geometric points are semisimple, every smooth, geometrically
connected, geometrically solvable closed subgroup is a torus. Over an algebraically closed field
the Borel subgroups of such a group are therefore exactly its maximal tori.

## Main declarations

* `TauCeti.HopfIdeal.exists_isBorelOverAlgClosed_le_of_torus`: every torus over an algebraically
  closed field is contained in a Borel subgroup.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le`: every maximal torus over an
  algebraically closed field is contained in a Borel subgroup.
* `TauCeti.HopfIdeal.exists_geometricBorel_le_baseChangeHopfIdeal_of_torus`: after passage to an
  algebraic closure, every torus is contained in a Borel subgroup of the geometric fibre.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isMaximalTorus_of_torus` and
  `TauCeti.HopfIdeal.IsBorel.isMaximalTorus_of_torus`: a Borel subgroup that is a torus is a
  maximal torus, over an algebraically closed field and over an arbitrary field.
* `TauCeti.HopfIdeal.IsBorelCandidate.torus_of_geometricallySemisimplePoints`: in a group whose
  geometric points are semisimple, every smooth, geometrically connected, geometrically solvable
  closed subgroup is a torus.
* `TauCeti.HopfIdeal.isBorelOverAlgClosed_iff_isMaximalTorus_of_geometricallySemisimplePoints`:
  in such a group over an algebraically closed field, Borel subgroups and maximal tori coincide.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.6 and §17.a.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.1.
* T. A. Springer, *Linear Algebraic Groups*, §6.2.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §19.3 and Exercise 21.4.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal

variable {k : Type u} [Field k]

/-- **Every torus over an algebraically closed field is contained in a Borel subgroup.**

In Hopf-ideal order, `J ≤ I` means that the closed subgroup cut out by `J` contains the torus
cut out by `I`. -/
theorem exists_isBorelOverAlgClosed_le_of_torus [IsAlgClosed k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ J : HopfIdeal k H, J ≤ I ∧ IsBorelOverAlgClosed k H J := by
  obtain ⟨J, hJI, hJ⟩ := exists_minimal_isBorelCandidate_le H
    (HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hI)
  exact ⟨J, hJI, (isBorelOverAlgClosed_iff k H J).mpr ⟨inferInstance, hJ⟩⟩

namespace IsMaximalTorus

/-- Every maximal torus over an algebraically closed field is contained in a Borel subgroup. -/
theorem exists_isBorelOverAlgClosed_le [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hI : IsMaximalTorus k H.obj I) :
    ∃ J : HopfIdeal k H, J ≤ I ∧ IsBorelOverAlgClosed k H J := by
  apply exists_isBorelOverAlgClosed_le_of_torus H
  exact (isMaximalTorus_iff k H.obj I).mp hI |>.1

end IsMaximalTorus

/-- **After passage to an algebraic closure, every torus is contained in a Borel subgroup.**

The returned ideal is a Borel subgroup of the geometric fibre and contains the base change of the
given torus. No descent of that Borel to the ground field is asserted. -/
theorem exists_geometricBorel_le_baseChangeHopfIdeal_of_torus
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    let K := AlgebraicClosure k
    let H' := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
    let I' := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
    ∃ J : HopfIdeal K H', J ≤ I' ∧ IsBorelOverAlgClosed K H' J := by
  let K := AlgebraicClosure k
  let H' := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let I' := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  let qIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) I
  have hsplit : splitTorusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (FiniteTypeCommHopfAlgCat.quotient H I)) := by
    rw [torusCommHopfAlgProperty_iff] at hI
    rw [splitTorusCommHopfAlgProperty_iff]
    exact hI
  have hsplit' : splitTorusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H' I') :=
    (splitTorusCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk (finiteTypeCommHopfAlgProperty K) qIso.symm) hsplit
  exact exists_isBorelOverAlgClosed_le_of_torus H'
    (splitTorusCommHopfAlgProperty.torus K _ hsplit')

/-- **A Borel subgroup over an algebraically closed field that is a torus is a maximal torus.**
A torus containing it is smooth, connected and solvable, hence equal to it. -/
theorem IsBorelOverAlgClosed.isMaximalTorus_of_torus
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hI : IsBorelOverAlgClosed k H I)
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    IsMaximalTorus k H.obj I :=
  (isMaximalTorus_iff k H.obj I).mpr ⟨hT, fun _ hJ hJI ↦
    ((isBorelOverAlgClosed_iff k H I).mp hI).2.le_of_le
      (HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hJ) hJI⟩

/-- **A Borel subgroup over an arbitrary field that is a torus is a maximal torus.**

A torus containing it is a Borel candidate, and remains one over an algebraic closure, where the
Borel subgroup is maximal among Borel candidates. The resulting containment descends to the
ground field. -/
theorem IsBorel.isMaximalTorus_of_torus {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {I : HopfIdeal k H} (hI : IsBorel k H I)
    (hT : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I)) :
    IsMaximalTorus k H I := by
  refine (isMaximalTorus_iff k H I).mpr ⟨hT, fun J hJ hJI ↦ ?_⟩
  have hIK := ((isBorelOverAlgClosed_iff _ _ _).mp
    ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI)).2
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff
    (algebraMap k (AlgebraicClosure k)).injective).mp
      (hIK.le_of_le (HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hJ).baseChange
        (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI))

section SemisimplePoints

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- **In an affine group whose geometric points are all semisimple, every smooth, geometrically
connected, geometrically solvable closed subgroup is a torus.**

The closed subgroup inherits semisimplicity of its geometric points, and a smooth geometrically
connected group with solvable, semisimple geometric points is a torus. -/
theorem IsBorelCandidate.torus_of_geometricallySemisimplePoints
    (hI : IsBorelCandidate k H I)
    (hH : geometricallySemisimplePointsCommHopfAlgProperty k H.obj) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) := by
  let _ : Algebra.IsGeometricallyReduced k (FiniteTypeCommHopfAlgCat.quotient H I) :=
    (geometricallyReducedCommHopfAlgProperty_of_smooth k _ hI.smooth).isGeometricallyReduced
  exact (torusCommHopfAlgProperty_iff_geometricallySolvable_and_geometricallySemisimplePoints _
    hI.geometricallyConnected).mpr ⟨hI.geometricallySolvable,
      geometricallySemisimplePointsCommHopfAlgProperty_of_surjective k
        (CommHopfAlgCat.mkQuotient H.obj I) (CommHopfAlgCat.mkQuotient_surjective H.obj I) hH⟩

/-- In an affine group whose geometric points are all semisimple, the smooth, geometrically
connected, geometrically solvable closed subgroups are exactly the torus closed subgroups. -/
theorem isBorelCandidate_iff_torus_of_geometricallySemisimplePoints
    (hH : geometricallySemisimplePointsCommHopfAlgProperty k H.obj) :
    IsBorelCandidate k H I ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  ⟨fun hI ↦ hI.torus_of_geometricallySemisimplePoints hH,
    HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate⟩

/-- **In an affine group over an algebraically closed field whose geometric points are all
semisimple, the Borel subgroups are exactly the maximal tori.** -/
theorem isBorelOverAlgClosed_iff_isMaximalTorus_of_geometricallySemisimplePoints [IsAlgClosed k]
    (hH : geometricallySemisimplePointsCommHopfAlgProperty k H.obj) :
    IsBorelOverAlgClosed k H I ↔ IsMaximalTorus k H.obj I := by
  -- Borel candidates and tori are the same closed subgroups, so they have the same minimal ones.
  have hP : IsBorelCandidate k H =
      fun J ↦ torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) :=
    funext fun _ ↦ propext (isBorelCandidate_iff_torus_of_geometricallySemisimplePoints hH)
  rw [isBorelOverAlgClosed_iff, and_iff_right ‹IsAlgClosed k›, hP, isMaximalTorus_iff]
  rfl

end SemisimplePoints

end HopfIdeal

end

end TauCeti
