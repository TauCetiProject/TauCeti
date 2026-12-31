/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.BaseChange

/-!
# Borel candidates under field extension

The three conditions defining a Borel candidate — smoothness, geometric connectedness and
geometric solvability of the coordinate quotient — are preserved by and descend along field
extensions. Consequently, a Borel subgroup over an arbitrary field, whose base change to an
algebraic closure is a maximal Borel candidate, is in particular a Borel candidate over the ground
field, and a Borel candidate over a field is one on every geometric fiber.

Each of the three conditions descends by its own mechanism. Smoothness descends along the
faithfully flat field extension `k → K`, by
`TauCeti.smoothCommHopfAlgProperty_quotient_baseChange_iff`. Geometric connectedness and geometric
solvability are stated in terms of geometric points, and are reflected by an arbitrary field
extension. In all three cases the coordinate quotient of the base-changed ideal is identified with
the base change of the coordinate quotient by `CommHopfAlgCat.quotientBaseChangeIso`.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelCandidate.baseChange`: Borel candidatehood is preserved by field
  extension.
* `TauCeti.HopfIdeal.IsBorelCandidate.of_baseChange`: Borel candidatehood descends along a field
  extension.
* `TauCeti.HopfIdeal.IsBorel.isBorelCandidate`: a Borel subgroup over an arbitrary field is a
  Borel candidate over that field.
* `TauCeti.HopfIdeal.IsBorel.map_of_le`: a Borel subgroup over an arbitrary field is a Borel
  subgroup of every closed subgroup containing it.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§17.a and 1.h.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.21.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal.IsBorelCandidate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {I : HopfIdeal k H}

/-- Borel candidatehood is preserved by field extension. -/
theorem baseChange
    (hI : IsBorelCandidate k ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) :
    IsBorelCandidate K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  let qIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) I
  refine IsBorelCandidate.mk ?_ ?_ ?_
  · exact (smoothCommHopfAlgProperty_quotient_baseChange_iff I).mpr hI.smooth
  · apply (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso qIso.symm
    exact geometricallyConnectedCommHopfAlgProperty.baseChange k K _ hI.geometricallyConnected
  · apply (geometricallySolvablePointsCommHopfAlgProperty K).prop_of_iso qIso.symm
    exact geometricallySolvablePointsCommHopfAlgProperty.baseChange
      (CommHopfAlgCat.quotient H I) hI.geometricallySolvable

/-- Borel candidatehood descends along a field extension. -/
theorem of_baseChange
    (hI : IsBorelCandidate K
      (FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)) :
    IsBorelCandidate k ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I := by
  let H' : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  let qIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) I
  refine IsBorelCandidate.mk ?_ ?_ ?_
  · exact (smoothCommHopfAlgProperty_quotient_baseChange_iff I).mp hI.smooth
  · apply geometricallyConnectedCommHopfAlgProperty.of_baseChange k K
      (FiniteTypeCommHopfAlgCat.quotient H' I).obj
    exact (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
      qIso hI.geometricallyConnected
  · apply geometricallySolvablePointsCommHopfAlgProperty.of_baseChange
      (K := K) (FiniteTypeCommHopfAlgCat.quotient H' I).obj
    exact (geometricallySolvablePointsCommHopfAlgProperty K).prop_of_iso
      qIso hI.geometricallySolvable

end HopfIdeal.IsBorelCandidate

namespace HopfIdeal.IsBorel

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
variable {I : HopfIdeal k H}

/-- A Borel subgroup over an arbitrary field is a Borel candidate over that field: its quotient
is smooth, geometrically connected, and geometrically solvable. -/
theorem isBorelCandidate (hI : IsBorel k H I) :
    IsBorelCandidate k ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I := by
  have hIK : IsBorelCandidate (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) I) :=
    ((isBorelOverAlgClosed_iff _ _ _).mp
      ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI)).2.1
  exact hIK.of_baseChange

/-- A Borel subgroup of `G` over an arbitrary field contained in the closed subgroup cut out by `S`
is a Borel subgroup of that closed subgroup. Hopf ideal order reverses inclusion of the represented
subgroups. -/
theorem map_of_le {H : FiniteTypeCommHopfAlgCat.{u, u} k} {S I : HopfIdeal k H}
    (hI : IsBorel k H.obj I) (hSI : S ≤ I) :
    IsBorel k (FiniteTypeCommHopfAlgCat.quotient H S).obj
      (I.map (Bialgebra.Quotient.mkBialgHom S.toIdeal)) := by
  refine (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mpr ?_
  have hI := (isBorel_iff_isBorelOverAlgClosed_baseChange _ _ _).mp hI
  let f : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H ⟶
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.quotient H S) :=
    ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj S))
  refine IsBorelOverAlgClosed.of_comapOfSurjective f
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ S)) ?_
  have h := CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective (K := AlgebraicClosure k)
    (I.map (Bialgebra.Quotient.mkBialgHom S.toIdeal)) (CommHopfAlgCat.mkQuotient H.obj S)
    (CommHopfAlgCat.mkQuotient_surjective _ S)
  simp only [CommHopfAlgCat.hom_mkQuotient, comapOfSurjective_map_mkBialgHom hSI] at h
  exact h ▸ hI

end HopfIdeal.IsBorel

end

end TauCeti
