/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.TorusCentralizer
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Central subgroups of reductive groups are of multiplicative type

Let `G = Spec H` be a reductive group over a field `k`, of any characteristic. A central subgroup
scheme of `G` centralizes every split maximal torus `T`, and `C_G(T) = T`, so it lies in `T`. Since
a maximal torus splits over an algebraic closure of `k`, every central subgroup scheme of `G` is of
multiplicative type. In particular the scheme-theoretic center `Z(G)` is of multiplicative type.

The center need not be smooth: in characteristic `p` the center of `SL_p` is `μ_p`.

## Main declarations

* `TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`: a central subgroup scheme of a
  reductive group lies in every split maximal torus.
* `TauCeti.reductiveCommHopfAlgProperty.multiplicativeType_quotient`: a central subgroup scheme of a
  reductive group is of multiplicative type.
* `TauCeti.reductiveCommHopfAlgProperty.multiplicativeType_center`: **the center of a reductive
  group over a field is of multiplicative type.**

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
* B. Conrad, *Reductive group schemes*, Theorem 3.3.4.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {k : Type u} [Field k]

/-- **A central subgroup scheme of a reductive group lies in every split maximal torus.** -/
theorem SplitMaximalTorus.definingIdeal_le_of_isCentral {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {r : ℕ} (T : SplitMaximalTorus k H r)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {I : HopfIdeal k H} (hI : I.IsCentral) : T.definingIdeal ≤ I := by
  rw [← T.centralizerHopfIdeal_eq_definingIdeal hH]
  refine le_trans ?_ ((CommHopfAlgCat.centerDefiningIdeal_le_iff H I).mpr hI)
  rw [CommHopfAlgCat.centerDefiningIdeal_eq_centralizerHopfIdeal]
  exact BialgHom.centralizerHopfIdeal_comp_le (BialgHom.id k H) T.coordinateMap.hom

namespace reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A central subgroup scheme of a reductive group over a field is of multiplicative type**, in
every characteristic. -/
theorem multiplicativeType_quotient (hH : reductiveCommHopfAlgProperty k H)
    {I : HopfIdeal k H.obj} (hI : I.IsCentral) :
    multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) := by
  let K := AlgebraicClosure k
  let IK := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  -- The base change of the closed subgroup is the closed subgroup of the base change.
  let e : FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) IK ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient H I) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)
  rw [multiplicativeTypeCommHopfAlgProperty_iff]
  refine (DiagonalizableGroup.groupLikeSpannedProperty K).prop_of_iso e ?_
  -- Over `K` it is a closed subgroup of a split maximal torus.
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := K)
    (H := (FiniteTypeCommHopfAlgCat.baseChange (K := K) H).obj)
  have hle : T.definingIdeal ≤ IK := T.definingIdeal_le_of_isCentral (hH.baseChange (K := K))
    ((CommHopfAlgCat.isCentral_baseChangeHopfIdeal_iff (K := K) I).mpr hI)
  exact DiagonalizableGroup.groupLikeSpannedProperty.of_surjective K
    (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      T.definingIdeal) _
    (ObjectProperty.homMk (CommHopfAlgCat.quotientMapOfLe _ hle))
    (CommHopfAlgCat.quotientMapOfLe_surjective _ hle)
    (T.splitTorus_quotient.groupLikeSpanned K _)

/-- **The center of a reductive group over a field is of multiplicative type**, in every
characteristic. -/
theorem multiplicativeType_center (hH : reductiveCommHopfAlgProperty k H) :
    multiplicativeTypeCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H.obj)) :=
  hH.multiplicativeType_quotient (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj)

end reductiveCommHopfAlgProperty

end TauCeti
