/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
public import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Reduction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Contraction
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Borel subgroups and reduction

Over a perfect field the nilradical of a commutative Hopf algebra is a Hopf ideal.
Every Borel candidate is smooth, hence reduced, so it factors through the reduction.
Consequently a finite-type affine group and its reduction have the same Borel subgroups
over an algebraically closed field. Combined with the identity-component comparison,
this passes Borel subgroups to a reduced connected ambient group.

Over a perfect field that need not be algebraically closed, every Borel candidate of every
extension of the ground field lies in the base change of the identity component of the reduction,
which is a smooth connected group over the ground field.

The proof uses `HopfIdeal.reduction_le_of_isReduced_quotient` and the surjective-coordinate
comparison in `Borel.Subgroup`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §11.4.
* J. S. Milne, *Algebraic Groups* (2017), §17.a.
-/

public section

open TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k] [PerfectField k]
variable {H : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- Every smooth, geometrically connected, geometrically solvable closed subgroup of an affine group
`G` of finite type over a perfect field lies in the identity component `(G_red)°` of the reduction
of `G`. The inequality is reversed on defining ideals. -/
theorem IsBorelCandidate.identityComponent_reduction_le {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H} (hI : IsBorelCandidate k H I) :
    (reduction k H).identityComponent ≤ I := by
  have : IsReduced (H ⧸ I.toIdeal) := isReduced_of_smoothCommHopfAlgProperty hI.smooth
  exact identityComponent_le_of_le (reduction_le_of_isReduced_quotient k H I)
    hI.geometricallyConnected

/-- Let `G` be an affine group of finite type over a perfect field `k` and `K` an extension field of
`k`. Every smooth, geometrically connected, geometrically solvable closed subgroup of `G_K` lies in
the base change of `(G_red)°`, a closed subgroup which is defined over `k`. -/
theorem IsBorelCandidate.baseChangeHopfIdeal_identityComponent_reduction_le
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {K : Type u} [Field K] [Algebra k K]
    {I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)}
    (hI : IsBorelCandidate K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) I) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (reduction k H).identityComponent ≤ I := by
  have : IsReduced ((K ⊗[k] H) ⧸ I.toIdeal) := isReduced_of_smoothCommHopfAlgProperty hI.smooth
  let f (_ : Unit) : CommHopfAlgCat.baseChange (K := K) H.obj ⟶ CommHopfAlgCat.quotient _ I :=
    CommHopfAlgCat.mkQuotient _ I
  have hf (J : HopfIdeal k H) : CommHopfAlgCat.baseChangeHopfIdeal (K := K) J ≤ I ↔
      J ≤ CommHopfAlgCat.contractHopfIdeal (CommHopfAlgCat.commonKernelHopfIdeal f) := by
    rw [CommHopfAlgCat.le_contractHopfIdeal_commonKernelHopfIdeal_iff, ← toIdeal_le_toIdeal,
      ← CommHopfAlgCat.mkQuotient_ker _ I]
    exact (forall_const Unit).symm
  -- The smallest closed `k`-subgroup whose base change contains the one cut out by `I` is
  -- geometrically connected and lies in the reduction of `G`.
  exact (hf _).mpr (identityComponent_le_of_le
    ((hf _).mp (CommHopfAlgCat.baseChangeHopfIdeal_reduction_le_of_isReduced_quotient I))
    (geometricallyConnectedCommHopfAlgProperty_quotient_contractHopfIdeal_commonKernelHopfIdeal
      f fun _ ↦ hI.geometricallyConnected))

/-- A closed subgroup of the reduction is Borel there exactly when it is Borel in the
original affine group. The statement also applies to nonreduced ambient groups. -/
theorem isBorelOverAlgClosed_comap_reduction_iff
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H (reduction k H))) :
    IsBorelOverAlgClosed k H
      (J.comapOfSurjective (Bialgebra.Quotient.mkBialgHom (reduction k H).toIdeal)
        (Bialgebra.Quotient.mkBialgHom_surjective _)) ↔
      IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H (reduction k H)) J := by
  apply isBorelOverAlgClosed_comapOfSurjective_iff
    (FiniteTypeCommHopfAlgCat.mkQuotient H (reduction k H))
  intro I hI
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) :=
    (smoothCommHopfAlgProperty_iff _).mp hI.smooth
  let _ : IsReduced (H ⧸ I.toIdeal) := isReduced_of_smooth k _
  apply (toIdeal_le_toIdeal).mp
  exact (kerOfSurjective_toIdeal _ _).le.trans
    ((FiniteTypeCommHopfAlgCat.mkQuotient_ker _ _).le.trans
      ((toIdeal_le_toIdeal).mpr (reduction_le_of_isReduced_quotient k H I)))

end TauCeti.HopfIdeal
