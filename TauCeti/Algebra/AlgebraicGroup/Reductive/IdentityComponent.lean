/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.Connected.Normal
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.NormalSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Reductivity of the identity component

Let `G` be a reduced affine group of finite type over a perfect field, not assumed to be connected.
If the unipotent radical of `G` is trivial, then the identity component of `G` is reductive.

Over a perfect field the unipotent radical commutes with extension to the algebraic closure, so the
geometric unipotent radical of `G` is trivial. The identity component is a normal subgroup, so its
geometric unipotent radical is trivial too.

## Main results

* `reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation`, in the namespace
  `TauCeti.FiniteTypeCommHopfAlgCat`: the identity component of a reduced finite-type group with
  trivial unipotent radical over a perfect field is reductive.
* `TauCeti.FiniteTypeCommHopfAlgCat.reductive_identityComponent_baseChange_iff`: the identity
  component of `G` is reductive exactly when it is so after an extension of the base field.
* `TauCeti.HopfIdeal.reductive_quotient_identityComponent_iff`: the identity component of a closed
  subgroup `N` of `G` is reductive as a closed subgroup of `G` exactly when it is reductive as the
  identity component of the group `N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46 and 19.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti.FiniteTypeCommHopfAlgCat

/-- Over a perfect field, the identity component of a reduced finite-type affine group with trivial
unipotent radical is reductive, in every characteristic. -/
theorem reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation
    {k : Type u} [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H]
    (h : unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H) :
    reductiveCommHopfAlgProperty k (identityComponent H) := by
  let _ : IsReduced (baseChange (K := AlgebraicClosure k) H) :=
    inferInstanceAs (IsReduced (AlgebraicClosure k ⊗[k] H))
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation]
  exact ⟨(smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _),
    geometricallyConnected_identityComponent H,
    H.unipotentRadicalDefiningIdeal_baseChange_quotient_eq_augmentation_of_isNormal _
      HopfAlgebra.isNormal_identityComponentHopfIdeal
      ((unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff H).mpr h)⟩

/-- **The formation of the reductive identity component commutes with extension of the base field.**
The identity component of `G` is reductive if and only if that of `G_K` is. -/
theorem reductive_identityComponent_baseChange_iff {k K : Type u} [Field k] [Field K] [Algebra k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    reductiveCommHopfAlgProperty K (identityComponent (baseChange (K := K) H)) ↔
      reductiveCommHopfAlgProperty k (identityComponent H) := by
  rw [← reductiveCommHopfAlgProperty.baseChange_iff (K := K) (identityComponent H)]
  have e := CommHopfAlgCat.quotientBaseChangeIso (K := K)
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))
  rw [CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal] at e
  exact (reductiveCommHopfAlgProperty K).prop_iff_of_iso
    (X := identityComponent (baseChange (K := K) H))
    (Y := baseChange (K := K) (identityComponent H))
    (CategoryTheory.ObjectProperty.isoMk _ e)

end TauCeti.FiniteTypeCommHopfAlgCat

/-- The identity component of a closed subgroup `N` is reductive as a closed subgroup of the ambient
group exactly when the identity component of the group `N` is reductive. -/
theorem TauCeti.HopfIdeal.reductive_quotient_identityComponent_iff {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent) ↔
      reductiveCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.identityComponent (FiniteTypeCommHopfAlgCat.quotient H I)) :=
  (reductiveCommHopfAlgProperty k).prop_iff_of_iso
    (CategoryTheory.InducedCategory.isoMk I.identityComponentQuotientIso)
