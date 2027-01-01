/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.Connected.Normal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.NormalSubgroup
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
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

So for every reduced affine group `G` of finite type over a perfect field the quotient `G ⧸ R_u(G)`
has reductive identity component. Over any field, having a reductive identity component is invariant
under isomorphisms and under extension of the base field, every reductive group has this property,
and a group with this property has trivial unipotent radical.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.identityComponent`: the identity component of a reductive
  group is reductive.
* `reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation`, in the namespace
  `TauCeti.FiniteTypeCommHopfAlgCat`: the identity component of a reduced finite-type group with
  trivial unipotent radical over a perfect field is reductive.
* `unipotentRadicalDefiningIdeal_eq_augmentation_of_identityComponent`, in the same namespace: over
  any field a finite-type group has trivial unipotent radical if its identity component has, for
  instance if the identity component is reductive.
* `reductive_identityComponent_coinvariants_unipotentRadical`, in the same namespace: over a perfect
  field the quotient of a reduced finite-type group by its unipotent radical has reductive identity
  component.
* `reductive_identityComponent_iff_of_iso` and `reductive_identityComponent_baseChange_iff`, in the
  same namespace: invariance under isomorphisms and under field extensions.
* `TauCeti.HopfIdeal.reductive_quotient_identityComponent_iff`: the identity component of a closed
  subgroup `N` of `G` is reductive as a closed subgroup of `G` exactly when it is reductive as the
  identity component of the group `N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§6.45–6.46 and 19.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- The identity component of a reductive group is reductive. (It is the whole group, since
reductive groups are connected.) -/
theorem TauCeti.reductiveCommHopfAlgProperty.identityComponent {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : reductiveCommHopfAlgProperty k H) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H) :=
  have := hH.smooth
  hH.quotient_of_isNormal _ HopfAlgebra.isNormal_identityComponentHopfIdeal
    (FiniteTypeCommHopfAlgCat.smooth_identityComponent H)
    (FiniteTypeCommHopfAlgCat.geometricallyConnected_identityComponent H)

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

/-- Over any field, the unipotent radical of a finite-type affine group is trivial if that of its
identity component is, for instance because the identity component is reductive. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation_of_identityComponent
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (h : unipotentRadicalDefiningIdeal (identityComponent H) =
      HopfIdeal.augmentation k (identityComponent H)) :
    unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  have hU := isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal H
  -- The unipotent radical is connected, so it lies in the identity component.
  have hle : HopfAlgebra.identityComponentHopfIdeal ≤ unipotentRadicalDefiningIdeal H := by
    have := hU.connectedSpace
    exact fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj _ x).mp <|
      HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
        (CommHopfAlgCat.mkQuotient H.obj _).hom (HopfIdeal.mem_toIdeal.mpr hx)
  have hmap := (unipotentRadicalDefiningIdeal_eq_augmentation_iff _).mp h _
    (HopfIdeal.IsUnipotentRadicalCandidate.of_isNormal_map_mkQuotient hle (hU.isNormal.map _)
      hU.geometricallyConnected hU.smoothUnipotent)
  rw [← HopfIdeal.comapOfSurjective_augmentation (CommHopfAlgCat.mkQuotient H.obj _).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _), ← hmap]
  exact (HopfIdeal.comapOfSurjective_map_mkBialgHom hle).symm

/-- Over a perfect field, the quotient `H ⧸ R_u(H)` of a reduced finite-type affine group by its
unipotent radical has reductive identity component. The group `H` may be disconnected. -/
theorem reductive_identityComponent_coinvariants_unipotentRadical
    {k : Type u} [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H] :
    reductiveCommHopfAlgProperty k (identityComponent
      ⟨CommHopfAlgCat.coinvariants (isNormal_unipotentRadicalDefiningIdeal H),
        (finiteTypeCommHopfAlgProperty_iff _).mpr
          (isNormal_unipotentRadicalDefiningIdeal H).finiteType_coinvariants⟩) := by
  have hN := isNormal_unipotentRadicalDefiningIdeal H
  have : IsReduced (CommHopfAlgCat.coinvariants hN) :=
    isReduced_of_injective (CommHopfAlgCat.coinvariantsι hN).hom
      (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective
  exact reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation
    ⟨CommHopfAlgCat.coinvariants hN, (finiteTypeCommHopfAlgProperty_iff _).mpr
      hN.finiteType_coinvariants⟩ (unipotentRadicalDefiningIdeal_coinvariants_eq_augmentation H)

/-- Isomorphic finite-type affine groups both have reductive identity component, or neither has. -/
theorem reductive_identityComponent_iff_of_iso {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (e : H ≅ K) :
    reductiveCommHopfAlgProperty k (identityComponent H) ↔
      reductiveCommHopfAlgProperty k (identityComponent K) := by
  have h : (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := K)).comapOfSurjective
      (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2 =
        HopfAlgebra.identityComponentHopfIdeal := by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective]
    exact HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff
      (.ofBijective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom))
  rw [identityComponent, ← h]
  exact (reductiveCommHopfAlgProperty k).prop_iff_of_iso (quotientIsoOfIso e _)

/-- **Reductivity of the identity component is invariant under every field extension.** -/
theorem reductive_identityComponent_baseChange_iff {k K : Type u} [Field k] [Field K] [Algebra k K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    reductiveCommHopfAlgProperty K (identityComponent (baseChange (K := K) H)) ↔
      reductiveCommHopfAlgProperty k (identityComponent H) := by
  rw [← reductiveCommHopfAlgProperty.baseChange_iff (K := K) (identityComponent H)]
  exact ((reductiveCommHopfAlgProperty K).prop_iff_of_iso (quotientBaseChangeIsoOfEq _ _
    CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal)).symm

end TauCeti.FiniteTypeCommHopfAlgCat

/-- The identity component of a closed subgroup `N` is reductive as a closed subgroup of the ambient
group exactly when the identity component of the group `N` is reductive. -/
theorem TauCeti.HopfIdeal.reductive_quotient_identityComponent_iff {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent) ↔
      reductiveCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.identityComponent (FiniteTypeCommHopfAlgCat.quotient H I)) :=
  (reductiveCommHopfAlgProperty k).prop_iff_of_iso
    (InducedCategory.isoMk I.identityComponentQuotientIso)
