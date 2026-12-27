/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Lie

/-!
# Unipotent subgroups of reductive groups in characteristic zero

Over a characteristic-zero field, a smooth normal unipotent closed subgroup of a reductive
affine group is trivial. Connectedness of the subgroup follows from unipotence, so it need
not be supplied separately. The subgroup can be defined over the original field; no
algebraically closed hypothesis is imposed.

This applies to normal unipotent kernels in commutative reductive groups, once those kernels
have been constructed as smooth closed subgroup schemes.

Over an algebraically closed field, normality can be replaced by a condition on the Lie algebra: a
unipotent closed subgroup of a reductive group is trivial if its Lie algebra is central in that of
the group. Being connected, the subgroup then lies in the centre of the group, so it is normal.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.eq_augmentation_of_isNormal_of_smoothUnipotent`: normal
  unipotent subgroups are trivial.
* `TauCeti.reductiveCommHopfAlgProperty.eq_augmentation_of_lieSubalgebra_le_center`: unipotent
  subgroups with central Lie algebra are trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_forall_lie_eq_zero`: the same for a unipotent subgroup of a
  closed subgroup `N` with reductive identity component, whose Lie algebra commutes with `Lie N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 14 and 19.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable {k : Type u} [Field k] [CharZero k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace reductiveCommHopfAlgProperty

/-- Every smooth normal unipotent closed subgroup of a reductive group in characteristic
zero is the identity subgroup, without a separate connectedness assumption. -/
theorem eq_augmentation_of_isNormal_of_smoothUnipotent
    (hH : reductiveCommHopfAlgProperty k H) (I : HopfIdeal k H) (hI : I.IsNormal)
    (hu : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    I = HopfIdeal.augmentation k H := by
  apply le_antisymm (HopfIdeal.le_augmentation k H I)
  rw [← hH.unipotentRadicalDefiningIdeal_eq_augmentation]
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le H I
    (HopfIdeal.IsUnipotentRadicalCandidate.mk hI hu.geometricallyConnected hu)

/-- Over an algebraically closed field of characteristic zero, a unipotent closed subgroup of a
reductive group whose Lie algebra is central in the ambient Lie algebra is trivial. -/
theorem eq_augmentation_of_lieSubalgebra_le_center [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H) {U : HopfIdeal k H}
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    (hle : U.lieSubalgebra (B := k) ≤
      (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toLieSubalgebra) :
    U = HopfIdeal.augmentation k H := by
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  rw [← FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center H] at hle
  have hcentral : U.IsCentral := (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).mono
    (HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected hU.geometricallyConnected hle)
  exact hH.eq_augmentation_of_isNormal_of_smoothUnipotent U hcentral.isNormal hU

end reductiveCommHopfAlgProperty

namespace HopfIdeal

/-- Over an algebraically closed field of characteristic zero, let `N` be a closed subgroup with
reductive identity component. A unipotent closed subgroup `U` of `N` whose tangent vectors commute
with those of `N` is trivial. -/
theorem eq_augmentation_of_forall_lie_eq_zero [IsAlgClosed k] {I U : HopfIdeal k H}
    (hI : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H I))) (hIU : I ≤ U)
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    (hlie : ∀ x ∈ U.lieSubalgebra (B := k), ∀ y ∈ I.lieSubalgebra (B := k), ⁅x, y⁆ = 0) :
    U = augmentation k H := by
  -- View `U` as a closed subgroup `V` of the identity component of `N`.
  have hle := identityComponent_le_of_le hIU hU.geometricallyConnected
  let f := CommHopfAlgCat.mkQuotient H.obj I.identityComponent
  have hf : Function.Surjective f.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  let V : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent) := U.map f.hom
  have hV : V.comapOfSurjective f.hom hf = U := comapOfSurjective_map_mkBialgHom hle
  let e := f.quotientIsoOfSurjective hf V
  rw [hV] at e
  have hVtriv : V = augmentation k _ := by
    refine (reductive_quotient_identityComponent_iff.mpr hI)
      |>.eq_augmentation_of_lieSubalgebra_le_center
      ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (InducedCategory.isoMk e) hU)
      fun x hx ↦ (LieModule.mem_maxTrivSubmodule k _ _ _).mpr fun y ↦ ?_
    have hy : I.identityComponent.quotientLieHom y ∈ I.lieSubalgebra (B := k) := by
      rw [← I.lieSubalgebra_identityComponent, ← quotientLieEquiv_apply_coe]
      exact Subtype.property _
    have hx' : I.identityComponent.quotientLieHom x ∈ U.lieSubalgebra (B := k) := by
      rw [← hV, quotientLieHom_apply]
      exact (derivationComp_mem_lieSubalgebra_comapOfSurjective_iff V f.hom hf x).mpr hx
    apply quotientLieHom_injective (B := k) I.identityComponent
    rw [_root_.map_zero, LieHom.map_lie, ← lie_skew, hlie _ hx' _ hy, neg_zero]
  rw [← hV, hVtriv, comapOfSurjective_augmentation]

end HopfIdeal

end TauCeti
