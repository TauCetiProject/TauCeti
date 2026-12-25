/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Conjugate diagonalizable subgroups and their characters

A conjugation carrying one closed diagonalizable subgroup onto another induces an
isomorphism of their character groups. Pulling a point back along this isomorphism
agrees with conjugation, for points over every commutative algebra. This compares
coordinates on split maximal tori even when their character groups use different
index types.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

variable {R H X Y : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]

/-- For conjugate closed embeddings of two diagonalizable groups, the conjugating
element identifies their characters. The same identification works on all points
over commutative algebras over the base. -/
theorem exists_mulEquiv_of_kerOfSurjective_eq_conjugate
    (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
    (hπ : Function.Surjective π) (hι : Function.Surjective ι) (g : WithConv (H →ₐ[R] R))
    (h : HopfIdeal.kerOfSurjective ι hι = (HopfIdeal.kerOfSurjective π hπ).conjugate g) :
    ∃ u : Y ≃* X, ∀ (A : Type*) [CommSemiring A] [Algebra R A] (t : X →* Aˣ),
      ι.mapDomain (pointsMulEquiv.symm (t.comp u.toMonoidHom)) =
        AlgHom.mapValue (Algebra.ofId R A) g * π.mapDomain (pointsMulEquiv.symm t) *
          (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  let e := (HopfIdeal.kerLiftBialgEquiv ι hι).symm.trans
    ((HopfIdeal.quotientConjugationEquiv _ _ g h).trans (HopfIdeal.kerLiftBialgEquiv π hπ))
  let u : Y ≃* X :=
    ((MonoidAlgebra.groupLikeEquiv R (H := Y)).symm.trans e.mapGroupLike).trans
      (MonoidAlgebra.groupLikeEquiv R (H := X))
  have hu : u.toMonoidHom = MonoidAlgebra.mapDomainBialgHomPreimage R e.toBialgHom := by
    ext y
    symm
    apply (MonoidAlgebra.mapDomainBialgHomPreimage_apply_eq_iff R _ _ _).mpr
    unfold u
    rw [BialgEquiv.coe_toBialgHom, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      MulEquiv.trans_apply, MonoidAlgebra.single_groupLikeEquiv, one_smul,
      BialgEquiv.val_mapGroupLike, MonoidAlgebra.val_groupLikeEquiv_symm]
  refine ⟨u, ?_⟩
  intro A _ _ t
  rw [← pointsMap_pointsMulEquiv_symm_apply, pointsMap, hu,
    MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
    ← HopfAlgebra.comp_pointConjugationAlgHom]
  apply ofConv_injective
  ext x
  unfold e
  rw [ofConv_toConv, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, BialgEquiv.coe_toBialgHom,
    BialgEquiv.trans_apply, HopfIdeal.kerLiftBialgEquiv_symm_apply, BialgEquiv.trans_apply,
    HopfIdeal.quotientConjugationEquiv_mk, HopfIdeal.kerLiftBialgEquiv_apply,
    HopfIdeal.kerLiftBialgHom_mk]

end TauCeti.DiagonalizableGroup
