/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Transport of characters under conjugacy

Let `π` and `ι` present closed subgroups `D(X)` and `D(Y)` of `Spec H` over a commutative
ring with connected prime spectrum. If `D(Y) = g D(X) g⁻¹`, conjugation by `g` pulls
characters back from `Y` to `X`. Connectedness lets us recover the characters as the
group-like elements of the two group algebras.

The coordinate equation characterizes the isomorphism `u : Y ≃* X`. For any commutative
algebra `A` and any point `t : X →* Aˣ`, the point `t ∘ u` of `D(Y)` is the conjugate
of the point `t` of `D(X)` by the image of `g`.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (ι : H →ₐc[R] MonoidAlgebra R Y)
  (hπ : Function.Surjective π) (hι : Function.Surjective ι) (g : WithConv (H →ₐ[R] R))
  (h : HopfIdeal.kerOfSurjective ι hι = (HopfIdeal.kerOfSurjective π hπ).conjugate g)

private noncomputable def conjugateCoordinateEquiv :
    MonoidAlgebra R Y ≃ₐc[R] MonoidAlgebra R X :=
  (HopfIdeal.kerLiftBialgEquiv ι hι).symm.trans
    ((HopfIdeal.quotientConjugationEquiv _ _ g h).trans (HopfIdeal.kerLiftBialgEquiv π hπ))

private theorem conjugateCoordinateEquiv_apply (x : H) :
    conjugateCoordinateEquiv π ι hπ hι g h (ι x) = π (HopfAlgebra.pointConjugationAlgHom g x) := by
  rw [conjugateCoordinateEquiv, BialgEquiv.trans_apply, HopfIdeal.kerLiftBialgEquiv_symm_apply,
    BialgEquiv.trans_apply, HopfIdeal.quotientConjugationEquiv_mk,
    HopfIdeal.kerLiftBialgEquiv_apply, HopfIdeal.kerLiftBialgHom_mk]

variable [ConnectedSpace (PrimeSpectrum R)]

/-- Over a base with connected prime spectrum, pull characters back along conjugation by
`g` from the closed subgroup `D(Y)` to `D(X)`. -/
noncomputable def characterEquivOfConjugate : Y ≃* X :=
  MonoidAlgebra.mapDomainBialgEquivPreimage R (conjugateCoordinateEquiv π ι hπ hι g h)

/-- On coordinate algebras the character isomorphism restricts conjugation by `g` to
the two closed subgroups over a base with connected prime spectrum. -/
theorem characterEquivOfConjugate_comp :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
      (MonoidAlgebra.domCongr R R (characterEquivOfConjugate π ι hπ hι g h)).toAlgHom.comp
        ι.toAlgHom := by
  rw [characterEquivOfConjugate, MonoidAlgebra.domCongr_toAlgHom,
    MonoidAlgebra.coe_mapDomainBialgEquivPreimage]
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom,
    ← conjugateCoordinateEquiv_apply π ι hπ hι g h]
  -- The underlying algebra map of mapDomainBialgHom is mapDomainAlgHom by construction.
  exact BialgHom.congr_fun (MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage R
    (conjugateCoordinateEquiv π ι hπ hι g h).toBialgHom).symm (ι x)

/-- For a base with connected prime spectrum the coordinate equation determines the
isomorphism of characters uniquely. -/
theorem characterEquivOfConjugate_unique (w : Y ≃* X)
    (hw : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp ι.toAlgHom) :
    w = characterEquivOfConjugate π ι hπ hι g h := by
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have he := (AlgHom.cancel_right (f := ι.toAlgHom) hι).mp
    (hw.symm.trans (characterEquivOfConjugate_comp π ι hπ hι g h))
  rw [MonoidAlgebra.domCongr_toAlgHom, MonoidAlgebra.domCongr_toAlgHom,
    ← MulEquiv.toMonoidHom_eq_coe, ← MulEquiv.toMonoidHom_eq_coe] at he
  exact MulEquiv.toMonoidHom_injective <| MonoidAlgebra.mapDomainBialgHom_injective R <|
    BialgHom.coe_toAlgHom_injective he

/-- For a base with connected prime spectrum, conjugation by the image of `g` carries the
point of `D(X)` given by `t` to the point of `D(Y)` obtained by precomposing `t` with
the character isomorphism. This holds over every commutative algebra over the base. -/
theorem characterEquivOfConjugate_points (A : Type*) [CommSemiring A] [Algebra R A]
    (t : X →* Aˣ) :
    ι.mapDomain
        (pointsMulEquiv.symm (t.comp (characterEquivOfConjugate π ι hπ hι g h).toMonoidHom)) =
      AlgHom.mapValue (Algebra.ofId R A) g * π.mapDomain (pointsMulEquiv.symm t) *
        (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [← pointsMap_pointsMulEquiv_symm_apply, pointsMap,
    ← HopfAlgebra.comp_pointConjugationAlgHom]
  have he := characterEquivOfConjugate_comp π ι hπ hι g h
  rw [MonoidAlgebra.domCongr_toAlgHom, ← MulEquiv.toMonoidHom_eq_coe] at he
  apply ofConv_injective
  ext x
  rw [ofConv_toConv, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  let f := (pointsMulEquiv (R := R) (A := A) (G := X)).symm t
  exact congrArg (fun a ↦ f.ofConv a) (AlgHom.congr_fun he x).symm

end TauCeti.DiagonalizableGroup
