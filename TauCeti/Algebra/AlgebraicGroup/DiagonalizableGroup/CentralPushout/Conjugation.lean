/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic

/-!
# Conjugation by points of `(G × D(Y)) / D(X)` on `G`

Let `(G × D(Y)) / D(X)` be the quotient of the product of an affine group `G` and a diagonalizable
group by an antidiagonal central subgroup (`TauCeti.DiagonalizableGroup.centralPushout`). The group
`G` is a normal subgroup of this quotient, so the rational points of the quotient act on `G` by
conjugation. For `G = SL₂` and `D(X) = μ₂ → D(Y) = 𝔾ₘ` the quotient is `GL₂`, and this is the action
of `GL₂` on `SL₂`. In general the action of a point is not conjugation by a point of `G`.

For a closed subgroup given by a normal Hopf ideal, `TauCeti.HopfIdeal.IsNormal.conjPoints` is the
action on points and `TauCeti.HopfIdeal.quotientConjugationEquiv` the action of a rational point on
the coordinate ring. Here the group `G` has its own coordinate ring `H`, and the action of a
rational point is an automorphism of the Hopf algebra `H`.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv`: the automorphism of `G` given
  by a rational point of `(G × D(Y)) / D(X)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomain_inl_mapDomain_conjugationBialgEquiv`: on
  points it is `g ↦ y g y⁻¹`.
* `TauCeti.DiagonalizableGroup.CentralPushout.eq_conjugationBialgEquiv`: it is determined by this.
* `TauCeti.DiagonalizableGroup.CentralPushout.toBialgHom_conjugationBialgEquiv_mk`: the class of
  `(g, χ)` acts as conjugation by `g`.
* `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv_one`,
  `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv_mul` and
  `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv_symm`: the unit acts trivially,
  products act by composition, and inverses by the inverse.
-/

public section

noncomputable section

open WithConv TauCeti.HopfAlgebra

namespace TauCeti.DiagonalizableGroup.CentralPushout

universe u v w x

variable {R : Type u} {Y : Type w} {X : Type x} [CommRing R] [CommGroup X] [CommGroup Y]
  {p : Y →* X} {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  {ε : H →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

/-- The closed subgroup `G` of `(G × D(Y)) / D(X)` is given by a normal Hopf ideal. -/
theorem isNormal_kerOfSurjective_inl :
    (HopfIdeal.kerOfSurjective (inl hε hp) (inl_surjective hε hp)).IsNormal := by
  refine (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal (.of R _) _).mpr fun A ↦ ?_
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
  exact normal_range_mapDomain_inl hε hp

variable {hε hp}

/-- **Conjugation by a point of `(G × D(Y)) / D(X)` on the normal subgroup `G`**, as an
automorphism of `G`. -/
def conjugationBialgEquiv (y : WithConv (centralPushout hε hp →ₐ[R] R)) : H ≃ₐc[R] H :=
  let e := HopfIdeal.kerLiftBialgEquiv (inl hε hp) (inl_surjective hε hp)
  have hI := isNormal_kerOfSurjective_inl hε hp
  e.symm.trans <| (HopfIdeal.quotientConjugationEquiv _ _ y <| le_antisymm (hI.le_conjugate y) <|
    (HopfIdeal.conjugate_le_iff_le_conjugate_inv _ _ y).mpr (hI.le_conjugate y⁻¹)).trans e

/-- On coordinate rings, conjugation on `G` is the restriction to `G` of conjugation on
`(G × D(Y)) / D(X)`. -/
theorem conjugationBialgEquiv_comp_inl (y : WithConv (centralPushout hε hp →ₐ[R] R)) :
    (conjugationBialgEquiv y).toBialgHom.comp (inl hε hp) =
      (inl hε hp).comp (pointConjugationBialgEquiv y).toBialgHom := by
  ext u
  simp [conjugationBialgEquiv, ← pointConjugationBialgEquiv_toAlgHom]

/-- **The image in `(G × D(Y)) / D(X)` of the conjugate of a point `g` of `G`** by a point `y` is
`y g y⁻¹`. -/
theorem mapDomain_inl_mapDomain_conjugationBialgEquiv {A : Type*} [CommRing A] [Algebra R A]
    (y : WithConv (centralPushout hε hp →ₐ[R] R)) (g : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (inl hε hp) (BialgHom.mapDomain (conjugationBialgEquiv y).toBialgHom g) =
      AlgHom.mapValue (Algebra.ofId R A) y * BialgHom.mapDomain (inl hε hp) g *
        (AlgHom.mapValue (Algebra.ofId R A) y)⁻¹ := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, conjugationBialgEquiv_comp_inl,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_pointConjugationBialgEquiv]

/-- Conjugation by `y` is the only homomorphism `G → G` whose composite with the inclusion in
`(G × D(Y)) / D(X)` is `g ↦ y g y⁻¹`. -/
theorem eq_conjugationBialgEquiv {f : H →ₐc[R] H} {y : WithConv (centralPushout hε hp →ₐ[R] R)}
    (hf : ∀ (A : Type v) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)),
      BialgHom.mapDomain (inl hε hp) (BialgHom.mapDomain f g) =
        AlgHom.mapValue (Algebra.ofId R A) y * BialgHom.mapDomain (inl hε hp) g *
          (AlgHom.mapValue (Algebra.ofId R A) y)⁻¹) :
    f = (conjugationBialgEquiv y).toBialgHom := by
  have h := hf H (toConv (AlgHom.id R H))
  rw [← mapDomain_inl_mapDomain_conjugationBialgEquiv] at h
  replace h := BialgHom.mapDomain_injective_of_surjective _ (inl_surjective hε hp) h
  rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp,
    AlgHom.id_comp] at h
  exact BialgHom.coe_toAlgHom_injective (toConv_injective h)

/-- Conjugation by the class of `(g, χ)` is conjugation by `g`. -/
@[simp]
theorem toBialgHom_conjugationBialgEquiv_mk (x : WithConv (H →ₐ[R] R) × (Y →* Rˣ)) :
    (conjugationBialgEquiv (mk hε hp x)).toBialgHom =
      (pointConjugationBialgEquiv x.1).toBialgHom := by
  refine (eq_conjugationBialgEquiv fun A _ _ g ↦ ?_).symm
  rw [mapDomain_pointConjugationBialgEquiv, mapDomain_inl, mapDomain_inl, mapValue_mk,
    eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (inv_mul_cancel_right _ _) (MonoidHom.ext fun _ ↦ mul_comm _ _))

/-- Conjugation by the unit is the identity. -/
@[simp]
theorem conjugationBialgEquiv_one :
    conjugationBialgEquiv (1 : WithConv (centralPushout hε hp →ₐ[R] R)) = .refl R H :=
  BialgEquiv.toBialgHom_injective <| (eq_conjugationBialgEquiv fun A _ _ g ↦ by
    simp [-AlgHom.mapValue_apply]).symm

/-- Conjugation by a product. The order is reversed on coordinate rings. -/
theorem conjugationBialgEquiv_mul (y y' : WithConv (centralPushout hε hp →ₐ[R] R)) :
    conjugationBialgEquiv (y * y') =
      (conjugationBialgEquiv y).trans (conjugationBialgEquiv y') := by
  refine BialgEquiv.toBialgHom_injective (eq_conjugationBialgEquiv fun A _ _ g ↦ ?_).symm
  rw [BialgEquiv.trans_toBialgHom, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapDomain_inl_mapDomain_conjugationBialgEquiv, mapDomain_inl_mapDomain_conjugationBialgEquiv,
    map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- The inverse of conjugation by `y` is conjugation by `y⁻¹`. -/
@[simp]
theorem conjugationBialgEquiv_symm (y : WithConv (centralPushout hε hp →ₐ[R] R)) :
    (conjugationBialgEquiv y).symm = conjugationBialgEquiv y⁻¹ := by
  ext a
  have h := conjugationBialgEquiv_mul y⁻¹ y
  rw [inv_mul_cancel, conjugationBialgEquiv_one] at h
  refine EquivLike.injective (conjugationBialgEquiv y) ?_
  rw [BialgEquiv.apply_symm_apply, ← BialgEquiv.trans_apply, ← h, BialgEquiv.refl_apply]

end TauCeti.DiagonalizableGroup.CentralPushout
