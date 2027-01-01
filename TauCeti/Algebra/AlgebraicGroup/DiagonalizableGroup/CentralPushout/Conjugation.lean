/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# Conjugation by points of `(G × D(Y)) / D(X)` on `G`

Let `(G × D(Y)) / D(X)` be the quotient of the product of an affine group `G` and a diagonalizable
group by an antidiagonal central subgroup (`TauCeti.DiagonalizableGroup.centralPushout`). The group
`G` is a normal subgroup of this quotient, so the rational points of the quotient act on `G` by
conjugation. For `G = SL₂` and `D(X) = μ₂ → D(Y) = 𝔾ₘ` the quotient is `GL₂`, and this is the action
of `GL₂` on `SL₂`. In general the action of a point is not conjugation by a point of `G`.

This is the case of the inclusion of `G` in the general construction
`TauCeti.HopfIdeal.IsNormal.conjugationBialgEquiv` for normal closed subgroups, and the general
lemmas apply.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv`: the automorphism of `G` given
  by a rational point of `(G × D(Y)) / D(X)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.isNormal_kerOfSurjective_inl`: the group `G` is a
  normal closed subgroup.
* `TauCeti.DiagonalizableGroup.CentralPushout.toBialgHom_conjugationBialgEquiv_mk`: the class of
  `(g, χ)` acts as conjugation by `g`.
* `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv_mk_one`: the points of `D(Y)`
  act trivially.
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
abbrev conjugationBialgEquiv (y : WithConv (centralPushout hε hp →ₐ[R] R)) : H ≃ₐc[R] H :=
  (isNormal_kerOfSurjective_inl hε hp).conjugationBialgEquiv y

/-- Conjugation by the class of `(g, χ)` is conjugation by `g`. -/
@[simp]
theorem toBialgHom_conjugationBialgEquiv_mk (x : WithConv (H →ₐ[R] R) × (Y →* Rˣ)) :
    (conjugationBialgEquiv (mk hε hp x)).toBialgHom =
      (pointConjugationBialgEquiv x.1).toBialgHom := by
  refine ((isNormal_kerOfSurjective_inl hε hp).eq_conjugationBialgEquiv fun A _ _ g ↦ ?_).symm
  rw [mapDomain_pointConjugationBialgEquiv, mapDomain_inl, mapDomain_inl, mapValue_mk,
    eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (inv_mul_cancel_right _ _) (MonoidHom.ext fun _ ↦ mul_comm _ _))

/-- The points of `D(Y)` act trivially on `G`. -/
@[simp]
theorem conjugationBialgEquiv_mk_one (χ : Y →* Rˣ) :
    conjugationBialgEquiv (mk hε hp (1, χ)) = .refl R H := by
  refine BialgEquiv.toBialgHom_injective
    ((isNormal_kerOfSurjective_inl hε hp).eq_conjugationBialgEquiv fun A _ _ g ↦ ?_).symm
  rw [BialgEquiv.refl_toBialgHom, BialgHom.mapDomain_id, MonoidHom.id_apply, mapDomain_inl,
    mapValue_mk, eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul, map_one]
  exact congrArg _ (Prod.ext ((mul_one _).trans (one_mul _).symm)
    (MonoidHom.ext fun _ ↦ mul_comm _ _))

end TauCeti.DiagonalizableGroup.CentralPushout
