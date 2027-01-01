/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.Bialgebra.Hom.Descend

/-!
# Conjugation by points of `(G × D(Y)) / D(X)` on `G`

Let `(G × D(Y)) / D(X)` be the quotient of the product of an affine group `G` and a diagonalizable
group by an antidiagonal central subgroup (`TauCeti.DiagonalizableGroup.centralPushout`). The group
`G` is a normal subgroup of this quotient, so the rational points of the quotient act on `G` by
conjugation. For `G = SL₂` and `D(X) = μ₂ → D(Y) = 𝔾ₘ` the quotient is `GL₂`, and this is the action
of `GL₂` on `SL₂`. In general the action of a point is not conjugation by a point of `G`.

For a closed subgroup given by a normal Hopf ideal, `TauCeti.HopfIdeal.IsNormal.conjPoints` is the
action on points. Here the group `G` has its own coordinate ring `H`, and the action of a rational
point is an automorphism of the Hopf algebra `H`.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.conjugationBialgEquiv`: the automorphism of `G` given
  by a rational point of `(G × D(Y)) / D(X)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomain_inl_mapDomain_conjugationBialgEquiv`: on
  points it is `g ↦ y g y⁻¹`.
* `TauCeti.DiagonalizableGroup.CentralPushout.eq_conjugationBialgEquiv`: it is determined by this.
* `TauCeti.DiagonalizableGroup.CentralPushout.toBialgHom_conjugationBialgEquiv_mk`: the class of
  `(g, χ)` acts as conjugation by `g`.
* `TauCeti.DiagonalizableGroup.CentralPushout.toBialgHom_conjugationBialgEquiv_mul`: products act by
  composition.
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

/-- The group `G` is normal in `(G × D(Y)) / D(X)`. -/
private theorem exists_mapDomain_inl_eq_conj {A : Type*} [CommRing A] [Algebra R A]
    (y : WithConv (centralPushout hε hp →ₐ[R] A)) (g : WithConv (H →ₐ[R] A)) :
    ∃ g', BialgHom.mapDomain (inl hε hp) g' = y * BialgHom.mapDomain (inl hε hp) g * y⁻¹ := by
  have hj : p.comp p.ker.subtype = 1 := MonoidHom.ext fun y ↦ y.property
  refine exists_mapDomain_inl_eq hε hp hj (by rw [Subgroup.range_subtype]) ?_
  rw [map_mul, map_mul, map_inv, mapDomain_inl, mapDomain_toDiagonalizable_mk, MonoidHom.one_comp,
    map_one, mul_one, mul_inv_cancel]

variable {hε hp}

/-- Conjugation by a point of `(G × D(Y)) / D(X)` restricts to `G`. -/
private theorem exists_comp_inl_eq (y : WithConv (centralPushout hε hp →ₐ[R] R)) :
    ∃ f : H →ₐ[R] H, f.comp (inl hε hp).toAlgHom =
      ((inl hε hp).comp (pointConjugationBialgEquiv y).toBialgHom).toAlgHom := by
  obtain ⟨f, hf⟩ := exists_mapDomain_inl_eq_conj hε hp (AlgHom.mapValue (Algebra.ofId R H) y)
    (toConv (AlgHom.id R H))
  refine ⟨f.ofConv, toConv_injective ?_⟩
  rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp] at hf
  exact hf.trans (toConv_comp_pointConjugationBialgEquiv _ y).symm

/-- Conjugation by a point of `(G × D(Y)) / D(X)`, as an endomorphism of `G`. -/
private def conjBialgHom (y : WithConv (centralPushout hε hp →ₐ[R] R)) : H →ₐc[R] H :=
  (inl hε hp).ofCompOfSurjective (inl_surjective hε hp)
    ((inl hε hp).comp (pointConjugationBialgEquiv y).toBialgHom) _
    (exists_comp_inl_eq y).choose_spec

private theorem conjBialgHom_comp_inl (y : WithConv (centralPushout hε hp →ₐ[R] R)) :
    (conjBialgHom y).comp (inl hε hp) =
      (inl hε hp).comp (pointConjugationBialgEquiv y).toBialgHom :=
  BialgHom.ofCompOfSurjective_comp ..

private theorem conjBialgHom_comp_conjBialgHom {y y' : WithConv (centralPushout hε hp →ₐ[R] R)}
    (h : y * y' = 1) : (conjBialgHom y').comp (conjBialgHom y) = .id R H := by
  refine BialgHom.coe_toAlgHom_injective <|
    (AlgHom.cancel_right (f := (inl hε hp).toAlgHom) (inl_surjective hε hp)).mp ?_
  have h' := congrArg BialgHom.toAlgHom <| calc
    ((conjBialgHom y').comp (conjBialgHom y)).comp (inl hε hp) =
        (inl hε hp).comp ((pointConjugationBialgEquiv y').toBialgHom.comp
          (pointConjugationBialgEquiv y).toBialgHom) := by
      rw [BialgHom.comp_assoc, conjBialgHom_comp_inl, ← BialgHom.comp_assoc, conjBialgHom_comp_inl,
        BialgHom.comp_assoc]
    _ = (BialgHom.id R H).comp (inl hε hp) := by
      have : (pointConjugationBialgEquiv y').toBialgHom.comp
          (pointConjugationBialgEquiv y).toBialgHom = .id R _ :=
        BialgHom.ext fun q ↦ by
          have hq := AlgHom.congr_fun (pointConjugationAlgHom_mul y y') q
          rw [h, pointConjugationAlgHom_one, ← pointConjugationBialgEquiv_toAlgHom,
            ← pointConjugationBialgEquiv_toAlgHom] at hq
          exact hq.symm
      rw [this, BialgHom.comp_id, BialgHom.id_comp]
  exact h'

/-- **Conjugation by a point of `(G × D(Y)) / D(X)` on the normal subgroup `G`**, as an
automorphism of `G`. -/
def conjugationBialgEquiv (y : WithConv (centralPushout hε hp →ₐ[R] R)) : H ≃ₐc[R] H :=
  .ofBialgHom (conjBialgHom y) (conjBialgHom y⁻¹)
    (conjBialgHom_comp_conjBialgHom (inv_mul_cancel y))
    (conjBialgHom_comp_conjBialgHom (mul_inv_cancel y))

/-- On coordinate rings, conjugation on `G` is the restriction to `G` of conjugation on
`(G × D(Y)) / D(X)`. -/
theorem conjugationBialgEquiv_comp_inl (y : WithConv (centralPushout hε hp →ₐ[R] R)) :
    (conjugationBialgEquiv y).toBialgHom.comp (inl hε hp) =
      (inl hε hp).comp (pointConjugationBialgEquiv y).toBialgHom := by
  rw [conjugationBialgEquiv, BialgEquiv.toBialgHom_ofBialgHom, conjBialgHom_comp_inl]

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

/-- Conjugation by a product. The order is reversed on coordinate rings. -/
theorem toBialgHom_conjugationBialgEquiv_mul (y y' : WithConv (centralPushout hε hp →ₐ[R] R)) :
    (conjugationBialgEquiv (y * y')).toBialgHom =
      (conjugationBialgEquiv y').toBialgHom.comp (conjugationBialgEquiv y).toBialgHom := by
  refine (eq_conjugationBialgEquiv fun A _ _ g ↦ ?_).symm
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_inl_mapDomain_conjugationBialgEquiv,
    mapDomain_inl_mapDomain_conjugationBialgEquiv, map_mul, mul_inv_rev]
  simp only [mul_assoc]

end TauCeti.DiagonalizableGroup.CentralPushout
