/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.BasicOpen
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Completion
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.PolynomialMap
public import TauCeti.RingTheory.MvPolynomial.Quotient.Lift

import TauCeti.Geometry.ComplexAnalyticSpace.Noetherian
import TauCeti.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Morphisms between affine analytic models

For an ideal `I` of `ℂ[X₀, …, Xₙ₋₁]`, the affine analytic model `Ideal.toComplexAnalyticSpace I`
comes with the comparison morphism `Ideal.toSpecQuotient I` to `Spec (ℂ[X] ⧸ I)`. This file shows
that morphisms into the model are determined by their composite with the comparison, and that a
map of `ℂ`-algebras `φ : ℂ[Y₀, …, Yₘ₋₁] ⧸ J → ℂ[X] ⧸ I` induces a morphism from the model of `I`
to that of `J` lying over `Spec φ`. The construction is functorial, so the analytic model of a
finitely generated `ℂ`-algebra does not depend, up to canonical isomorphism, on its presentation.
These are the transition maps needed to glue affine analytic models along an arbitrary affine
cover of a scheme locally of finite type over `ℂ`.

Uniqueness (`Ideal.hom_ext_of_comp_toSpecQuotient`) is the injectivity half of the universal
property `Hom(A, X^an) ≃ Hom(A, X)` of analytification for affine `X`. Two morphisms with the same
composite agree on points, since the comparison is injective on points
(`Ideal.toSpecQuotient_base_injective`). On stalks, the two local homomorphisms agree on the image
of the algebraic local ring, and every analytic germ agrees with such an image to every finite
order (`Ideal.exists_sub_stalkMap_toSpecQuotient_toStalk_mem`), so they agree up to every power of
the maximal ideal of the target stalk. The stalks of complex analytic spaces are Noetherian
(`TauCeti.ComplexAnalyticSpace.isNoetherianRing_stalk`), hence separated for this topology by
Krull's intersection theorem (`IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow`). Not every
germ comes from the algebraic local ring (the germ of `exp` at a point of `ℂ` is not a rational
function), so agreement on its image does not give equality directly; equality follows from
agreement on jets together with this separation.

Existence uses polynomials `P j` lifting the images `φ(Yⱼ)`: the polynomial map `ℂⁿ → ℂᵐ` with
coordinates `P` is holomorphic, pulls the extension of `J` into that of `I`, and so induces a
morphism of the closed analytic subspaces (`TauCeti.closedAnalyticSubspace.map`). By uniqueness
the result does not depend on the lifts. Nilpotents are kept throughout: the models are those of
the ideals themselves, not of their radicals.

## Main definitions

* `AlgHom.toComplexAnalyticSpaceMap φ`: the morphism of affine analytic models induced by a map of
  `ℂ`-algebras `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I`.
* `AlgEquiv.toComplexAnalyticSpaceIso e`: the isomorphism of affine analytic models induced by an
  isomorphism of `ℂ`-algebras.

## Main results

* `Ideal.hom_ext_of_comp_toSpecQuotient_left`, `Ideal.hom_ext_of_comp_toSpecQuotient`: morphisms
  into an affine analytic model, from a locally ringed space with maximal-adically separated
  stalks or from a complex analytic space, are determined by their composites with the
  comparison.
* `AlgHom.toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient`: the morphism induced by `φ`
  lies over the morphism of spectra induced by `φ`, and `AlgHom.eq_toComplexAnalyticSpaceMap`: it
  is the only one.
* `AlgHom.toComplexAnalyticSpaceMap_hom_left`,
  `AlgHom.toComplexAnalyticSpaceHomeomorph_toComplexAnalyticSpaceMap`: in coordinates, it is the
  polynomial map whose coordinates lift the images of the variables.
* `AlgHom.toComplexAnalyticSpaceMap_id`, `AlgHom.toComplexAnalyticSpaceMap_comp`: functoriality.
* `Ideal.basicOpenProjection_eq_toComplexAnalyticSpaceMap`: the chart of a basic open subset is
  the morphism induced by the localization map.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.ComplexAnalyticSpace
open IsLocalRing TopCat.Presheaf TopologicalSpace
open scoped Manifold ContDiff

universe u

variable {n : ℕ}

namespace Ideal

variable (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- **Morphisms into an affine analytic model are determined by the comparison.** Two morphisms
into the analytic model of `I` from a locally ringed space whose stalks are separated for the
topology of their maximal ideals (for instance, Noetherian) are equal as soon as their composites
with the comparison morphism to `Spec (ℂ[X] ⧸ I)` are. -/
theorem hom_ext_of_comp_toSpecQuotient_left {X : LocallyRingedSpace.{u}}
    [∀ x : X, IsHausdorff (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)]
    {f g : X ⟶ (toComplexAnalyticSpace.{u} I).obj.left}
    (h : f ≫ (toSpecQuotient I).left = g ≫ (toSpecQuotient I).left) : f = g := by
  have hbase : f.base = g.base := by
    ext x
    refine toSpecQuotient_base_injective I ?_
    have := congrArg (fun k : X ⟶ _ ↦ k.base x) h
    simpa only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply] using this
  refine LocallyRingedSpace.Hom.ext' (congrArg InducedCategory.Hom.hom
    (SheafedSpace.hom_stalk_ext f.toShHom g.toShHom hbase fun x ↦ ?_))
  have hx : f.base x = g.base x := congrArg (fun k ↦ k x) hbase
  let e := (toComplexAnalyticSpace.{u} I).obj.left.presheaf.stalkCongr (Inseparable.of_eq hx)
  -- The two stalk maps at `x` agree on the image of the algebraic local ring, which is dense for
  -- the topology of the maximal ideal (`exists_sub_stalkMap_toSpecQuotient_toStalk_mem`).
  have H : (toSpecQuotient I).left.stalkMap (f.base x) ≫ f.stalkMap x =
      (toSpecQuotient I).left.stalkMap (f.base x) ≫ e.hom ≫ g.stalkMap x := by
    have h₁ := LocallyRingedSpace.stalkMap_congr_hom _ _ h x
    rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at h₁
    rw [h₁]
    exact (LocallyRingedSpace.stalkMap_congr_point_assoc _ _ _ hx _).symm
  have hg : IsLocalHom (e.hom ≫ g.stalkMap x).hom := by
    rw [CommRingCat.hom_comp]
    infer_instance
  refine CommRingCat.hom_ext (IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow
    (I := maximalIdeal _) (J := maximalIdeal (X.presheaf.stalk x))
    (ι := ((toSpecQuotient I).left.stalkMap (f.base x)).hom) (fun k b ↦ ?_)
    (maximalIdeal_comap (f.stalkMap x).hom).ge (maximalIdeal_comap (e.hom ≫ g.stalkMap x).hom).ge
    -- The underlying ring map of a composite in `CommRingCat` is by definition the composite.
    (congrArg CommRingCat.Hom.hom H))
  obtain ⟨p, hp⟩ := exists_sub_stalkMap_toSpecQuotient_toStalk_mem I (f.base x) k b
  exact ⟨_, hp⟩

/-- **Morphisms of complex analytic spaces into an affine analytic model are determined by the
comparison.** Two morphisms from a complex analytic space into the analytic model of `I` are equal
as soon as their composites with the comparison morphism to `Spec (ℂ[X] ⧸ I)` are. -/
theorem hom_ext_of_comp_toSpecQuotient {X : ComplexAnalyticSpace.{u}}
    {f g : X ⟶ toComplexAnalyticSpace.{u} I}
    (h : f.hom ≫ toSpecQuotient I = g.hom ≫ toSpecQuotient I) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (hom_ext_of_comp_toSpecQuotient_left I (congrArg CommaMorphism.left h)))

end Ideal

/-! ### Morphisms induced by polynomial maps -/

namespace TauCeti.ComplexAnalyticSpace

variable {m : ℕ} {P : Fin m → MvPolynomial (Fin n) ℂ} {I : Ideal (MvPolynomial (Fin n) ℂ)}
  {J : Ideal (MvPolynomial (Fin m) ℂ)}

variable (P) in
/-- The morphism of affine analytic models induced by polynomials `P` mapping `J` into `I`. -/
private def polynomialModelMap (h : J ≤ I.comap (MvPolynomial.aeval P)) :
    Ideal.toComplexAnalyticSpace.{u} I ⟶ Ideal.toComplexAnalyticSpace.{u} J :=
  ObjectProperty.homMk (eqToHom (Ideal.toComplexAnalyticSpace_obj _) ≫
    closedAnalyticSubspace.mapOver (contMDiff_polynomialMapTop P)
      (map_toHolomorphic_le_toHolomorphic h) ≫
      eqToHom (Ideal.toComplexAnalyticSpace_obj J).symm)

variable (P) in
private theorem polynomialModelMap_hom_left (h : J ≤ I.comap (MvPolynomial.aeval P)) :
    (polynomialModelMap.{u} P h).hom.left =
      eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I) ≫
        LocallyRingedSpace.uliftMap.{u} (closedAnalyticSubspace.map
          (contMDiff_polynomialMapTop P) (map_toHolomorphic_le_toHolomorphic h)) ≫
          eqToHom (Ideal.toComplexAnalyticSpace_left.{u} J).symm := by
  rw [polynomialModelMap, ObjectProperty.homMk_hom, Over.comp_left, Over.comp_left,
    Over.eqToHom_left, Over.eqToHom_left, closedAnalyticSubspace.mapOver_left]
  -- The sides differ only in the intermediate objects `(closedAnalyticSubspace.toOver _).left`
  -- and `(closedAnalyticSubspace _).ulift`, which are equal by definition
  -- (`closedAnalyticSubspace.toOver_left`).
  rfl

variable (P) in
/-- The morphism induced by polynomials `P` lifting a `ℂ`-algebra map `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` is
compatible with the comparison morphisms and the morphism of spectra induced by `φ`. -/
private theorem polynomialModelMap_comp_toSpecQuotient (h : J ≤ I.comap (MvPolynomial.aeval P))
    (φ : MvPolynomial (Fin m) ℂ ⧸ J →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I)
    (hφ : ∀ q, φ (Ideal.Quotient.mk J q) = Ideal.Quotient.mk I (MvPolynomial.aeval P q)) :
    (polynomialModelMap.{u} P h).hom.left ≫ (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.toRingHom.ulift) := by
  rw [polynomialModelMap_hom_left, Category.assoc, Category.assoc]
  exact uliftMap_comp_toSpecQuotient _ _ (polynomialQuotientToSections_comp_Γ_map_map
    (contMDiff_polynomialMapTop P) _ (MvPolynomial.aeval P).toRingHom
    (precompTop_polynomialMapTop_polynomialToHolomorphic P) _ hφ)

end TauCeti.ComplexAnalyticSpace

/-! ### Morphisms induced by maps of finitely generated `ℂ`-algebras -/

namespace AlgHom

open TauCeti.ComplexAnalyticSpace

variable {m : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}
  (φ : MvPolynomial (Fin m) ℂ ⧸ J →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I)

/-- Polynomials lifting the images under `φ` of the coordinates. -/
private def coordinateLift (j : Fin m) : MvPolynomial (Fin n) ℂ :=
  (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk J (MvPolynomial.X j)))).choose

private theorem quotient_mk_coordinateLift (j : Fin m) :
    Ideal.Quotient.mk I (φ.coordinateLift j) = φ (Ideal.Quotient.mk J (MvPolynomial.X j)) :=
  (Ideal.Quotient.mk_surjective (φ (Ideal.Quotient.mk J (MvPolynomial.X j)))).choose_spec

/-- **The morphism of affine analytic models induced by a map of `ℂ`-algebras.** A `ℂ`-algebra
map `φ : ℂ[Y₀, …, Yₘ₋₁] ⧸ J → ℂ[X₀, …, Xₙ₋₁] ⧸ I` induces the morphism from the analytic model of
`I` to that of `J` which, on points, is the polynomial map whose coordinates lift the images of the
`Yⱼ` (`AlgHom.toComplexAnalyticSpaceHomeomorph_toComplexAnalyticSpaceMap`), and which pulls back
germs along this map (`AlgHom.toComplexAnalyticSpaceMap_hom_left`). It is the unique morphism
compatible with the morphism of spectra induced by `φ`
(`AlgHom.toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient`,
`AlgHom.eq_toComplexAnalyticSpaceMap`), so it does not depend on the choice of the lifts. -/
def toComplexAnalyticSpaceMap :
    Ideal.toComplexAnalyticSpace.{u} I ⟶ Ideal.toComplexAnalyticSpace.{u} J :=
  polynomialModelMap φ.coordinateLift (φ.le_comap_aeval φ.quotient_mk_coordinateLift)

/-- **The morphism induced by `φ` is compatible with the comparisons.** Mapping the analytic model
of `I` to that of `J` and comparing with `Spec (ℂ[Y] ⧸ J)` is comparing with `Spec (ℂ[X] ⧸ I)` and
then applying the morphism of spectra induced by `φ`. -/
@[reassoc]
theorem toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient :
    (φ.toComplexAnalyticSpaceMap.{u}).hom.left ≫ (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.toRingHom.ulift) :=
  polynomialModelMap_comp_toSpecQuotient _ _ φ fun q ↦
    (φ.quotient_mk_aeval φ.quotient_mk_coordinateLift q).symm

/-- **Uniqueness of the morphism induced by `φ`.** A morphism between the analytic models of `I`
and `J` which is compatible with the comparisons and the morphism of spectra induced by `φ` is the
morphism induced by `φ`. -/
theorem eq_toComplexAnalyticSpaceMap
    {f : Ideal.toComplexAnalyticSpace.{u} I ⟶ Ideal.toComplexAnalyticSpace.{u} J}
    (hf : f.hom.left ≫ (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.toRingHom.ulift)) :
    f = φ.toComplexAnalyticSpaceMap :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Ideal.hom_ext_of_comp_toSpecQuotient_left J
    (hf.trans (φ.toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient).symm)))

/-- **The morphism induced by `φ` in coordinates.** For any polynomials `P j` lifting the images
under `φ` of the coordinates, the morphism induced by `φ` is the universe lift of the morphism of
closed analytic subspaces induced by the polynomial map with coordinates `P`. -/
theorem toComplexAnalyticSpaceMap_hom_left {P : Fin m → MvPolynomial (Fin n) ℂ}
    (hP : ∀ j, Ideal.Quotient.mk I (P j) = φ (Ideal.Quotient.mk J (MvPolynomial.X j))) :
    (φ.toComplexAnalyticSpaceMap.{u}).hom.left =
      eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I) ≫
        LocallyRingedSpace.uliftMap.{u} (closedAnalyticSubspace.map
          (contMDiff_polynomialMapTop P)
          (map_toHolomorphic_le_toHolomorphic (φ.le_comap_aeval hP))) ≫
          eqToHom (Ideal.toComplexAnalyticSpace_left.{u} J).symm := by
  rw [← polynomialModelMap_hom_left P (φ.le_comap_aeval hP), φ.eq_toComplexAnalyticSpaceMap
    (polynomialModelMap_comp_toSpecQuotient P _ φ fun q ↦ (φ.quotient_mk_aeval hP q).symm)]

/-- **The morphism induced by `φ` on points.** For any polynomials `P j` lifting the images under
`φ` of the coordinates, the morphism induced by `φ` sends a complex zero `z` of `I` to
`(P₀(z), …, Pₘ₋₁(z))`. -/
theorem toComplexAnalyticSpaceHomeomorph_toComplexAnalyticSpaceMap
    {P : Fin m → MvPolynomial (Fin n) ℂ}
    (hP : ∀ j, Ideal.Quotient.mk I (P j) = φ (Ideal.Quotient.mk J (MvPolynomial.X j)))
    (x : (Ideal.toComplexAnalyticSpace.{u} I).obj.left) :
    (Ideal.toComplexAnalyticSpaceHomeomorph J
        ((φ.toComplexAnalyticSpaceMap.{u}).hom.left.base x)).down.val.val =
      fun j ↦
        MvPolynomial.eval (Ideal.toComplexAnalyticSpaceHomeomorph I x).down.val.val (P j) := by
  -- The transports `eqToHom` cancel, leaving the universe lift of the polynomial map.
  rw [Ideal.toComplexAnalyticSpaceHomeomorph_apply, Ideal.toComplexAnalyticSpaceHomeomorph_apply,
    ← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base]
  simp only [φ.toComplexAnalyticSpaceMap_hom_left hP, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply]
  obtain ⟨w⟩ := (eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I)).base x
  rw [LocallyRingedSpace.uliftMap_base_apply]
  exact (congrArg Subtype.val (closedAnalyticSubspace.map_base_apply _ _ w)).trans
    (coe_polynomialMapTop P _)

variable (I) in
/-- The identity of `ℂ[X] ⧸ I` induces the identity of the analytic model of `I`. -/
@[simp]
theorem toComplexAnalyticSpaceMap_id :
    (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).toComplexAnalyticSpaceMap.{u} = 𝟙 _ :=
  ((AlgHom.id ℂ _).eq_toComplexAnalyticSpaceMap (by
    -- `CommRingCat.uliftFunctor` sends `𝟙 (of A)` to `ofHom (RingHom.id A).ulift` by definition,
    -- so the universe lift of the identity is the identity by its functor law.
    have : CommRingCat.ofHom (RingHom.id (MvPolynomial (Fin n) ℂ ⧸ I)).ulift.{u} = 𝟙 _ :=
      CommRingCat.uliftFunctor.{u}.map_id (.of _)
    simp only [ObjectProperty.FullSubcategory.id_hom, Over.id_left, Category.id_comp,
      AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, this, Spec.locallyRingedSpaceMap_id]
    exact (Category.comp_id _).symm)).symm

/-- **Functoriality.** The morphism induced by a composite of `ℂ`-algebra maps is the composite,
in the opposite order, of the induced morphisms. -/
@[simp]
theorem toComplexAnalyticSpaceMap_comp {k : ℕ} {K : Ideal (MvPolynomial (Fin k) ℂ)}
    (ψ : MvPolynomial (Fin k) ℂ ⧸ K →ₐ[ℂ] MvPolynomial (Fin m) ℂ ⧸ J) :
    (φ.comp ψ).toComplexAnalyticSpaceMap.{u} =
      φ.toComplexAnalyticSpaceMap ≫ ψ.toComplexAnalyticSpaceMap :=
  ((φ.comp ψ).eq_toComplexAnalyticSpaceMap (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient,
      toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient_assoc]
    -- `CommRingCat.uliftFunctor` sends `ofHom f` to `ofHom f.ulift` by definition, and
    -- `(φ.comp ψ).toRingHom` is `φ.toRingHom.comp ψ.toRingHom` by definition, so the universe
    -- lift of `φ.comp ψ` is the composite of the universe lifts by its functor law.
    have : CommRingCat.ofHom ψ.toRingHom.ulift.{u} ≫ CommRingCat.ofHom φ.toRingHom.ulift.{u} =
        CommRingCat.ofHom (φ.comp ψ).toRingHom.ulift.{u} :=
      (CommRingCat.uliftFunctor.{u}.map_comp (CommRingCat.ofHom ψ.toRingHom)
        (CommRingCat.ofHom φ.toRingHom)).symm
    rw [← Spec.locallyRingedSpaceMap_comp, this])).symm

end AlgHom

namespace AlgEquiv

variable {m : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}

/-- **Independence of the presentation.** An isomorphism of `ℂ`-algebras
`ℂ[Y₀, …, Yₘ₋₁] ⧸ J ≃ ℂ[X₀, …, Xₙ₋₁] ⧸ I` induces an isomorphism between the analytic models of
`I` and `J`, compatible with the comparisons to the spectra
(`AlgHom.toComplexAnalyticSpaceMap_hom_left_comp_toSpecQuotient`). So the affine analytic model
depends, up to canonical isomorphism, only on the `ℂ`-algebra and not on its presentation. -/
def toComplexAnalyticSpaceIso
    (e : (MvPolynomial (Fin m) ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I)) :
    Ideal.toComplexAnalyticSpace.{u} I ≅ Ideal.toComplexAnalyticSpace.{u} J where
  hom := e.toAlgHom.toComplexAnalyticSpaceMap
  inv := e.symm.toAlgHom.toComplexAnalyticSpaceMap
  hom_inv_id := by
    rw [← AlgHom.toComplexAnalyticSpaceMap_comp, ← AlgHom.toComplexAnalyticSpaceMap_id I]
    congr 1
    exact AlgHom.ext e.apply_symm_apply
  inv_hom_id := by
    rw [← AlgHom.toComplexAnalyticSpaceMap_comp, ← AlgHom.toComplexAnalyticSpaceMap_id J]
    congr 1
    exact AlgHom.ext e.symm_apply_apply

/-- The isomorphism induced by `e` is the morphism induced by `e`. -/
@[simp]
theorem toComplexAnalyticSpaceIso_hom
    (e : (MvPolynomial (Fin m) ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I)) :
    (e.toComplexAnalyticSpaceIso.{u}).hom = e.toAlgHom.toComplexAnalyticSpaceMap :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is the morphism induced by `e.symm`. -/
@[simp]
theorem toComplexAnalyticSpaceIso_inv
    (e : (MvPolynomial (Fin m) ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I)) :
    (e.toComplexAnalyticSpaceIso.{u}).inv = e.symm.toAlgHom.toComplexAnalyticSpaceMap :=
  (rfl)

end AlgEquiv

namespace Ideal

/-- The projection from the model of the standard presentation of a basic open subset `D(p)` is
the morphism induced by the localization map `ℂ[X] ⧸ I → (ℂ[X] ⧸ I)[1/p]`. -/
theorem basicOpenProjection_eq_toComplexAnalyticSpaceMap (I : Ideal (MvPolynomial (Fin n) ℂ))
    (p : MvPolynomial (Fin n) ℂ) :
    basicOpenProjection.{u} I p = (basicOpenQuotientMap I p).toComplexAnalyticSpaceMap :=
  (basicOpenQuotientMap I p).eq_toComplexAnalyticSpaceMap
    (basicOpenProjection_comp_toSpecQuotient I p)

end Ideal
