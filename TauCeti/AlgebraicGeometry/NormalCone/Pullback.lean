/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Normal cones under base change

Let `i : X ⟶ Y` be a closed immersion with ideal sheaf `I`, let `f : Y' ⟶ Y` be any morphism, and
let `i' : X' ⟶ Y'` be the base change of `i` along `f`, with projection `g : X' ⟶ X`. The ideal
sheaf of `i'` is the inverse image `I.comap f` (`IdealSheafData.ker_eq_comap_of_isPullback`), so
the comparison `f^* (⨁ₙ Iⁿ) ⟶ ⨁ₙ (I.comap f)ⁿ` of Rees algebras
(`IdealSheafData.reesAlgebraPullbackHom`), pulled back along `i'`, is a morphism

`g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹`

from the pullback of the normal cone algebra of `i` to the normal cone algebra of `i'`, using
`g^* i^* ≅ (g ≫ i)^* = (i' ≫ f)^* ≅ i'^* f^*`. It is an epimorphism in every degree, since the Rees
comparison is. Taking relative spectra and using that relative spectra commute with base change
(`isPullback_relativeSpecPullbackFst`) gives the closed immersion of normal cones

`C_{X'} Y' ⟶ X' ×_X C_X Y`

over `X'` (Fulton, *Intersection Theory*, §6.1). For a regular immersion, `C_X Y` is the normal
bundle and this is the embedding of the normal cone into the pulled-back normal bundle used by
refined Gysin maps.

For flat `f`, pullback of modules along `f` preserves the inclusions `Iⁿ ⟶ 𝒪_Y`, so the Rees
comparison is an isomorphism (`IdealSheafData.isIso_reesAlgebraPullbackHom`), and so are the
comparison of normal cone algebras and `C_{X'} Y' ⟶ X' ×_X C_X Y`
(`isIso_normalConeToPullback`): normal cones commute with flat base change.

Normal cones in Tau Ceti are defined for immersions through the closed immersion `i.liftCoborder`
into the open `U = i.coborderRange`, the largest open in which `X` is closed, and the comparison
holds for every immersion `i`. The base change `i'` is closed in the open `f⁻¹(U)`
(`liftPreimageCoborder`, the base change of `i.liftCoborder` along `f ∣_ U`), which may be smaller
than `i'.coborderRange` (`preimage_coborderRange_le`). The comparison along `f ∣_ U` lands in the
algebra of `X'` computed in `f⁻¹(U)`, which is that computed in `i'.coborderRange`: comparison
along the open immersion `f⁻¹(U) ⟶ i'.coborderRange` is an isomorphism, as open immersions are
flat (`isPullback_liftPreimageCoborder_homOfLE`). For a closed immersion, `U` is all of `Y`
(`coborderRange_eq_top`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.reesAlgebraPullbackHomOfIsPullback h`: for a pullback square `h` of
  a closed immersion `j : X ⟶ U` along `fU : U' ⟶ U`, with base change `j' : X' ⟶ U'` and
  projection `g : X' ⟶ X`, the morphism of graded quasi-coherent algebras
  `g^* j^* (⨁ₙ (ker j)ⁿ) ⟶ j'^* (⨁ₙ (ker j')ⁿ)`, an epimorphism in every degree
  (`epi_reesAlgebraPullbackHomOfIsPullback_hom_hom_hom`).
* `AlgebraicGeometry.Scheme.Hom.liftPreimageCoborder h`: for a pullback square `h` of an
  immersion `i` along `f`, the closed immersion of `X'` into `f⁻¹(i.coborderRange)`, the base change
  of `i.liftCoborder` (`isPullback_liftPreimageCoborder`).
* `AlgebraicGeometry.Scheme.Hom.normalConeAlgebraPullbackHom h`: for a pullback square `h` of an
  immersion `i` along `f`, the comparison `g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹` of normal cone
  algebras, an epimorphism in every degree
  (`epi_normalConeAlgebraPullbackHom_hom_hom_hom`).
* `AlgebraicGeometry.Scheme.Hom.normalConeToPullback h`: the morphism of normal cones
  `C_{X'} Y' ⟶ X' ×_X C_X Y`, over `X'` (`normalConeToPullback_snd`), with
  `isClosedImmersion_normalConeToPullback`: it is a closed immersion.
* `AlgebraicGeometry.Scheme.Hom.isIso_normalConeToPullback`: for flat `f` it is an isomorphism,
  so normal cones commute with flat base change.
* `AlgebraicGeometry.Scheme.Hom.normalConeIsoOfIsOpenImmersion`: for an immersion `j : X ⟶ V` and
  an open immersion `o : V ⟶ Y`, the normal cones of `j` and `j ≫ o` agree, over `X`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §6.1.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

noncomputable section

section Rees

variable {X X' U U' : Scheme.{u}} {j : X ⟶ U} {j' : X' ⟶ U'} {g : X' ⟶ X} {fU : U' ⟶ U}
  [IsClosedImmersion j]

/-- For a pullback square `h` exhibiting `j' : X' ⟶ U'` as the base change of a closed immersion
`j : X ⟶ U` along `fU : U' ⟶ U`, with projection `g : X' ⟶ X`, the morphism of graded
quasi-coherent algebras `g^* j^* (⨁ₙ (ker j)ⁿ) ⟶ j'^* (⨁ₙ (ker j')ⁿ)`: the composite
`g^* j^* ≅ (g ≫ j)^* = (j' ≫ fU)^* ≅ j'^* fU^*` followed by the pullback along `j'` of the Rees
algebra comparison `fU^* (⨁ₙ (ker j)ⁿ) ⟶ ⨁ₙ ((ker j).comap fU)ⁿ`, and the identification
`(ker j).comap fU = ker j'` (`IdealSheafData.ker_eq_comap_of_isPullback`). -/
def reesAlgebraPullbackHomOfIsPullback (h : IsPullback j' g fU j) :
    (GradedQuasicoherentAlgebra.pullback g).obj
        ((GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra) ⟶
      (GradedQuasicoherentAlgebra.pullback j').obj j'.ker.reesAlgebra :=
  (GradedQuasicoherentAlgebra.pullbackComp g j).hom.app _ ≫ eqToHom (by rw [h.w]) ≫
    (GradedQuasicoherentAlgebra.pullbackComp j' fU).inv.app _ ≫
      (GradedQuasicoherentAlgebra.pullback j').map (j.ker.reesAlgebraPullbackHom fU) ≫
        eqToHom (by rw [IdealSheafData.ker_eq_comap_of_isPullback j h])

/-- The comparison `reesAlgebraPullbackHomOfIsPullback h` is the pullback along `j'` of the Rees
algebra comparison, between the identifications of the pullbacks and of the ideal sheaves. -/
theorem reesAlgebraPullbackHomOfIsPullback_def (h : IsPullback j' g fU j) :
    reesAlgebraPullbackHomOfIsPullback h =
      (GradedQuasicoherentAlgebra.pullbackComp g j).hom.app _ ≫ eqToHom (by rw [h.w]) ≫
        (GradedQuasicoherentAlgebra.pullbackComp j' fU).inv.app _ ≫
          (GradedQuasicoherentAlgebra.pullback j').map (j.ker.reesAlgebraPullbackHom fU) ≫
            eqToHom (by rw [IdealSheafData.ker_eq_comap_of_isPullback j h]) :=
  (rfl)

/-- The comparison `reesAlgebraPullbackHomOfIsPullback h` is an epimorphism in every degree: the
Rees algebra comparison is, pullback of modules preserves epimorphisms, and the other factors
are isomorphisms. -/
instance epi_reesAlgebraPullbackHomOfIsPullback_hom_hom_hom (h : IsPullback j' g fU j) (n : ℕ) :
    Epi ((reesAlgebraPullbackHomOfIsPullback h).hom.hom.hom n) := by
  have hmap : Epi (((GradedQuasicoherentAlgebra.pullback j').map
      (j.ker.reesAlgebraPullbackHom fU)).hom.hom.hom n) := by
    rw [GradedQuasicoherentAlgebra.pullback_map_hom_hom_hom]
    have : Epi ((j.ker.reesAlgebraPullbackHom fU).hom.hom.hom n) :=
      IdealSheafData.epi_reesAlgebraPullbackHom_hom_hom_hom j.ker fU n
    exact epi_comp'
      (IsIso.epi_of_iso (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X j' _ n)).hom)
      (epi_comp' (@Functor.map_epi _ _ _ _ (Scheme.Modules.pullback j') _ _ _ _ this)
        (IsIso.epi_of_iso
          (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X j' _ n).symm).hom))
  rw [reesAlgebraPullbackHomOfIsPullback_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
    GradedObject.categoryOfGradedObjects_comp]
  infer_instance

/-- For a flat `fU`, the comparison `reesAlgebraPullbackHomOfIsPullback h` is an isomorphism: the
Rees algebra comparison is (`IdealSheafData.isIso_reesAlgebraPullbackHom`), and the other factors
are isomorphisms. -/
instance isIso_reesAlgebraPullbackHomOfIsPullback (h : IsPullback j' g fU j) [Flat fU] :
    IsIso (reesAlgebraPullbackHomOfIsPullback h) := by
  rw [reesAlgebraPullbackHomOfIsPullback_def]
  infer_instance

end Rees

section Immersion

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i]

/-- For a pullback square `h` of an immersion `i` along `f`, the preimage under `f` of the open
`i.coborderRange`, in which `X` is closed, lies in the open `i'.coborderRange`, in which `X'` is
closed: the range of `i'` is the preimage of that of `i`, and preimages under continuous maps
shrink coborders. -/
theorem preimage_coborderRange_le [IsImmersion i'] (h : IsPullback i' g f i) :
    f ⁻¹ᵁ i.coborderRange ≤ i'.coborderRange := by
  change f ⁻¹' coborder (Set.range i) ⊆ coborder (Set.range i')
  rw [Scheme.Pullback.range_fst_of_isPullback h]
  exact f.continuous.preimage_coborder_subset _

/-- For a pullback square `h` of an immersion `i` along `f`, the morphism `X' ⟶ f⁻¹(U)` through
which `i'` factors, for `U = i.coborderRange`: the base change of the closed immersion
`i.liftCoborder : X ⟶ U` along the restriction `f ∣_ U` (`isPullback_liftPreimageCoborder`). -/
def liftPreimageCoborder (h : IsPullback i' g f i) : X' ⟶ f ⁻¹ᵁ i.coborderRange :=
  (isPullback_morphismRestrict f i.coborderRange).flip.lift i' (g ≫ i.liftCoborder)
    (by rw [Category.assoc, liftCoborder_ι, h.w])

/-- The morphism `liftPreimageCoborder h` followed by the inclusion of `f⁻¹(U)` is `i'`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_ι (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ (f ⁻¹ᵁ i.coborderRange).ι = i' :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism `liftPreimageCoborder h` followed by `f ∣_ U` is `g ≫ i.liftCoborder`. -/
@[reassoc]
theorem liftPreimageCoborder_morphismRestrict (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ f ∣_ i.coborderRange = g ≫ i.liftCoborder :=
  IsPullback.lift_snd _ _ _ _

/-- The square `X' ⟶ f⁻¹(U)`, `X ⟶ U` of `liftPreimageCoborder h` and `i.liftCoborder` over
`f ∣_ U` is a pullback square: pasted with the pullback square of `f ∣_ U` it is `h`. -/
theorem isPullback_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) g (f ∣_ i.coborderRange) i.liftCoborder :=
  IsPullback.of_right (by rwa [liftPreimageCoborder_ι, liftCoborder_ι])
    (liftPreimageCoborder_morphismRestrict h) (isPullback_morphismRestrict f _).flip

/-- `liftPreimageCoborder h` is a closed immersion, as a base change of `i.liftCoborder`. -/
instance isClosedImmersion_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsClosedImmersion (liftPreimageCoborder h) :=
  MorphismProperty.of_isPullback (isPullback_liftPreimageCoborder h).flip inferInstance

variable [IsImmersion i']

/-- The morphism `liftPreimageCoborder h` followed by the inclusion `f⁻¹(U) ⟶ i'.coborderRange`
of opens of `Y'` is `i'.liftCoborder`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ Y'.homOfLE (preimage_coborderRange_le h) = i'.liftCoborder := by
  rw [← cancel_mono i'.coborderRange.ι, Category.assoc, Scheme.homOfLE_ι, liftPreimageCoborder_ι,
    liftCoborder_ι]

/-- The closed immersion `i'.liftCoborder` restricts over the open `f⁻¹(U)` of `i'.coborderRange`
to `liftPreimageCoborder h`: the square with the identity of `X'` is a pullback square, since
`X'` lies over `f⁻¹(U)`. -/
theorem isPullback_liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) (𝟙 X') (Y'.homOfLE (preimage_coborderRange_le h))
      i'.liftCoborder := by
  have H : Set.range i'.liftCoborder ⊆ Set.range (Y'.homOfLE (preimage_coborderRange_le h)) := by
    rw [← liftPreimageCoborder_homOfLE h, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have hl : IsOpenImmersion.lift _ _ H = liftPreimageCoborder h := by
    rw [← cancel_mono (Y'.homOfLE (preimage_coborderRange_le h)), IsOpenImmersion.lift_fac,
      liftPreimageCoborder_homOfLE]
  exact hl ▸ IsOpenImmersion.isPullback_lift_id _ _ H

/-- **Normal cone algebras under base change.** For a pullback square `h` exhibiting the immersion
`i' : X' ⟶ Y'` as the base change of the immersion `i : X ⟶ Y` along `f : Y' ⟶ Y`, with
projection `g : X' ⟶ X`, the morphism `g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹` from the pullback of the
normal cone algebra of `i` to that of `i'`. With `U = i.coborderRange`, it is the comparison of
Rees algebras (`reesAlgebraPullbackHomOfIsPullback`) for the closed immersion `i.liftCoborder`
along `f ∣_ U : f⁻¹(U) ⟶ U`, followed by the inverse of the comparison along the open immersion
`f⁻¹(U) ⟶ i'.coborderRange`, an isomorphism since open immersions are flat: the normal cone
algebra of `i'` may be computed in the smaller open `f⁻¹(U)`. -/
def normalConeAlgebraPullbackHom (h : IsPullback i' g f i) :
    (GradedQuasicoherentAlgebra.pullback g).obj i.normalConeAlgebra ⟶ i'.normalConeAlgebra :=
  eqToHom (by rw [normalConeAlgebra_def]) ≫
    reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder h) ≫
      inv (reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder_homOfLE h)) ≫
        (GradedQuasicoherentAlgebra.pullbackId X').hom.app _ ≫
          eqToHom (by rw [Functor.id_obj, normalConeAlgebra_def])

/-- The comparison of normal cone algebras is the comparison of Rees algebras along `f ∣_ U`,
followed by the inverse of the comparison along the open immersion `f⁻¹(U) ⟶ i'.coborderRange`. -/
theorem normalConeAlgebraPullbackHom_def (h : IsPullback i' g f i) :
    normalConeAlgebraPullbackHom h =
      eqToHom (by rw [normalConeAlgebra_def]) ≫
        reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder h) ≫
          inv (reesAlgebraPullbackHomOfIsPullback (isPullback_liftPreimageCoborder_homOfLE h)) ≫
            (GradedQuasicoherentAlgebra.pullbackId X').hom.app _ ≫
              eqToHom (by rw [Functor.id_obj, normalConeAlgebra_def]) :=
  (rfl)

/-- The comparison of normal cone algebras is an epimorphism in every degree. -/
instance epi_normalConeAlgebraPullbackHom_hom_hom_hom (h : IsPullback i' g f i) (n : ℕ) :
    Epi ((normalConeAlgebraPullbackHom h).hom.hom.hom n) := by
  rw [normalConeAlgebraPullbackHom_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom,
    GradedObject.categoryOfGradedObjects_comp]
  infer_instance

/-- The comparison of normal cone algebras on the underlying quasi-coherent algebras
`g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹`, where the pullback of the direct sum is identified with the
direct sum of the pullbacks. -/
def normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    (QuasicoherentAlgebra.pullback g).obj
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra) ⟶
      GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i'.normalConeAlgebra :=
  (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso g).hom.app i.normalConeAlgebra ≫
    GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (normalConeAlgebraPullbackHom h)

/-- The comparison on the underlying quasi-coherent algebras is the direct sum of the graded
comparison, preceded by `g^* (⨁ₙ Aₙ) ≅ ⨁ₙ g^* Aₙ`. -/
theorem normalConeQuasicoherentAlgebraPullbackHom_def (h : IsPullback i' g f i) :
    normalConeQuasicoherentAlgebraPullbackHom h =
      (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso g).hom.app
          i.normalConeAlgebra ≫
        GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (normalConeAlgebraPullbackHom h) :=
  (rfl)

/-- The comparison of normal cone algebras is a surjection of quasi-coherent algebras. -/
instance epi_normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    Epi (normalConeQuasicoherentAlgebraPullbackHom h).hom.hom.hom := by
  have : Epi (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
      (normalConeAlgebraPullbackHom h)).hom.hom.hom :=
    GradedQuasicoherentAlgebra.epi_toQuasicoherentAlgebra_map _ fun n _ ↦ inferInstance
  rw [normalConeQuasicoherentAlgebraPullbackHom_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom]
  infer_instance

/-- **Normal cones under base change.** For a pullback square `h` exhibiting the immersion
`i' : X' ⟶ Y'` as the base change of the immersion `i : X ⟶ Y` along `f : Y' ⟶ Y`, with
projection `g : X' ⟶ X`, the morphism `C_{X'} Y' ⟶ X' ×_X C_X Y` of normal cones: the relative
spectrum of the comparison `g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹`, followed by the identification of
the relative spectrum of the pullback with the fibre product. It is a closed immersion
(`isClosedImmersion_normalConeToPullback`) over `X'` (`normalConeToPullback_snd`). -/
def normalConeToPullback (h : IsPullback i' g f i) :
    i'.normalCone ⟶ pullback i.normalConeToBase g :=
  CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
    (isPullback_relativeSpecPullbackFst _ g).isoPullback.hom

/-- The morphism of normal cones is the relative spectrum of the comparison of algebras, followed
by the identification of the relative spectrum of the pullback with the fibre product. -/
theorem normalConeToPullback_def (h : IsPullback i' g f i) :
    normalConeToPullback h =
      CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
        (isPullback_relativeSpecPullbackFst _ g).isoPullback.hom :=
  (rfl)

/-- The morphism of normal cones, followed by the projection to `C_X Y`, is the relative
spectrum of the comparison of algebras followed by the projection
`Spec_{X'} (g^* (⨁ₙ Iⁿ/Iⁿ⁺¹)) ⟶ C_X Y`. -/
@[reassoc]
theorem normalConeToPullback_fst (h : IsPullback i' g f i) :
    normalConeToPullback h ≫ pullback.fst _ _ =
      CommMon.relativeSpecMap (normalConeQuasicoherentAlgebraPullbackHom h).hom ≫
        relativeSpecPullbackFst _ g := by
  exact (Category.assoc _ _ _).trans (congrArg _ (IsPullback.isoPullback_hom_fst _))

/-- The morphism of normal cones lies over `X'`: followed by the projection to `X'` it is the
projection `C_{X'} Y' ⟶ X'`. -/
@[reassoc (attr := simp)]
theorem normalConeToPullback_snd (h : IsPullback i' g f i) :
    normalConeToPullback h ≫ pullback.snd _ _ = i'.normalConeToBase := by
  exact (Category.assoc _ _ _).trans ((congrArg _ (IsPullback.isoPullback_hom_snd _)).trans
    (CommMon.relativeSpecMap_relativeSpecToBase _))

/-- **The normal cone of a base change embeds in the base change of the normal cone.** For a
pullback square of immersions, `C_{X'} Y' ⟶ X' ×_X C_X Y` is a closed immersion, since
`g^* (⨁ₙ Iⁿ/Iⁿ⁺¹) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹` is surjective. -/
instance isClosedImmersion_normalConeToPullback (h : IsPullback i' g f i) :
    IsClosedImmersion (normalConeToPullback h) := by
  rw [normalConeToPullback_def]
  have := CommMon.isClosedImmersion_relativeSpecMap_of_epi
    (normalConeQuasicoherentAlgebraPullbackHom h).hom
  -- Instance search fails on the iso factor of the unfolded composite, so both factors are named.
  have hI : IsClosedImmersion (isPullback_relativeSpecPullbackFst
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj i.normalConeAlgebra)
        g).isoPullback.hom :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ this hI

section Flat

variable [Flat f]

/-- Along a flat morphism the comparison of normal cone algebras is an isomorphism. -/
instance isIso_normalConeAlgebraPullbackHom (h : IsPullback i' g f i) :
    IsIso (normalConeAlgebraPullbackHom h) := by
  rw [normalConeAlgebraPullbackHom_def]
  infer_instance

/-- Along a flat morphism the comparison of the underlying quasi-coherent algebras of the normal
cone algebras is an isomorphism. -/
instance isIso_normalConeQuasicoherentAlgebraPullbackHom (h : IsPullback i' g f i) :
    IsIso (normalConeQuasicoherentAlgebraPullbackHom h) := by
  rw [normalConeQuasicoherentAlgebraPullbackHom_def]
  infer_instance

/-- **Normal cones commute with flat base change.** For a pullback square of immersions
along a flat morphism `f : Y' ⟶ Y`, the closed immersion `C_{X'} Y' ⟶ X' ×_X C_X Y` is an
isomorphism. -/
instance isIso_normalConeToPullback (h : IsPullback i' g f i) :
    IsIso (normalConeToPullback h) := by
  rw [normalConeToPullback_def]
  -- Instance search fails on the unfolded composite, so both factors are named.
  exact IsIso.comp_isIso' (CommMon.isIso_relativeSpecMap _) (Iso.isIso_hom _)

end Flat

section OpenImmersion

variable {X V Y : Scheme.{u}} (j : X ⟶ V) (o : V ⟶ Y) [IsOpenImmersion o]

/-- For an open immersion `o : V ⟶ Y`, the immersion `j : X ⟶ V` is the base change of `j ≫ o`
along `o`, with the identity of `X` as projection. -/
theorem isPullback_comp_of_isOpenImmersion : IsPullback j (𝟙 X) o (j ≫ o) := by
  have H : Set.range (j ≫ o) ⊆ Set.range o := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have hl : IsOpenImmersion.lift o (j ≫ o) H = j := by
    rw [← cancel_mono o, IsOpenImmersion.lift_fac]
  have h := IsOpenImmersion.isPullback_lift_id (j ≫ o) o H
  rwa [hl] at h

variable [IsImmersion j]

/-- **The normal cone does not change under shrinking the ambient scheme to an open.** For an
immersion `j : X ⟶ V` and an open immersion `o : V ⟶ Y`, the normal cone of `j` is that of
`j ≫ o`: `j` is the base change of `j ≫ o` along the flat `o`
(`isPullback_comp_of_isOpenImmersion`), so `C_X V ⟶ X ×_X C_X Y` is an isomorphism
(`isIso_normalConeToPullback`), followed by the projection `X ×_X C_X Y ⟶ C_X Y`. -/
def normalConeIsoOfIsOpenImmersion : j.normalCone ≅ (j ≫ o).normalCone :=
  asIso (normalConeToPullback (isPullback_comp_of_isOpenImmersion j o)) ≪≫
    asIso (pullback.fst (j ≫ o).normalConeToBase (𝟙 X))

/-- The isomorphism `normalConeIsoOfIsOpenImmersion` is `normalConeToPullback` followed by the
first projection. -/
theorem normalConeIsoOfIsOpenImmersion_hom :
    (normalConeIsoOfIsOpenImmersion j o).hom =
      normalConeToPullback (isPullback_comp_of_isOpenImmersion j o) ≫ pullback.fst _ _ :=
  (rfl)

/-- The isomorphism `normalConeIsoOfIsOpenImmersion` lies over `X`. -/
@[reassoc (attr := simp)]
theorem normalConeIsoOfIsOpenImmersion_hom_normalConeToBase :
    (normalConeIsoOfIsOpenImmersion j o).hom ≫ (j ≫ o).normalConeToBase = j.normalConeToBase := by
  rw [normalConeIsoOfIsOpenImmersion_hom, Category.assoc, pullback.condition, Category.comp_id,
    normalConeToPullback_snd]

end OpenImmersion

end Immersion

end

end AlgebraicGeometry.Scheme.Hom
