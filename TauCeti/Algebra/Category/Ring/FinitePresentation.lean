/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.RingHomProperties

/-!
# Descent of finitely presented algebras

A finitely presented algebra over a filtered colimit of commutative rings is a pushout
of a finitely presented algebra over one stage. Lift the finitely many coefficients of a
native algebra presentation to a common stage, then use its model and tensor equivalence.
This is the affine object-descent step for finitely presented schemes.

A property of ring maps stable under base change spreads out of small filtered colimits
if every map with the property admits a model with the property over a finite type ℤ-algebra.
For a model `A₀ → B₀`, only the source `A₀` must be of finite type over ℤ.
No finiteness over ℤ is required of `B₀`.

## Main results

* `TauCeti.CommRingCat.exists_isPushout_of_finitePresentation`: descent to a stage, with
  independently sized indexing categories.
* `RingHom.FinitePresentation.preIndSpreads`: the instance for morphism-property consumers.
* `RingHom.IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType`: the model criterion
  used for smooth and étale maps.
-/

public section

universe categoryHom categoryObj ringUniverse

open CategoryTheory Limits

namespace TauCeti.CommRingCat

/-- A finitely presented algebra over a filtered colimit is the pushout of a finitely presented
algebra over one stage. -/
theorem exists_isPushout_of_finitePresentation
    {Index : Type categoryObj} [Category.{categoryHom} Index] [IsFiltered Index]
    (diagram : Index ⥤ CommRingCat.{ringUniverse}) (cocone : Cocone diagram)
    [PreservesColimit diagram (forget CommRingCat)] (colimit : IsColimit cocone)
    {T : CommRingCat.{ringUniverse}} (f : cocone.pt ⟶ T) (hfp : f.hom.FinitePresentation) :
    ∃ (stage : Index) (B : CommRingCat.{ringUniverse})
      (fᵢ : diagram.obj stage ⟶ B) (_ : fᵢ.hom.FinitePresentation)
      (g : B ⟶ T), IsPushout (cocone.ι.app stage) fᵢ f g := by
  classical
  let := f.hom.toAlgebra
  have : Algebra.FinitePresentation cocone.pt T := hfp
  let P := Algebra.Presentation.ofFinitePresentation cocone.pt T
  let : Fintype P.coeffs := P.finite_coeffs.fintype
  -- Only the finite coefficient set must be lifted; the native model handles the relations.
  have hsurj : ∀ r : cocone.pt, ∃ (j : Index) (x : diagram.obj j),
      (cocone.ι.app j).hom x = r := by
    simpa only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, CommRingCat.forget_map_apply]
      using! Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget _) colimit)
  choose j x hx using fun r : P.coeffs ↦ hsurj r
  obtain ⟨i, hi⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let : Algebra (diagram.obj i) cocone.pt := (cocone.ι.app i).hom.toAlgebra
  let : Algebra (diagram.obj i) T := (f.hom.comp (cocone.ι.app i).hom).toAlgebra
  have : IsScalarTower (diagram.obj i) cocone.pt T :=
    IsScalarTower.of_algebraMap_eq' (R := diagram.obj i) (S := cocone.pt) (A := T) rfl
  have : P.HasCoeffs (diagram.obj i) := by
    constructor
    intro r hr
    obtain ⟨hji⟩ := hi (Finset.mem_image_of_mem j (Finset.mem_univ (⟨r, hr⟩ : P.coeffs)))
    refine ⟨diagram.map hji (x ⟨r, hr⟩), ?_⟩
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      using (congrArg (fun g ↦ g.hom (x ⟨r, hr⟩)) (cocone.w hji)).trans (hx ⟨r, hr⟩)
  let B := P.ModelOfHasCoeffs (diagram.obj i)
  let e := P.tensorModelOfHasCoeffsEquiv (diagram.obj i)
  refine ⟨i, CommRingCat.of B, CommRingCat.ofHom (algebraMap (diagram.obj i) B),
    RingHom.finitePresentation_algebraMap.mpr inferInstance,
    CommRingCat.ofHom (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom), ?_⟩
  refine (CommRingCat.isPushout_tensorProduct (diagram.obj i) cocone.pt B).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
    (by simp [RingHom.algebraMap_toAlgebra]) (by simp) ?_
    (CommRingCat.ofHom_comp _ _).symm
  ext r
  -- The tensor product's `SMul` is not found by unification against `Algebra.toSMul`, so name
  -- the algebras of `e` explicitly.
  simpa [RingHom.algebraMap_toAlgebra] using
    AlgEquiv.commutes (R := cocone.pt) (A₁ := TensorProduct (diagram.obj i) cocone.pt B)
      (A₂ := T) e r

end TauCeti.CommRingCat

namespace RingHom

/-- Finitely presented ring maps descend out of small filtered colimits. -/
instance FinitePresentation.preIndSpreads :
    MorphismProperty.PreIndSpreads.{ringUniverse}
      (toMorphismProperty FinitePresentation : MorphismProperty CommRingCat.{ringUniverse}) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    obtain ⟨j, B, f', hf', g, h⟩ :=
      TauCeti.CommRingCat.exists_isPushout_of_finitePresentation D c hc f hf
    exact ⟨j, B, f', g, h, hf'⟩

open scoped TensorProduct

/-- A property of ring maps stable under base change spreads out of small filtered colimits
if every algebra with the property is a base change of one with the property over a finite
type ℤ-algebra. The map from this ring of definition to the base need not be injective. -/
theorem IsStableUnderBaseChange.preIndSpreads_of_exists_finiteType
    {P : ∀ {R S : Type ringUniverse} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : IsStableUnderBaseChange P)
    (hmodel : ∀ (A B : Type ringUniverse) [CommRing A] [CommRing B] [Algebra A B],
      P (algebraMap A B) →
        ∃ (A₀ B₀ : Type ringUniverse) (_ : CommRing A₀) (_ : CommRing B₀)
          (_ : Algebra A₀ A) (_ : Algebra A₀ B₀),
          Algebra.FiniteType ℤ A₀ ∧ P (algebraMap A₀ B₀) ∧ Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀)) :
    MorphismProperty.PreIndSpreads.{ringUniverse} (toMorphismProperty P) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    -- The proof follows the plan of `Ring.DirectLimit.exists_etale_finite_algEquiv_tensorProduct`
    -- for finite étale algebras. We factor the map from the ring of definition to the colimit
    -- through a stage, then use pasting of pushout squares to recover the original algebra.
    let := f.hom.toAlgebra
    obtain ⟨A₀, B₀, _, _, _, _, hft, hb, ⟨e⟩⟩ := hmodel c.pt T
      (by simpa [toMorphismProperty, algebraMap_toAlgebra] using hf)
    -- The initial ring in the diagram's universe is ULift ℤ. Transport finite presentation
    -- along its equivalence with ℤ to factor A₀ → colim D through a stage.
    obtain ⟨i, a, -, ha⟩ := EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ D
      ((Functor.isInitialConst J CommRingCat.isInitial).to D)
      (CommRingCat.ofHom ((algebraMap ℤ A₀).comp (ULift.ringEquiv (R := ℤ)).toRingHom)) c hc
      ((finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp hft)).comp
        (FinitePresentation.of_bijective ULift.ringEquiv.bijective))
      (CommRingCat.ofHom (algebraMap A₀ c.pt)) fun _ ↦ CommRingCat.isInitial.hom_ext _ _
    -- Push the model out along a and cancel this square from the outer tensor product square.
    let b := CommRingCat.ofHom (algebraMap A₀ B₀)
    let E := e.symm.toRingEquiv.toCommRingCatIso
    have : (toMorphismProperty P).IsStableUnderCobaseChange :=
      isStableUnderCobaseChange_toMorphismProperty_iff.mpr hP
    refine ⟨i, _, pushout.inl a b, _, IsPushout.of_left'
      (h₂₃ := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ E.hom)
      ?_ (.of_hasPushout a b), (toMorphismProperty P).pushout_inl a b hb⟩
    refine (CommRingCat.isPushout_tensorProduct A₀ c.pt B₀).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) E (by simpa using ha) (by simp [b]) ?_ (by simp)
    -- The algebra equivalence sends the left inclusion to the original map f.
    ext x
    simpa [E, algebraMap_toAlgebra] using e.symm.commutes x

end RingHom
