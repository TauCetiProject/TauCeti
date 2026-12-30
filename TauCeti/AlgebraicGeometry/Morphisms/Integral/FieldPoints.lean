/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Integral.Normal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Affine
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-!
# Integral morphisms with lifts of field-valued points

An integral morphism between integral schemes with normal target is an isomorphism if the
canonical morphism from the function field of the target lifts. For a possibly disconnected
normal target, lifts of all field-valued points also imply integrality of the target.

Points with values in an algebraically closed field lift along every surjective integral morphism
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegralHom`), and the lifts of a given point do
not change when the field is extended
(`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_isIntegralHom`).
-/

public section

open CategoryTheory IsLocalRing Limits Topology TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An integral morphism of integral schemes with normal target is an isomorphism if the canonical
morphism from the function field of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_section_genericPoint [IsIntegral X] [IsIntegral Y]
    [IsNormalScheme Y] [IsIntegralHom f] (x : Spec Y.functionField ⟶ X)
    (hx : x ≫ f = Y.fromSpecStalk (genericPoint Y)) : IsIso f := by
  have : IsDominant (x ≫ f) := by
    rw [hx]
    infer_instance
  have : IsDominant f := IsDominant.of_comp x f
  have hfx : f (x (closedPoint Y.functionField)) = genericPoint Y :=
    (Scheme.Hom.comp_apply x f (closedPoint Y.functionField)).symm.trans
      ((congrArg (fun m : Spec Y.functionField ⟶ Y ↦ m (closedPoint Y.functionField)) hx).trans
        Scheme.fromSpecStalk_closedPoint)
  have hη : x (closedPoint Y.functionField) = genericPoint X := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    apply Order.coheight_eq_zero.mp
    rw [← f.coheight_apply_eq_coheight, hfx, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hp : genericPoint (Spec Y.functionField) = closedPoint Y.functionField :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) _ _
  have : IsDominant x := isDominant_iff_genericPoint_eq.mpr (congrArg (fun p ↦ x p) hp |>.trans hη)
  have := f.isIso_fromNormalization_of_isDominant_section x hx
  rw [← f.toNormalization_fromNormalization]
  infer_instance

/-- An integral morphism from an integral scheme to a normal scheme is an
isomorphism if every field-valued point of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_fieldValuedPoint_lifts [IsIntegral X] [IsNormalScheme Y]
    [IsIntegralHom f]
    (h : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ f = y) : IsIso f := by
  have : Surjective f := f.surjective_of_geometricPoint_lifts fun K _ _ p ↦ h K p
  have : IrreducibleSpace Y := f.surjective.irreducibleSpace f.continuous
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  obtain ⟨x, hx⟩ := h Y.functionField (Y.fromSpecStalk (genericPoint Y))
  exact f.isIso_of_isIntegralHom_of_section_genericPoint x hx

/-- **Points with values in an algebraically closed field lift along integral surjections**, without
extending the field. -/
theorem exists_comp_eq_of_isIntegralHom [IsIntegralHom f] [Surjective f] {K : Type u} [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Y) : ∃ x : Spec (.of K) ⟶ X, x ≫ f = t := by
  -- the fibre product is the spectrum of a nonzero integral `K`-algebra, which maps to `K`
  obtain ⟨R, φ, i, hi, h⟩ := f.exists_isPullback_specMap_of_isIntegralHom t
  have : Surjective (Spec.map φ) := MorphismProperty.of_isPullback h ‹_›
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨((Spec.map φ).surjective default).choose⟩
  obtain ⟨χ, hχ⟩ := φ.hom.exists_ringHom_comp_eq_of_isIntegral (RingHom.id K) hi
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp φ.hom.injective]; exact bot_le)
  have hφχ : φ ≫ CommRingCat.ofHom χ = 𝟙 _ := CommRingCat.hom_ext hχ
  exact ⟨Spec.map (CommRingCat.ofHom χ) ≫ i, by
    simp [h.w, ← Spec.map_comp_assoc, hφχ]⟩

/-- **Lifts of an algebraically closed point along an integral morphism do not change under
extension of the field.** Let `f : X ⟶ Y` be integral, `s : Spec Ω ⟶ Y` with `Ω` algebraically
closed and `φ : Spec Ω' ⟶ Spec Ω` for a field, or only a domain, `Ω'`. Then `u ↦ φ ≫ u` is a
bijection from the lifts of `s` to `X` onto the lifts of `φ ≫ s`. The version for unramified
morphisms, where `Ω` need only be separably closed, is
`AlgebraicGeometry.Scheme.Hom.bijective_comp_of_formallyUnramified`. -/
theorem bijective_comp_of_isIntegralHom [IsIntegralHom f] {Ω Ω' : Type u} [Field Ω]
    [IsAlgClosed Ω] [CommRing Ω'] [IsDomain Ω'] (φ : Spec (.of Ω') ⟶ Spec (.of Ω))
    (s : Spec (.of Ω) ⟶ Y) :
    Function.Bijective fun u : {u : Spec (.of Ω) ⟶ X // u ≫ f = s} ↦
      (⟨φ ≫ u.val, by rw [Category.assoc, u.property]⟩ :
        {v : Spec (.of Ω') ⟶ X // v ≫ f = φ ≫ s}) := by
  refine ⟨fun u v h ↦ Subtype.ext ((cancel_epi φ).mp congr(($h).val)), ?_⟩
  rintro ⟨v, hv⟩
  -- the fibre of `f` over `s` is the spectrum of an integral `Ω`-algebra `R`
  obtain ⟨R, ρ, i, hρ, h⟩ := f.exists_isPullback_specMap_of_isIntegralHom s
  obtain ⟨g, rfl⟩ := Spec.map_surjective φ
  let := ρ.hom.toAlgebra
  let := g.hom.toAlgebra
  have : Algebra.IsIntegral Ω R := ⟨hρ⟩
  -- points of `Spec R` with values in `Ω` and in `Ω'` are its underlying scheme points
  have hw : (h.lift v _ hv).IsOver (Spec (.of Ω)) := ⟨h.lift_snd v _ hv⟩
  obtain ⟨⟨u, hu⟩, huw⟩ := (specOverPointEquivPrimeSpectrum Ω R Ω).surjective
    (specOverPointEquivPrimeSpectrum Ω R Ω' ⟨_, hw⟩)
  have hgu : Spec.map g ≫ u = h.lift v _ hv := congrArg Subtype.val <|
    (specOverPointEquivPrimeSpectrum Ω R Ω').injective <|
      (specOverPointEquivPrimeSpectrum_specMap_comp (Algebra.ofId Ω Ω') u).trans huw
  have huρ : u ≫ Spec.map ρ = 𝟙 _ := hu.comp_over.trans (Spec.map_id _)
  exact ⟨⟨u ≫ i, by rw [Category.assoc, h.w, reassoc_of% huρ]⟩,
    Subtype.ext (by dsimp only; rw [reassoc_of% hgu, h.lift_fst])⟩

end AlgebraicGeometry.Scheme.Hom
