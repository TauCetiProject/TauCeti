/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Integral.Normal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Integral morphisms with lifts of field-valued points

An integral morphism between integral schemes with normal target is an isomorphism if the
canonical morphism from the function field of the target lifts. For a possibly disconnected
normal target, lifts of all field-valued points also imply integrality of the target.

Points with values in an algebraically closed field lift along every surjective integral morphism
(`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegralHom`).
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
  -- the fibre product is the spectrum of a nonzero integral `K`-algebra `A`, and the residue field
  -- of `A` at a maximal ideal is `K`
  let W := pullback f t
  have : IsAffine W := isAffine_of_isAffineHom (pullback.snd f t)
  have : Nonempty W := ⟨((pullback.snd f t).surjective default).choose⟩
  let φ := Spec.preimage (W.isoSpec.inv ≫ pullback.snd f t)
  have hφ : Spec.map φ = W.isoSpec.inv ≫ pullback.snd f t := Spec.map_preimage _
  have hi : φ.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hφ]
    infer_instance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(W, ⊤)
  let ψ := φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk m)
  have hψ : Function.Bijective ψ.hom := by
    let := ψ.hom.toAlgebra
    have : Algebra.IsIntegral K (Γ(W, ⊤) ⧸ m) :=
      ⟨hi.trans _ _ ((Ideal.Quotient.mk m).isIntegral_of_surjective Ideal.Quotient.mk_surjective)⟩
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr hψ
  have h : Spec.map ψ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ W.isoSpec.inv ≫
      pullback.snd f t := by rw [Spec.map_comp, hφ]
  refine ⟨inv (Spec.map ψ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫
    W.isoSpec.inv ≫ pullback.fst f t, ?_⟩
  simp only [Category.assoc]
  rw [pullback.condition, IsIso.inv_comp_eq, h]
  simp only [Category.assoc]

end AlgebraicGeometry.Scheme.Hom
