/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Charts
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField

/-!
# Generic first coordinate of a plane cubic defined by sections

Evaluating the section ratios at the generic point describes the map to a Weierstrass cubic.
After base change, the pullback of the affine coordinate `X/Z` is the germ of the corresponding
ratio on the inverse image of the chart `Z ≠ 0`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} (W : WeierstrassCurve R)
  (L : InvertibleSheaf X) (s : Fin 3 → Γ(L.obj, ⊤)) (φ : R →+* Γ(X, ⊤))
  (h : W.SectionEquation L s φ) (hgen : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
  (g : Y ⟶ X)

/-- At a generic point in any nonvanishing chart, the cubic morphism is represented by
the germs of the three normalized sections on that chart. -/
theorem fromSpecStalk_projModelMapOfSections [IrreducibleSpace Y] (i : Fin 3)
    [Nonempty (g ⁻¹ᵁ L.obj.nonvanishingLocus (s i))] :
    let D := L.obj.nonvanishingLocus (s i)
    let a := (X.presheaf.map D.leTop.op).hom.comp φ
    let b := (g.app D ≫ Y.germToFunctionField (g ⁻¹ᵁ D)).hom
    let P := b ∘ L.sectionRatio s i
    ∃ (hP : (W.toProjective.map (b.comp a)).Equation P) (hi : IsUnit (P i)),
      Y.fromSpecStalk (genericPoint Y) ≫ g ≫ W.projModelMapOfSections L s φ h hgen =
        W.projModelPoint (b.comp a) hP hi := by
  let D := L.obj.nonvanishingLocus (s i)
  let V := g ⁻¹ᵁ D
  let a := (X.presheaf.map D.leTop.op).hom.comp φ
  let b := (g.app D ≫ Y.germToFunctionField V).hom
  have hη : genericPoint Y ∈ V :=
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  let δ := V.fromSpecStalkOfMem (genericPoint Y) hη
  have hb : δ ≫ (g ∣_ D) ≫ D.toSpecΓ = Spec.map (CommRingCat.ofHom b) := by
    rw [← Scheme.Opens.toSpecΓ_naturality, ← Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_toSpecΓ, ← Spec.map_comp]
    rfl
  have hP : (W.toProjective.map (b.comp a)).Equation (b ∘ L.sectionRatio s i) := by
    simpa only [WeierstrassCurve.map_map] using (h i).map b
  refine ⟨hP, (L.isUnit_sectionRatio_self s i).map b, ?_⟩
  rw [← V.fromSpecStalkOfMem_ι (genericPoint Y) hη, Category.assoc,
    ← morphismRestrict_ι_assoc, W.ι_projModelMapOfSections, localProjModelMap_def,
    ← Category.assoc (g ∣_ D) D.toSpecΓ, ← Category.assoc]
  change (δ ≫ (g ∣_ D) ≫ D.toSpecΓ) ≫ _ = _
  rw [hb, W.SpecMap_projModelPoint]

/-- The pullback of the affine first coordinate over a domain is the germ of the
first section ratio, including after extending the base of the plane cubic. -/
theorem functionFieldAlgHom_genericX_projModelMapOfSections [IsIntegral Y]
    {k : Type u} [CommRing k] [IsDomain k] (ρ : R →+* k) [Y.Over (Spec (.of k))]
    (f : Y ⟶ (W.map ρ).projModel) [IsDominant f] [f.IsOver (Spec (.of k))]
    (hf : f ≫ W.projModelBaseChange ρ = g ≫ W.projModelMapOfSections L s φ h hgen)
    [Nonempty (g ⁻¹ᵁ L.obj.nonvanishingLocus (s 2))] :
    let D := L.obj.nonvanishingLocus (s 2)
    f.functionFieldAlgHom k
        ((W.map ρ).projModelFunctionFieldBaseAlgEquiv.symm (W.map ρ).toAffine.genericX) =
      Y.germToFunctionField (g ⁻¹ᵁ D) (g.app D (L.sectionRatio s 2 0)) := by
  let D := L.obj.nonvanishingLocus (s 2)
  let a := (X.presheaf.map D.leTop.op).hom.comp φ
  let b := (g.app D ≫ Y.germToFunctionField (g ⁻¹ᵁ D)).hom
  let P := b ∘ L.sectionRatio s 2
  let η := Y.fromSpecStalk (genericPoint Y)
  obtain ⟨hP, hi, hη⟩ := W.fromSpecStalk_projModelMapOfSections L s φ h hgen g 2
  change η ≫ g ≫ _ = W.projModelPoint (b.comp a) (P := P) hP hi at hη
  obtain ⟨⟨κ⟩, hκ⟩ := Spec.map_surjective (η ≫ f ≫ (W.map ρ).projModelOver)
  change Spec.map (CommRingCat.ofHom κ) = _ at hκ
  have hbase : Spec.map (CommRingCat.ofHom (κ.comp ρ)) =
      Spec.map (CommRingCat.ofHom (b.comp a)) := calc
    _ = ((η ≫ f) ≫ W.projModelBaseChange ρ) ≫ W.projModelOver := by
      simp only [CommRingCat.ofHom_comp, Spec.map_comp, hκ, Category.assoc,
        W.projModelBaseChange_projModelOver]
    _ = (η ≫ g ≫ W.projModelMapOfSections L s φ h hgen) ≫ W.projModelOver := by
      rw [Category.assoc η f, hf]
    _ = _ := by rw [hη, W.projModelPoint_projModelOver]
  have hc : κ.comp ρ = b.comp a := congrArg CommRingCat.Hom.hom (Spec.map_injective hbase)
  have hPk : ((W.map ρ).toProjective.map κ).Equation P := by
    simpa only [WeierstrassCurve.map_map, hc] using hP
  have hpoint : η ≫ f = (W.map ρ).projModelPoint κ hPk hi := by
    apply (W.isPullback_projModelBaseChange ρ).hom_ext
    · rw [Category.assoc, hf, hη, projModelPoint_projModelBaseChange]
      congr 1
      exact hc.symm
    · rw [Category.assoc, ← hκ, projModelPoint_projModelOver]
  have hval := (W.map ρ).functionFieldAlgHom_genericX_mul_of_genericPoint f κ hPk hi hpoint
  change _ = b (L.sectionRatio s 2 0)
  simpa only [P, Function.comp_apply, L.sectionRatio_self, map_one, mul_one] using hval

end WeierstrassCurve
