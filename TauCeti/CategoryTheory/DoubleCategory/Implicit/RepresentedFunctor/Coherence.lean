/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Concatenation
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.InducedCategory

/-!
# Coherence of natural path reduction with concatenation

The natural comparison between reducing then mapping and mapping then reducing
respects path concatenation. Along the factorwise route, reducing a concatenated
path in the source via `R₁.repCompComparison`, passing to target generators via
`generatorCompComparison`, applying `repFunctorComparison` to each factor, and
composing the resulting generators agrees with the concatenated route: comparing
on the whole concatenated path via `repFunctorComparison`, transporting along
`horizontalCompComparison`, and reducing the target concatenation via
`R₂.repCompComparison`.

Empty paths are included, and generator composition need not be strict. The
equality is stated both on individual pairs of paths and as an equality of
natural isomorphisms on the product hom-category. Applying the results to the
transposed functor gives the vertical version.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

/-- The comparison between mapping and reducing respects path concatenation: the
factorwise route through source concatenation reduction `R₁.repCompIso`,
generator-composition preservation, and factorwise reduction comparisons agrees
with the concatenated route through `repFunctorComparison` on the composite path,
`horizontalCompComparison`, and target concatenation reduction `R₂.repCompIso`. -/
theorem repFunctorComparison_hom_app_comp {a b c : O₁}
    (p : D₁.HorizontalGlobular a b) (q : D₁.HorizontalGlobular b c) :
    (F.horizontalGeneratorFunctor a c).map (R₁.repCompIso p q).hom ≫
        eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj c))
          (hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)) ≫
        (R₂.compFunctor (F.obj a) (F.obj b) (F.obj c)).map
          (Prod.mkHom ((hF.repFunctorComparison a b).hom.app p)
            ((hF.repFunctorComparison b c).hom.app q)) =
      (hF.repFunctorComparison a c).hom.app ⟨@Quiver.Path.comp O₁ H₁ a b c p.edge q.edge⟩ ≫
        (R₂.repFunctor (F.obj a) (F.obj c)).map
          ((F.toStrictDoubleFunctor.horizontalCompComparison a b c).hom.app (p, q)) ≫
        (R₂.repCompIso ⟨F.hMap p.edge⟩ ⟨F.hMap q.edge⟩).hom := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  dsimp only
  simp only [repFunctorComparison_hom_app,
    StrictDoubleFunctor.horizontalCompComparison_hom_app]
  have hpq : Prod.mkHom
      (eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p))
      (eqToHom (C := D₂.HorizontalGenerator (F.obj b) (F.obj c)) (hF.map_rep q)) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b) ×
        D₂.HorizontalGenerator (F.obj b) (F.obj c))
        (Prod.ext (hF.map_rep p) (hF.map_rep q)) := by
    ext <;> simp
  -- `horizontalGeneratorFunctor.obj` is definitionally `F.hGenerator`.
  erw [hpq, eqToHom_map, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]
  have hnat := (F.horizontalGeneratorComparison a c).hom.naturality (R₁.repCompIso ⟨p⟩ ⟨q⟩).hom
  have hmap := congrArg Iso.hom (hF.map_repCompIso p q)
  simp only [Functor.comp_map, horizontalGeneratorComparison_hom_app,
    inducedFunctor_map] at hnat
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom] at hmap
  exact (TauCeti.InducedCategory.comp_eqToHom_eq_eqToHom_comp_iff _ _).mpr
    ((comp_eqToHom_eq_eqToHom_comp_iff _ _ _ _ _ _).mpr (hnat.trans (congrArg _ hmap)))

/-- The natural square relating the source and target concatenation-reduction
comparisons `R₁.repCompComparison` and `R₂.repCompComparison` with the functor's
generator-composition comparison `generatorCompComparison`, the path-concatenation
comparison `horizontalCompComparison`, and the reduction comparisons
`repFunctorComparison`, as an equality of natural isomorphisms on the product of
globular hom-categories. -/
theorem repFunctorComparison_repCompComparison (a b c : O₁) :
    Functor.isoWhiskerRight (R₁.repCompComparison a b c)
        (F.horizontalGeneratorFunctor a c) ≪≫
      Functor.isoWhiskerLeft ((R₁.repFunctor a b).prod (R₁.repFunctor b c))
        (hF.generatorCompComparison a b c) ≪≫
      Functor.isoWhiskerRight
        (NatIso.prod (hF.repFunctorComparison a b) (hF.repFunctorComparison b c))
        (R₂.compFunctor (F.obj a) (F.obj b) (F.obj c)) =
    Functor.isoWhiskerLeft D₁.hCompFunctor (hF.repFunctorComparison a c) ≪≫
      Functor.isoWhiskerRight (F.toStrictDoubleFunctor.horizontalCompComparison a b c)
        (R₂.repFunctor (F.obj a) (F.obj c)) ≪≫
      Functor.isoWhiskerLeft
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).prod
          (F.toStrictDoubleFunctor.horizontalGlobularFunctor b c))
        (R₂.repCompComparison (F.obj a) (F.obj b) (F.obj c)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext ⟨p, q⟩
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatIso.prod_hom, NatTrans.prod, Functor.comp_obj,
    HorizontalRepresentation.repCompComparison_hom_app, generatorCompComparison_hom_app,
    Functor.prod_obj]
  exact hF.repFunctorComparison_hom_app_comp p q

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
