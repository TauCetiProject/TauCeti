/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Sequential telescopes in module categories

For any sequential diagram `D : ℕ ⥤ ModCat.{w} C`, the telescope short complex
`∐ D.obj ⟶ ∐ D.obj ⟶ colimit D` is short exact (`TauCeti.ModCat.shortExact_telescopeShortComplex`),
proved pointwise by transferring `ModuleCat.shortExact_telescopeShortComplex` along the equivalence
between abelian groups and `ℤ`-modules.

When every stage `D.obj i` is projective, both coproducts in the telescope are projective, so the
sequential colimit `colimit D` has projective dimension at most `1`
(`TauCeti.ModCat.hasProjectiveDimensionLE_one_colimit_of_projective`).

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, Lemma 2, pp. 98–100.
* B. L. Osofsky, *Upper bounds on homological dimensions*,
  Nagoya Math. J. 32 (1968), 315–322, §1, Lemma 1.2, p. 316.
-/

public section

universe w v u

open CategoryTheory Category DirectSum Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The telescope short complex `∐ D.obj ⟶ ∐ D.obj ⟶ colimit D` of a sequential diagram of
modules. Its first map subtracts the successor transition from each summand inclusion, and its
second map is induced by the colimit legs. -/
@[expose, implicit_reducible]
noncomputable def telescopeShortComplex (D : ℕ ⥤ ModCat.{w} C) : ShortComplex (ModCat.{w} C) :=
  ShortComplex.mk (X₃ := colimit D)
    (Sigma.desc fun i ↦ Sigma.ι D.obj i -
      D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1))
    (Sigma.desc (colimit.ι D)) (by
      apply Sigma.hom_ext
      intro i
      simp [Preadditive.sub_comp])

/-- The source of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₁ (D : ℕ ⥤ ModCat.{w} C) :
    (telescopeShortComplex D).X₁ = ∐ D.obj := (rfl)

/-- The middle object of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₂ (D : ℕ ⥤ ModCat.{w} C) :
    (telescopeShortComplex D).X₂ = ∐ D.obj := (rfl)

/-- The target of the telescope is the sequential colimit. -/
@[simp]
theorem telescopeShortComplex_X₃ (D : ℕ ⥤ ModCat.{w} C) :
    (telescopeShortComplex D).X₃ = colimit D := (rfl)

/-- On each summand, the first telescope map subtracts the transition to its successor. -/
@[simp]
theorem ι_telescopeShortComplex_f (D : ℕ ⥤ ModCat.{w} C) (i : ℕ) :
    Sigma.ι D.obj i ≫ (telescopeShortComplex D).f =
      Sigma.ι D.obj i - D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1) :=
  Sigma.ι_comp_desc _ _

/-- The second telescope map is induced by the colimit legs. -/
@[simp]
theorem telescopeShortComplex_g (D : ℕ ⥤ ModCat.{w} C) :
    (telescopeShortComplex D).g = Sigma.desc (colimit.ι D) := (rfl)

private theorem telescopeShortComplex_map_g {R : Type*} [Ring R] (D : ℕ ⥤ ModCat.{w} C)
    (E : ModCat.{w} C ⥤ ModuleCat.{w} R)
    (e : ModuleCat.of R (⨁ i, E.obj (D.obj i)) ≅ E.obj (∐ D.obj))
    (hι : ∀ i : ℕ, ModuleCat.ofHom (lof R ℕ (fun j ↦ E.obj (D.obj j)) i) ≫
      e.hom = E.map (Sigma.ι D.obj i)) :
    let t := E.mapCocone (colimit.cocone D)
    e.hom ≫ E.map (telescopeShortComplex D).g =
      ModuleCat.ofHom (toModule R ℕ t.pt (fun j ↦ (t.ι.app j).hom)) := by
  intro t
  apply Cofan.IsColimit.hom_ext (ModuleCat.coproductCoconeIsColimit fun i ↦ E.obj (D.obj i))
  intro i
  change ModuleCat.ofHom (lof R ℕ (fun j ↦ E.obj (D.obj j)) i) ≫ e.hom ≫
      E.map (telescopeShortComplex D).g =
    ModuleCat.ofHom (lof R ℕ (fun j ↦ E.obj (D.obj j)) i) ≫
      ModuleCat.ofHom (toModule R ℕ t.pt (fun j ↦ (t.ι.app j).hom))
  rw [← assoc, hι, ← E.map_comp, telescopeShortComplex_g, Sigma.ι_comp_desc]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    DirectSum.toModule_lof, t, Functor.mapCocone_ι_app, colimit.cocone_ι]

private theorem shortExact_map_telescopeShortComplex {R : Type*} [Ring R] (D : ℕ ⥤ ModCat.{w} C)
    (E : ModCat.{w} C ⥤ ModuleCat.{w} R) [E.Additive] [PreservesColimitsOfShape ℕ E]
    [PreservesColimitsOfShape (Discrete ℕ) E] :
    ((telescopeShortComplex D).map E).ShortExact := by
  let H := D ⋙ E
  let t := E.mapCocone (colimit.cocone D)
  let S := telescopeShortComplex D
  let P := ModuleCat.coproductCoconeIsColimit H.obj
  let Q := isColimitOfHasCoproductOfPreservesColimit E D.obj
  let e : ModuleCat.of R (⨁ i, H.obj i) ≅ E.obj (∐ D.obj) := P.coconePointUniqueUpToIso Q
  have hι (i : ℕ) :
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun j ↦ H.obj j) i) ≫ e.hom =
        E.map (Sigma.ι D.obj i) :=
    P.comp_coconePointUniqueUpToIso_hom Q (Discrete.mk i)
  have hι_apply (i : ℕ) (x : H.obj i) :
      e.hom.hom (DirectSum.lof R ℕ (fun j ↦ H.obj j) i x) =
        (E.map (Sigma.ι D.obj i)).hom x :=
    congrArg (fun m : H.obj i ⟶ E.obj (∐ D.obj) ↦ m.hom x) (hι i)
  have hf : e.hom ≫ E.map S.f = ModuleCat.ofHom (ModuleCat.telescopeDiff H) ≫ e.hom := by
    apply Cofan.IsColimit.hom_ext P
    intro i
    change ModuleCat.ofHom (lof R ℕ (fun j ↦ H.obj j) i) ≫ e.hom ≫ E.map S.f =
      ModuleCat.ofHom (lof R ℕ (fun j ↦ H.obj j) i) ≫
        ModuleCat.ofHom (ModuleCat.telescopeDiff H) ≫ e.hom
    rw [← assoc, hι, ← E.map_comp]
    dsimp only [S]
    rw [ι_telescopeShortComplex_f, E.map_sub, E.map_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, ModuleCat.hom_ofHom, ModuleCat.telescopeDiff_lof, map_sub, hι_apply,
      H, Functor.comp_map]
  have hg := telescopeShortComplex_map_g D E e hι
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ModuleCat.telescopeShortComplex H t) (S₂ := S.map E)
      (eqToIso (ModuleCat.telescopeShortComplex_X₁ H t) ≪≫ e)
      (eqToIso (ModuleCat.telescopeShortComplex_X₂ H t) ≪≫ e)
      (eqToIso (ModuleCat.telescopeShortComplex_X₃ H t)) ?_ ?_)
    (ModuleCat.shortExact_telescopeShortComplex H (isColimitOfPreserves E (colimit.isColimit D)))
  · simpa [S, ModuleCat.telescopeShortComplex_f, Iso.trans_hom, eqToIso.hom]
      using congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₁ H t) ≫ ·) hf
  · simpa [t, S, ModuleCat.telescopeShortComplex_g, Iso.trans_hom, eqToIso.hom]
      using congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₂ H t) ≫ ·) hg

/-- The telescope short complex of any sequential diagram of modules is short exact. -/
theorem shortExact_telescopeShortComplex (D : ℕ ⥤ ModCat.{w} C) :
    (telescopeShortComplex D).ShortExact := by
  let U := (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι
  let A := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.inverse
  refine ShortExact.reflects_shortExact_of_faithful U
    (ShortComplex.shortExact_of_forall_evaluation _ fun X ↦ ?_)
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj X
  have : A.Additive := Functor.additive_of_preserves_binary_products A
  apply ShortExact.reflects_shortExact_of_faithful A
  have : PreservesColimitsOfShape ℕ (U ⋙ E) := comp_preservesColimitsOfShape U E
  have : PreservesColimitsOfShape (Discrete ℕ) (U ⋙ E) := comp_preservesColimitsOfShape U E
  have : PreservesColimitsOfShape ℕ ((U ⋙ E) ⋙ A) := comp_preservesColimitsOfShape _ _
  have : PreservesColimitsOfShape (Discrete ℕ) ((U ⋙ E) ⋙ A) := comp_preservesColimitsOfShape _ _
  exact shortExact_map_telescopeShortComplex D ((U ⋙ E) ⋙ A)

/-- A sequential colimit of projective modules has projective dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_colimit_of_projective (D : ℕ ⥤ ModCat.{w} C)
    [∀ i, Projective (D.obj i)] :
    HasProjectiveDimensionLE (colimit D) 1 := by
  have : Projective (∐ D.obj) := Projective.of_isColimit_cofan (coproductIsCoproduct D.obj)
  have h1 : HasProjectiveDimensionLT (telescopeShortComplex D).X₁ 1 :=
    inferInstanceAs (HasProjectiveDimensionLT (∐ D.obj) 1)
  have h2 : HasProjectiveDimensionLT (telescopeShortComplex D).X₂ 2 :=
    inferInstanceAs (HasProjectiveDimensionLT (∐ D.obj) 2)
  exact (shortExact_telescopeShortComplex D).hasProjectiveDimensionLT_X₃ 1 h1 h2

end TauCeti.ModCat
