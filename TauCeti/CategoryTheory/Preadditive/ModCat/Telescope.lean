/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Sequential telescopes in module categories

For any cocone `c` over a sequential diagram `D : ℕ ⥤ ModCat.{w} C`, the telescope short complex
`∐ D.obj ⟶ ∐ D.obj ⟶ c.pt` (`TauCeti.ModCat.telescopeShortComplex`) is short exact whenever `c` is
a colimit cocone (`TauCeti.ModCat.shortExact_telescopeShortComplex`), proved pointwise by
transferring `ModuleCat.shortExact_telescopeShortComplex` along the equivalence between abelian
groups and `ℤ`-modules.

Dimension shifting along the telescope gives projective dimension `< n + 1` on `c.pt` whenever
`∐ D.obj` has projective dimension `< n`
(`TauCeti.ModCat.hasProjectiveDimensionLT_succ_of_isColimit'`).
When `ModCat.{w} C` has enough projectives and every stage `D.obj i` has projective dimension `< n`,
the exactness of coproducts discharges the coproduct hypothesis
(`TauCeti.ModCat.hasProjectiveDimensionLT_succ_of_isColimit`).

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

/-- The telescope short complex `∐ D.obj ⟶ ∐ D.obj ⟶ c.pt` of a cocone `c` over a sequential
diagram `D` of modules. Its first map subtracts the successor transition from each summand
inclusion, and its second map is induced by the legs of `c`. -/
noncomputable def telescopeShortComplex (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) :
    ShortComplex (ModCat.{w} C) :=
  ShortComplex.mk (X₃ := c.pt)
    (Sigma.desc fun i ↦ Sigma.ι D.obj i -
      D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1))
    (Sigma.desc fun i ↦ c.ι.app i) (by
      apply Sigma.hom_ext
      intro i
      simp [Preadditive.sub_comp])

/-- The source of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₁ (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) :
    (telescopeShortComplex D c).X₁ = ∐ D.obj := (rfl)

/-- The middle object of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₂ (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) :
    (telescopeShortComplex D c).X₂ = ∐ D.obj := (rfl)

/-- The target of the telescope is the point of the cocone. -/
@[simp]
theorem telescopeShortComplex_X₃ (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) :
    (telescopeShortComplex D c).X₃ = c.pt := (rfl)

/-- On each summand, the first telescope map subtracts the transition to its successor. -/
@[reassoc (attr := simp)]
theorem ι_telescopeShortComplex_f (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) (i : ℕ) :
    Sigma.ι D.obj i ≫ eqToHom (telescopeShortComplex_X₁ D c).symm ≫
        (telescopeShortComplex D c).f ≫ eqToHom (telescopeShortComplex_X₂ D c) =
      Sigma.ι D.obj i - D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1) := by
  simp [telescopeShortComplex]

/-- The second telescope map is induced by the cocone legs. -/
theorem telescopeShortComplex_g (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) :
    (telescopeShortComplex D c).g =
      eqToHom (telescopeShortComplex_X₂ D c) ≫ Sigma.desc (fun i ↦ c.ι.app i) ≫
        eqToHom (telescopeShortComplex_X₃ D c).symm := (rfl)

/-- On each summand, the second telescope map is the corresponding leg of the cocone. -/
@[reassoc (attr := simp)]
theorem ι_telescopeShortComplex_g (D : ℕ ⥤ ModCat.{w} C) (c : Cocone D) (i : ℕ) :
    Sigma.ι D.obj i ≫ eqToHom (telescopeShortComplex_X₂ D c).symm ≫
        (telescopeShortComplex D c).g ≫ eqToHom (telescopeShortComplex_X₃ D c) =
      c.ι.app i := by
  simp [telescopeShortComplex]

private theorem telescopeShortComplex_map_g {R : Type*} [Ring R] (D : ℕ ⥤ ModCat.{w} C)
    (c : Cocone D) (E : ModCat.{w} C ⥤ ModuleCat.{w} R)
    (e : ModuleCat.of R (⨁ i, E.obj (D.obj i)) ≅ E.obj (∐ D.obj))
    (hι : ∀ i : ℕ, ModuleCat.ofHom (lof R ℕ (fun j ↦ E.obj (D.obj j)) i) ≫
      e.hom = E.map (Sigma.ι D.obj i)) :
    let t := E.mapCocone c
    e.hom ≫ E.map (eqToHom (telescopeShortComplex_X₂ D c).symm ≫
        (telescopeShortComplex D c).g ≫ eqToHom (telescopeShortComplex_X₃ D c)) =
      ModuleCat.ofHom (toModule R ℕ t.pt (fun j ↦ (t.ι.app j).hom)) := by
  intro t
  apply Cofan.IsColimit.hom_ext (ModuleCat.coproductCoconeIsColimit (D ⋙ E).obj)
  intro i
  simp only [ModuleCat.coproductCocone, Cofan.inj, Cofan.mk_ι_app]
  rw [← assoc, hι, ← E.map_comp, ι_telescopeShortComplex_g]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply]
  rw [DirectSum.toModule_lof]
  simp only [t, Functor.mapCocone_ι_app]

private theorem shortExact_map_telescopeShortComplex {R : Type*} [Ring R] (D : ℕ ⥤ ModCat.{w} C)
    {c : Cocone D} (hc : IsColimit c) (E : ModCat.{w} C ⥤ ModuleCat.{w} R) [E.Additive]
    [PreservesColimitsOfShape ℕ E] [PreservesColimitsOfShape (Discrete ℕ) E] :
    ((telescopeShortComplex D c).map E).ShortExact := by
  let H := D ⋙ E
  let t := E.mapCocone c
  let S := telescopeShortComplex D c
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
  have hf : e.hom ≫ E.map (eqToHom (telescopeShortComplex_X₁ D c).symm ≫ S.f ≫
      eqToHom (telescopeShortComplex_X₂ D c)) =
      ModuleCat.ofHom (ModuleCat.telescopeDiff H) ≫ e.hom := by
    apply Cofan.IsColimit.hom_ext P
    intro i
    simp only [ModuleCat.coproductCocone, Cofan.inj, Cofan.mk_ι_app]
    rw [← assoc, hι, ← E.map_comp, ι_telescopeShortComplex_f, E.map_sub, E.map_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, ModuleCat.hom_ofHom]
    rw [ModuleCat.telescopeDiff_lof, map_sub, hι_apply, hι_apply]
    simp only [H, Functor.comp_map]
  have hg := telescopeShortComplex_map_g D c E e hι
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ModuleCat.telescopeShortComplex H t) (S₂ := S.map E)
      (eqToIso (ModuleCat.telescopeShortComplex_X₁ H t) ≪≫ e ≪≫
        E.mapIso (eqToIso (telescopeShortComplex_X₁ D c).symm))
      (eqToIso (ModuleCat.telescopeShortComplex_X₂ H t) ≪≫ e ≪≫
        E.mapIso (eqToIso (telescopeShortComplex_X₂ D c).symm))
      (eqToIso (ModuleCat.telescopeShortComplex_X₃ H t) ≪≫
        E.mapIso (eqToIso (telescopeShortComplex_X₃ D c).symm)) ?_ ?_)
    (ModuleCat.shortExact_telescopeShortComplex H (isColimitOfPreserves E hc))
  · have hf' := congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₁ H t) ≫ · ≫
        E.map (eqToHom (telescopeShortComplex_X₂ D c).symm)) hf
    simpa [S, ModuleCat.telescopeShortComplex_f, Functor.map_comp, assoc] using hf'
  · have hg' := congrArg (eqToHom (ModuleCat.telescopeShortComplex_X₂ H t) ≫ · ≫
        E.map (eqToHom (telescopeShortComplex_X₃ D c).symm)) hg
    simpa [t, S, ModuleCat.telescopeShortComplex_g, Functor.map_comp, assoc] using hg'

/-- The telescope short complex of any colimit cocone over a sequential diagram of modules is
short exact. -/
theorem shortExact_telescopeShortComplex (D : ℕ ⥤ ModCat.{w} C) {c : Cocone D} (hc : IsColimit c) :
    (telescopeShortComplex D c).ShortExact := by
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
  exact shortExact_map_telescopeShortComplex D hc ((U ⋙ E) ⋙ A)

/-- For any colimit cocone over a sequential diagram of modules, the induced map from the
coproduct of the stages to the colimit point is an epimorphism. -/
theorem epi_sigmaDesc_of_isColimit {D : ℕ ⥤ ModCat.{w} C} {c : Cocone D} (hc : IsColimit c) :
    Epi (Sigma.desc fun i ↦ c.ι.app i) := by
  have := (shortExact_telescopeShortComplex D hc).epi_g
  have h : eqToHom (telescopeShortComplex_X₂ D c).symm ≫ (telescopeShortComplex D c).g ≫
      eqToHom (telescopeShortComplex_X₃ D c) = Sigma.desc fun i ↦ c.ι.app i := by
    simp [telescopeShortComplex_g]
  rw [← h]
  exact epi_comp _ _

/-- If the coproduct of the stages of a sequential diagram has projective dimension `< n`, then
the point of any colimit cocone has projective dimension `< n + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit' (D : ℕ ⥤ ModCat.{w} C) {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) [HasProjectiveDimensionLT (∐ D.obj) n] :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have hS := shortExact_telescopeShortComplex D hc
  rw [← telescopeShortComplex_X₃ D c]
  exact hS.hasProjectiveDimensionLT_X₃ n
    (telescopeShortComplex_X₁ D c ▸ ‹HasProjectiveDimensionLT (∐ D.obj) n›)
    (telescopeShortComplex_X₂ D c ▸
      hasProjectiveDimensionLT_of_ge (∐ D.obj) n (n + 1) n.le_succ)

/-- The colimit of a sequence of modules of projective dimension `< n` has projective dimension
`< n + 1`. In terms of `HasProjectiveDimensionLE`, a sequential colimit of modules of projective
dimension at most `d` has projective dimension at most `d + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit [EnoughProjectives (ModCat.{w} C)]
    (D : ℕ ⥤ ModCat.{w} C) {c : Cocone D} (hc : IsColimit c) (n : ℕ)
    (h : ∀ i, HasProjectiveDimensionLT (D.obj i) n) :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have : HasProjectiveDimensionLT (∐ D.obj) n :=
    hasProjectiveDimensionLT_of_isColimit_cofan (coproductIsCoproduct D.obj) n h
  exact hasProjectiveDimensionLT_succ_of_isColimit' D hc n

end TauCeti.ModCat
