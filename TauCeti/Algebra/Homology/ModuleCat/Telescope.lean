/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The telescope short exact sequence of complexes of modules

For a sequential diagram of complexes, the identity minus the successor map on the coproduct
of the stages fits into a short exact sequence with the colimit. In each degree this is
`ModuleCat.telescopeShortComplex`. The sequence can therefore be used to pass from the stages
to their colimit in the derived category, as in Stacks, Lemma 13.33.7 (Tag 0949).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (D : ℕ ⥤ HomologicalComplex (ModuleCat.{v} R) c) (s : Cocone D)

/-- The telescope short complex of a sequential diagram and a cocone over it. The first map is
the identity minus the successor transition and the second map is induced by the cocone legs. -/
def telescopeShortComplex :
    ShortComplex (HomologicalComplex (ModuleCat.{v} R) c) :=
  ShortComplex.mk (X₃ := s.pt)
    (𝟙 (∐ fun k : ULift.{v} ℕ ↦ D.obj k.down) - Sigma.desc (fun k : ULift.{v} ℕ ↦
      D.map (homOfLE (k.down.le_add_right 1)) ≫
        Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up (k.down + 1))))
    (Sigma.desc fun k : ULift.{v} ℕ ↦ s.ι.app k.down) (by
      apply Sigma.hom_ext
      intro k
      simp [Preadditive.sub_comp, Preadditive.comp_sub])

/-- The source of the telescope is the coproduct of the stages. -/
@[simp]
lemma telescopeShortComplex_X₁ : (telescopeShortComplex D s).X₁ =
    ∐ fun k : ULift.{v} ℕ ↦ D.obj k.down := (rfl)

/-- The middle term of the telescope is the coproduct of the stages. -/
@[simp]
lemma telescopeShortComplex_X₂ : (telescopeShortComplex D s).X₂ =
    ∐ fun k : ULift.{v} ℕ ↦ D.obj k.down := (rfl)

/-- The target of the telescope is the cocone point. -/
@[simp]
lemma telescopeShortComplex_X₃ : (telescopeShortComplex D s).X₃ = s.pt := (rfl)

/-- On each summand the first telescope map subtracts the transition to its successor. -/
@[reassoc (attr := simp)]
lemma ι_telescopeShortComplex_f (k : ℕ) :
    Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up k) ≫
      eqToHom (telescopeShortComplex_X₁ D s).symm ≫
      (telescopeShortComplex D s).f ≫ eqToHom (telescopeShortComplex_X₂ D s) =
        Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up k) -
          D.map (homOfLE (k.le_add_right 1)) ≫
            Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up (k + 1)) := by
  simp [telescopeShortComplex, Preadditive.comp_sub]

/-- The second telescope map restricts on each summand to the corresponding cocone leg. -/
@[reassoc (attr := simp)]
lemma ι_telescopeShortComplex_g (k : ℕ) :
    Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up k) ≫
      eqToHom (telescopeShortComplex_X₂ D s).symm ≫
      (telescopeShortComplex D s).g ≫ eqToHom (telescopeShortComplex_X₃ D s) = s.ι.app k := by
  simp [telescopeShortComplex]

private def evaluatedStagesCofan (i : ι) : Cofan (D ⋙ eval _ c i).obj :=
  Cofan.mk ((eval _ c i).obj (∐ fun k : ULift.{v} ℕ ↦ D.obj k.down))
    fun k ↦ (eval _ c i).map (Sigma.ι (fun k : ULift.{v} ℕ ↦ D.obj k.down) (ULift.up k))

private def evaluatedStagesIsColimit (i : ι) : IsColimit (evaluatedStagesCofan D i) :=
  Cofan.isColimitEquivOfEquiv (Equiv.ulift.symm : ℕ ≃ ULift.{v} ℕ) _
    (isColimitCofanMkObjOfIsColimit (eval _ c i) _ _
      (coproductIsCoproduct (fun k : ULift.{v} ℕ ↦ D.obj k.down)))

/-- The telescope evaluated in degree `i` is the module telescope of the evaluated diagram. -/
def telescopeShortComplexEvalIso (i : ι) :
    (telescopeShortComplex D s).map (eval _ c i) ≅
      ModuleCat.telescopeShortComplex (D ⋙ eval _ c i) ((eval _ c i).mapCocone s) := by
  let F := eval (ModuleCat.{v} R) c i
  let A := D ⋙ F
  let b : Cofan A.obj := evaluatedStagesCofan D i
  let hb : IsColimit b := evaluatedStagesIsColimit D i
  let e := hb.coconePointUniqueUpToIso (coproductIsCoproduct A.obj) ≪≫
    ModuleCat.coprodIsoDirectSum A.obj
  have hι (k : ℕ) : b.inj k ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ A.obj k) k) := by
    exact (hb.comp_coconePointUniqueUpToIso_hom_assoc (coproductIsCoproduct A.obj) ⟨k⟩
      (ModuleCat.coprodIsoDirectSum A.obj).hom).trans (ModuleCat.ι_coprodIsoDirectSum_hom A.obj k)
  let t := ModuleCat.telescopeShortComplex A (F.mapCocone s)
  let h₁ := (ModuleCat.telescopeShortComplex_X₁ A (F.mapCocone s)).symm
  let h₂ := (ModuleCat.telescopeShortComplex_X₂ A (F.mapCocone s)).symm
  let h₃ := (ModuleCat.telescopeShortComplex_X₃ A (F.mapCocone s)).symm
  refine ShortComplex.isoMk (S₂ := t) (e ≪≫ eqToIso h₁) (e ≪≫ eqToIso h₂) (eqToIso h₃) ?_ ?_
  · refine Cofan.IsColimit.hom_ext hb _ _ fun k ↦ ?_
    have hf : b.inj k ≫ F.map (telescopeShortComplex D s).f =
        b.inj k - A.map (homOfLE (k.le_add_right 1)) ≫ b.inj (k + 1) := by
      simp only [b, evaluatedStagesCofan, Cofan.inj, Cofan.mk_ι_app]
      dsimp only [telescopeShortComplex]
      rw [← F.map_comp]
      simp only [Preadditive.comp_sub, Category.comp_id, Sigma.ι_comp_desc, Functor.map_sub,
        Functor.map_comp, A, Functor.comp_map, F]
      rfl
    -- Expose the cofan compositions so the comparison can be computed on their legs.
    change b.inj k ≫ (e.hom ≫ eqToHom h₁) ≫ t.f =
      b.inj k ≫ F.map (telescopeShortComplex D s).f ≫ e.hom ≫ eqToHom h₂
    rw [Category.assoc, ← Category.assoc (b.inj k) e.hom, hι]
    refine Eq.trans ?_ ((congrArg (· ≫ e.hom ≫ eqToHom h₂) hf).symm.trans
      (Category.assoc _ _ _))
    have hdiff : ModuleCat.ofHom (DirectSum.lof R ℕ (fun k ↦ A.obj k) k) ≫
        ModuleCat.ofHom (ModuleCat.telescopeDiff A) =
          (b.inj k - A.map (homOfLE (k.le_add_right 1)) ≫ b.inj (k + 1)) ≫ e.hom := by
      rw [Preadditive.sub_comp, Category.assoc, hι, hι]
      ext x
      simp
    simpa only [t, ModuleCat.telescopeShortComplex_f, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc] using! congrArg (· ≫ eqToHom h₂) hdiff
  · refine Cofan.IsColimit.hom_ext hb _ _ fun k ↦ ?_
    have hg : b.inj k ≫ F.map (telescopeShortComplex D s).g = F.map (s.ι.app k) := by
      simp only [b, evaluatedStagesCofan, Cofan.inj, Cofan.mk_ι_app]
      dsimp only [telescopeShortComplex]
      rw [← F.map_comp, Sigma.ι_comp_desc]
    -- Use the same cofan point to compare the two maps with the cocone leg.
    change b.inj k ≫ (e.hom ≫ eqToHom h₂) ≫ t.g =
      b.inj k ≫ F.map (telescopeShortComplex D s).g ≫ eqToHom h₃
    rw [Category.assoc, ← Category.assoc (b.inj k) e.hom, hι]
    refine Eq.trans ?_ ((congrArg (· ≫ eqToHom h₃) hg).symm.trans (Category.assoc _ _ _))
    simp only [t, ModuleCat.telescopeShortComplex_g, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← Category.assoc]
    exact congrArg (· ≫ eqToHom h₃) (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp))

/-- The telescope of a sequential diagram of complexes is short exact for a colimit cocone. -/
lemma shortExact_telescopeShortComplex (hs : IsColimit s) :
    (telescopeShortComplex D s).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun i ↦
    ShortComplex.shortExact_of_iso (telescopeShortComplexEvalIso D s i).symm
      (ModuleCat.shortExact_telescopeShortComplex _
        (isColimitOfPreserves (eval _ c i) hs))

end HomologicalComplex
