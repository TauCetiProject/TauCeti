/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Preservation of colimits from finite and filtered colimits

A functor preserving finite and filtered colimits preserves all colimits of the given
size. The coproduct argument uses Mathlib's diagram of finite partial coproducts,
`CategoryTheory.Limits.CoproductsFromFiniteFiltered.liftToFinsetObj`.
-/

public section

universe w

namespace CategoryTheory.Limits

open CoproductsFromFiniteFiltered

variable {C D : Type*} [Category* C] [Category* D]

/-- Extend a cocone on the mapped summands to the diagram of mapped finite coproducts. -/
private noncomputable def extendCofan (F : C ⥤ D) [HasFiniteCoproducts C]
    [PreservesFiniteCoproducts F] {ι : Type w} (f : ι → C) (s : Cofan (F.obj ∘ f)) :
    Cocone (liftToFinsetObj (Discrete.functor f) ⋙ F) := by
  let finiteColimit (S : Finset (Discrete ι)) :=
    isColimitOfHasCoproductOfPreservesColimit F (fun j : S ↦ f j.val.as)
  let restrict (S : Finset (Discrete ι)) := Cofan.mk s.pt fun j : S ↦ s.inj j.val.as
  have fac (S : Finset (Discrete ι)) (j : S) :
      F.map (Sigma.ι (fun k : S ↦ f k.val.as) j) ≫ (finiteColimit S).desc (restrict S) =
        s.inj j.val.as :=
    (finiteColimit S).fac (restrict S) ⟨j⟩
  refine
    { pt := s.pt
      ι := { app := fun S ↦ (finiteColimit S).desc (restrict S), naturality := ?_ } }
  intro S T g
  apply (finiteColimit S).hom_ext
  rintro ⟨j⟩
  -- Expose the finite coproduct objects shared by the functor and the cofans.
  change F.map (Sigma.ι (fun k : S ↦ f k.val.as) j) ≫
      F.map (Sigma.desc fun i : S ↦
        Sigma.ι (fun k : T ↦ f k.val.as) ⟨i.val, g.down.down i.property⟩) ≫
      (finiteColimit T).desc (restrict T) =
    F.map (Sigma.ι (fun k : S ↦ f k.val.as) j) ≫ (finiteColimit S).desc (restrict S) ≫ 𝟙 s.pt
  simp only [← F.map_comp_assoc, Sigma.ι_comp_desc, fac]
  rw [← Category.assoc, fac]
  exact (Category.comp_id (s.inj j.val.as)).symm

/-- A functor preserving finite coproducts and filtered colimits preserves coproducts. -/
theorem preservesCoproducts_of_finite_and_filtered (F : C ⥤ D)
    [HasFiniteCoproducts C] [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFiniteCoproducts F] [PreservesFilteredColimitsOfSize.{w, w} F] :
    ∀ (ι : Type w), PreservesColimitsOfShape (Discrete ι) F := by
  classical
  have : HasCoproducts.{w} C := hasCoproducts_of_finite_and_filtered
  intro ι
  apply (config := { allowSynthFailures := true }) preservesColimitsOfShape_of_discrete
  intro f
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
  refine (Cofan.isColimitMapCoconeEquiv F f _).symm ?_
  let c := F.mapCocone (finiteSubcoproductsCocone f)
  have hc : IsColimit c := isColimitOfPreserves F (isColimitFiniteSubproductsCocone f)
  have hι (S : Finset (Discrete ι)) (j : S) {Y : D} (k : F.obj (∐ f) ⟶ Y) :
      F.map (Sigma.ι (fun i : S ↦ f i.val.as) j) ≫ c.ι.app S ≫ k =
        F.map (Sigma.ι f j.val.as) ≫ k := by
    -- Expose the leg of the finite partial coproduct cocone.
    change F.map (Sigma.ι (fun i : S ↦ f i.val.as) j) ≫
      F.map (Sigma.desc fun i : S ↦ Sigma.ι f i.val.as) ≫ k = _
    rw [← F.map_comp_assoc, Sigma.ι_comp_desc]
  let hf (S : Finset (Discrete ι)) :=
    isColimitOfHasCoproductOfPreservesColimit F (fun j : S ↦ f j.val.as)
  have hfac (s : Cofan (F.obj ∘ f)) (S : Finset (Discrete ι)) (j : S) :
      F.map (Sigma.ι (fun i : S ↦ f i.val.as) j) ≫ (extendCofan F f s).ι.app S =
        s.inj j.val.as :=
    (hf S).fac (Cofan.mk s.pt fun j : S ↦ s.inj j.val.as) ⟨j⟩
  refine Cofan.IsColimit.mk _ (fun s ↦ hc.desc (extendCofan F f s)) ?_ ?_
  · intro s i
    let S : Finset (Discrete ι) := {Discrete.mk i}
    let j : S := ⟨Discrete.mk i, by simp [S]⟩
    exact (hι S j _).symm.trans
      ((congrArg (F.map (Sigma.ι (fun i : S ↦ f i.val.as) j) ≫ ·)
        (hc.fac (extendCofan F f s) S)).trans (hfac s S j))
  · intro s m hm
    apply hc.uniq (extendCofan F f s) m
    intro S
    apply (hf S).hom_ext
    rintro ⟨j⟩
    exact (hι S j m).trans ((hm j.val.as).trans (hfac s S j).symm)

/-- Preservation of finite colimits and filtered colimits implies preservation of all colimits
of the same size. -/
theorem preservesColimitsOfSize_of_finite_and_filtered (F : C ⥤ D)
    [HasFiniteColimits C]
    [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFiniteColimits F] [PreservesFilteredColimitsOfSize.{w, w} F] :
    PreservesColimitsOfSize.{w, w} F := by
  have : HasCoproducts.{w} C := hasCoproducts_of_finite_and_filtered
  have := preservesCoproducts_of_finite_and_filtered.{w} F
  exact preservesColimits_of_preservesCoequalizers_and_coproducts F

end CategoryTheory.Limits
