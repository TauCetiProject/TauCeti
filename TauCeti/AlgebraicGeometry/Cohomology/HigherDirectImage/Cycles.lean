/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Presheaf

/-!
# Cycle classes in higher direct image presheaves

Let `f : X ⟶ Y` be a morphism of schemes and `M` a sheaf of modules on `X`.
For an open `V` of `Y`, the comparison of the higher direct image presheaf with cohomology
on `f⁻¹ V` takes the class of a cycle in any pushed forward injective resolution of `M`
to the cohomology class of the same cycle on `f⁻¹ V`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Functor Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The complex of presheaves of modules underlying the termwise pushforward of an
injective resolution of `M`. Its homology is the presheaf `V ↦ Hⁿ(f⁻¹ V, M)`. -/
private abbrev modComplex {M : X.Modules} (I : InjectiveResolution M) :
    CochainComplex Y.PresheafOfModules ℕ :=
  ((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex _).obj
    I.cocomplex

/-- The complex of abelian presheaves underlying an injective resolution of `M`. -/
private abbrev abComplex {M : X.Modules} (I : InjectiveResolution M) :
    CochainComplex (X.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  ((sheafToPresheaf _ AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (((toSheaf X).mapHomologicalComplex _).obj I.cocomplex)

/-- Precomposition with taking preimages under `f`. -/
private abbrev preimageWhisker :
    (X.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Y.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (whiskeringLeft Y.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj (Opens.map f.base).op

/-- For an injective resolution `I` of `M`, the cycles of the presheaf complex
underlying `f_* I`, without their scalars, are the cycles of the abelian presheaves underlying
`I` on preimages. -/
private abbrev cyclesComparison {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj ((modComplex f I).cycles n) ⟶
      (preimageWhisker f).obj ((abComplex I).cycles n) :=
  -- The source and target of `pushforwardSectionsComplexIso` are values of composite functors.
  -- On `I` they are the complexes here by definition, also in `cyclesComparison_comp_iCycles`.
  HomologicalComplex.cyclesComparison (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj)
    (modComplex f I) n (preimageWhisker f) (abComplex I)
    ((pushforwardSectionsComplexIso f).hom.app I.cocomplex)

/-- On homology classes, the comparison with cohomology is the class of the corresponding cycle of
the resolution. -/
private lemma homologyπ_comp_higherDirectImagePresheafToPresheafIso_hom
    {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    letI := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map ((modComplex f I).homologyπ n) ≫
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
        (I.isoRightDerivedObj
          (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv ≫
      (f.higherDirectImagePresheafToPresheafIso M n).hom =
    cyclesComparison f I n ≫ (preimageWhisker f).map ((abComplex I).homologyπ n) ≫
      (preimageWhisker f).map (I.cohomologyPresheafIso n).hom := by
  let := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
  let t := PresheafOfModules.toPresheaf Y.ringCatSheaf.obj
  let Kmod := modComplex f I
  let W := preimageWhisker f
  have hG : t.map (I.isoRightDerivedObj
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv ≫
      (f.higherDirectImagePresheafToPresheafIso M n).hom =
      (t.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app Kmod ≫
      HomologicalComplex.homologyMap
        ((pushforwardSectionsComplexIso f).hom.app I.cocomplex) n ≫
      (W.mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app (abComplex I) ≫
      W.map (I.cohomologyPresheafIso n).hom := by
    rw [higherDirectImagePresheafToPresheafIso_eq_of_injectiveResolution f I n]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
    -- By definition, `homologyFunctor` sends the isomorphism `pushforwardSectionsComplexIso` to
    -- `homologyMap` of its `hom`.
    exact Iso.inv_hom_id_map_assoc _ _ _
  rw [hG]
  have h := HomologicalComplex.cyclesComparison_homologyπ t Kmod n W (abComplex I)
    ((pushforwardSectionsComplexIso f).hom.app I.cocomplex)
  -- `modComplex` and `abComplex` abbreviate the two complexes of `cyclesComparison_homologyπ`.
  exact (reassoc_of% h) (W.map (I.cohomologyPresheafIso n).hom)

/-- For an injective resolution `I` of `M`, the comparison followed by the inclusion of
cycles of `I` on preimages is the inclusion of cycles of `f_* I` with scalars forgotten. -/
private lemma cyclesComparison_comp_iCycles {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    cyclesComparison f I n ≫ (preimageWhisker f).map ((abComplex I).iCycles n) =
      (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map ((modComplex f I).iCycles n) :=
  (HomologicalComplex.cyclesComparison_iCycles
    (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj)
    (modComplex f I) n (preimageWhisker f) (abComplex I)
    ((pushforwardSectionsComplexIso f).hom.app I.cocomplex)).trans
      ((congrArg (_ ≫ ·) (pushforwardSectionsComplexIso_hom_app_f f _ n)).trans
        (Category.comp_id _))

/-- **Classes of cycles.** Let `I` be an injective resolution of `M`. The comparison with
cohomology sends the homology class of a cycle `s ∈ Γ(f⁻¹ V, Iⁿ)` to the class of `s` in
`Hⁿ(f⁻¹ V, M)` (`CategoryTheory.Sheaf.H'.resolutionClass`). -/
lemma higherDirectImagePresheafToPresheafIso_hom_app_homologyπ
    {M : X.Modules} (I : InjectiveResolution M) (n : ℕ)
    (V : Y.Opens)
    (z : ((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
        _).obj I.cocomplex).cycles n).obj (.op V)) :
    letI := Functor.additive_of_preserves_binary_products
      (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y)
    (f.higherDirectImagePresheafToPresheafIso M n).hom.app (.op V)
        ((I.isoRightDerivedObj
          (Modules.pushforward f ⋙ Modules.toPresheafOfModules Y) n).inv.app (.op V)
          (((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
            _).obj I.cocomplex).homologyπ n).app (.op V) z)) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((toSheaf X).mapHomologicalComplex _).obj I.cocomplex)
        ((toSheaf X).map (I.ι.f 0))
        (CochainComplex.map_augmentation_comp_d (toSheaf X)
          I.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact (toSheaf X) I.exact₀)
        (CochainComplex.map_exactAt_succ (toSheaf X) I.cocomplex_exactAt_succ)
        (f ⁻¹ᵁ V)
        (((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
          _).obj I.cocomplex).iCycles n).app (.op V) z) (by
          have h := ConcreteCategory.congr_hom
            (congrArg (fun φ ↦ PresheafOfModules.Hom.app φ (.op V))
            ((((Modules.pushforward f ⋙ Modules.toPresheafOfModules Y).mapHomologicalComplex
              _).obj I.cocomplex).iCycles_d n (n + 1))) z
          exact h) := by
  have e1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (homologyπ_comp_higherDirectImagePresheafToPresheafIso_hom f I n) (op V)) z
  simp only [NatTrans.comp_app] at e1
  -- Here and in the last step, the value of `(preimageWhisker f).map` at `op V` is by definition
  -- the value at `op (f ⁻¹ᵁ V)`.
  refine e1.trans ((I.cohomologyPresheafIso_hom_app_homologyπ_apply ..).trans ?_)
  congr 1
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (cyclesComparison_comp_iCycles f I n) (op V)) z

end AlgebraicGeometry.Scheme.Hom
