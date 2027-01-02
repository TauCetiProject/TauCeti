/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark, Codex, and Claude. -/

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Generation
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Monadicity
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Representability
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Transition
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Exactness of represented internal Homs

Chosen adjunctions for fixed-object action functors define internal Hom contravariantly
in the source object. In an exact module category it preserves short exact sequences
in each variable. For the contravariant variable, a projective separator detects exactness
through the additive Hom adjunction and the split sequence obtained by acting with it.
The two Hom universes are independent: both group-valued Hom functors are lifted to their
maximum before they are compared.

Conversely, preservation of epimorphisms by every representing right adjoint already gives
the native projective-action condition. The reconstruction specialization retains its
separate quotient-generation hypothesis and uses the same adjunction throughout.

The all-module-functors criterion of Proposition 7.9.7(2) is a separate research obligation.
It additionally requires the corrected tensor-category assumption (simple unit), both module
categories nonzero, and simple-unit faithfulness; it is not a conclusion of this file.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, authors' final version,
  pp. 148–149, Corollaries 7.9.5–6 and Proposition 7.9.7(1).
* The authors' corrections, 2026-12-17, p. 6, correction to Proposition 7.9.7(2).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Opposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

section Contravariant

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Internal Hom into a fixed target, contravariant in the source, for chosen right adjoints. -/
@[expose] noncomputable def internalHomFirstVariable (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (n : M) : Mᵒᵖ ⥤ C where
  obj m := (R m.unop).obj n
  map {m m'} f :=
    (internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n
  map_id m := by simp
  map_comp {m m' m''} f g := by
    apply internalHom_hom_ext (adj m''.unop)
    change (internalHomMap (adj m.unop) (adj m''.unop) (G := 𝟭 M)
        (g.unop ≫ f.unop)).app n ⊵ₗ m''.unop ≫ internalHomEval (adj m''.unop) n =
      ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n ≫
        (internalHomMap (adj m'.unop) (adj m''.unop) (G := 𝟭 M) g.unop).app n) ⊵ₗ
          m''.unop ≫ internalHomEval (adj m''.unop) n
    have h := internalHomMap_app_eval (adj m.unop) (adj m''.unop)
      (G := 𝟭 M) (g.unop ≫ f.unop) n
    have h' := comp_internalHomMap_app_eval (adj m'.unop) (adj m''.unop)
      (G := 𝟭 M) g.unop
      ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n)
    have h'' := internalHomMap_app_eval (adj m.unop) (adj m'.unop)
      (G := 𝟭 M) f.unop n
    simp only [Functor.id_obj, Functor.id_map] at h h' h''
    simp at h h' h''
    simp only [comp_actionHomLeft, Category.assoc]
    rw [h, h', h'']

/-- The contravariant map evaluates by precomposition with the source morphism. -/
@[reassoc] theorem internalHomFirstVariable_map_eval (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (n : M) {m m' : Mᵒᵖ} (f : m ⟶ m') :
    (internalHomFirstVariable R adj n).map f ⊵ₗ m'.unop ≫
        internalHomEval (adj m'.unop) n =
      (R m.unop).obj n ⊴ₗ f.unop ≫ internalHomEval (adj m.unop) n := by
  dsimp only [internalHomFirstVariable]
  simpa using internalHomMap_app_eval (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop n

variable [Preadditive C] [Preadditive M]
  [∀ m : M, (actionRight C m).Additive] [∀ X : C, (actionLeft M X).Additive]

/-- Bilinearity of the action makes represented internal Hom additive in its source. -/
instance internalHomFirstVariable_additive (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (n : M) :
    (internalHomFirstVariable R adj n).Additive where
  map_add {m m'} f g := by
    apply internalHom_hom_ext (adj m'.unop)
    change (internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M)
        (f.unop + g.unop)).app n ⊵ₗ m'.unop ≫ internalHomEval (adj m'.unop) n =
      ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n +
        (internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop).app n) ⊵ₗ
          m'.unop ≫ internalHomEval (adj m'.unop) n
    have h := internalHomMap_app_eval (adj m.unop) (adj m'.unop)
      (G := 𝟭 M) (f.unop + g.unop) n
    have hf := internalHomMap_app_eval (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop n
    have hg := internalHomMap_app_eval (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop n
    simp at h hf hg
    rw [h]
    change (actionLeft M ((R m.unop).obj n)).map (f.unop + g.unop) ≫
        internalHomEval (adj m.unop) n =
      (actionRight C m'.unop).map
        ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n +
          (internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop).app n) ≫
        internalHomEval (adj m'.unop) n
    have hleft : (actionLeft M ((R m.unop).obj n)).map (f.unop + g.unop) =
        (actionLeft M ((R m.unop).obj n)).map f.unop +
          (actionLeft M ((R m.unop).obj n)).map g.unop :=
      (actionLeft M ((R m.unop).obj n)).map_add
    have hright : (actionRight C m'.unop).map
        ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n +
          (internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop).app n) =
        (actionRight C m'.unop).map
          ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n) +
        (actionRight C m'.unop).map
          ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop).app n) :=
      (actionRight C m'.unop).map_add
    dsimp only [actionLeft, actionRight] at hleft hright ⊢
    rw [hleft, hright]
    change (((R m.unop).obj n ⊴ₗ f.unop) + ((R m.unop).obj n ⊴ₗ g.unop)) ≫
        internalHomEval (adj m.unop) n =
      (((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop).app n ⊵ₗ
          m'.unop) +
        ((internalHomMap (adj m.unop) (adj m'.unop) (G := 𝟭 M) g.unop).app n ⊵ₗ
          m'.unop)) ≫ internalHomEval (adj m'.unop) n
    rw [Preadditive.add_comp, Preadditive.add_comp]
    rw [hf, hg]

end Contravariant

section HomComparison

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [MonoidalLeftAction C M]
  [∀ m : M, (actionRight C m).Additive]

/-- The additive Hom adjunction is natural also in the contravariant source.
Universe lifting keeps the two categories' Hom universes independent. -/
@[expose] noncomputable def internalHomFirstVariableHomIso (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (P : C) (n : M) :
    internalHomFirstVariable R adj n ⋙ preadditiveCoyoneda.obj (op P) ⋙
        AddCommGrpCat.uliftFunctor.{v₂, v₁} ≅
      (actionLeft M P).op ⋙ preadditiveYoneda.obj n ⋙
        AddCommGrpCat.uliftFunctor.{v₁, v₂} :=
  NatIso.ofComponents
    (fun m => AddEquiv.toAddCommGrpIso
      (X := (internalHomFirstVariable R adj n ⋙ preadditiveCoyoneda.obj (op P) ⋙
        AddCommGrpCat.uliftFunctor.{v₂, v₁}).obj m)
      (Y := ((actionLeft M P).op ⋙ preadditiveYoneda.obj n ⋙
        AddCommGrpCat.uliftFunctor.{v₁, v₂}).obj m)
      (AddEquiv.ulift.trans (((adj m.unop).homAddEquiv P n).symm.trans
        AddEquiv.ulift.symm)))
    (fun {m m'} f => by
      ext t
      dsimp only [Functor.comp_obj, internalHomFirstVariable, preadditiveCoyoneda,
        preadditiveCoyonedaObj, AddCommGrpCat.uliftFunctor] at t
      change ULift.up (((adj m'.unop).homEquiv P n).symm
          (t.down ≫ (internalHomMap (adj m.unop) (adj m'.unop)
            (G := 𝟭 M) f.unop).app n)) =
        ULift.up (P ⊴ₗ f.unop ≫ ((adj m.unop).homEquiv P n).symm t.down)
      apply ULift.ext
      simp only [Adjunction.homEquiv_counit]
      rw [← internalHomEval_eq_counit_app (adj m'.unop) n,
        ← internalHomEval_eq_counit_app (adj m.unop) n]
      change (t.down ≫ (internalHomMap (adj m.unop) (adj m'.unop)
          (G := 𝟭 M) f.unop).app n) ⊵ₗ m'.unop ≫
          internalHomEval (adj m'.unop) n =
        P ⊴ₗ f.unop ≫ t.down ⊵ₗ m.unop ≫ internalHomEval (adj m.unop) n
      simpa [comp_actionHomLeft, Category.assoc] using
        comp_internalHomMap_app_eval (adj m.unop) (adj m'.unop) (G := 𝟭 M) f.unop t.down)

end HomComparison

section FirstExact

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C]
  [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction C M]
  [∀ m : M, (actionRight C m).Additive] [TauCeti.IsExactModule C M]

/-- A projective separator detects first-variable exactness of represented internal Hom.
Acting with the separator makes the third object projective, so the acted-on sequence splits. -/
theorem internalHomFirstVariable_shortExact (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (P : C) [Projective P] (hP : IsSeparator P)
    (n : M) (S : ShortComplex Mᵒᵖ) (hS : S.ShortExact) :
    (S.map (internalHomFirstVariable R adj n)).ShortExact := by
  let _ := (isSeparator_iff_faithful_preadditiveCoyoneda P).1 hP
  let J := preadditiveCoyoneda.obj (op P) ⋙ AddCommGrpCat.uliftFunctor.{v₂, v₁}
  apply ShortExact.reflects_shortExact_of_faithful J
  rw [← ShortComplex.map_comp]
  apply ShortComplex.shortExact_of_iso
    (S.mapNatIso (internalHomFirstVariableHomIso R adj P n).symm)
  rw [ShortComplex.map_comp, ShortComplex.map_comp]
  have : Projective (S.unop.map (actionLeft M P)).X₃ :=
    TauCeti.IsExactModule.projective_actionObj P S.unop.X₃
  let split := (hS.unop.map_of_exact (actionLeft M P)).splittingOfProjective
  exact ((split.op.map (preadditiveYoneda.obj n)).map
    AddCommGrpCat.uliftFunctor.{v₁, v₂}).shortExact

omit [∀ m : M, (actionRight C m).Additive] in
/-- With a projective separator, first-variable internal Hom preserves finite limits
and colimits. -/
theorem internalHomFirstVariable_exact (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (P : C) [Projective P] (hP : IsSeparator P) (n : M) :
    PreservesFiniteLimits (internalHomFirstVariable R adj n) ∧
      PreservesFiniteColimits (internalHomFirstVariable R adj n) := by
  let _ : ∀ m : M, (actionRight C m).Additive := fun m => by
    let _ := (adj m).isLeftAdjoint
    let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (actionRight C m)
    exact (actionRight C m).additive_of_preservesBinaryBiproducts
  exact ((Functor.exact_tfae _).out 1 4).mp
    (fun S hS => internalHomFirstVariable_shortExact R adj P hP n S hS)

omit [∀ m : M, (actionRight C m).Additive] in
/-- A finite linear acting category supplies the projective separator for the first variable. -/
theorem internalHomFirstVariable_exact_of_finite {k : Type*} [Field k] [Linear k C]
    (hC : TauCeti.IsFiniteLinear k C) (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m) (n : M) :
    PreservesFiniteLimits (internalHomFirstVariable R adj n) ∧
      PreservesFiniteColimits (internalHomFirstVariable R adj n) := by
  obtain ⟨P, hP, hsep, _⟩ := TauCeti.isFiniteLinear_iff_exists_projective_separator.mp hC
  exact internalHomFirstVariable_exact R adj P hsep n

end FirstExact

section Converse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Preservation of epimorphisms in the second variable implies the projective-action condition.
There is no assumption about the contravariant variable, rigidity, or finiteness. -/
theorem isExactModule_of_internalHom_preservesEpimorphisms (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m)
    (hR : ∀ m, (R m).PreservesEpimorphisms) : TauCeti.IsExactModule C M where
  projective_actionObj P hP m := by
    let _ := hR m
    exact (adj m).map_projective P hP

/-- Right exactness of all represented internal Homs implies exactness of the module category. -/
theorem isExactModule_of_internalHom_preservesFiniteColimits (R : M → M ⥤ C)
    (adj : ∀ m, actionRight C m ⊣ R m)
    (hR : ∀ m, PreservesFiniteColimits (R m)) : TauCeti.IsExactModule C M := by
  apply isExactModule_of_internalHom_preservesEpimorphisms R adj
  intro m
  let _ := hR m
  infer_instance

end Converse

section SecondExact

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C]
  [RigidCategory C] [EnoughProjectives C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction C M]
  [TauCeti.IsExactModule C M]

/-- The canonical tensor strength makes the representing right adjoint right exact. -/
theorem internalHom_preservesFiniteColimits {m : M} {R : M ⥤ C}
    (adj : actionRight C m ⊣ R) : PreservesFiniteColimits R := by
  let _ := adj.isRightAdjoint
  let _ := internalHomLaxLeftLinear adj
  let _ : ∀ X : C, (actionRight C X).PreservesEpimorphisms := fun X => by
    change (tensorRight X).PreservesEpimorphisms
    infer_instance
  exact TauCeti.IsExactModule.preservesFiniteColimits_of_laxLeftLinear C R

/-- Internal Hom is exact in the second variable: limits come from the same right adjunction. -/
theorem internalHom_exact {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R) :
    PreservesFiniteLimits R ∧ PreservesFiniteColimits R := by
  let _ := adj.isRightAdjoint
  exact ⟨inferInstance, internalHom_preservesFiniteColimits adj⟩

end SecondExact

section Reconstruction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C]
  [RigidCategory C] [EnoughProjectives C]
  {M : Type u₂} [Category.{v₁} M] [Abelian M] [MonoidalLeftAction C M]
  [TauCeti.IsExactModule C M]

/-- Exactness discharges coequalizer preservation in reconstruction, while quotient generation
remains a separate hypothesis. This uses the canonical tensor strength of the same adjunction. -/
theorem internalHomRightModFunctor_isEquivalence_of_exact {m : M} {R : M ⥤ C}
    (adj : actionRight C m ⊣ R)
    (hgen : ∀ n : M, ∃ X : C, ∃ p : X ⊙ₗ m ⟶ n, Epi p) :
    let _ := internalEndMonObj adj
    (internalHomRightModFunctor adj).IsEquivalence := by
  let _ := internalHom_preservesFiniteColimits adj
  have := comparison_isEquivalence_of_preservesCoequalizers adj hgen
  exact isEquivalence_internalHomRightModFunctor adj

end Reconstruction

section Finite

variable {k : Type*} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C] [Linear k C]
  [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ m : M, (actionRight C m).Linear k]
  [∀ m : M, PreservesFiniteColimits (actionRight C m)] [TauCeti.IsExactModule C M]

/-- Finite linear representability and exactness provide chosen internal Homs exact in both
variables. Right exactness in the acting variable is retained in the representability hypothesis. -/
theorem exists_exact_internalHoms (hC : TauCeti.IsFiniteLinear k C)
    (hM : TauCeti.IsFiniteLinear k M) :
    ∃ (R : M → M ⥤ C) (adj : ∀ m, actionRight C m ⊣ R m),
      (∀ m, PreservesFiniteLimits (R m) ∧ PreservesFiniteColimits (R m)) ∧
      ∀ n, PreservesFiniteLimits (internalHomFirstVariable R adj n) ∧
        PreservesFiniteColimits (internalHomFirstVariable R adj n) := by
  let _ := hC.enoughProjectives
  let _ : ∀ m : M, (actionRight C m).IsLeftAdjoint :=
    fun m => hC.isLeftAdjoint_of_preservesFiniteColimits hM (actionRight C m)
  let R : M → M ⥤ C := fun m => (actionRight C m).rightAdjoint
  let adj : ∀ m : M, actionRight C m ⊣ R m :=
    fun m => Adjunction.ofIsLeftAdjoint (actionRight C m)
  exact ⟨R, adj, fun m => internalHom_exact (adj m),
    fun n => internalHomFirstVariable_exact_of_finite hC R adj n⟩

end Finite

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]

/-- For the regular action, contravariant internal Hom is tensoring the target by a right dual. -/
@[expose] noncomputable def regularInternalHomFirstVariable (n : C) : Cᵒᵖ ⥤ C :=
  internalHomFirstVariable (fun m => tensorRight mᘁ)
    (fun m => tensorRightAdjunction m mᘁ) n

/-- The regular-action internal Hom has the expected value `n ⊗ mᘁ`. -/
@[simp] theorem regularInternalHomFirstVariable_obj (n : C) (m : Cᵒᵖ) :
    (regularInternalHomFirstVariable n).obj m = n ⊗ m.unopᘁ := rfl

/-- The regular-action contravariant morphism is the mate of precomposition by its source map. -/
theorem regularInternalHomFirstVariable_map (n : C) {m m' : Cᵒᵖ} (f : m ⟶ m') :
    (regularInternalHomFirstVariable n).map f =
      (mateEquiv (tensorRightAdjunction m.unop m.unopᘁ)
        (tensorRightAdjunction m'.unop m'.unopᘁ)
        (actionRightSquare C (G := 𝟭 C) f.unop)).app n :=
  internalHomMap_app _ _ _ _

end Regular

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
