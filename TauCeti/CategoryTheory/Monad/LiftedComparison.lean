/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Comparing monads along a lift of a right adjoint

Transposing the unit of one adjunction through the other gives a morphism of monads.
If both comparison functors are equivalences and the monad morphism is pointwise
invertible, the functor between the two source categories is an equivalence.

Monadicity is also invariant under an equivalence of the base category: the composite of an
equivalence with a monadic adjunction is monadic
(`CategoryTheory.Adjunction.isEquivalence_comparison_equivalence_comp`).
-/

public section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃

section

variable {C D E : Type*} [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {L : C ⥤ E} {R : E ⥤ C} {F : C ⥤ D} {U : D ⥤ E} (adj : F ⊣ U ⋙ R) (b : L ⊣ R)

/-- The left mate of the identity on the common right adjoint. -/
private def liftedMate : TwoSquare (𝟭 C) F L U :=
  (mateEquiv (G := 𝟭 C) (H := U) adj b).symm (𝟙 (U ⋙ R))

/-- The mate of the identity commutes with the two units. -/
private theorem liftedMate_unit (X : C) :
    b.unit.app X ≫ R.map ((liftedMate adj b).app X) =
      adj.unit.app X := by
  simp [liftedMate]

/-- The mate of the identity commutes with the two counits. -/
private theorem liftedMate_counit (Y : D) :
    (liftedMate adj b).app
        (R.obj (U.obj Y)) ≫ U.map (adj.counit.app Y) = b.counit.app (U.obj Y) := by
  simpa [liftedMate] using (mateEquiv_counit_symm (G := 𝟭 C) (H := U) adj b (𝟙 (U ⋙ R)) Y).symm

/-- The mate of the identity on the lifted right adjoint induces a morphism of monads. -/
def liftedMonadHom : b.toMonad ⟶ adj.toMonad where
  app X := R.map ((liftedMate adj b).app X)
  naturality X Y f := by
    have h := (liftedMate adj b).naturality f
    have hn := congrArg R.map h
    rw [R.map_comp, R.map_comp] at hn
    dsimp only [Adjunction.toMonad]
    exact hn
  app_η X := liftedMate_unit adj b X
  app_μ X := by
    let e := liftedMate adj b
    have hc : e.app (R.obj (U.obj (F.obj X))) ≫ U.map (adj.counit.app (F.obj X)) =
        b.counit.app (U.obj (F.obj X)) := liftedMate_counit adj b (F.obj X)
    have h : b.counit.app (L.obj X) ≫ e.app X =
        (L.map (R.map (e.app X)) ≫ e.app (R.obj (U.obj (F.obj X)))) ≫
          U.map (adj.counit.app (F.obj X)) := by
      rw [Category.assoc, hc]
      exact (b.counit.naturality (e.app X)).symm
    have hm := congrArg R.map h
    rw [R.map_comp, R.map_comp, R.map_comp] at hm
    dsimp only [Adjunction.toMonad]
    exact hm

private theorem liftedMonadHom_app_mate (X : C) :
    (adj.liftedMonadHom b).app X = R.map ((liftedMate adj b).app X) := rfl

@[simp]
theorem liftedMonadHom_app (X : C) :
    (adj.liftedMonadHom b).app X =
      R.map ((b.homEquiv X (U.obj (F.obj X))).symm (adj.unit.app X)) := by
  have h : b.homEquiv X (U.obj (F.obj X))
      ((liftedMate adj b).app X) = adj.unit.app X := by
    rw [Adjunction.homEquiv_unit]
    exact liftedMate_unit adj b X
  rw [liftedMonadHom_app_mate, ← h, Equiv.symm_apply_apply]

/-- Comparison after lifting agrees with restriction along the induced monad morphism. -/
def liftedComparisonIso :
    U ⋙ Monad.comparison b ≅
      Monad.comparison adj ⋙ Monad.algebraFunctorOfMonadHom (adj.liftedMonadHom b) :=
  NatIso.ofComponents (fun Y ↦ Monad.Algebra.isoMk (Iso.refl (R.obj (U.obj Y))) (by
    have hm := congrArg R.map (liftedMate_counit adj b Y)
    rw [R.map_comp] at hm
    dsimp [Monad.comparison, Monad.algebraFunctorOfMonadHom, liftedMonadHom]
    simp only [Functor.map_id, Category.id_comp]
    exact hm.trans (Category.comp_id (R.map (b.counit.app (U.obj Y)))).symm))
    fun f ↦ by
      ext
      dsimp [Monad.comparison, Monad.algebraFunctorOfMonadHom, Monad.Algebra.isoMk]
      simp

@[simp]
theorem liftedComparisonIso_hom_app_f (Y : D) :
    ((adj.liftedComparisonIso b).hom.app Y).f = 𝟙 (R.obj (U.obj Y)) :=
  (rfl)

@[simp]
theorem liftedComparisonIso_inv_app_f (Y : D) :
    ((adj.liftedComparisonIso b).inv.app Y).f = 𝟙 (R.obj (U.obj Y)) :=
  (rfl)

/-- A lift between two monadic right adjoints is an equivalence if it induces an
isomorphism of monads. -/
theorem isEquivalence_of_isIso_liftedMonadHom_app [(Monad.comparison adj).IsEquivalence]
    [(Monad.comparison b).IsEquivalence] [∀ X, IsIso ((adj.liftedMonadHom b).app X)] :
    U.IsEquivalence := by
  let m := adj.liftedMonadHom b
  have : IsIso m.toNatTrans := NatIso.isIso_of_isIso_app _
  let e : b.toMonad ≅ adj.toMonad :=
    MonadIso.mk (asIso m.toNatTrans) m.app_η m.app_μ
  have : (Monad.algebraFunctorOfMonadHom m).IsEquivalence :=
    (Monad.algebraEquivOfIsoMonads e.symm).isEquivalence_functor
  have := Functor.isEquivalence_of_iso (adj.liftedComparisonIso b).symm
  exact Functor.isEquivalence_of_comp_right U (Monad.comparison b)

end

section

variable {B C D : Type*} [Category.{v₁} B] [Category.{v₂} C] [Category.{v₃} D]
  {F : C ⥤ D} {U : D ⥤ C}

/-- The counit of the composite adjunction, after applying the composite right adjoint. -/
private theorem comp_counit_map (e : B ≌ C) (adj : F ⊣ U) (Y : D) :
    e.inverse.map (U.map ((e.toAdjunction.comp adj).counit.app Y)) =
      e.inverse.map (U.map (F.map (e.counit.app (U.obj Y)))) ≫
        e.inverse.map (U.map (adj.counit.app Y)) := by
  simp

/-- Fullness of the comparison functor is preserved by an equivalence of the base category. -/
private theorem full_comparison_equivalence_comp (e : B ≌ C) (adj : F ⊣ U)
    [(Monad.comparison adj).Full] : (Monad.comparison (e.toAdjunction.comp adj)).Full where
  map_surjective {X Y} g := by
    -- Name the algebra morphism and its equivariance by their underlying morphisms.
    let g' : e.inverse.obj (U.obj X) ⟶ e.inverse.obj (U.obj Y) := g.f
    obtain ⟨k, hk⟩ : ∃ k, e.inverse.map k = g' := e.inverse.map_surjective g'
    have hg : e.inverse.map (U.map (F.map (e.functor.map g'))) ≫
        e.inverse.map (U.map ((e.toAdjunction.comp adj).counit.app Y)) =
          e.inverse.map (U.map ((e.toAdjunction.comp adj).counit.app X)) ≫ g' := g.h
    have hn : e.functor.map (e.inverse.map k) ≫ e.counit.app (U.obj Y) =
        e.counit.app (U.obj X) ≫ k := e.counit.naturality k
    have h : U.map (F.map k) ≫ U.map (adj.counit.app Y) = U.map (adj.counit.app X) ≫ k := by
      apply e.inverse.map_injective
      rw [comp_counit_map, comp_counit_map, ← hk, ← Functor.map_comp_assoc, ← U.map_comp,
        ← F.map_comp, hn] at hg
      rw [← cancel_epi (e.inverse.map (U.map (F.map (e.counit.app (U.obj X)))))]
      simpa only [Functor.map_comp, Category.assoc] using hg
    obtain ⟨f, hf⟩ := (Monad.comparison adj).map_surjective (X := X) (Y := Y) ⟨k, h⟩
    refine ⟨f, Monad.Algebra.Hom.ext ?_⟩
    exact (congrArg e.inverse.map (congrArg Monad.Algebra.Hom.f hf)).trans hk

/-- Essential surjectivity of the comparison functor is preserved by an equivalence of the base
category: an algebra `X` over the composite is transported to an algebra on `e.functor.obj X.A`. -/
private theorem essSurj_comparison_equivalence_comp (e : B ≌ C) (adj : F ⊣ U)
    [(Monad.comparison adj).EssSurj] : (Monad.comparison (e.toAdjunction.comp adj)).EssSurj where
  mem_essImage X := by
    -- Name the algebra structure and its laws by their underlying morphisms.
    let a : e.inverse.obj (U.obj (F.obj (e.functor.obj X.A))) ⟶ X.A := X.a
    have ha : e.unit.app X.A ≫ e.inverse.map (adj.unit.app (e.functor.obj X.A)) ≫ a = 𝟙 X.A := by
      have h : (e.toAdjunction.comp adj).unit.app X.A ≫ a = 𝟙 X.A := X.unit
      rw [Adjunction.comp_unit_app] at h
      exact (Category.assoc _ _ _).symm.trans h
    have ha' : e.inverse.map (U.map (adj.counit.app (F.obj (e.functor.obj X.A)))) ≫ a =
        e.inverse.map (U.map (F.map (e.counitInv.app _ ≫ e.functor.map a))) ≫ a := by
      have h : e.inverse.map (U.map ((e.toAdjunction.comp adj).counit.app
        (F.obj (e.functor.obj X.A)))) ≫ a =
          e.inverse.map (U.map (F.map (e.functor.map a))) ≫ a := X.assoc
      rw [comp_counit_map, Category.assoc] at h
      have hc : e.inverse.map (U.map (F.map (e.counit.app _))) ≫
          e.inverse.map (U.map (F.map (e.counitInv.app _ ≫ e.functor.map a))) =
            e.inverse.map (U.map (F.map (e.functor.map a))) := by
        rw [← e.inverse.map_comp, ← U.map_comp, ← F.map_comp, Iso.hom_inv_id_app_assoc]
      rw [← cancel_epi (e.inverse.map (U.map (F.map (e.counit.app _)))), h, reassoc_of% hc]
    let b : U.obj (F.obj (e.functor.obj X.A)) ⟶ e.functor.obj X.A :=
      e.counitInv.app _ ≫ e.functor.map a
    have hb {W : C} (g : W ⟶ U.obj (F.obj (e.functor.obj X.A))) :
        g ≫ b = e.counitInv.app W ≫ e.functor.map (e.inverse.map g ≫ a) := by
      simp [b]
    let Z : adj.toMonad.Algebra :=
      { A := e.functor.obj X.A
        a := b
        unit := by
          refine (hb _).trans ?_
          have h := congrArg e.functor.map ha
          simpa using h
        assoc := (hb _).trans <| (congrArg (fun g => _ ≫ e.functor.map g) ha').trans (hb _).symm }
    let i := (Monad.comparison adj).objObjPreimageIso Z
    let Y := (Monad.comparison adj).objPreimage Z
    let j : U.obj Y ≅ e.functor.obj X.A := adj.toMonad.forget.mapIso i
    have hj : U.map (F.map j.hom) ≫ b = U.map (adj.counit.app Y) ≫ j.hom := i.hom.h
    have hj' : e.inverse.map (U.map (F.map j.hom)) ≫ a =
        e.inverse.map (U.map (adj.counit.app Y)) ≫ e.inverse.map j.hom ≫ e.unitInv.app X.A := by
      rw [← Functor.map_comp_assoc, ← hj, hb]
      simp
    refine ⟨Y, ⟨Monad.Algebra.isoMk (e.inverse.mapIso j ≪≫ e.unitIso.symm.app X.A) ?_⟩⟩
    -- Write the equivariance of the isomorphism in terms of `a` and `j`.
    change e.inverse.map (U.map (F.map (e.functor.map
      (e.inverse.map j.hom ≫ e.unitInv.app X.A)))) ≫ a =
        e.inverse.map (U.map ((e.toAdjunction.comp adj).counit.app Y)) ≫
          e.inverse.map j.hom ≫ e.unitInv.app X.A
    rw [comp_counit_map, Category.assoc, ← hj', ← Functor.map_comp_assoc, ← U.map_comp,
      ← F.map_comp]
    simp

/-- If the adjunction `F ⊣ U` is monadic, so is its composite with an equivalence of the base
category of `F`. -/
theorem isEquivalence_comparison_equivalence_comp (e : B ≌ C) (adj : F ⊣ U)
    [(Monad.comparison adj).IsEquivalence] :
    (Monad.comparison (e.toAdjunction.comp adj)).IsEquivalence :=
  have : U.Faithful := Functor.Faithful.of_iso (Monad.comparisonForget adj)
  have := full_comparison_equivalence_comp e adj
  have := essSurj_comparison_equivalence_comp e adj
  { }

end

end CategoryTheory.Adjunction
