/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.StableEquivalence
public import TauCeti.Algebra.Category.ModuleCat.Ext.FiniteLength

/-!
# Naturality of the Auslander–Reiten formula in the presented module

For a finitely presented module `X`, the Auslander–Reiten formula identifies the dual of
`Ext¹(X, N)` with morphisms `N ⟶ D Tr X` modulo maps factoring through injectives. For a map
`t : X ⟶ X'` lifted to finite projective presentations, the dual of pullback along `t`
corresponds to postcomposition with the class of `D Tr(t)`.

The stable translate makes the presentation-level formula independent of a choice of lifts.
The resulting pairing is natural in both variables. Matlis biduality turns the pairing into
the first Auslander–Reiten formula when `Ext¹(X, N)` has finite length over the base ring.
This holds for finitely generated modules over an Artin algebra.

## References

* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. **365**
  (2003), 267–270, second Corollary, p. 269.
-/

public section

namespace TauCeti

open CategoryTheory ExactStructure

universe u v w

variable {R : Type w} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {E : Type v}
  [AddCommGroup E] [Module R E] [Module.Injective R E] [Small.{v} R]

open scoped ModuleCat.Algebra

local notation "S" => ExactStructure.abelian (ModuleCat A)

/-- The Auslander–Reiten pairing for the stable translate `τ`. Maps from `N` to `τX`
modulo injectives identify with the dual of `Ext¹(X, N)`. -/
noncomputable def stableAuslanderReitenFormula
    (X : FinitelyPresentedStableModule.{u, max u v} A) (N : ModuleCat.{max u v} A) :
    ((S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) ≃ₗ[R]
      ((S).Ext1 X.obj.as N →ₗ[R] E) :=
  Linear.homCongr R (Iso.refl _) (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X) ≪≫ₗ
    (abelian_enoughInjectives (A := ModuleCat.{max u v} A)).injectiveStableHomLinearEquiv R N
      (ModuleCat.matlisDualTranspose R E X.presentation) ≪≫ₗ
    ModuleCat.auslanderReitenFormula R E X.presentation N

/-- Evaluate the stable pairing by transporting the morphism to the dual transpose of the
chosen presentation. -/
theorem stableAuslanderReitenFormula_apply
    (X : FinitelyPresentedStableModule.{u, max u v} A) (N : ModuleCat.{max u v} A)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    stableAuslanderReitenFormula (R := R) (E := E) X N a =
      ModuleCat.auslanderReitenFormula R E X.presentation N
        ((abelian_enoughInjectives (A := ModuleCat.{max u v} A)).injectiveStableHomLinearEquiv R N
          (ModuleCat.matlisDualTranspose R E X.presentation)
          (a ≫ (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).hom)) := by
  simp only [stableAuslanderReitenFormula, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]

/-- On the stable class of a map `b` to the dual transpose of the chosen presentation, the stable
pairing evaluates the Auslander–Reiten form on the pushout along `b`. -/
@[simp]
theorem stableAuslanderReitenFormula_map_comp_inv
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N : ModuleCat.{max u v} A}
    (b : N ⟶ ModuleCat.matlisDualTranspose R E X.presentation) (ξ : (S).Ext1 X.obj.as N) :
    stableAuslanderReitenFormula (R := R) (E := E) X N
        ((S).injectiveStableFunctor.map b ≫
          (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).inv) ξ =
      ModuleCat.auslanderReitenForm R E X.presentation (ξ.pushout b) := by
  rw [stableAuslanderReitenFormula_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    EnoughInjectives.injectiveStableHomLinearEquiv_map, ModuleCat.auslanderReitenFormula_map_apply]

/-- The composite-representative form of `stableAuslanderReitenFormula_map_comp_inv`, for
simp normal forms in which the stable class of `f ≫ g` has been split by `Functor.map_comp`. -/
@[simp]
theorem stableAuslanderReitenFormula_map_comp_map_comp_inv
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N N'' : ModuleCat.{max u v} A}
    (f : N ⟶ N'') (g : N'' ⟶ ModuleCat.matlisDualTranspose R E X.presentation)
    (ξ : (S).Ext1 X.obj.as N) :
    stableAuslanderReitenFormula (R := R) (E := E) X N
        ((S).injectiveStableFunctor.map f ≫ (S).injectiveStableFunctor.map g ≫
          (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).inv) ξ =
      ModuleCat.auslanderReitenForm R E X.presentation (ξ.pushout (f ≫ g)) := by
  rw [← Category.assoc, ← Functor.map_comp, stableAuslanderReitenFormula_map_comp_inv]

/-- In the stable pairing, pullback along `t` corresponds to postcomposition with the translate
of its stable class. -/
@[simp]
theorem stableAuslanderReitenFormula_pullback
    {X X' : FinitelyPresentedStableModule.{u, max u v} A} (t : X.obj.as ⟶ X'.obj.as)
    {N : ModuleCat.{max u v} A} (ξ : (S).Ext1 X'.obj.as N)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    stableAuslanderReitenFormula (R := R) (E := E) X N a (ξ.pullback t) =
      stableAuslanderReitenFormula (R := R) (E := E) X' N
        (a ≫ (stableTranslate R A E).map (ObjectProperty.homMk ((S).projectiveStableFunctor.map t)))
        ξ := by
  obtain ⟨t₀, t₁, ht₀, ht₁⟩ := exists_lift_projective_presentation
    X.presentation.exact.linearMap_comp_eq_zero X'.presentation.exact X'.presentation.surjective
    t.hom
  -- The translate of `t` is the class of `D Tr(t)`, so the right side is the formula of `X'`
  -- on `a` followed by `D Tr(t)`, which `auslanderReitenFormula_comap` computes.
  have hsq : (a ≫ (stableTranslate R A E).map
        (ObjectProperty.homMk ((S).projectiveStableFunctor.map t))) ≫
        (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X').hom =
      (a ≫ (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).hom) ≫
        (S).injectiveStableFunctor.map
          (ModuleCat.matlisDualTransposeMap R E X.presentation X'.presentation ht₁) := by
    rw [Category.assoc, stableTranslateObjIsoMatlisDualTranspose_naturality t ht₀ ht₁,
      Category.assoc]
  rw [stableAuslanderReitenFormula_apply, stableAuslanderReitenFormula_apply, hsq,
    EnoughInjectives.injectiveStableHomLinearEquiv_apply,
    EnoughInjectives.injectiveStableHomLinearEquiv_apply,
    Functor.map_comp _ (a ≫ (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).hom),
    injectiveStableToTrivialFunctor_map,
    ModuleCat.auslanderReitenFormula_comap R E X.presentation X'.presentation N ht₀ ht₁,
    LinearMap.comp_apply, Ext1.pullbackLinearMap_apply]

/-- In the stable pairing, pushout along a map of coefficient modules corresponds to
precomposition with its costable class. -/
@[simp]
theorem stableAuslanderReitenFormula_pushout
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N N' : ModuleCat.{max u v} A}
    (f : N ⟶ N') (ξ : (S).Ext1 X.obj.as N)
    (a : (S).injectiveStableFunctor.obj N' ⟶ (stableTranslate R A E).obj X) :
    stableAuslanderReitenFormula (R := R) (E := E) X N' a (ξ.pushout f) =
      stableAuslanderReitenFormula (R := R) (E := E) X N
        ((S).injectiveStableFunctor.map f ≫ a) ξ := by
  -- Precomposition with the class of `f` is the dual of cobase change along `f`
  -- (`auslanderReitenFormula_naturality`).
  rw [stableAuslanderReitenFormula_apply, stableAuslanderReitenFormula_apply, Category.assoc,
    EnoughInjectives.injectiveStableHomLinearEquiv_apply,
    EnoughInjectives.injectiveStableHomLinearEquiv_apply,
    Functor.map_comp _ ((S).injectiveStableFunctor.map f), injectiveStableToTrivialFunctor_map,
    ModuleCat.auslanderReitenFormula_naturality,
    LinearMap.comp_apply, Ext1.pushoutLinearMap_apply]

variable (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)

/-- **The first Auslander–Reiten formula.** If `Ext¹(X, N)` has finite length over `R`, it is
the Matlis dual of maps from `N` to `τX` modulo injectives.
Here `τ` is the stable translate `D Tr`, and the dual is taken with respect to an injective
`R`-module `E` whose socle contains one copy of each simple `R`-module. Yoneda extensions are
computed in `ModuleCat A`. -/
noncomputable def ext1EquivDualCostableHom
    (X : FinitelyPresentedStableModule.{u, max u v} A) (N : ModuleCat.{max u v} A)
    (h : IsFiniteLength R ((S).Ext1 X.obj.as N)) :
    (S).Ext1 X.obj.as N ≃ₗ[R]
      (((S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) →ₗ[R] E) :=
  (LinearEquiv.ofBijective LinearMap.applyₗ (bijective_applyₗ_of_forall_isMaximal hE h)) ≪≫ₗ
    ((stableAuslanderReitenFormula (R := R) (E := E) X N).arrowCongr
      (LinearEquiv.refl R E)).symm

/-- The first Auslander–Reiten formula evaluates the stable pairing on any costable morphism. -/
@[simp]
theorem ext1EquivDualCostableHom_apply_apply
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N : ModuleCat.{max u v} A}
    (h : IsFiniteLength R ((S).Ext1 X.obj.as N)) (ξ : (S).Ext1 X.obj.as N)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHom hE X N h ξ a =
      stableAuslanderReitenFormula (R := R) (E := E) X N a ξ := by
  simp only [ext1EquivDualCostableHom, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_symm_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, LinearEquiv.ofBijective_apply,
    LinearMap.applyₗ_apply_apply]

/-- On the stable class of a map to the dual transpose of the chosen presentation,
the first Auslander–Reiten formula evaluates the Auslander–Reiten form on the pushout. -/
theorem ext1EquivDualCostableHom_map_comp_inv
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N : ModuleCat.{max u v} A}
    (h : IsFiniteLength R ((S).Ext1 X.obj.as N)) (ξ : (S).Ext1 X.obj.as N)
    (a : N ⟶ ModuleCat.matlisDualTranspose R E X.presentation) :
    ext1EquivDualCostableHom hE X N h ξ
      ((S).injectiveStableFunctor.map a ≫
        (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := E) X).inv) =
      ModuleCat.auslanderReitenForm R E X.presentation (ξ.pushout a) := by
  rw [ext1EquivDualCostableHom_apply_apply, stableAuslanderReitenFormula_map_comp_inv]

/-- Pullback along `t` corresponds to the dual of postcomposition with the translate of its
stable class. -/
theorem ext1EquivDualCostableHom_pullback
    {X X' : FinitelyPresentedStableModule.{u, max u v} A} (t : X.obj.as ⟶ X'.obj.as)
    {N : ModuleCat.{max u v} A} (h : IsFiniteLength R ((S).Ext1 X.obj.as N))
    (h' : IsFiniteLength R ((S).Ext1 X'.obj.as N)) (ξ : (S).Ext1 X'.obj.as N)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHom hE X N h (ξ.pullback t) a =
      ext1EquivDualCostableHom hE X' N h' ξ
        (a ≫ (stableTranslate R A E).map
          (ObjectProperty.homMk ((S).projectiveStableFunctor.map t))) := by
  simpa only [ext1EquivDualCostableHom_apply_apply] using
    stableAuslanderReitenFormula_pullback (R := R) (E := E) t ξ a

/-- Pushout in the coefficient module corresponds to the dual of precomposition with its
costable class. -/
theorem ext1EquivDualCostableHom_pushout
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N N' : ModuleCat.{max u v} A}
    (h : IsFiniteLength R ((S).Ext1 X.obj.as N)) (h' : IsFiniteLength R ((S).Ext1 X.obj.as N'))
    (f : N ⟶ N') (ξ : (S).Ext1 X.obj.as N)
    (a : (S).injectiveStableFunctor.obj N' ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHom hE X N' h' (ξ.pushout f) a =
      ext1EquivDualCostableHom hE X N h ξ ((S).injectiveStableFunctor.map f ≫ a) := by
  simpa only [ext1EquivDualCostableHom_apply_apply] using
    stableAuslanderReitenFormula_pushout (R := R) (E := E) X f ξ a

variable [IsArtinianRing R] [Module.Finite R A]

/-- The first Auslander–Reiten formula for finitely generated modules over an Artin algebra,
where `Ext¹(X, N)` has finite length over the base ring. -/
noncomputable def ext1EquivDualCostableHomOfArtinAlgebra
    (X : FinitelyPresentedStableModule.{u, max u v} A) (N : ModuleCat.{max u v} A)
    [Module.Finite A N] :
    (S).Ext1 X.obj.as N ≃ₗ[R]
      (((S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) →ₗ[R] E) :=
  have : Module.FinitePresentation A X.obj.as := X.property
  ext1EquivDualCostableHom hE X N (ModuleCat.isFiniteLength_ext1 R X.obj.as N)

/-- Over an Artin algebra, the first Auslander–Reiten formula evaluates the stable pairing on any
costable morphism. -/
@[simp]
theorem ext1EquivDualCostableHomOfArtinAlgebra_apply_apply
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N : ModuleCat.{max u v} A}
    [Module.Finite A N] (ξ : (S).Ext1 X.obj.as N)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHomOfArtinAlgebra hE X N ξ a =
      stableAuslanderReitenFormula (R := R) (E := E) X N a ξ :=
  have : Module.FinitePresentation A X.obj.as := X.property
  ext1EquivDualCostableHom_apply_apply hE X (ModuleCat.isFiniteLength_ext1 R X.obj.as N) ξ a

/-- Pullback in the first Auslander–Reiten formula over an Artin algebra corresponds to the dual
of postcomposition with the translate of the stable class. -/
theorem ext1EquivDualCostableHomOfArtinAlgebra_pullback
    {X X' : FinitelyPresentedStableModule.{u, max u v} A} (t : X.obj.as ⟶ X'.obj.as)
    {N : ModuleCat.{max u v} A} [Module.Finite A N] (ξ : (S).Ext1 X'.obj.as N)
    (a : (S).injectiveStableFunctor.obj N ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHomOfArtinAlgebra hE X N (ξ.pullback t) a =
      ext1EquivDualCostableHomOfArtinAlgebra hE X' N ξ
        (a ≫ (stableTranslate R A E).map
          (ObjectProperty.homMk ((S).projectiveStableFunctor.map t))) := by
  simpa only [ext1EquivDualCostableHomOfArtinAlgebra_apply_apply] using
    stableAuslanderReitenFormula_pullback (R := R) (E := E) t ξ a

/-- Pushout in the first Auslander–Reiten formula over an Artin algebra corresponds to the dual
of precomposition with the costable class. -/
theorem ext1EquivDualCostableHomOfArtinAlgebra_pushout
    (X : FinitelyPresentedStableModule.{u, max u v} A) {N N' : ModuleCat.{max u v} A}
    [Module.Finite A N] [Module.Finite A N'] (f : N ⟶ N') (ξ : (S).Ext1 X.obj.as N)
    (a : (S).injectiveStableFunctor.obj N' ⟶ (stableTranslate R A E).obj X) :
    ext1EquivDualCostableHomOfArtinAlgebra hE X N' (ξ.pushout f) a =
      ext1EquivDualCostableHomOfArtinAlgebra hE X N ξ ((S).injectiveStableFunctor.map f ≫ a) := by
  simpa only [ext1EquivDualCostableHomOfArtinAlgebra_apply_apply] using
    stableAuslanderReitenFormula_pushout (R := R) (E := E) X f ξ a

end TauCeti
