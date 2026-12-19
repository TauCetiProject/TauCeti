/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomRightMod
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Generation and conservativity of represented internal Homs

The representing right adjoint is faithful precisely when every object is a
quotient of an action object. The forward implication uses its counit; the reverse
implication factors each quotient through the counit and reuses the adjunction
faithfulness criterion. In a balanced acted-on category this proves conservativity.
With preservation of the required split coequalizers, Beck monadicity makes the
actual adjunction comparison an equivalence. A second formulation uses ordinary
coequalizers and their preservation, the right-exactness condition relevant to
abelian module categories. These results do not yet identify the monad algebra
category with right modules over the represented internal endomorphism object.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Theorem 7.10.1.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The represented internal Hom is faithful precisely when action objects generate by quotients. -/
theorem internalHom_faithful_iff_quotients (adj : actionRight C m ⊣ R) :
    R.Faithful ↔ ∀ n : M, ∃ X : C, ∃ p : X ⊙ₗ m ⟶ n, Epi p := by
  constructor
  · intro hR
    let _ := hR
    intro n
    refine ⟨R.obj n, internalHomEval adj n, ?_⟩
    rw [internalHomEval_eq_counit_app]
    exact adj.counit_epi_of_R_faithful n
  · intro hgen
    let _ : ∀ n, Epi (adj.counit.app n) := fun n => by
      obtain ⟨X, p, hp⟩ := hgen n
      let _ : Epi p := hp
      have h := (adj.homEquiv X n).symm_apply_apply p
      change (adj.homEquiv X n p) ⊵ₗ m ≫ adj.counit.app n = p at h
      exact epi_of_epi_fac h
    exact adj.faithful_R_of_epi_counit_app

/-- Quotient generation makes represented internal Hom conservative in a balanced category. -/
theorem internalHom_reflectsIsomorphisms_of_quotients (adj : actionRight C m ⊣ R)
    [Balanced M]
    (hgen : ∀ n : M, ∃ X : C, ∃ p : X ⊙ₗ m ⟶ n, Epi p) :
    R.ReflectsIsomorphisms := by
  let _ := (internalHom_faithful_iff_quotients adj).2 hgen
  refine ⟨fun f _ => ?_⟩
  let _ : Mono f := R.mono_of_mono_map inferInstance
  let _ : Epi f := R.epi_of_epi_map inferInstance
  exact isIso_of_mono_of_epi f

/-- Quotient generation and the split-coequalizer hypotheses prove equivalence
of the actual represented action adjunction comparison. -/
theorem internalHomComparison_isEquivalence_of_quotients [Balanced M]
    [Monad.HasCoequalizerOfIsSplitPair R] [Monad.PreservesColimitOfIsSplitPair R]
    (hgen : ∀ n : M, ∃ X : C, ∃ p : X ⊙ₗ m ⟶ n, Epi p) :
    (Monad.comparison adj).IsEquivalence := by
  let _ := internalHom_reflectsIsomorphisms_of_quotients adj hgen
  exact (Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms adj).eqv

/-- If internal Hom preserves coequalizers and action objects generate by quotients,
its actual adjunction comparison is an equivalence. In an abelian module category,
existence of coequalizers and balancedness are automatic; their preservation is
the right-exactness hypothesis. -/
theorem internalHomComparison_isEquivalence_of_preservesCoequalizers [Balanced M]
    [CategoryTheory.Limits.HasCoequalizers M]
    [CategoryTheory.Limits.PreservesColimitsOfShape CategoryTheory.Limits.WalkingParallelPair R]
    (hgen : ∀ n : M, ∃ X : C, ∃ p : X ⊙ₗ m ⟶ n, Epi p) :
    (Monad.comparison adj).IsEquivalence := by
  let _ : Monad.HasCoequalizerOfIsSplitPair R := ⟨by intros; infer_instance⟩
  let _ : Monad.PreservesColimitOfIsSplitPair R := ⟨by intros; infer_instance⟩
  exact internalHomComparison_isEquivalence_of_quotients adj hgen

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
