/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced
import Mathlib.CategoryTheory.Limits.Connected
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct

/-!
# The augmented chain complex preserves connected colimits

In degree `n + 1` the augmented chain complex of a simplicial set `X` with coefficients in `R` is
the term of the chain complex of `X` in degree `n`, which commutes with all colimits in `X`. In
degree `0` it is `R` for every `X`, and a constant functor preserves connected colimits. So the
augmented chain complex commutes with connected colimits, such as pushouts, but not with coproducts.
In the same way it preserves monomorphisms.

## Main results

* `SSet.preservesColimitsOfShape_augmentedChainComplexFunctor`: the augmented chain complex functor
  preserves connected colimits.
* `SSet.mono_augmentedChainComplexMap`: it preserves monomorphisms.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u v' u'

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The degree `0` part of the augmented chain complex is constant. -/
private def augmentedChainComplexEvalZeroIso :
    (Functor.const SSet.{w}).obj R ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ 0 :=
  NatIso.ofComponents (fun X ↦ (X.augmentedChainComplexXZeroIso R).symm) fun f ↦ by simp

/-- The degree `n + 1` part of the augmented chain complex is that of `n`-chains. -/
private def augmentedChainComplexEvalSuccIso (n : ℕ) :
    (chainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ n ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ (n + 1) :=
  NatIso.ofComponents (fun X : SSet.{w} ↦ (X.augmentedChainComplexXSuccIso R n).symm)
    fun {X Y : SSet.{w}} f ↦ chainComplex_hom_ext (X := X) fun x ↦ by simp

/-- The augmented chain complex functor preserves connected colimits. It does not preserve
coproducts, since the augmented chain complex of every simplicial set is `R` in degree `0`. -/
instance preservesColimitsOfShape_augmentedChainComplexFunctor {J : Type u'} [Category.{v'} J]
    [IsConnected J] [HasColimitsOfShape J (Type w)] :
    PreservesColimitsOfShape J ((augmentedChainComplexFunctor.{w} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun
    | 0 =>
      have : PreservesColimitsOfShape J ((Functor.const SSet.{w}).obj R) :=
        ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨isColimitConstCocone J R⟩⟩⟩
      preservesColimitsOfShape_of_natIso (augmentedChainComplexEvalZeroIso R)
    | n + 1 =>
      -- Degree `n` of the chain complex is by definition evaluation at `⦋n⦌` followed by
      -- `sigmaConst.obj R`.
      have : PreservesColimitsOfShape J
          ((chainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ n) :=
        inferInstanceAs (PreservesColimitsOfShape J
          ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R))
      preservesColimitsOfShape_of_natIso (augmentedChainComplexEvalSuccIso R n)

/-- The map of augmented chain complexes induced by a monomorphism is a monomorphism. -/
instance mono_augmentedChainComplexMap {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] :
    Mono (augmentedChainComplexMap f R) := by
  have key {F G : SSet.{w} ⥤ C} (e : F ≅ G) : Mono (F.map f) → Mono (G.map f) :=
    ((MorphismProperty.monomorphisms C).arrow_mk_iso_iff (Arrow.isoOfNatIso e (Arrow.mk f))).1
  exact HomologicalComplex.mono_of_mono_f _ fun
    | 0 => key (augmentedChainComplexEvalZeroIso R) (inferInstanceAs (Mono (𝟙 R)))
    | n + 1 => key (augmentedChainComplexEvalSuccIso R n) (mono_chainComplexMap_f f R n)

end SSet
