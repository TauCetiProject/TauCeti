/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.AlgebraicTopology.Singular.Twisted.MapCoefficients

/-!
# The action of a coefficient module on twisted singular chains

Let `K` be a local system of modules over a commutative ring `R` on a space `X`, and let `M` be an
`R`-module. Tensoring with `M` sends the chains twisted by `K` to the chains twisted by `M ⊗ K`,
the tensor product of the constant system `M` with `K`: the chain map
`M ⊗ C(X; K) ⟶ C(X; M ⊗ K)` sends `m ⊗ (σ, b)` to `(σ, m ⊗ b)`
(`TauCeti.LocalCoefficientSystem.twistedChainComplexAction`). Since `M ⊗ -` is additive and
preserves the coproduct of simplex summands, it is the change of coefficients
`CategoryTheory.Functor.mapTwistedChainComplexIso` for `M ⊗ -`, followed by the identification of
the system `K ⋙ (M ⊗ -)` with `M ⊗ K`.

The action is natural in `K` (`TauCeti.LocalCoefficientSystem.twistedChainComplexAction_naturality`)
and in the space (`TauCeti.LocalCoefficientSystem.twistedChainComplexAction_space_naturality`),
through the comparison `TauCeti.LocalCoefficientSystem.pullbackConstantTensorIso`. It is the action
along which twisted cochains with values in `M` cap twisted chains.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
* A. Dold, *Lectures on Algebraic Topology*, Chapters VII–VIII.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type (max v w)} [CommRing R] {X : TopCat.{v}}

variable (M : ModuleCat.{max v w} R) (K : LocalCoefficientSystem.{max v w, v, max v w} R X)

/-- The local systems `K ⋙ (M ⊗ -)` and `M ⊗ K` have the same fibres `M ⊗ K x` and the same
transports; this is the identity between them. -/
@[simps]
private def tensorLeftCompToConstantTensor :
    K ⋙ tensorLeft M ⟶ (constantFunctor X).obj M ⊗ K where
  app _ := 𝟙 _
  naturality _ _ g := by simp [Monoidal.tensorObj_map]

/-- **The action of the coefficient module `M` on twisted chains**: the chain map
`M ⊗ C(X; K) ⟶ C(X; M ⊗ K)` sending `m ⊗ (σ, b)` to `(σ, m ⊗ b)`, where `M ⊗ K` is the tensor
product of the constant system `M` with `K`. It is the change of coefficients
`CategoryTheory.Functor.mapTwistedChainComplexIso` for `M ⊗ -`, followed by the identification of
`K ⋙ (M ⊗ -)` with `M ⊗ K`. It is the action along which twisted cochains with values in `M` cap
twisted chains. -/
def twistedChainComplexAction :
    ((tensorLeft M).mapHomologicalComplex _).obj K.twistedChainComplex ⟶
      ((constantFunctor X).obj M ⊗ K).twistedChainComplex :=
  ((tensorLeft M).mapTwistedChainComplexIso K).hom ≫
    twistedChainComplexCoefficientMap (tensorLeftCompToConstantTensor M K)

/-- On the summand of a simplex, the action of `M` sends `m ⊗ b` to the coefficient `m ⊗ b` of the
same simplex. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f (q : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋q⦌) :
    (M ◁ ιTwistedChainComplex K q σ) ≫ (twistedChainComplexAction M K).f q =
      ιTwistedChainComplex ((constantFunctor X).obj M ⊗ K) q σ := by
  rw [twistedChainComplexAction, comp_f]
  refine ((tensorLeft M).map_ιTwistedChainComplex_mapTwistedChainComplexIso_hom_f_assoc K q σ
    _).trans ?_
  rw [ιTwistedChainComplex_twistedChainComplexCoefficientMap_f, tensorLeftCompToConstantTensor_app]
  -- The fibres of `K ⋙ (M ⊗ -)` and `M ⊗ K` agree only up to defeq, so `rw [Category.id_comp]`
  -- cannot see the identity; `exact` checks it up to that defeq.
  exact Category.id_comp _

variable {M K} {K' : LocalCoefficientSystem.{max v w, v, max v w} R X}

/-- The action of `M` commutes with changes of the local coefficient system `K`. -/
@[reassoc]
lemma twistedChainComplexAction_naturality (θ : K ⟶ K') :
    twistedChainComplexAction M K ≫
        twistedChainComplexCoefficientMap ((constantFunctor X).obj M ◁ θ) =
      ((tensorLeft M).mapHomologicalComplex _).map (twistedChainComplexCoefficientMap θ) ≫
        twistedChainComplexAction M K' := by
  ext q : 1
  apply Functor.map_twistedChainComplexX_hom_ext (F := tensorLeft M)
  intro σ
  have h₁ : (M ◁ ιTwistedChainComplex K q σ) ≫ (twistedChainComplexAction M K ≫
      twistedChainComplexCoefficientMap ((constantFunctor X).obj M ◁ θ)).f q =
        (M ◁ θ.app (initialVertex σ)) ≫
          ιTwistedChainComplex ((constantFunctor X).obj M ⊗ K') q σ := by
    rw [comp_f]
    exact (whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f_assoc M K q σ _).trans
      (ιTwistedChainComplex_twistedChainComplexCoefficientMap_f _ q σ)
  have h₂ : (M ◁ ιTwistedChainComplex K q σ) ≫
      (((tensorLeft M).mapHomologicalComplex _).map (twistedChainComplexCoefficientMap θ) ≫
        twistedChainComplexAction M K').f q =
        (M ◁ θ.app (initialVertex σ)) ≫
          ιTwistedChainComplex ((constantFunctor X).obj M ⊗ K') q σ := by
    rw [comp_f, Functor.mapHomologicalComplex_map_f, curriedTensor_obj_map,
      ← whiskerLeft_comp_assoc, ιTwistedChainComplex_twistedChainComplexCoefficientMap_f,
      whiskerLeft_comp_assoc, whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f]
  exact h₁.trans h₂.symm

section Space

variable {Y : TopCat.{v}} (f : X ⟶ Y) (M : ModuleCat.{max v w} R)
  (K : LocalCoefficientSystem.{max v w, v, max v w} R Y)

/-- The action of `M` commutes with continuous maps: acting on the chains of `X` twisted by the
pullback of `K` and pushing forward along `f` is pushing forward and acting on the chains of `Y`
twisted by `K`. -/
@[reassoc]
lemma twistedChainComplexAction_space_naturality :
    twistedChainComplexAction M ((pullback f.hom).obj K) ≫
        twistedChainComplexCoefficientMap (pullbackConstantTensorIso f.hom M K).hom ≫
          twistedChainComplexMap f ((constantFunctor Y).obj M ⊗ K) =
      ((tensorLeft M).mapHomologicalComplex _).map (twistedChainComplexMap f K) ≫
        twistedChainComplexAction M K := by
  ext q : 1
  apply Functor.map_twistedChainComplexX_hom_ext (F := tensorLeft M)
  intro σ
  have h₁ : (M ◁ ιTwistedChainComplex ((pullback f.hom).obj K) q σ) ≫
      (twistedChainComplexAction M ((pullback f.hom).obj K) ≫
        twistedChainComplexCoefficientMap (pullbackConstantTensorIso f.hom M K).hom ≫
          twistedChainComplexMap f ((constantFunctor Y).obj M ⊗ K)).f q =
        ιTwistedChainComplex ((constantFunctor Y).obj M ⊗ K) q ((TopCat.toSSet.map f).app _ σ) := by
    rw [comp_f, comp_f]
    refine (whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f_assoc _ _ q σ _).trans ?_
    refine (ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc _ q σ _).trans ?_
    rw [pullbackConstantTensorIso_hom_app]
    exact (Category.id_comp _).trans (ιTwistedChainComplex_twistedChainComplexMap_f f _ q σ)
  have h₂ : (M ◁ ιTwistedChainComplex ((pullback f.hom).obj K) q σ) ≫
      (((tensorLeft M).mapHomologicalComplex _).map (twistedChainComplexMap f K) ≫
        twistedChainComplexAction M K).f q =
        ιTwistedChainComplex ((constantFunctor Y).obj M ⊗ K) q ((TopCat.toSSet.map f).app _ σ) := by
    rw [comp_f, Functor.mapHomologicalComplex_map_f, curriedTensor_obj_map,
      ← whiskerLeft_comp_assoc, ιTwistedChainComplex_twistedChainComplexMap_f]
    exact whiskerLeft_ιTwistedChainComplex_twistedChainComplexAction_f M K q _
  exact h₁.trans h₂.symm

end Space

end TauCeti.LocalCoefficientSystem
