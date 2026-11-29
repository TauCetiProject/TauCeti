/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.AlgebraicTopology.Singular.Relative.Basic

/-!
# Tensoring short exact sequences of relative singular chains

For topological spaces `X` and `Y`, subsets `A ⊆ X` and `B ⊆ Y`, and coefficient objects `R` and
`S` in an abelian monoidal category `C` with `w`-indexed coproducts, the inclusion
`C(A; R) ⟶ C(X; R)` splits in each degree. Hence tensoring on the right with `C(Y; S)` or on the
left with `C(X, A; R)` preserves short exactness of the singular chain sequence of a pair.

## Main results

* `TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex`:
  `0 ⟶ C(A; R) ⊗ C(Y; S) ⟶ C(X; R) ⊗ C(Y; S) ⟶ C(X, A; R) ⊗ C(Y; S) ⟶ 0` is short exact.
* `TopCat.shortExact_tensorLeftShortComplex_singularChainComplexShortComplex`:
  `0 ⟶ C(X, A; R) ⊗ C(B; S) ⟶ C(X, A; R) ⊗ C(Y; S) ⟶ C(X, A; R) ⊗ C(Y, B; S) ⟶ 0` is short exact.
* `TopCat.singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap`,
  `TopCat.singularChainComplexπ_tensorHom_singularChainComplexπ_eq`: commuting and factorization
  identities for the quotient projections and subspace inclusions tensored in the two variables.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- Tensoring on the right with `C(Y; S)` preserves the short exact sequence
`C(A; R) ⟶ C(X; R) ⟶ C(X, A; R)` of singular chains of the pair `(X, A)`, since the inclusion of
the singular chains of `A` splits in each degree. -/
theorem shortExact_tensorRightShortComplex_singularChainComplexShortComplex :
    (tensorRightShortComplex ((toSSet.obj Y).chainComplex S)
      ((TopPair.ofSubset A).singularChainComplexShortComplex R)).ShortExact :=
  shortExact_tensorRightShortComplex _ _
    ((TopPair.ofSubset A).shortExact_singularChainComplexShortComplex R)

/-- Tensoring on the left with `C(X, A; R)` preserves the short exact sequence
`C(B; S) ⟶ C(Y; S) ⟶ C(Y, B; S)` of singular chains of the pair `(Y, B)`, since the inclusion of
the singular chains of `B` splits in each degree. -/
theorem shortExact_tensorLeftShortComplex_singularChainComplexShortComplex :
    (tensorLeftShortComplex ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplexShortComplex S)).ShortExact :=
  shortExact_tensorLeftShortComplex _
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S)

/-- The projection `C(X; R) ⟶ C(X, A; R)` and the subspace inclusion `C(B; S) ⟶ C(Y; S)`,
tensored in the two variables, commute. -/
lemma singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap :
    ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ
        𝟙 ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S)) ≫
      (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        (SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset B)).hom S :
          (toSSet.obj (TopPair.ofSubset B).snd).chainComplex S ⟶
            (toSSet.obj Y).chainComplex S)) =
      (𝟙 ((toSSet.obj X).chainComplex R) ⊗ₘ
          (SSet.chainComplexMap (toSSet.map (TopPair.ofSubset B).map) S :
            (toSSet.obj (TopPair.ofSubset B).snd).chainComplex S ⟶
              (toSSet.obj Y).chainComplex S)) ≫
        ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) := by
  let : MonoidalCategory (ChainComplex C ℕ) := monoidalCategory C (ComplexShape.down ℕ)
  rw [TopPair.toSSetPair_obj_hom]
  exact (tensor_id_comp_id_tensor _ _).trans (id_tensor_comp_tensor_id _ _).symm

/-- The projection `C(X; R) ⊗ C(Y; S) ⟶ C(X, A; R) ⊗ C(Y, B; S)` is the projection in the first
variable followed by the projection in the second. -/
lemma singularChainComplexπ_tensorHom_singularChainComplexπ_eq :
    (TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ (TopPair.ofSubset B).singularChainComplexπ S =
      ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) ≫
        (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
          (TopPair.ofSubset B).singularChainComplexπ S) :=
  (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _).symm (Category.id_comp _).symm).trans
    (mapBifunctorMap_comp _ _ _ _ _ _)

end TopCat
