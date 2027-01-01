/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.EnoughFree
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Bounded

/-!
# Weights in resolutions by classes with enough free comodules

Let `𝒲` be a class of finite comodules over a coalgebra `C` which contains enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`). A comodule on a finite projective
module has a left resolution by objects of `𝒲` whose matrix coefficients lie in one finitely
generated submodule of `C`. So along every coalgebra map from `C` to a monoid algebra only finitely
many weights occur in the resolution. The same holds after every extension of scalars.

## Main results

* `ObjectProperty.ContainsEnoughFreeComodules.exists_isLeftResolution_weightSpace_eq_bot`:
  resolutions with finitely many weights.
* `ObjectProperty.ContainsEnoughFreeComodules.exists_isLeftResolution_baseChange`: resolutions
  over all `R`-algebras by extensions of scalars of objects of `𝒲`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
-/

public section

open TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

namespace CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules

universe u v x

/-- **Resolutions with finitely many weights.** If `𝒲` contains enough free comodules, then every
comodule `V` on a finite projective module has a left resolution by objects of `𝒲` on finite
projective modules, such that for every coalgebra map from `C` to a monoid algebra only finitely
many weights occur in the resolution. -/
theorem exists_isLeftResolution_weightSpace_eq_bot {R : Type u} [CommRing R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)} (h : 𝒲.ContainsEnoughFreeComodules)
    (V : FGComoduleCat.{u, v, max u v} R C) (hV : FGComoduleCat.isProjective R C V) :
    ∃ (K : ChainComplex (FGComoduleCat.{u, v, max u v} R C) ℕ) (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧ (∀ n, 𝒲 (K.X n) ∧ FGComoduleCat.isProjective R C (K.X n)) ∧
        ∀ {X : Type*} (f : C →ₗc[R] MonoidAlgebra R X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ := by
  obtain ⟨K, ε, hε, hK, E, hE, hKE⟩ := h.exists_isLeftResolution V hV
  refine ⟨K, ε, hε, hK, fun f ↦ ?_⟩
  obtain ⟨S, hS⟩ := DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot f hE
  refine ⟨S, fun n ↦ ?_⟩
  have := (isProjective_iff _).mp (hK n).2
  exact hS _ (hKE n)

/-- **Resolutions over all `R`-algebras.** Suppose that the class `𝒲` of finite comodules over the
`R`-coalgebra `C` contains enough free comodules. Then for every commutative ring `A` which is an
`R`-algebra, every `A ⊗[R] C`-comodule `V` on a finite projective module has a left resolution whose
terms are finite projective modules and extensions of scalars `A ⊗[R] W` of objects `W` of `𝒲`. For
every coalgebra map from `A ⊗[R] C` to a monoid algebra, for instance the restriction of functions
to a diagonalizable group over `A`, only finitely many weights occur in the resolution. -/
theorem exists_isLeftResolution_baseChange {R : Type u} [CommSemiring R] {C : Type v}
    [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {𝒲 : ObjectProperty (FGComoduleCat.{u, v, max u v} R C)}
    (h : 𝒲.ContainsEnoughFreeComodules) (A : Type (max u x)) [CommRing A] [Algebra R A]
    (V : FGComoduleCat.{max u x, max u v x, max u v x} A (A ⊗[R] C))
    (hV : FGComoduleCat.isProjective A _ V) :
    ∃ (K : ChainComplex (FGComoduleCat.{max u x, max u v x, max u v x} A (A ⊗[R] C)) ℕ)
      (ε : K.X 0 ⟶ V),
      IsLeftResolution ε ∧
        (∀ n, 𝒲.map (FGComoduleCat.baseChange.{u, v, max u v, max u x} R C A) (K.X n) ∧
          FGComoduleCat.isProjective A _ (K.X n)) ∧
        ∀ {X : Type*} (f : A ⊗[R] C →ₗc[A] MonoidAlgebra A X),
          ∃ S : Finset X, ∀ n, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X n) f x = ⊥ :=
  (h.baseChange (A := A) fun _ ↦ 𝒲.prop_map_obj _).exists_isLeftResolution_weightSpace_eq_bot
    V hV

end CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules
