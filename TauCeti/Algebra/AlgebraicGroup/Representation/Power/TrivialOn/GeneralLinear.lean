/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.TrivialOn.Resolution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Resolution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.TensorGenerator

/-!
# Trivial actions on all representations of `GLₙ` from one representation

Let `R` be a commutative ring. There is one finite projective representation `U` of `GLₙ` over `R`
which controls the triviality of actions on the values of representations of `GLₙ`, over all
noetherian `𝔟`-adic `R`-algebras `B` with `𝔟` in the Jacobson radical. Let `T` be a coherent action
of the representations of the powers of `GLₙ` over `B` on a triangulated category `C` with a
t-structure, and let `P` be the image of a group whose pro-order is invertible in `B`. Suppose that
`V ↦ T_V(A)` is equivariantly exact, that the group acts FG-continuously on its values, that is, by
FG-continuous maps to the `B`-modules of endomorphisms (`TauCeti.FGContinuous`), and that these
values are uniformly bounded above for the `V` with weights in a finite set. If `P` acts trivially
on `T_{B ⊗ U}(A)`, then `P` acts trivially on `T_V(A)` for each finite projective representation `V`
of `GLₙ` over `B` such that `T_V(A)` has no nonzero morphisms to sufficiently negative objects.

The representation `U` is the integral tensor generator of
`TauCeti.GeneralLinear.exists_forall_exists_isLeftResolution_tensorThickHull`. The resolutions by
representations in the thick tensor hull of `B ⊗ U` have bounded weights, and so an upper bound on
the values of `T` is only needed for sets of representations with weights in a finite set. The
conditions are made for the Hecke operators `T_V` and a compact object `A`.

## Main results

* `TauCeti.GeneralLinear.exists_forall_isTrivialOn_repFactorProjective`: the reduction of the
  triviality to one integral representation.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition IX.5.1 and its proof](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits CommHopfAlgCat TauCeti.FGComoduleCat

universe u v w x y z

attribute [local instance] endofunctorMonoidalCategory

namespace TauCeti.GeneralLinear

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **One integral representation of `GLₙ` controls all representations.** There is a finite
projective representation `U` of `GLₙ` over `R` with the following property. Let `B` be an
`R`-algebra which is a noetherian `𝔟`-adic ring with `𝔟` in the Jacobson radical, let `K` be a group
whose pro-order is invertible in `B`, with a homomorphism `φ : K →* Γ`, and let `P` be its image.
Let `C` be a triangulated `B`-linear category with a t-structure, let `T` be a coherent action of
the representations of the powers of `GLₙ` over `B` on `C`, and let `A` be an object of `C`, such
that

* `V ↦ T_V(A)` is equivariantly exact on the representations with one leg,
* `K` acts FG-continuously on `T_V(A)` for all representations `V` with one leg,
* for every finite set `S` of weights along `π`, for example for the diagonal torus, the objects
  `T_V(A)` for the representations `V` with weights in `S` are uniformly bounded above.

Suppose that `P` acts trivially on `T_{B ⊗ U}(A)`. Let `V` be a finite projective representation of
`GLₙ` over `B` such that there are no nonzero morphisms from `T_V(A)` to sufficiently negative
objects. Then `P` acts trivially on `T_V(A)`, and `P^I` acts trivially on the value at the
representation `V` of each factor of `GLₙ^I`. -/
theorem exists_forall_isTrivialOn_repFactorProjective :
    ∃ U : (FGComoduleCat.isProjective.{u, u, u} R (coordinateHopfAlgebra R n)).FullSubcategory,
      ∀ (B : Type u) [CommRing B] [Algebra R B] [TopologicalSpace B] [IsNoetherianRing B]
        {𝔟 : Ideal B} (_ : IsAdic 𝔟) (_ : 𝔟 ≤ Ring.jacobson B)
        {K : Type y} [Group K] [TopologicalSpace K] (_ : HasUnitProOrder B K)
        {Γ : Type v} [Monoid Γ] {φ : K →* Γ}
        {C : Type w} [Category.{x} C] [Preadditive C] [Linear B C] [HasZeroObject C] [HasShift C ℤ]
        [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)
        {T : PowerRepAction B (coordinateHopfAlgebra B n) Γ (C ⥤ C)} {A : C}
        (_ : (T.actionAt Unit A).IsEquivariantlyExact)
        (_ : ∀ V : PowerRep B (coordinateHopfAlgebra B n) Unit,
          FGContinuous B fun x ↦ ((T.actionAt Unit A).obj V).ρ (Pi.mulSingle () (φ x)))
        {G : Type z} (π : coordinateHopfAlgebra B n →ₗc[B] MonoidAlgebra B G)
        (_ : ∀ S : Finset G, ∃ a : ℤ,
          ∀ V : (FGComoduleCat.isProjective.{u, u, u} B
            (coordinateHopfAlgebra B n)).FullSubcategory,
            (∀ g ∉ S, DiagonalizableGroup.weightSpace V.obj π g = ⊥) →
              t.IsLE ((T.actionAt Unit A).obj ((repFactorProjective B _ ()).obj V)).V a)
        (_ : T.isTrivialOn (MonoidHom.mrange φ) Unit A ((repFactorProjective B _ ()).obj
          ⟨(extendScalars R B n).obj U.obj, isProjective_extendScalars_obj R B n U.property⟩))
        (V : (FGComoduleCat.isProjective.{u, u, u} B (coordinateHopfAlgebra B n)).FullSubcategory)
        (_ : ∃ b : ℤ, ∀ Y, t.IsLE Y b →
          ∀ f : ((T.actionAt Unit A).obj ((repFactorProjective B _ ()).obj V)).V ⟶ Y, f = 0)
        {I : Type} [Finite I] (i : I),
        T.isTrivialOn (MonoidHom.mrange φ) I A ((repFactorProjective B _ i).obj V) := by
  classical
  obtain ⟨U, hU, h⟩ := exists_forall_exists_isLeftResolution_tensorThickHull R n
  refine ⟨⟨U, hU⟩, ?_⟩
  intro B _ _ _ _ 𝔟 h𝔟 h𝔟j K _ _ hK Γ _ φ C _ _ _ _ _ _ _ t T A hT hφ G π ha hTU V ⟨b, hb⟩ I _ i
  obtain ⟨N, k, X, ε, hε, hX, hXd⟩ := h B V.obj V.property
  obtain ⟨S, hS⟩ :=
    exists_finset_forall_weightSpace_eq_bot_of_dual_twistedPolynomialComodule B n π N k
  obtain ⟨a, ha⟩ := ha S
  refine PowerRepAction.isTrivialOn_mrange_repFactorProjective_of_isLeftResolution h𝔟 h𝔟j hK hT hφ
    hTU hε hX t a b (fun j Z _ f _ hf _ ↦ ha Z fun g hg ↦ ?_) hb i
  rw [DiagonalizableGroup.weightSpace_eq_comap_of_injective π f.hom hf, hS X hXd j g hg,
    Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr hf

end TauCeti.GeneralLinear
