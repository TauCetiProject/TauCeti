/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.WreathProduct
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.EnoughFree

/-!
# Resolutions of representations of powers of `GLₙ^κ ⋊ Γ`

Let a finite group `Γ` act on a finite set `κ`, and so on `GLₙ^κ` by permutations of the factors,
over a commutative ring `R`. Let `L = GLₙ^κ ⋊ Γ`. For example, let `F'/F` be a finite separable
extension of fields, let `κ` be the set of embeddings of `F'` over `F` in a splitting field `K`, and
let `Γ` be the Galois group of `K/F`. Then `L` is the L-group of the Weil restriction of `GLₙ` from
`F'` to `F`.

Let `I` be a finite set and `A` an `R`-algebra in the universe of `R`. We construct left resolutions
of the representations of the power `L^I` on finite projective `A`-modules by finite sums of
exterior products of representations of `L`, in which only finitely many weights occur. The order of
`Γ` is not assumed to be invertible in `R`.

## Main results

* `TauCeti.GeneralLinear.exists_forall_exists_isLeftResolution_sumsOfExternalTensors_permutedPower`:
  the resolutions.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty MonoidalCategory Limits TauCeti.FGComoduleCat
  CommHopfAlgCat TauCeti.ConstantGroup
open scoped TensorProduct

universe u

namespace TauCeti.GeneralLinear

/-- **Resolutions by exterior products for `(GLₙ^κ ⋊ Γ)^I`.** Let the finite group `Γ` act on the
finite set `κ`, and so on `GLₙ^κ` by permutations of the factors. There is a representation `U` of
`GLₙ^κ ⋊ Γ` over `R` on a finite projective module with the following property. Let `I` be a finite
set and `A` an `R`-algebra in the universe of `R`. Every representation `V` of `(GLₙ^κ ⋊ Γ)^I` over
`A` on a finite projective module has a left resolution `K` by representations on finite projective
modules, such that:

* Each `K.X j` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  the `M i` are representations of `GLₙ^κ ⋊ Γ` on finite projective modules in the thick tensor hull
  of `U`.
* So each `K.X j` lies in the thick tensor hull of `A ⊗[R] W`, where `W` is the direct sum over `i`
  of the inflations of `U` along the `i`-th projection.
* For every homomorphism from a diagonalizable group to `(GLₙ^κ ⋊ Γ)^I` over `A`, for instance the
  inclusion of a product of diagonal tori, only finitely many weights occur in the resolution. -/
theorem exists_forall_exists_isLeftResolution_sumsOfExternalTensors_permutedPower (R : Type u)
    [CommRing R] (n : ℕ) (κ : Type*) [Finite κ] (Γ : Type u) [Group Γ] [Finite Γ] [MulAction Γ κ] :
    letI H : CommHopfAlgCat R := .of R (action
      ((wreathTensorPower R (coordinateHopfAlgebra R n) κ).comp
        (SemidirectProduct.inr.comp (MulAction.toPermHom Γ κ)))).coordinateHopfAlgebra
    ∃ U : FGComoduleCat.{u, u, u} R H, isProjective R H U ∧
      ∀ (I : Type*) [Finite I] (A : Type u) [CommRing A] [Algebra R A],
        letI L := CommHopfAlgCat.tensorPower R H I
        ∀ V : FGComoduleCat.{u, u, u} A (A ⊗[R] L), isProjective A _ V →
          ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
            FGComoduleCat.IsLeftResolution ε ∧
              (∀ j, isProjective A _ (K.X j) ∧
                (sumsOfExternalTensors fun _ : I ↦ tensorThickHull U ⊓ isProjective R H).map
                  (FGComoduleCat.baseChange.{u, u, u, u} R L A) (K.X j) ∧
                tensorThickHull ((FGComoduleCat.baseChange.{u, u, u, u} R L A).obj
                  (⨁ fun i : I ↦ (corestrict
                    (includeFactor R (fun _ ↦ H) i).hom.toCoalgHom).obj U)) (K.X j)) ∧
              ∀ {X : Type*} (f : A ⊗[R] L →ₗc[A] MonoidAlgebra A X),
                ∃ S : Finset X, ∀ j, ∀ x ∉ S, DiagonalizableGroup.weightSpace (K.X j) f x = ⊥ := by
  obtain ⟨U₀, hU₀, h₀⟩ := exists_containsEnoughFreeComodules_tensorThickHull R n
  obtain ⟨U, hU, h⟩ :=
    exists_containsEnoughFreeComodules_tensorThickHull_permutedPower (κ := κ) (Γ := Γ) hU₀ h₀
  exact ⟨U, hU, fun I _ A _ _ V hV ↦ exists_isLeftResolution_sumsOfExternalTensors_tensorThickHull
    (H := fun _ ↦ .of R _) (fun _ ↦ h) A V hV⟩

end TauCeti.GeneralLinear
