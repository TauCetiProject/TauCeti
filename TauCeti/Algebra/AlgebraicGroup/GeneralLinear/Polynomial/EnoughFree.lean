/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProductResolution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.TensorGenerator
import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Resolutions by exterior products for products of general linear groups

Let `R` be a commutative ring and let `P_d` be the representation of `GLₙ` on homogeneous
polynomials of degree `d` in the matrix entries. We show that the finite sums of the duals
`(P_d ⊗ det ^ (-k))ᵛ` contain enough free comodules
(`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`). This property passes to finite
products of groups and to extensions of scalars. So for every `R`-algebra `A` in the universe of
`R`, the representations of a finite product of groups `GL_{n i}` over `A` on finite projective
modules have left resolutions by extensions of scalars of finite sums of exterior products of
representations of the factors over `R`. The factors of the exterior products are taken from the
thick tensor hull of one finite projective representation `U n` of each `GLₙ` over `R`. No integer
has to be invertible in `R`, and representations need not be completely reducible.

The resolutions for one group in
`TauCeti.GeneralLinear.exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule` do not
suffice for this, because a representation of a product is not an exterior product. One needs that
the finite free coalgebra of all functions `p · det ^ (-k)`, with `p` a polynomial of degree at most
`N`, is a direct summand of the coordinate ring of `GLₙ` as an `R`-module. The coordinate ring is a
free `R`-module, so this can be checked over the residue fields of `R`. There it is the injectivity
of the same map for `GLₙ` over the residue field.

## Main results

* `TauCeti.GeneralLinear.exists_leftInverse_coalgHomDesc_twistedPolynomialCoalgHom`: the functions
  `p · det ^ m` with `p` of degree at most `N` form a direct summand of the coordinate ring.
* `TauCeti.GeneralLinear.containsEnoughFreeComodules_of_dual_twistedPolynomialComodule`: the finite
  sums of the representations `(P_d ⊗ det ^ (-k))ᵛ` contain enough free comodules.
* `TauCeti.GeneralLinear.exists_containsEnoughFreeComodules_tensorThickHull`: so does the thick
  tensor hull of one finite projective representation.
* `TauCeti.GeneralLinear.exists_forall_exists_isLeftResolution_sumsOfExternalTensors`: resolutions
  by exterior products for finite products of general linear groups, in particular for the powers of
  one group `GLₙ`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory Limits CommHopfAlgCat TauCeti.FGComoduleCat
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- For a fixed power of the determinant, the homogeneous polynomials of degrees at most `N`, times
`det ^ m`, form a direct summand of the coordinate ring of `GLₙ` as a module, over every commutative
ring. -/
theorem exists_leftInverse_coalgHomDesc_twistedPolynomialCoalgHom (N : ℕ) (m : ℤ) :
    ∃ r : coordinateHopfAlgebra R n →ₗ[R]
        ∀ d : Fin (N + 1), (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) (d : ℕ)).toSubmodule,
      Function.LeftInverse r
        (Pi.coalgHomDesc fun d : Fin (N + 1) ↦ twistedPolynomialCoalgHom R n d m) := by
  obtain ⟨r, hr⟩ := (LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField
    (Pi.coalgHomDesc fun d : Fin (N + 1) ↦ twistedPolynomialCoalgHom R n d m).toLinearMap).mpr
      fun I _ ↦ lTensor_coalgHomDesc_twistedPolynomialCoalgHom_injective R I.ResidueField n N m
  exact ⟨r, LinearMap.congr_fun hr⟩

variable {R n}

/-- **Enough free comodules for `GLₙ`.** A class of representations of `GLₙ` which is closed under
finite sums contains enough free comodules, if it contains the representations
`(P_d ⊗ det ^ (-k))ᵛ` for all natural numbers `d` and `k`, where `P_d` is the representation on
homogeneous polynomials of degree `d` in the matrix entries. -/
theorem containsEnoughFreeComodules_of_dual_twistedPolynomialComodule
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n))}
    [𝒲.IsClosedUnderFiniteProducts]
    (h : ∀ d k : ℕ, 𝒲 (dual R _ (twistedPolynomialComodule R n d (-k)))) :
    𝒲.ContainsEnoughFreeComodules := by
  have := 𝒲.isClosedUnderIsomorphisms_of_isClosedUnderLimitsOfShape (Discrete PUnit.{1})
  refine .of_dualCorestrict (Function.Involutive.bijective HopfAlgebra.antipode_antipode)
    fun P hP ↦ ?_
  obtain ⟨N, k, hN⟩ := exists_le_range_coalgHomDesc_twistedPolynomialCoalgHom R n hP
  obtain ⟨r, hr⟩ := exists_leftInverse_coalgHomDesc_twistedPolynomialCoalgHom R n N (-k)
  refine ⟨_, _, _, _, inferInstance, inferInstance, _, r, hr, hN, 𝒲.prop_of_iso
    (dualCorestrictPiIso _).symm <| 𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun d ↦ ?_⟩
  -- By definition, `FGComoduleCat.corestrict` keeps the module and changes the coaction to
  -- `Comodule.Corestrict`. So `(twistedPolynomialCoalgHom R n d (-k)).dualCorestrict` is the dual
  -- of `twistedPolynomialComodule R n d (-k)`.
  exact h d k

variable (R n)

/-- There is a finite projective representation `U` of `GLₙ` over `R` whose thick tensor hull
contains enough free comodules. -/
theorem exists_containsEnoughFreeComodules_tensorThickHull :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      (tensorThickHull U).ContainsEnoughFreeComodules := by
  obtain ⟨U, hU, hUd, h⟩ := exists_forall_tensorThickHull_twistedPolynomialComodule R n
  exact ⟨U, hU, containsEnoughFreeComodules_of_dual_twistedPolynomialComodule fun d k ↦
    (ObjectProperty.inverseImageDual_iff _).mp (hUd _ (h d _))⟩

/-- **Resolutions by exterior products for products of general linear groups.** For every `n` there
is a representation `U n` of `GLₙ` over `R` on a finite projective module with the following
property. Let `I` be a finite set and let `n i` be a natural number for each `i` in `I`. For every
`R`-algebra `A` in the universe of `R`, every representation `V` over `A` of the product `G` of the
groups `GL_{n i}` on a finite projective module has a left resolution `K` by representations on
finite projective modules, such that:

* Each `K.X j` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  `M i` is a representation of `GL_{n i}` on a finite projective module in the thick tensor hull of
  `U (n i)`.
* So each `K.X j` lies in the thick tensor hull of `A ⊗[R] W`, where `W` is the direct sum over `i`
  of the inflations of the `U (n i)` along the projections of `G`.
* For every homomorphism from a diagonalizable group to `G` over `A`, for instance the inclusion of
  the product of the diagonal tori, only finitely many weights occur in the resolution.

For a constant family `n` this is the case of the power `GLₙ^I`. -/
theorem exists_forall_exists_isLeftResolution_sumsOfExternalTensors :
    ∃ U : ∀ n, FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n),
      (∀ n, isProjective R _ (U n)) ∧
        ∀ {I : Type*} [Finite I] (n : I → ℕ) (A : Type u) [CommRing A] [Algebra R A],
          letI H (i : I) : CommHopfAlgCat R := coordinateHopfAlgebra R (n i)
          letI L := iteratedTensorProduct R H
          ∀ V : FGComoduleCat.{u, u, u} A (A ⊗[R] L), isProjective A _ V →
            ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (A ⊗[R] L)) ℕ) (ε : K.X 0 ⟶ V),
              FGComoduleCat.IsLeftResolution ε ∧
                (∀ j, isProjective A _ (K.X j) ∧
                  (sumsOfExternalTensors fun i ↦ tensorThickHull (U (n i)) ⊓
                    isProjective R (H i)).map (FGComoduleCat.baseChange.{u, u, u, u} R L A)
                      (K.X j) ∧
                  tensorThickHull ((FGComoduleCat.baseChange.{u, u, u, u} R L A).obj
                    (⨁ fun i ↦ (corestrict (includeFactor R H i).hom.toCoalgHom).obj (U (n i))))
                      (K.X j)) ∧
                ∀ {X : Type*} (f : A ⊗[R] L →ₗc[A] MonoidAlgebra A X),
                  ∃ S : Finset X, ∀ j, ∀ x ∉ S,
                    DiagonalizableGroup.weightSpace (K.X j) f x = ⊥ := by
  choose U hU hU' using exists_containsEnoughFreeComodules_tensorThickHull R
  exact ⟨U, hU, fun n A _ _ V hV ↦
    exists_isLeftResolution_sumsOfExternalTensors_tensorThickHull (fun i ↦ hU' (n i)) A V hV⟩

end TauCeti.GeneralLinear
