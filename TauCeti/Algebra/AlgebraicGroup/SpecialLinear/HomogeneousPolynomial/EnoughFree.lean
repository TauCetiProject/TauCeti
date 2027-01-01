/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.HomogeneousPolynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProductResolution
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.HomogeneousPolynomial.TensorGenerator
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PolynomialPresentation
import TauCeti.Algebra.CharP.Interval
import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Resolutions by exterior products for products of special linear groups

Let `R` be a commutative ring and let `P_d` be the representation of `SLₙ` on homogeneous
polynomials of degree `d` in the matrix entries. We show that the finite sums of the duals `P_dᵛ`
contain enough free comodules (`CategoryTheory.ObjectProperty.ContainsEnoughFreeComodules`). This
property passes to finite products of groups and to extensions of scalars. So for every `R`-algebra
`A` in the universe of `R`, the representations of a finite product of groups `SL_{n i}` over `A` on
finite projective modules have left resolutions by extensions of scalars of finite sums of exterior
products of representations of the factors over `R`. The factors of the exterior products are taken
from the thick tensor hull of one finite projective representation `U n` of each `SLₙ` over `R`. No
integer has to be invertible in `R`, and representations need not be completely reducible.

The resolutions for one group in
`TauCeti.SpecialLinear.exists_isLeftResolution_biproduct_dual_homogeneousComodule` do not suffice
for this, because a representation of a product is not an exterior product. One needs that the
restrictions to `SLₙ` of the polynomials which are sums of homogeneous polynomials with degrees in a
window `N - n < d ≤ N` form a direct summand of the coordinate ring of `SLₙ` as an `R`-module. These
restrictions form a finite free coalgebra, because a sum of homogeneous polynomials with degrees in
the window which vanishes on `SLₙ` is zero. The coordinate ring `R[X] / (det X - 1)` is a free
`R`-module (`TauCeti.SpecialLinear.free_coordinateHopfAlgebra`), so being a direct summand can be
checked over the residue fields of `R`. There it is the injectivity of the same map for `SLₙ` over
the residue field.

## Main results

* `TauCeti.SpecialLinear.exists_leftInverse_coalgHomDesc_homogeneousCoalgHom`: the restrictions of
  the homogeneous polynomials with degrees pairwise distinct modulo `n`, for instance with degrees
  in a window of length `n`, form a direct summand of the coordinate ring.
* `TauCeti.SpecialLinear.containsEnoughFreeComodules_of_dual_homogeneousComodule`: the finite sums
  of the representations `P_dᵛ` contain enough free comodules.
* `TauCeti.SpecialLinear.exists_containsEnoughFreeComodules_tensorThickHull`: so does the thick
  tensor hull of one finite projective representation.
* `TauCeti.SpecialLinear.exists_forall_exists_isLeftResolution_sumsOfExternalTensors`: resolutions
  by exterior products for finite products of special linear groups, in particular for the powers of
  one group `SLₙ`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), Section IX.2 and the proof of
  Proposition IX.5.1.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory Limits CommHopfAlgCat TauCeti.FGComoduleCat
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

variable {n} in
/-- For degrees `d i` which are pairwise distinct modulo `n`, the joint restriction to `SLₙ` of the
homogeneous polynomials of degrees `d i` is the inclusion of a direct summand of the coordinate ring
of `SLₙ` as a module, over every commutative ring. -/
theorem exists_leftInverse_coalgHomDesc_homogeneousCoalgHom {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → ℕ} (hd : Function.Injective fun i ↦ (d i : ZMod n)) :
    ∃ r : coordinateHopfAlgebra R n →ₗ[R]
        ∀ i, (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) (d i)).toSubmodule,
      Function.LeftInverse r (Pi.coalgHomDesc fun i ↦ homogeneousCoalgHom R n (d i)) := by
  obtain ⟨r, hr⟩ := (LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField
    (Pi.coalgHomDesc fun i ↦ homogeneousCoalgHom R n (d i)).toLinearMap).mpr
      fun I _ ↦ lTensor_coalgHomDesc_homogeneousCoalgHom_injective R I.ResidueField hd
  exact ⟨r, LinearMap.congr_fun hr⟩

variable {R n}

/-- **Enough free comodules for `SLₙ`.** A class of representations of `SLₙ` which is closed under
finite sums contains enough free comodules, if it contains the representations `P_dᵛ` for all
natural numbers `d`, where `P_d` is the representation on homogeneous polynomials of degree `d` in
the matrix entries. -/
theorem containsEnoughFreeComodules_of_dual_homogeneousComodule
    {𝒲 : ObjectProperty (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n))}
    [𝒲.IsClosedUnderFiniteProducts] (h : ∀ d : ℕ, 𝒲 (dual R _ (homogeneousComodule R n d))) :
    𝒲.ContainsEnoughFreeComodules := by
  have := 𝒲.isClosedUnderIsomorphisms_of_isClosedUnderLimitsOfShape (Discrete PUnit.{1})
  refine .of_dualCorestrict (Function.Involutive.bijective HopfAlgebra.antipode_antipode)
    fun P hP ↦ ?_
  obtain ⟨N, hN⟩ := exists_le_range_coalgHomDesc_homogeneousCoalgHom R n hP
  obtain ⟨r, hr⟩ := exists_leftInverse_coalgHomDesc_homogeneousCoalgHom R
    (CharP.natCast_window_injective (ZMod n) n N)
  refine ⟨_, _, _, _, inferInstance, inferInstance, _, r, hr, hN, 𝒲.prop_of_iso
    (dualCorestrictPiIso _).symm <| 𝒲.prop_of_isLimit_fan (biproduct.isLimit _) fun d ↦ ?_⟩
  -- By definition, `FGComoduleCat.corestrict` keeps the module and changes the coaction to
  -- `Comodule.Corestrict`. So `(homogeneousCoalgHom R n d).dualCorestrict` is the dual of
  -- `homogeneousComodule R n d`.
  exact h d

variable (R n)

/-- There is a finite projective representation `U` of `SLₙ` over `R` whose thick tensor hull
contains enough free comodules. -/
theorem exists_containsEnoughFreeComodules_tensorThickHull :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      (tensorThickHull U).ContainsEnoughFreeComodules := by
  obtain ⟨U, hU, hUd, h⟩ := exists_forall_tensorThickHull_homogeneousComodule R n
  exact ⟨U, hU, containsEnoughFreeComodules_of_dual_homogeneousComodule fun d ↦
    (ObjectProperty.inverseImageDual_iff _).mp (hUd _ (h d))⟩

/-- **Resolutions by exterior products for products of special linear groups.** For every `n` there
is a representation `U n` of `SLₙ` over `R` on a finite projective module with the following
property. Let `I` be a finite set and let `n i` be a natural number for each `i` in `I`. For every
`R`-algebra `A` in the universe of `R`, every representation `V` over `A` of the product `G` of the
groups `SL_{n i}` on a finite projective module has a left resolution `K` by representations on
finite projective modules, such that:

* Each `K.X j` is `A ⊗[R] X` for a finite sum `X` of exterior products `⊠ i, M i` over `R`, where
  `M i` is a representation of `SL_{n i}` on a finite projective module in the thick tensor hull of
  `U (n i)`.
* So each `K.X j` lies in the thick tensor hull of `A ⊗[R] W`, where `W` is the direct sum over `i`
  of the inflations of the `U (n i)` along the projections of `G`.
* For every homomorphism from a diagonalizable group to `G` over `A`, for instance the inclusion of
  the product of the diagonal tori, only finitely many weights occur in the resolution.

For a constant family `n` this is the case of the power `SLₙ^I`. -/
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

end TauCeti.SpecialLinear
