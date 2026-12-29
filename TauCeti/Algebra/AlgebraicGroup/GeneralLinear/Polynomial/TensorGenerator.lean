/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Dual
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Resolution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.SymmetricPower
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective

/-!
# An integral tensor generator for `GLₙ`

Let `R` be a commutative ring. We construct one finite projective representation `U` of `GLₙ` over
`R` which generates the finite projective representations of `GLₙ` over every `R`-algebra `A`, in
the following sense. Every such representation has a left resolution whose terms lie in the thick
tensor hull of `A ⊗ U`, that is, are obtained from the tensor powers of `A ⊗ U` by retracts and by
extensions, kernels and cokernels in exact sequences which split over `A`. Integers need not be
invertible in `R`, and representations need not be completely reducible.

Let `P_d` be the representation on homogeneous polynomials of degree `d` in the matrix entries. By
`TauCeti.GeneralLinear.exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule` there are
resolutions by finite direct sums of duals of the representations `P_d ⊗ det ^ m`. Now
`P_d ⊗ det ^ m` is `Sym^d (Stdⁿ) ⊗ det ^ m` for the standard representation `Std`, and the thick
tensor hull of a suitable `U` contains all of these and is closed under duals. All of this is
compatible with extension of scalars.

## Main results

* `TauCeti.GeneralLinear.exists_forall_tensorThickHull_twistedPolynomialComodule`: one
  representation generates all `P_d ⊗ det ^ m` and their duals.
* `TauCeti.GeneralLinear.exists_forall_exists_isLeftResolution_tensorThickHull`: resolutions of all
  finite projective representations over all `R`-algebras, by one integral representation.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.GeneralLinear

open FGComoduleCat

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

section

attribute [local instance] piStandardComodule Comodule.symmetricAlgebra
  Comodule.symmetricPower

/-- The representation `P_d ⊗ det ^ m` is `Sym^d (Stdⁿ) ⊗ det ^ m`. -/
private theorem nonempty_twistedPolynomialComodule_iso (d : ℕ) (m : ℤ) :
    Nonempty (of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d) ⊗
      (determinantGroupLike R n ^ m).line ≅ twistedPolynomialComodule R n d m) := by
  let S := Comodule.symmetricPowerSubcomodule R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d
  let L : twistedPolynomialComodule R n d 0 ≃ₗ[R]
      SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d :=
    polynomialEquivSymmetricPower R n d ≪≫ₗ
      .ofEq _ _ (Comodule.symmetricPowerSubcomodule_toSubmodule d)
  have hL := Comodule.Hom.map_coact_of_comp_eq
    (S.subtype.comp (twistedPolynomialComoduleZeroIso R n d).hom)
    (Comodule.Hom.symmetricPowerSubtype R (coordinateHopfAlgebra R n) (Fin n → Fin n → R) d)
    (g := L.toLinearMap)
    (by
      rw [Comodule.Hom.symmetricPowerSubtype_toLinearMap]
      exact DirectSum.subtype_rTensor_injective _ _ d)
    (LinearMap.ext fun p ↦ calc
      _ = ((L p : _) : SymmetricAlgebra R (Fin n → Fin n → R)) :=
        Comodule.Hom.symmetricPowerSubtype_apply d (L p)
      _ = MatrixMonoid.polynomialEquivSymmetricAlgebra R (Fin n) _ :=
        coe_polynomialEquivSymmetricPower_apply R n d p
      _ = ((twistedPolynomialComoduleZeroIso R n d).hom p : S) :=
        (coe_twistedPolynomialComoduleZeroIso_hom_apply R n d p).symm
      _ = _ := (S.subtype_apply _).symm)
  exact ⟨whiskerRightIso (isoOfLinearEquiv (M := twistedPolynomialComodule R n d 0)
    (N := of (SymmetricAlgebra.homogeneousSubmodule R (Fin n → Fin n → R) d)) L hL).symm _ ≪≫
      twistedPolynomialComoduleTensorIso R n d 0 m ≪≫ eqToIso (by rw [zero_add])⟩

/-- **One representation of `GLₙ` generates all `P_d ⊗ det ^ m` and their duals.** There is a finite
projective representation `U` of `GLₙ` over `R` whose thick tensor hull is closed under duals and
contains, for all `d : ℕ` and `m : ℤ`, the representation on homogeneous polynomials of degree `d`
in the matrix entries, twisted by `det ^ m`. -/
theorem exists_forall_tensorThickHull_twistedPolynomialComodule :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      tensorThickHull U ≤ (tensorThickHull U).inverseImageDual ∧
        ∀ d m, tensorThickHull U (twistedPolynomialComodule R n d m) := by
  obtain ⟨U, hU, hUd, h⟩ := exists_forall_tensorThickHull_symmetricPower_line R
    (coordinateHopfAlgebra R n) (Fin n → Fin n → R) (Subgroup.zpowers (determinantGroupLike R n))
  exact ⟨U, hU, hUd, fun d m ↦ have ⟨e⟩ := nonempty_twistedPolynomialComodule_iso R n d m
    (tensorThickHull U).prop_of_iso e (h d _ (zpow_mem (Subgroup.mem_zpowers _) m))⟩

end

/-- **An integral tensor generator for `GLₙ`.** There is a finite projective representation `U` of
`GLₙ` over `R` such that for every `R`-algebra `A` in the universe of `R`, every finite projective
representation of `GLₙ` over `A` has a left resolution, in general infinite, whose terms lie in the
thick tensor hull of the representation `A ⊗ U`. -/
theorem exists_forall_exists_isLeftResolution_tensorThickHull :
    ∃ U : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n), isProjective R _ U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A]
        (V : FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)), isProjective A _ V →
          ∃ (K : ChainComplex (FGComoduleCat.{u, u, u} A (coordinateHopfAlgebra A n)) ℕ)
            (ε : K.X 0 ⟶ V), IsLeftResolution ε ∧
              ∀ j, tensorThickHull ((extendScalars R A n).obj U) (K.X j) := by
  obtain ⟨U, hU, hUd, hUP⟩ := exists_forall_tensorThickHull_twistedPolynomialComodule R n
  refine ⟨U, hU, fun A _ _ V hV ↦ ?_⟩
  let F := extendScalars R A n
  have hF {X Y Z : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)} {f : X ⟶ Y} {g : Y ⟶ Z}
      (h : IsLinearlySplitExact f g) : IsLinearlySplitExact (F.map f) (F.map g) :=
    (h.baseChange A).corestrict _
  obtain ⟨N, k, K, ε, hε, hK⟩ :=
    exists_isLeftResolution_biproduct_dual_twistedPolynomialComodule A n V hV
  refine ⟨K, ε, hε, fun j ↦ ?_⟩
  obtain ⟨ι, _, d, ⟨e⟩⟩ := hK j
  -- The term `K.X j` is a finite sum of duals of representations in the hull.
  refine (tensorThickHull (F.obj U)).prop_of_iso e.symm <|
    (tensorThickHull (F.obj U)).prop_of_isLimit_fan (biproduct.isLimit _) fun x ↦ ?_
  exact (ObjectProperty.inverseImageDual_iff _).mp <|
    tensorThickHull_map_le_inverseImageDual F hF hUd _ <|
      (tensorThickHull (F.obj U)).prop_of_iso (twistedPolynomialComoduleBaseChangeIso R A n (d x) _)
        (tensorThickHull_map F hF (hUP _ _))

end TauCeti.GeneralLinear
