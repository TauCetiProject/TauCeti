/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.RingTheory.Localization.FiniteFree

/-!
# Localizations of polynomial rings and quadratic algebras

Let `R` be a commutative semiring, `a b : R`, and `F` a localization of `R[X_σ]` at a submonoid `M`.
Write `R[ω]` for `QuadraticAlgebra R a b`, where `ω ^ 2 = a + b ω`, and `F[ω]` for the quadratic
algebra over `F` with the images of `a` and `b` as parameters. Then `F[ω]` is the localization of
`R[ω][X_σ]` at the image of `M`. If `R` is a ring and `F` is the total ring of fractions of
`R[X_σ]`, then `F[ω]` is the total ring of fractions of `R[ω][X_σ]`.

## Main results

Both hold for every `R[ω][X_σ]`-algebra structure on `F[ω]` that is compatible with those over
`R[ω]` and over `R[X_σ]`.

* `Submonoid.isLocalization_mvPolynomial_quadraticAlgebra`: if `F` is the localization of `R[X_σ]`
  at `M`, then `F[ω]` is the localization of `R[ω][X_σ]` at the image of `M`.
* `TauCeti.QuadraticAlgebra.isFractionRing_mvPolynomial`: if `R` is a ring and `F` is the total ring
  of fractions of `R[X_σ]`, then `F[ω]` is the total ring of fractions of `R[ω][X_σ]`.

## Implementation notes

`MvPolynomial.algebraMvPolynomial`, which makes `R[ω][X_σ]` an algebra over `R[X_σ]`, and
`QuadraticAlgebra.algebra`, which makes `F[ω]` an algebra over `R[ω]`, are not global instances. The
statements use them as local instances.
-/

public section

namespace TauCeti.QuadraticAlgebra

attribute [local instance] MvPolynomial.algebraMvPolynomial QuadraticAlgebra.algebra

/-- Let `F` be the localization of `R[X_σ]` at a submonoid `M`, where `R` is a commutative semiring,
and let `a b : R`. Then `F[ω]`, with `ω ^ 2 = a + b ω`, is the localization of `R[ω][X_σ]` at the
image of `M`, for every `R[ω][X_σ]`-algebra structure on `F[ω]` that is compatible with those over
`R[ω]` and over `R[X_σ]`. -/
theorem _root_.Submonoid.isLocalization_mvPolynomial_quadraticAlgebra {σ R F : Type*}
    [CommSemiring R] [CommSemiring F] [Algebra R F] [Algebra (MvPolynomial σ R) F]
    (M : Submonoid (MvPolynomial σ R)) [IsLocalization M F] (a b : R)
    [Algebra (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))]
    [IsScalarTower (QuadraticAlgebra R a b) (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))]
    [IsScalarTower (MvPolynomial σ R) (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))] :
    IsLocalization (Algebra.algebraMapSubmonoid (MvPolynomial σ (QuadraticAlgebra R a b)) M)
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b)) := by
  let Rω := QuadraticAlgebra R a b
  let Fω := QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b)
  have : IsScalarTower R (MvPolynomial σ Rω) Fω := .to₁₃₄ _ Rω _ _
  -- `F` embeds in `F[ω]`, so the tower from `R` through `R[X_σ]` to `F[ω]` descends to `F`.
  have : FaithfulSMul F Fω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr QuadraticAlgebra.algebraMap_injective
  have : IsScalarTower R (MvPolynomial σ R) Fω := .to₁₂₄ _ _ (MvPolynomial σ Rω) _
  have : IsScalarTower R (MvPolynomial σ R) F := .to₁₂₃ _ _ _ Fω
  have hpush : Algebra.IsPushout (MvPolynomial σ R) F (MvPolynomial σ Rω) Fω :=
    (Algebra.IsPushout.comp_iff R (MvPolynomial σ R) Rω (MvPolynomial σ Rω)).mp inferInstance
  exact (Algebra.isLocalization_iff_isPushout M F).mpr hpush.symm

/-- Let `F` be the total ring of fractions of `R[X_σ]`, where `R` is a commutative ring, and let
`a b : R`. Then `F[ω]`, with `ω ^ 2 = a + b ω`, is the total ring of fractions of `R[ω][X_σ]`, for
every `R[ω][X_σ]`-algebra structure on `F[ω]` that is compatible with those over `R[ω]` and over
`R[X_σ]`. -/
theorem isFractionRing_mvPolynomial {σ R F : Type*} [CommRing R]
    [CommRing F] [Algebra R F] [Algebra (MvPolynomial σ R) F] [IsFractionRing (MvPolynomial σ R) F]
    (a b : R)
    [Algebra (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))]
    [IsScalarTower (QuadraticAlgebra R a b) (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))]
    [IsScalarTower (MvPolynomial σ R) (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b))] :
    IsFractionRing (MvPolynomial σ (QuadraticAlgebra R a b))
      (QuadraticAlgebra F (algebraMap R F a) (algebraMap R F b)) := by
  let Rω := QuadraticAlgebra R a b
  have := (nonZeroDivisors (MvPolynomial σ R)).isLocalization_mvPolynomial_quadraticAlgebra
    (F := F) a b
  -- `R[ω][X_σ]` is finite free over `R[X_σ]`, so this is its total ring of fractions.
  have hbase := Algebra.IsPushout.out (R := R) (S := MvPolynomial σ R) (R' := Rω)
    (S' := MvPolynomial σ Rω)
  have : Module.Free (MvPolynomial σ R) (MvPolynomial σ Rω) := IsBaseChange.free hbase
  have : Module.Finite (MvPolynomial σ R) (MvPolynomial σ Rω) := IsBaseChange.finite hbase
  exact .of_isLocalization_algebraMapSubmonoid (MvPolynomial σ R) _

end TauCeti.QuadraticAlgebra
