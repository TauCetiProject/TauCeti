/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Category.CommAlgCat.PowerSeries
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Polynomials and Laurent polynomials as functors of the coefficients

For a commutative ring `k`, the polynomials `R[X]` and the Laurent polynomials `R[T;T⁻¹]` over a
commutative `k`-algebra `R` are commutative `k`-algebras, functorially in `R`: a `k`-algebra map
`f : R → S` acts on coefficients. They are the coordinate algebras of the affine line `𝔸¹_R` and
the punctured affine line `𝔾ₘ` over `R`, as functors of the coefficient algebra; composing them
with the functor of points of an affine group gives its polynomial loop groups.

The coefficient inclusions

  `R[X] → R[T;T⁻¹]`, `R[X] → R⟦X⟧`, `R[T;T⁻¹] → R⸨X⸩`

are natural in `R`, injective, and form a commutative square with the inclusion
`R⟦X⟧ → R⸨X⸩` of `CommAlgCat.ofPowerSeries`. Evaluation at `0` is a natural retraction
`R[X] → R` of the inclusion of constants `R → R[X]`.

As in `TauCeti.Algebra.Category.CommAlgCat.PowerSeries`, `R⸨X⸩` carries its coefficientwise
`k`-algebra structure `HahnSeries.instAlgebra`.

## Main definitions

* `CommAlgCat.polynomial k`: the functor `R ↦ R[X]` on commutative `k`-algebras.
* `CommAlgCat.laurentPolynomial k`: the functor `R ↦ R[T;T⁻¹]` on commutative `k`-algebras.
* `CommAlgCat.toLaurent k`: the natural inclusion `R[X] → R[T;T⁻¹]`.
* `CommAlgCat.coeToPowerSeries k`: the natural inclusion `R[X] → R⟦X⟧`.
* `CommAlgCat.toLaurentSeries k`: the natural inclusion `R[T;T⁻¹] → R⸨X⸩`.
* `CommAlgCat.polynomialC k`, `CommAlgCat.polynomialEvalZero k`: the inclusion of constants
  `R → R[X]` and evaluation at `0`, `R[X] → R`, natural in `R`.

## Main results

* `CommAlgCat.toLaurent_comp_toLaurentSeries`: the two inclusions `R[X] → R⸨X⸩`, through
  `R[T;T⁻¹]` and through `R⟦X⟧`, agree.
* `CommAlgCat.polynomialC_comp_polynomialEvalZero`: evaluation at `0` retracts the constants.
-/

public section

open CategoryTheory
open scoped Polynomial LaurentPolynomial LaurentSeries

universe u w

namespace CommAlgCat

variable (k : Type u) [CommRing k]

attribute [local instance 1100] HahnSeries.instAlgebra

/-- The polynomial functor `R ↦ R[X]` on commutative `k`-algebras, acting on coefficients. -/
noncomputable abbrev polynomial : CommAlgCat.{w} k ⥤ CommAlgCat.{w} k where
  obj R := of k R[X]
  map f := ofHom (Polynomial.mapAlgHom f.hom)
  map_id R := hom_ext (AlgHom.ext fun p ↦ by simp)
  map_comp f g := hom_ext (AlgHom.ext fun p ↦ by simp)

/-- The polynomial functor sends `R` to `R[X]`. -/
lemma polynomial_obj (R : CommAlgCat.{w} k) : (polynomial k).obj R = of k R[X] :=
  (rfl)

/-- The polynomial functor applies a morphism to every coefficient. -/
lemma polynomial_map_hom {R S : CommAlgCat.{w} k} (f : R ⟶ S) :
    ((polynomial k).map f).hom = Polynomial.mapAlgHom f.hom :=
  (rfl)

/-- The Laurent polynomial functor `R ↦ R[T;T⁻¹]` on commutative `k`-algebras, acting on
coefficients. -/
noncomputable abbrev laurentPolynomial : CommAlgCat.{w} k ⥤ CommAlgCat.{w} k where
  obj R := of k R[T;T⁻¹]
  map f := ofHom (AddMonoidAlgebra.mapAlgHom ℤ f.hom)
  map_id R := hom_ext (AlgHom.ext fun p ↦ by simp)
  map_comp f g := hom_ext (AlgHom.ext fun p ↦ by simp)

/-- The Laurent polynomial functor sends `R` to `R[T;T⁻¹]`. -/
lemma laurentPolynomial_obj (R : CommAlgCat.{w} k) :
    (laurentPolynomial k).obj R = of k R[T;T⁻¹] :=
  (rfl)

/-- The Laurent polynomial functor applies a morphism to every coefficient. -/
lemma laurentPolynomial_map_hom {R S : CommAlgCat.{w} k} (f : R ⟶ S) :
    ((laurentPolynomial k).map f).hom = AddMonoidAlgebra.mapAlgHom ℤ f.hom :=
  (rfl)

/-- The inclusion `R[X] → R[T;T⁻¹]` of polynomials into Laurent polynomials, natural in `R`. -/
noncomputable def toLaurent : polynomial.{u, w} k ⟶ laurentPolynomial k where
  app R := ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars k)
  naturality R S f := hom_ext (AlgHom.ext fun p ↦
    DFunLike.congr_fun (LaurentPolynomial.toLaurent_comp_mapRingHom (f.hom : R →+* S)) p)

/-- The component of `toLaurent` at `R` is `Polynomial.toLaurent`. -/
@[simp]
lemma toLaurent_app_hom (R : CommAlgCat.{w} k) :
    ((toLaurent k).app R).hom = (Polynomial.toLaurentAlg (R := R)).restrictScalars k :=
  (rfl)

/-- Polynomials embed into Laurent polynomials. -/
lemma toLaurent_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((toLaurent k).app R).hom :=
  Polynomial.toLaurent_injective

/-- The inclusion `R[X] → R⟦X⟧` of polynomials into power series, natural in `R`. -/
noncomputable def coeToPowerSeries : polynomial.{u, w} k ⟶ powerSeries k where
  app R := ofHom ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k)
  naturality R S f := hom_ext (AlgHom.ext fun p ↦ by
    simp [Polynomial.coeToPowerSeries.algHom_apply, PowerSeries.mapAlgHom_apply])

/-- The component of `coeToPowerSeries` at `R` is the coercion `R[X] → R⟦X⟧`. -/
@[simp]
lemma coeToPowerSeries_app_hom (R : CommAlgCat.{w} k) :
    ((coeToPowerSeries k).app R).hom = (Polynomial.coeToPowerSeries.algHom R).restrictScalars k :=
  (rfl)

/-- Polynomials embed into power series. -/
lemma coeToPowerSeries_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((coeToPowerSeries k).app R).hom := fun p q h ↦
  Polynomial.coe_injective R (by simpa [Polynomial.coeToPowerSeries.algHom_apply] using h)

/-- The inclusion `R[T;T⁻¹] → R⸨X⸩` of Laurent polynomials into Laurent series, natural in
`R`. -/
noncomputable def toLaurentSeries : laurentPolynomial.{u, w} k ⟶ laurentSeries k where
  app R := ofHom (LaurentPolynomial.toLaurentSeriesAlgHom k)
  naturality R S f := hom_ext (AlgHom.ext fun p ↦ HahnSeries.ext (funext fun n ↦ by
    simp [HahnSeries.coeff_mapAlgHom]))

/-- The component of `toLaurentSeries` at `R` is `LaurentPolynomial.toLaurentSeries`. -/
@[simp]
lemma toLaurentSeries_app_hom (R : CommAlgCat.{w} k) :
    ((toLaurentSeries k).app R).hom = LaurentPolynomial.toLaurentSeriesAlgHom (R := R) k :=
  (rfl)

/-- Laurent polynomials embed into Laurent series. -/
lemma toLaurentSeries_app_injective (R : CommAlgCat.{w} k) :
    Function.Injective ((toLaurentSeries k).app R).hom := by
  rw [toLaurentSeries_app_hom, LaurentPolynomial.coe_toLaurentSeriesAlgHom]
  exact LaurentPolynomial.toLaurentSeries_injective

/-- The two inclusions `R[X] → R⸨X⸩`, through Laurent polynomials and through power series,
agree. -/
@[reassoc]
lemma toLaurent_comp_toLaurentSeries :
    toLaurent.{u, w} k ≫ toLaurentSeries k = coeToPowerSeries k ≫ ofPowerSeries k :=
  NatTrans.ext (funext fun R ↦ hom_ext (by
    simpa only [NatTrans.comp_app, hom_comp, toLaurent_app_hom, toLaurentSeries_app_hom,
      coeToPowerSeries_app_hom, ofPowerSeries_app_hom] using
      LaurentPolynomial.toLaurentSeriesAlgHom_comp_toLaurentAlg k R))

/-- The inclusion `R → R[X]` of constant polynomials, natural in `R`. -/
noncomputable def polynomialC : 𝟭 (CommAlgCat.{w} k) ⟶ polynomial k where
  app R := ofHom (IsScalarTower.toAlgHom k R R[X])
  naturality R S f := hom_ext (AlgHom.ext fun r ↦ by simp)

/-- The component of `polynomialC` at `R` is the inclusion of constants. -/
@[simp]
lemma polynomialC_app_hom (R : CommAlgCat.{w} k) :
    ((polynomialC k).app R).hom = IsScalarTower.toAlgHom k R R[X] :=
  (rfl)

/-- Evaluation at `0`, `R[X] → R`, natural in `R`. -/
noncomputable def polynomialEvalZero : polynomial.{u, w} k ⟶ 𝟭 (CommAlgCat.{w} k) where
  app R := ofHom ((Polynomial.aeval (R := R) (0 : R)).restrictScalars k)
  naturality R S f := hom_ext (AlgHom.ext fun p ↦ by simp)

/-- The component of `polynomialEvalZero` at `R` is evaluation at `0`. -/
@[simp]
lemma polynomialEvalZero_app_hom (R : CommAlgCat.{w} k) :
    ((polynomialEvalZero k).app R).hom = (Polynomial.aeval (R := R) (0 : R)).restrictScalars k :=
  (rfl)

/-- Evaluation at `0` retracts the inclusion of constants. -/
@[reassoc (attr := simp)]
lemma polynomialC_comp_polynomialEvalZero :
    polynomialC.{u, w} k ≫ polynomialEvalZero k = 𝟙 _ :=
  NatTrans.ext (funext fun R ↦ hom_ext (AlgHom.ext fun r ↦ by simp))

end CommAlgCat
