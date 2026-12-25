/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.TotalMonoidAlgebra.Defs

/-!
# Algebra structure and coefficient change on total additive monoid algebras

For a semiring `S` and an additive monoid `M` in which every element has only finitely many
decompositions `m = a + b` (`Finset.HasAntidiagonal M`), Mathlib's
`TotalAddMonoidAlgebra S M`, written `S⟦M⟧`, is the ring of *all* functions `M → S`, multiplied by
the finite convolution `(f g)(m) = ∑_{a + b = m} f(a) g(b)`. For `M = ℕ` it is a copy of the ring
of formal power series; for the totally positive elements of a lattice in a totally real field,
together with `0`, it is the ring of formal series holding the `q`-expansions of Hilbert modular
forms at a cusp. This file supplies the algebraic structure that Mathlib does not yet put on it.

* For an `R`-module `S`, `S⟦M⟧` is an `R`-module, and for an `R`-algebra `S` it is an `R`-algebra
  whose constants are the series `single 0 s`. Each coefficient is `R`-linear (`lcoeff`).
* The finitely supported functions are a subalgebra: `ofAddMonoidAlgebra R` is the injective
  `R`-algebra map `S[M] → S⟦M⟧` keeping every coefficient.
* A map of coefficients `f : S → T` acts coefficientwise (`map`); for a ring homomorphism this is
  a ring homomorphism `mapRingHom M f : S⟦M⟧ → T⟦M⟧`, functorial in `f`, injective or surjective
  when `f` is, and compatible with `ofAddMonoidAlgebra`.
* When `M` is commutative and `0` is its only additive unit, `0` has the single decomposition
  `0 = 0 + 0`, so the constant coefficient `f ↦ f(0)` is a ring homomorphism `constantCoeff`
  (an `R`-algebra homomorphism `constantCoeffAlgHom R` for an `R`-algebra `S`), a left inverse of
  the constants. Without this hypothesis it is not multiplicative: in
  `S⟦ZMod 2⟧` with `S ≠ 0`, the series `single 1 1` has constant coefficient `0` and square `1`.

## Main definitions

* `TotalAddMonoidAlgebra.lcoeff`: the coefficient at `m`, as an `R`-linear map `S⟦M⟧ → S`.
* `TotalAddMonoidAlgebra.ofAddMonoidAlgebra`: the inclusion `S[M] → S⟦M⟧` of finitely supported
  functions, as an `R`-algebra homomorphism.
* `TotalAddMonoidAlgebra.map`, `TotalAddMonoidAlgebra.mapRingHom`: coefficient change.
* `TotalAddMonoidAlgebra.constantCoeff`, `TotalAddMonoidAlgebra.constantCoeffAlgHom`: the
  constant coefficient, as a ring homomorphism and as an `R`-algebra homomorphism, when `0` is the
  only additive unit of `M`.
-/

public section

open Finset

namespace TotalAddMonoidAlgebra

variable {R S T M : Type*}

/-! ### Module and algebra structure -/

section Module

variable [Semiring R] [Semiring S] [Module R S]

/-- For an `R`-module `S`, the total additive monoid algebra `S⟦M⟧` is an `R`-module under the
coefficientwise action. -/
instance module : Module R (TotalAddMonoidAlgebra S M) :=
  fast_instance% coeffAddEquiv.module R

variable (R) in
/-- The coefficient at `m`, as an `R`-linear map `S⟦M⟧ → S`. -/
def lcoeff (m : M) : TotalAddMonoidAlgebra S M →ₗ[R] S where
  toFun x := x.coeff m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem lcoeff_apply (m : M) (x : TotalAddMonoidAlgebra S M) : lcoeff R m x = x.coeff m := (rfl)

end Module

section Algebra

variable [CommSemiring R] [Semiring S] [Algebra R S] [AddMonoid M] [HasAntidiagonal M]
  [DecidableEq M]

/-- For an `R`-algebra `S`, the total additive monoid algebra `S⟦M⟧` is an `R`-algebra; the image
of `r : R` is the constant series `single 0 (algebraMap R S r)`. -/
instance algebra : Algebra R (TotalAddMonoidAlgebra S M) where
  algebraMap := singleZeroRingHom.comp (algebraMap R S)
  smul_def' r x := by ext; simp [coeff_single_zero_mul, Algebra.smul_def]
  commutes' r x := by ext; simp [coeff_single_zero_mul, coeff_mul_single_zero, Algebra.commutes]

@[simp]
theorem algebraMap_apply (r : R) :
    algebraMap R (TotalAddMonoidAlgebra S M) r = single 0 (algebraMap R S r) := (rfl)

end Algebra

/-! ### Finitely supported series -/

section OfAddMonoidAlgebra

variable [CommSemiring R] [Semiring S] [Algebra R S] [AddMonoid M] [HasAntidiagonal M]
  [DecidableEq M]

variable (R) in
/-- The inclusion of the additive monoid algebra `S[M]`, whose elements are the finitely supported
functions `M → S`, into the total additive monoid algebra `S⟦M⟧` of all functions, as an
`R`-algebra homomorphism. Both products are the convolution over the antidiagonal. -/
def ofAddMonoidAlgebra : AddMonoidAlgebra S M →ₐ[R] TotalAddMonoidAlgebra S M where
  toFun x := ofCoeff x.coeff
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    ext m
    simp [AddMonoidAlgebra.one_def, one_def, Finsupp.single_apply, Pi.single_apply]
  map_mul' x y := by
    ext m
    simp only [coeff_mul]
    exact AddMonoidAlgebra.coeff_mul_antidiag x y m (antidiagonal m) mem_antidiagonal
  commutes' r := by
    ext m
    simp [AddMonoidAlgebra.coe_algebraMap, Finsupp.single_apply, Pi.single_apply]

@[simp]
theorem coeff_ofAddMonoidAlgebra (x : AddMonoidAlgebra S M) :
    (ofAddMonoidAlgebra R x).coeff = ⇑x.coeff := (rfl)

@[simp]
theorem ofAddMonoidAlgebra_single (m : M) (s : S) :
    ofAddMonoidAlgebra R (AddMonoidAlgebra.single m s) = single m s := by
  ext m'
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem ofAddMonoidAlgebra_injective :
    Function.Injective (ofAddMonoidAlgebra R (S := S) (M := M)) := fun _ _ h ↦
  AddMonoidAlgebra.coeff_injective <| DFunLike.coe_injective congr(($h).coeff)

@[simp]
theorem ofAddMonoidAlgebra_inj {x y : AddMonoidAlgebra S M} :
    ofAddMonoidAlgebra R x = ofAddMonoidAlgebra R y ↔ x = y :=
  ofAddMonoidAlgebra_injective.eq_iff

end OfAddMonoidAlgebra

/-! ### Coefficient change -/

section Map

variable [Semiring S] [Semiring T]

/-- Coefficientwise application of an additive map `f : S →+ T`, from `S⟦M⟧` to `T⟦M⟧`. -/
def map (f : S →+ T) (x : TotalAddMonoidAlgebra S M) : TotalAddMonoidAlgebra T M :=
  ofCoeff (f ∘ x.coeff)

@[simp]
theorem coeff_map (f : S →+ T) (x : TotalAddMonoidAlgebra S M) (m : M) :
    (map f x).coeff m = f (x.coeff m) := (rfl)

@[simp]
protected theorem map_zero (f : S →+ T) : map f (0 : TotalAddMonoidAlgebra S M) = 0 := by
  ext; simp

protected theorem map_add (f : S →+ T) (x y : TotalAddMonoidAlgebra S M) :
    map f (x + y) = map f x + map f y := by
  ext; simp

@[simp]
theorem map_single [DecidableEq M] (f : S →+ T) (m : M) (s : S) :
    map f (single m s) = single m (f s) := by
  ext m'
  simp [Pi.single_apply, apply_ite f]

@[simp]
theorem map_id (x : TotalAddMonoidAlgebra S M) : map (AddMonoidHom.id S) x = x := (rfl)

theorem map_map {U : Type*} [Semiring U] (f : S →+ T) (g : T →+ U)
    (x : TotalAddMonoidAlgebra S M) : map g (map f x) = map (g.comp f) x := (rfl)

theorem map_injective {f : S →+ T} (hf : Function.Injective f) :
    Function.Injective (map (M := M) f) := fun _ _ h ↦
  coeff_injective <| hf.comp_left congr(($h).coeff)

theorem map_surjective {f : S →+ T} (hf : Function.Surjective f) :
    Function.Surjective (map (M := M) f) := fun y ↦
  (hf.comp_left y.coeff).imp' ofCoeff fun _ h ↦ congrArg ofCoeff h

@[simp]
theorem map_ofAddMonoidAlgebra [CommSemiring R] [Algebra R S] [Algebra R T] [AddMonoid M]
    [HasAntidiagonal M] [DecidableEq M] (f : S →+ T) (x : AddMonoidAlgebra S M) :
    map f (ofAddMonoidAlgebra R x) = ofAddMonoidAlgebra R (AddMonoidAlgebra.map f x) := by
  ext; simp

@[simp]
protected theorem map_one [Zero M] [DecidableEq M] (f : S →+* T) :
    map (f : S →+ T) (1 : TotalAddMonoidAlgebra S M) = 1 := by
  simp [one_def]

protected theorem map_mul [Add M] [HasAntidiagonal M] (f : S →+* T)
    (x y : TotalAddMonoidAlgebra S M) :
    map (f : S →+ T) (x * y) = map (f : S →+ T) x * map (f : S →+ T) y := by
  ext m
  simp [coeff_mul, map_sum, map_mul]

variable [AddMonoid M] [HasAntidiagonal M] [DecidableEq M]

variable (M) in
/-- The ring homomorphism `S⟦M⟧ → T⟦M⟧` induced by a ring homomorphism `f : S →+* T` of
coefficients. -/
def mapRingHom (f : S →+* T) : TotalAddMonoidAlgebra S M →+* TotalAddMonoidAlgebra T M where
  toFun := map (f : S →+ T)
  map_zero' := TotalAddMonoidAlgebra.map_zero _
  map_add' := TotalAddMonoidAlgebra.map_add _
  map_one' := TotalAddMonoidAlgebra.map_one f
  map_mul' := TotalAddMonoidAlgebra.map_mul f

theorem coe_mapRingHom (f : S →+* T) : ⇑(mapRingHom M f) = map (f : S →+ T) := (rfl)

@[simp]
theorem coeff_mapRingHom (f : S →+* T) (x : TotalAddMonoidAlgebra S M) (m : M) :
    (mapRingHom M f x).coeff m = f (x.coeff m) := (rfl)

@[simp]
theorem mapRingHom_single (f : S →+* T) (m : M) (s : S) :
    mapRingHom M f (single m s) = single m (f s) :=
  map_single (f : S →+ T) m s

@[simp]
theorem mapRingHom_id : mapRingHom M (RingHom.id S) = RingHom.id (TotalAddMonoidAlgebra S M) :=
  (rfl)

@[simp]
theorem mapRingHom_comp {U : Type*} [Semiring U] (g : T →+* U) (f : S →+* T) :
    mapRingHom M (g.comp f) = (mapRingHom M g).comp (mapRingHom M f) := (rfl)

theorem mapRingHom_injective {f : S →+* T} (hf : Function.Injective f) :
    Function.Injective (mapRingHom M f) :=
  map_injective (f := (f : S →+ T)) hf

theorem mapRingHom_surjective {f : S →+* T} (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom M f) :=
  map_surjective (f := (f : S →+ T)) hf

@[simp]
theorem mapRingHom_ofAddMonoidAlgebra [CommSemiring R] [Algebra R S] [Algebra R T] (f : S →+* T)
    (x : AddMonoidAlgebra S M) :
    mapRingHom M f (ofAddMonoidAlgebra R x) =
      ofAddMonoidAlgebra R (AddMonoidAlgebra.mapRingHom M f x) := by
  ext; simp

theorem mapRingHom_comp_singleZeroRingHom (f : S →+* T) :
    (mapRingHom M f).comp singleZeroRingHom = singleZeroRingHom.comp f := by
  ext; simp

end Map

/-! ### The constant coefficient -/

section ConstantCoeff

variable [Semiring S] [AddCommMonoid M] [HasAntidiagonal M] [DecidableEq M]
  [Subsingleton (AddUnits M)]

omit [DecidableEq M] in
/-- When `0` is the only additive unit of `M`, the constant coefficient of a product is the product
of the constant coefficients: `0 = 0 + 0` is the only decomposition of `0`. -/
@[simp]
theorem coeff_zero_mul (x y : TotalAddMonoidAlgebra S M) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have h : antidiagonal (0 : M) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp [add_eq_zero]
  simp [coeff_mul, h]

/-- The constant coefficient `x ↦ x(0)`, as a ring homomorphism `S⟦M⟧ →+* S`, when `0` is the only
additive unit of `M`. -/
def constantCoeff : TotalAddMonoidAlgebra S M →+* S where
  toFun x := x.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by simp
  map_mul' := coeff_zero_mul

@[simp]
theorem constantCoeff_apply (x : TotalAddMonoidAlgebra S M) : constantCoeff x = x.coeff 0 :=
  (rfl)

@[simp]
theorem constantCoeff_comp_singleZeroRingHom :
    (constantCoeff (M := M)).comp singleZeroRingHom = RingHom.id S := by
  ext; simp

theorem constantCoeff_comp_mapRingHom [Semiring T] (f : S →+* T) :
    constantCoeff.comp (mapRingHom M f) = f.comp constantCoeff := by
  ext; simp

variable (R) [CommSemiring R] [Algebra R S]

/-- The constant coefficient `x ↦ x(0)`, as an `R`-algebra homomorphism `S⟦M⟧ →ₐ[R] S` for an
`R`-algebra `S`, when `0` is the only additive unit of `M`. -/
def constantCoeffAlgHom : TotalAddMonoidAlgebra S M →ₐ[R] S where
  __ := constantCoeff
  commutes' _ := by simp

@[simp]
theorem coe_constantCoeffAlgHom :
    ⇑(constantCoeffAlgHom R : TotalAddMonoidAlgebra S M →ₐ[R] S) = constantCoeff :=
  (rfl)

end ConstantCoeff

end TotalAddMonoidAlgebra
