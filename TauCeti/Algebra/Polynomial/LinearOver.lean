/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.FieldTheory.Finite.Card

/-!
# Polynomials that are linear over a ring of scalars

Let `K` be a commutative semiring and `R` a commutative `K`-algebra. A polynomial `f` over `R` is
*`K`-linear* when it is additive, `f(X + Y) = f(X) + f(Y)`, and commutes with the scalars of `K`,
`f(c X) = c f(X)` for `c ∈ K`. These are identities of polynomials, so `f` then defines a `K`-linear
map `x ↦ f(x)` on every commutative `R`-algebra, and `K`-linear polynomials are closed under
composition.

The main examples have a finite field `K` with `q` elements, when the `K`-linear polynomials are
the *`q`-polynomials* `∑ aᵢ X ^ q ^ i`. This is proved in
`TauCeti.FieldTheory.Finite.LinearOver`. Here we show that the subspace
polynomial `∏_{v ∈ V} (X - v)` of a finite `K`-subspace `V` of a domain is `K`-linear.

## Main definitions

* `Polynomial.IsLinearOver K f`: the polynomial `f` is `K`-linear.
* `Polynomial.linearOver K R`: the `R`-submodule of `K`-linear polynomials over `R`.

## Main statements

* `Polynomial.IsLinearOver.isLinearMap_aeval`: evaluation of a `K`-linear polynomial is a
  `K`-linear map.
* `Polynomial.IsLinearOver.comp`: the composite of `K`-linear polynomials is `K`-linear.
* `Submodule.isLinearOver_additivePolynomial`: subspace polynomials are `K`-linear.

## References

* B. Poonen, *Introduction to Drinfeld modules*, Contemp. Math. 779 (2022), §3.1.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, Chapter 1.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Theorem 3.52 (subspace polynomials).
-/

public section

open Polynomial

namespace Polynomial

open Bivariate

section CommSemiring

variable (K : Type*) {R : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]

/-- A polynomial `f` over a commutative `K`-algebra `R` is **`K`-linear** when
`f(X + Y) = f(X) + f(Y)` and `f(c X) = c f(X)` for every `c` in `K`. -/
structure IsLinearOver (f : R[X]) : Prop where
  /-- A `K`-linear polynomial is additive: `f(X + Y) = f(X) + f(Y)`. -/
  aeval_C_X_add_Y : aeval (C X + Y : R[X][Y]) f = C f + f.map C
  /-- A `K`-linear polynomial commutes with the scalars: `f(c X) = c f(X)`. -/
  comp_C_mul_X (c : K) : f.comp (C (algebraMap K R c) * X) = C (algebraMap K R c) * f

variable {K} {f g : R[X]}

namespace IsLinearOver

/-- The zero polynomial is `K`-linear. -/
@[simp]
protected theorem zero : IsLinearOver K (0 : R[X]) :=
  ⟨by simp, by simp⟩

/-- The variable is a `K`-linear polynomial. -/
@[simp]
protected theorem X : IsLinearOver K (X : R[X]) :=
  ⟨by simp, by simp⟩

/-- The sum of two `K`-linear polynomials is `K`-linear. -/
protected theorem add (hf : f.IsLinearOver K) (hg : g.IsLinearOver K) :
    (f + g).IsLinearOver K where
  aeval_C_X_add_Y := by
    rw [map_add, hf.aeval_C_X_add_Y, hg.aeval_C_X_add_Y, Polynomial.map_add, C_add]
    ring
  comp_C_mul_X c := by rw [add_comp, hf.comp_C_mul_X, hg.comp_C_mul_X, mul_add]

/-- An `R`-multiple of a `K`-linear polynomial is `K`-linear. -/
protected theorem C_mul (hf : f.IsLinearOver K) (a : R) : (C a * f).IsLinearOver K where
  aeval_C_X_add_Y := by
    rw [map_mul, hf.aeval_C_X_add_Y, Polynomial.map_mul, map_C, aeval_C,
      algebraMap_apply, algebraMap_eq, C_mul, mul_add]
  comp_C_mul_X c := by rw [mul_comp, C_comp, hf.comp_C_mul_X, mul_left_comm]

/-- A finite sum of `K`-linear polynomials is `K`-linear. -/
protected theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).IsLinearOver K) : (∑ i ∈ s, f i).IsLinearOver K :=
  Finset.sum_induction f _ (fun _ _ ↦ .add) .zero hf

/-- The composite of two `K`-linear polynomials is `K`-linear. -/
protected theorem comp (hf : f.IsLinearOver K) (hg : g.IsLinearOver K) :
    (f.comp g).IsLinearOver K where
  aeval_C_X_add_Y := by
    have hC : (C (f.comp g) : R[X][Y]) = aeval (C g : R[X][Y]) f := by
      rw [comp_eq_aeval, ← algebraMap_eq (R := R[X]), aeval_algebraMap_apply]
    have hY (h : R[X]) : h.map C = aeval (Y : R[X][Y]) h := (aeval_X_left_eq_map h).symm
    rw [aeval_comp, hg.aeval_C_X_add_Y, aeval_add_of_aeval_C_X_add_Y_eq hf.aeval_C_X_add_Y, hC, hY,
      hY, aeval_comp]
  comp_C_mul_X c := by
    rw [comp_assoc, hg.comp_C_mul_X]
    have h := congrArg (·.comp g) (hf.comp_C_mul_X c)
    simpa only [comp_assoc, mul_comp, C_comp, X_comp] using h

/-- **Evaluation of a `K`-linear polynomial is `K`-linear.** If `f` is a `K`-linear polynomial over
`R`, then `x ↦ f(x)` is a `K`-linear map on every commutative `R`-algebra. -/
theorem isLinearMap_aeval {A : Type*} [CommSemiring A] [Algebra R A] [Algebra K A]
    [IsScalarTower K R A] (hf : f.IsLinearOver K) : IsLinearMap K fun x : A ↦ aeval x f where
  map_add := aeval_add_of_aeval_C_X_add_Y_eq hf.aeval_C_X_add_Y
  map_smul c x := by
    have h := congrArg (aeval x) (hf.comp_C_mul_X c)
    simpa [aeval_comp, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def] using h

end IsLinearOver

variable (K R) in
/-- The `K`-linear polynomials over `R`, as an `R`-submodule of `R[X]`. -/
def linearOver : Submodule R R[X] where
  carrier := {f | f.IsLinearOver K}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' a f hf := by simpa only [Set.mem_ofPred_eq, smul_eq_C_mul] using hf.C_mul a

@[simp]
theorem mem_linearOver : f ∈ linearOver K R ↔ f.IsLinearOver K := .rfl

/-- If the power map `x ↦ x ^ n` is `K`-linear on the bivariate polynomial ring `R[X][Y]`, then the
polynomial `X ^ n` is `K`-linear. -/
theorem isLinearOver_X_pow_of_isLinearMap {n : ℕ}
    (h : IsLinearMap K fun x : R[X][Y] ↦ x ^ n) : (X ^ n : R[X]).IsLinearOver K where
  aeval_C_X_add_Y := by simpa using h.map_add (C X) Y
  comp_C_mul_X c := by
    have h' : (C (C (algebraMap K R c) * X : R[X]) : R[X][Y]) ^ n =
        C (C (algebraMap K R c) * X ^ n) := by
      simpa [Algebra.smul_def, algebraMap_apply] using h.map_smul c (C X)
    rw [X_pow_comp]
    exact C_injective (by rw [C_pow, h'])

end CommSemiring

namespace IsLinearOver

variable {K R : Type*} [CommSemiring K] [CommRing R] [Algebra K R] {f g : R[X]}

/-- The negative of a `K`-linear polynomial is `K`-linear. -/
protected theorem neg (hf : f.IsLinearOver K) : (-f).IsLinearOver K := by
  simpa using hf.C_mul (-1)

/-- The difference of two `K`-linear polynomials is `K`-linear. -/
protected theorem sub (hf : f.IsLinearOver K) (hg : g.IsLinearOver K) :
    (f - g).IsLinearOver K := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end IsLinearOver

end Polynomial

namespace Submodule

variable {K F : Type*} [Field K] [CommRing F] [IsDomain F] [Algebra K F]

/-- **Subspace polynomials are linear.** For a finite `K`-subspace `V` of a domain containing the
field `K`, the polynomial `∏_{v ∈ V} (X - v)` is `K`-linear. -/
theorem isLinearOver_additivePolynomial (V : Submodule K F) [Fintype V.toAddSubgroup] :
    V.toAddSubgroup.additivePolynomial.IsLinearOver K where
  aeval_C_X_add_Y := by
    rw [AddSubgroup.aeval_additivePolynomial_add, aeval_X_left_eq_map, algebraMap_eq,
      ← algebraMap_eq (R := F[X]), aeval_algebraMap_apply, aeval_X_left_apply]
  comp_C_mul_X c := by
    obtain rfl | hc := eq_or_ne c 0
    · have h : V.toAddSubgroup.additivePolynomial.eval 0 = 0 := by
        simpa using V.toAddSubgroup.aeval_additivePolynomial_algebraMap (A := F) V.zero_mem
      simp [h]
    -- Scaling by `c` permutes `V`, so `a_V(c X) = ∏ (c X - c v) = c ^ |V| a_V(X)`. The types of
    -- elements of `V` and of `V.toAddSubgroup` are definitionally equal, and the former carries the
    -- action of `K`.
    let e : V.toAddSubgroup ≃ V.toAddSubgroup :=
      MulAction.toPerm (α := Kˣ) (β := V) (Units.mk0 c hc)
    have he (v : V.toAddSubgroup) : (e v : F) = algebraMap K F c * v := Algebra.smul_def c (v : F)
    have hcard : algebraMap K F c ^ Fintype.card V.toAddSubgroup = algebraMap K F c := by
      rw [← map_pow, ← Nat.card_eq_fintype_card]
      have : Finite V := .of_fintype V.toAddSubgroup
      exact congrArg _ (TauCeti.FiniteField.pow_natCard_module V c)
    rw [AddSubgroup.additivePolynomial_eq_prod, prod_comp, ← e.prod_comp]
    simp only [sub_comp, X_comp, mul_comp, C_comp, he, C_mul, ← mul_sub, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← C_pow, hcard]

end Submodule
