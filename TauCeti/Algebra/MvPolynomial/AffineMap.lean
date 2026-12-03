/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Comap
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Polynomials composed with affine maps

For a finite type `σ` and a commutative ring `R`, an affine functional `ℓ : (σ → R) →ᵃ[R] R` is a
polynomial function of degree at most one; `AffineMap.toMvPolynomial ℓ` is that polynomial,
`∑ j, ℓ.linear (Pi.single j 1) X j + ℓ 0`. Precomposition with an affine map
`g : (σ → R) →ᵃ[R] (τ → R)` is then the algebra map `AffineMap.compMvPolynomial g` from
`MvPolynomial τ R` to `MvPolynomial σ R` substituting for `X i` the polynomial of the `i`-th
coordinate of `g`, so that `eval x (g.compMvPolynomial p) = eval (g x) p`. It is contravariantly
functorial, Mathlib's `MvPolynomial.comap` recovers `g` from it, and for a linear map it is the
linear change of variables `MvPolynomial.linearSubst` by its matrix.

The affine group of `σ → R` therefore acts on `MvPolynomial σ R` by ring automorphisms, with the
inverse in the action so that it is a left action: `eval x (e • p) = eval (e.symm x) p`. In
particular a translation by `t` acts as `p ↦ p (· - t)`, the translation convention of the
difference operators of Beuzart-Plessis, Liu, Zhang and Zhu.

If `g x = x - ℓ x • v` for an affine functional `ℓ` and a vector `v`, as for an affine
reflection with equation `ℓ`, then `p - g.compMvPolynomial p` is divisible by the polynomial of
`ℓ` for every `p` (`AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial`). This is what makes the
divided-difference operators `(1 - s) / ℓ` preserve polynomials.

## Main definitions

* `AffineMap.toMvPolynomial`: the polynomial of an affine functional on `σ → R`.
* `AffineMap.compMvPolynomial`: precomposition of polynomials with an affine map.
* `MvPolynomial.instMulSemiringActionAffineEquiv`: the affine group of `σ → R` acts on
  `MvPolynomial σ R` by `e • p = p ∘ e⁻¹`.

## Main results

* `AffineMap.eval_toMvPolynomial`, `AffineMap.eval_compMvPolynomial`: the evaluation
  characterizations.
* `AffineMap.compMvPolynomial_comp`: contravariant functoriality.
* `AffineMap.toMvPolynomial_dvd_sub_compMvPolynomial`: divisibility of `p - p ∘ g` by `ℓ` when
  `g` moves every point `x` by a multiple `ℓ x` of a fixed vector.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.4, the notation
  before Lemma 2.20.
-/

public section

open MvPolynomial

namespace AffineMap

variable {R σ τ υ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The polynomial of an affine functional `ℓ` on `σ → R`: the linear form
`∑ j, ℓ.linear (Pi.single j 1) X j` plus the constant `ℓ 0`. It evaluates to `ℓ`
(`AffineMap.eval_toMvPolynomial`). -/
noncomputable def toMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) : MvPolynomial σ R :=
  ∑ j, C (ℓ.linear (Pi.single j 1)) * X j + C (ℓ 0)

/-- The defining formula of the polynomial of an affine functional. -/
theorem toMvPolynomial_def (ℓ : (σ → R) →ᵃ[R] R) :
    ℓ.toMvPolynomial = ∑ j, C (ℓ.linear (Pi.single j 1)) * X j + C (ℓ 0) := by
  rw [toMvPolynomial]

/-- The linear part of an affine functional on `σ → R`, written in coordinates. -/
private theorem linear_eq_sum (ℓ : (σ → R) →ᵃ[R] R) (x : σ → R) :
    ℓ.linear x = ∑ j, ℓ.linear (Pi.single j 1) * x j := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr
  ext k
  simp [Pi.single_apply, eq_comm]

/-- The polynomial of an affine functional evaluates to the functional. -/
@[simp]
theorem eval_toMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) (x : σ → R) :
    eval x ℓ.toMvPolynomial = ℓ x := by
  rw [ℓ.apply_eq_linear_add_apply_zero, linear_eq_sum]
  simp [toMvPolynomial_def, mul_comm]

/-- The polynomial of a constant functional is the constant polynomial. -/
@[simp]
theorem toMvPolynomial_const (c : R) :
    (AffineMap.const R (σ → R) c).toMvPolynomial = C c := by
  simp [toMvPolynomial_def]

/-- The polynomial of the `i`-th coordinate functional is the variable `X i`. -/
@[simp]
theorem toMvPolynomial_proj (i : σ) :
    (AffineMap.proj i : (σ → R) →ᵃ[R] R).toMvPolynomial = X i := by
  simp [toMvPolynomial_def, Pi.single_apply]

/-- The polynomial of a sum of affine functionals is the sum of their polynomials. -/
@[simp]
theorem toMvPolynomial_add (ℓ ℓ' : (σ → R) →ᵃ[R] R) :
    (ℓ + ℓ').toMvPolynomial = ℓ.toMvPolynomial + ℓ'.toMvPolynomial := by
  simp only [toMvPolynomial_def, add_linear, LinearMap.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, FunLike.coe_add, Pi.add_apply]
  ring

/-- The polynomial of `c • ℓ` is `C c` times the polynomial of `ℓ`. -/
@[simp]
theorem toMvPolynomial_smul (c : R) (ℓ : (σ → R) →ᵃ[R] R) :
    (c • ℓ).toMvPolynomial = C c * ℓ.toMvPolynomial := by
  simp [toMvPolynomial_def, mul_add, Finset.mul_sum, mul_assoc]

/-- The polynomial of `-ℓ` is minus the polynomial of `ℓ`. -/
@[simp]
theorem toMvPolynomial_neg (ℓ : (σ → R) →ᵃ[R] R) :
    (-ℓ).toMvPolynomial = -ℓ.toMvPolynomial := by
  rw [← neg_one_smul R ℓ, toMvPolynomial_smul, map_neg, map_one, neg_one_mul]

/-- The polynomial of a difference of affine functionals is the difference of their
polynomials. -/
@[simp]
theorem toMvPolynomial_sub (ℓ ℓ' : (σ → R) →ᵃ[R] R) :
    (ℓ - ℓ').toMvPolynomial = ℓ.toMvPolynomial - ℓ'.toMvPolynomial := by
  rw [sub_eq_add_neg, toMvPolynomial_add, toMvPolynomial_neg, sub_eq_add_neg]

/-- The polynomial of a finite sum of affine functionals is the sum of their polynomials. -/
@[simp]
theorem toMvPolynomial_sum {ι : Type*} (s : Finset ι) (ℓ : ι → (σ → R) →ᵃ[R] R) :
    (∑ i ∈ s, ℓ i).toMvPolynomial = ∑ i ∈ s, (ℓ i).toMvPolynomial :=
  map_sum (AddMonoidHom.mk' (toMvPolynomial (σ := σ) (R := R)) toMvPolynomial_add) ℓ s

/-- Distinct affine functionals have distinct polynomials. -/
theorem toMvPolynomial_injective :
    Function.Injective (toMvPolynomial : ((σ → R) →ᵃ[R] R) → MvPolynomial σ R) :=
  fun _ _ h ↦ AffineMap.ext fun x ↦ by rw [← eval_toMvPolynomial, h, eval_toMvPolynomial]

/-- **Precomposition of polynomials with an affine map** `g : (σ → R) →ᵃ[R] (τ → R)`: the
algebra map `MvPolynomial τ R → MvPolynomial σ R` sending `X i` to the polynomial of the `i`-th
coordinate of `g`. It is characterized by `eval x (g.compMvPolynomial p) = eval (g x) p`
(`AffineMap.eval_compMvPolynomial`). -/
noncomputable def compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) :
    MvPolynomial τ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ ((AffineMap.proj i : (τ → R) →ᵃ[R] R).comp g).toMvPolynomial

/-- Precomposition with `g` sends `X i` to the polynomial of the `i`-th coordinate of `g`. -/
@[simp]
theorem compMvPolynomial_X (g : (σ → R) →ᵃ[R] (τ → R)) (i : τ) :
    g.compMvPolynomial (X i) = ((AffineMap.proj i : (τ → R) →ᵃ[R] R).comp g).toMvPolynomial :=
  aeval_X _ _

/-- Evaluating `p ∘ g` at `x` is evaluating `p` at `g x`. -/
@[simp]
theorem eval_compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) (p : MvPolynomial τ R) (x : σ → R) :
    eval x (g.compMvPolynomial p) = eval (g x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [compMvPolynomial]
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all

/-- Mathlib's `MvPolynomial.comap` of the precomposition with `g` is `g`. -/
@[simp]
theorem comap_compMvPolynomial (g : (σ → R) →ᵃ[R] (τ → R)) :
    MvPolynomial.comap g.compMvPolynomial = g := by
  ext x i
  simp [MvPolynomial.comap_apply]

/-- Precomposing the polynomial of an affine functional `ℓ` with `g` gives the polynomial of
`ℓ.comp g`. -/
@[simp]
theorem compMvPolynomial_toMvPolynomial [Fintype τ] [DecidableEq τ]
    (g : (σ → R) →ᵃ[R] (τ → R)) (ℓ : (τ → R) →ᵃ[R] R) :
    g.compMvPolynomial ℓ.toMvPolynomial = (ℓ.comp g).toMvPolynomial := by
  have hcomp : ℓ.comp g = ∑ j, ℓ.linear (Pi.single j 1) •
      (AffineMap.proj j : (τ → R) →ᵃ[R] R).comp g + AffineMap.const R (σ → R) (ℓ 0) := by
    ext x
    simp [ℓ.apply_eq_linear_add_apply_zero (g x), linear_eq_sum ℓ (g x)]
  rw [hcomp, toMvPolynomial_add, toMvPolynomial_const, toMvPolynomial_sum]
  simp [toMvPolynomial_def ℓ]

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compMvPolynomial_id :
    (AffineMap.id R (σ → R)).compMvPolynomial = AlgHom.id R (MvPolynomial σ R) := by
  ext i
  simp

/-- Precomposition is contravariantly functorial. -/
theorem compMvPolynomial_comp [Fintype τ] [DecidableEq τ] (g : (τ → R) →ᵃ[R] (υ → R))
    (h : (σ → R) →ᵃ[R] (τ → R)) :
    (g.comp h).compMvPolynomial = h.compMvPolynomial.comp g.compMvPolynomial := by
  ext i
  simp [AffineMap.comp_assoc]

/-- Precomposition with `g.comp h` is precomposition with `g` followed by precomposition with
`h`. -/
theorem compMvPolynomial_comp_apply [Fintype τ] [DecidableEq τ] (g : (τ → R) →ᵃ[R] (υ → R))
    (h : (σ → R) →ᵃ[R] (τ → R)) (p : MvPolynomial υ R) :
    (g.comp h).compMvPolynomial p = h.compMvPolynomial (g.compMvPolynomial p) := by
  rw [compMvPolynomial_comp, AlgHom.comp_apply]

/-- If `g` moves each point `x` by `-ℓ x • v`, then `g` substitutes `X i - v i ℓ` for `X i`. -/
theorem compMvPolynomial_eq_aeval_of_apply_eq (ℓ : (σ → R) →ᵃ[R] R) (v : σ → R)
    {g : (σ → R) →ᵃ[R] (σ → R)} (hg : ∀ x, g x = x - ℓ x • v) :
    g.compMvPolynomial = aeval fun i ↦ X i - C (v i) * ℓ.toMvPolynomial := by
  ext i
  have : (AffineMap.proj i : (σ → R) →ᵃ[R] R).comp g = AffineMap.proj i - v i • ℓ := by
    ext x
    simp [hg, mul_comm]
  simp [this]

/-- If `g` moves each point `x` by `-ℓ x • v`, as an affine reflection with equation `ℓ` does,
then the polynomial of `ℓ` divides `p - p ∘ g` for every polynomial `p`. -/
theorem toMvPolynomial_dvd_sub_compMvPolynomial (ℓ : (σ → R) →ᵃ[R] R) (v : σ → R)
    {g : (σ → R) →ᵃ[R] (σ → R)} (hg : ∀ x, g x = x - ℓ x • v) (p : MvPolynomial σ R) :
    ℓ.toMvPolynomial ∣ p - g.compMvPolynomial p := by
  rw [← Ideal.mem_span_singleton, compMvPolynomial_eq_aeval_of_apply_eq ℓ v hg]
  have h := aeval_sub_aeval_mem (R := R) p (I := Ideal.span {ℓ.toMvPolynomial}) (x := X)
    (t := fun i ↦ X i - C (v i) * ℓ.toMvPolynomial) fun i ↦ by
      simpa using Ideal.mul_mem_left _ (C (v i)) (Ideal.mem_span_singleton_self _)
  rwa [aeval_X_left_apply] at h

end AffineMap

/-- For a linear map, precomposition is the linear change of variables by its matrix. -/
theorem LinearMap.compMvPolynomial_toAffineMap {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (f : (σ → R) →ₗ[R] (σ → R)) :
    f.toAffineMap.compMvPolynomial = linearSubst (LinearMap.toMatrix' f) := by
  ext i
  simp [AffineMap.toMvPolynomial_def, LinearMap.toMatrix'_apply]

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The affine group of `σ → R` acts on polynomials by precomposition with the inverse:
`eval x (e • p) = eval (e.symm x) p`. -/
noncomputable instance instMulSemiringActionAffineEquiv :
    MulSemiringAction ((σ → R) ≃ᵃ[R] (σ → R)) (MvPolynomial σ R) where
  smul e p := e.symm.toAffineMap.compMvPolynomial p
  -- In the two fields below `•` is the `smul` field just given; `change` unfolds it, using that
  -- the inverse of `1` and of `e * e'` are, as affine maps, `id` and `e'⁻¹.comp e⁻¹`.
  one_smul p := by
    change (AffineMap.id R (σ → R)).compMvPolynomial p = p
    simp
  mul_smul e e' p := by
    change ((e'.symm.toAffineMap).comp e.symm.toAffineMap).compMvPolynomial p = _
    exact AffineMap.compMvPolynomial_comp_apply _ _ p
  smul_zero e := map_zero _
  smul_add e := map_add _
  smul_one e := map_one _
  smul_mul e := map_mul _

/-- An affine equivalence `e` acts on polynomials by precomposition with `e.symm`. -/
theorem affineEquiv_smul_def (e : (σ → R) ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) :
    e • p = e.symm.toAffineMap.compMvPolynomial p :=
  rfl

/-- Evaluating `e • p` at `x` is evaluating `p` at `e.symm x`. -/
@[simp]
theorem eval_affineEquiv_smul (e : (σ → R) ≃ᵃ[R] (σ → R)) (p : MvPolynomial σ R) (x : σ → R) :
    eval x (e • p) = eval (e.symm x) p := by
  simp [affineEquiv_smul_def]

instance : SMulCommClass ((σ → R) ≃ᵃ[R] (σ → R)) R (MvPolynomial σ R) where
  smul_comm e c p := by simp only [affineEquiv_smul_def, map_smul]

/-- A translation by `t` acts as `p ↦ p (· - t)`. -/
theorem eval_constVAdd_smul (t x : σ → R) (p : MvPolynomial σ R) :
    eval x (AffineEquiv.constVAdd R (σ → R) t • p) = eval (x - t) p := by
  simp [sub_eq_neg_add]

/-- A translation by `t` substitutes `X i - t i` for `X i`. -/
@[simp]
theorem constVAdd_smul_X (t : σ → R) (i : σ) :
    AffineEquiv.constVAdd R (σ → R) t • (X i : MvPolynomial σ R) = X i - C (t i) := by
  have : (AffineMap.proj i : (σ → R) →ᵃ[R] R).comp (AffineEquiv.constVAdd R (σ → R) (-t)) =
      AffineMap.proj i - AffineMap.const R (σ → R) (t i) := by
    ext x
    simp [sub_eq_neg_add]
  simp [affineEquiv_smul_def, this]

end MvPolynomial
