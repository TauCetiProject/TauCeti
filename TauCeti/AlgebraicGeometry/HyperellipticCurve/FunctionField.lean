/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Function fields of hyperelliptic Weierstrass models

The equation `y² + h(x)y = f(x)` defines a quadratic root algebra over `k(x)`.
For a smooth model in characteristic other than two this algebra is a field, its
constant field is exactly `k`, and its genus is the model's parameter `g`.
In particular, a smooth model with `g ≥ 2` defines a hyperelliptic function field.

The construction uses `AdjoinRoot`, also for models for which irreducibility is
supplied separately. The genus calculation completes the square with the generator
`2y + h(x)` and applies `TauCeti.genus_eq_of_sq_eq` to `4f + h²`.
It does not require a rational point or a perfect constant field.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer,
  2009, Proposition 6.2.3.
-/

public section

noncomputable section

open Polynomial
open scoped IntermediateField

namespace TauCeti.HyperellipticCurve.Model

variable {k : Type*} [Field k] {g : ℕ}

/-- The equation `Y² + h(x)Y - f(x)` over the rational function field. -/
def equationPolynomial (W : Model k g) : (RatFunc k)[X] :=
  X ^ 2 + C (algebraMap k[X] (RatFunc k) W.h) * X -
    C (algebraMap k[X] (RatFunc k) W.f)

theorem equationPolynomial_def (W : Model k g) : W.equationPolynomial =
    X ^ 2 + C (algebraMap k[X] (RatFunc k) W.h) * X -
      C (algebraMap k[X] (RatFunc k) W.f) := (rfl)

/-- Evaluating the defining equation in an algebra over `k(x)`. -/
@[simp]
theorem aeval_equationPolynomial (W : Model k g) {A : Type*} [Ring A]
    [Algebra (RatFunc k) A] (y : A) :
    aeval y W.equationPolynomial =
      y ^ 2 + algebraMap (RatFunc k) A (algebraMap k[X] (RatFunc k) W.h) * y -
        algebraMap (RatFunc k) A (algebraMap k[X] (RatFunc k) W.f) := by
  rw [equationPolynomial_def]
  simp

/-- The defining equation is monic in `Y`. -/
@[simp]
theorem monic_equationPolynomial (W : Model k g) : W.equationPolynomial.Monic := by
  rw [equationPolynomial_def]
  monicity!

/-- Every model gives a quadratic equation, even when the root algebra is not a field. -/
@[simp]
theorem natDegree_equationPolynomial (W : Model k g) : W.equationPolynomial.natDegree = 2 := by
  rw [equationPolynomial_def]
  compute_degree!

/-- The root algebra of a model over `k(x)`. It is a field under
`Fact (Irreducible W.equationPolynomial)`, automatically available for smooth models
away from characteristic two. -/
abbrev FunctionField (W : Model k g) := AdjoinRoot W.equationPolynomial

/-- The generic `y`-coordinate in the root algebra. -/
def genY (W : Model k g) : W.FunctionField := AdjoinRoot.root W.equationPolynomial

theorem genY_def (W : Model k g) : W.genY = AdjoinRoot.root W.equationPolynomial := (rfl)

/-- The generic coordinate satisfies the model equation. -/
theorem genY_equation (W : Model k g) :
    W.genY ^ 2 + algebraMap (RatFunc k) W.FunctionField
      (algebraMap k[X] (RatFunc k) W.h) * W.genY =
        algebraMap (RatFunc k) W.FunctionField (algebraMap k[X] (RatFunc k) W.f) := by
  have h : aeval W.genY W.equationPolynomial = 0 := by
    rw [genY_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rwa [aeval_equationPolynomial, sub_eq_zero] at h

/-- Completing the square gives the Weierstrass form in every characteristic. -/
theorem sq_two_mul_genY_add (W : Model k g) :
    (2 * W.genY + algebraMap (RatFunc k) W.FunctionField
      (algebraMap k[X] (RatFunc k) W.h)) ^ 2 =
        algebraMap (RatFunc k) W.FunctionField
          (algebraMap k[X] (RatFunc k) W.weierstrassForm) := by
  rw [weierstrassForm_def, map_add, map_mul, map_ofNat, map_pow,
    map_add, map_mul, map_ofNat, map_pow]
  linear_combination 4 * W.genY_equation

/-- The root algebra is finite-dimensional over `k(x)` without any smoothness hypothesis. -/
instance (W : Model k g) : FiniteDimensional (RatFunc k) W.FunctionField :=
  W.monic_equationPolynomial.finite_adjoinRoot

/-- The root algebra has dimension two over `k(x)`. -/
@[simp]
theorem finrank_functionField (W : Model k g) :
    Module.finrank (RatFunc k) W.FunctionField = 2 := by
  calc
    _ = W.equationPolynomial.natDegree := (AdjoinRoot.powerBasis
      W.monic_equationPolynomial.ne_zero).finrank
    _ = 2 := W.natDegree_equationPolynomial

/-- A smooth model has an irreducible equation away from characteristic two, including
at genus zero. The nonconstant separable Weierstrass form cannot be a square in `k(x)`. -/
theorem irreducible_equationPolynomial (W : Model k g) (h2 : (2 : k) ≠ 0) [W.IsSmooth] :
    Irreducible W.equationPolynomial := by
  obtain ⟨hsep, hdeg⟩ := (W.isSmooth_iff_separable h2).mp inferInstance
  apply irreducible_of_degree_le_three_of_not_isRoot
    (by simp [Finset.mem_Icc])
  intro r hr
  have heq : r ^ 2 + algebraMap k[X] (RatFunc k) W.h * r =
      algebraMap k[X] (RatFunc k) W.f := by
    simpa [IsRoot, equationPolynomial_def, sub_eq_zero] using hr
  have hsq : (2 * r + algebraMap k[X] (RatFunc k) W.h) ^ 2 =
      algebraMap k[X] (RatFunc k) W.weierstrassForm := by
    rw [weierstrassForm_def, map_add, map_mul, map_ofNat, map_pow]
    linear_combination 4 * heq
  have hgen : (RatFunc k)⟮2 * r + algebraMap k[X] (RatFunc k) W.h⟯ = ⊤ :=
    Subsingleton.elim _ _
  have h := TauCeti.finrank_ratFunc_eq_two_of_sq_eq hsep.squarefree (by omega) hgen
    (by simpa using hsq)
  simp at h

/-- Smoothness supplies the field structure in characteristic other than two. -/
instance (W : Model k g) [W.IsSmooth] [NeZero (2 : k)] :
    Fact (Irreducible W.equationPolynomial) :=
  ⟨W.irreducible_equationPolynomial (NeZero.ne 2)⟩

section Field

variable (W : Model k g) [Fact (Irreducible W.equationPolynomial)]

/-- Adjoining the generic `y`-coordinate to `k(x)` gives the whole function field. -/
theorem adjoin_genY_eq_top : (RatFunc k)⟮W.genY⟯ = ⊤ := by
  rw [genY_def]
  exact IntermediateField.adjoin_root_eq_top W.equationPolynomial

/-- An irreducible model equation defines an algebraic function field over `k`, in
every characteristic and without a smoothness hypothesis. -/
theorem isFunctionField_functionField : TauCeti.IsFunctionField k W.FunctionField :=
  isFunctionField_iff_functionField.mpr inferInstance

variable [NeZero (2 : k)]

/-- An irreducible model equation is separable over `k(x)` away from characteristic two. -/
instance : Algebra.IsSeparable (RatFunc k) W.FunctionField := by
  apply TauCeti.Algebra.isSeparable_of_finrank_eq_two _ W.finrank_functionField
  simpa only [map_ofNat] using
    (map_ne_zero_iff (algebraMap k (RatFunc k)) (algebraMap k (RatFunc k)).injective).mpr
      (NeZero.ne (2 : k))

/-- Completing the square does not change the generated field when two is invertible. -/
theorem adjoin_two_mul_genY_add_eq_top :
    (RatFunc k)⟮2 * W.genY + algebraMap (RatFunc k) W.FunctionField
      (algebraMap k[X] (RatFunc k) W.h)⟯ = ⊤ := by
  have h2 : (2 : RatFunc k) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap k (RatFunc k)) (algebraMap k (RatFunc k)).injective).mpr
        (NeZero.ne (2 : k))
  rw [IntermediateField.adjoin_simple_add_algebraMap,
    ← map_ofNat (algebraMap (RatFunc k) W.FunctionField) 2, mul_comm,
    IntermediateField.adjoin_simple_mul_algebraMap _ _ h2, adjoin_genY_eq_top]

variable [W.IsSmooth]

/-- The constant field of a smooth model is exactly `k` away from characteristic two.
No rational point is required. -/
theorem isIntegrallyClosedIn_functionField : IsIntegrallyClosedIn k W.FunctionField := by
  obtain ⟨hsep, hdeg⟩ := (W.isSmooth_iff_separable (NeZero.ne 2)).mp inferInstance
  exact TauCeti.isIntegrallyClosedIn_of_sq_eq (NeZero.ne 2) hsep.squarefree (by omega)
    W.adjoin_two_mul_genY_add_eq_top W.sq_two_mul_genY_add

/-- A smooth model has function-field genus `g` away from characteristic two.
This also includes genus zero and genus one. -/
@[simp]
theorem genus_functionField : TauCeti.genus k W.FunctionField = g := by
  obtain ⟨hsep, hdeg⟩ := (W.isSmooth_iff_separable (NeZero.ne 2)).mp inferInstance
  have h := TauCeti.genus_eq_of_sq_eq (NeZero.ne 2) hsep.squarefree (by omega)
    W.adjoin_two_mul_genY_add_eq_top W.sq_two_mul_genY_add
  have := W.natDegree_weierstrassForm_le
  omega

/-- A smooth model of genus at least two defines a hyperelliptic function field
in characteristic other than two. -/
theorem isHyperellipticFunctionField (hg : 2 ≤ g) :
    TauCeti.IsHyperellipticFunctionField k W.FunctionField := by
  obtain ⟨hsep, hdeg⟩ := (W.isSmooth_iff_separable (NeZero.ne 2)).mp inferInstance
  exact TauCeti.isHyperellipticFunctionField_of_sq_eq (NeZero.ne 2) hsep.squarefree (by omega)
    W.adjoin_two_mul_genY_add_eq_top W.sq_two_mul_genY_add

end Field

end TauCeti.HyperellipticCurve.Model
