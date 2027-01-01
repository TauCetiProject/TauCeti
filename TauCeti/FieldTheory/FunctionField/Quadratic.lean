/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.Squarefree.Basic
import TauCeti.FieldTheory.Kummer.Quadratic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Quadratic function fields `y² = f`

Let `K` be a field. Every quadratic extension of the rational function field `K(t)` with
`2 ≠ 0` in `K` is `L_f = K(t)[y] / (y² - f)` for a squarefree polynomial `f ∈ K[t]`
(`TauCeti.exists_squarefree_sq_eq_of_finrank_ratFunc_eq_two`). This file sets up these algebras in
Kummer form.

* `Polynomial.quadraticPoly f` is `y² - f` over `K(t)` and `Polynomial.QuadraticFunctionField f` is
  `L_f = AdjoinRoot (y² - f)`, a `K(t)`-algebra of dimension two. It is a field exactly when `f` is
  not a square (`Polynomial.irreducible_quadraticPoly_iff`), in particular when `f` has odd degree
  (`Polynomial.irreducible_quadraticPoly`).
* For `h = 0` this is the algebra `TauCeti.HyperellipticCurve.Model.FunctionField` of the model
  `y² = f`; that carrier fixes a genus bound on `deg f` and writes the equation as `Y² + h Y - f`,
  whereas `L_f` here is indexed by `f` alone, in the Kummer form `Y² - f` that the isomorphism
  criterion `TauCeti.nonempty_algEquiv_adjoinRoot_X_sq_sub_C_iff` is stated for.
* Away from characteristic two, two squarefree polynomials give `K(t)`-isomorphic algebras exactly
  when they differ by a square constant (`Polynomial.nonempty_algEquiv_quadraticFunctionField_iff`).
-/

public section

open Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The polynomial `y² - f` over the rational function field `K(t)`, for `f ∈ K[t]`. -/
noncomputable def quadraticPoly (f : K[X]) : (RatFunc K)[X] :=
  X ^ 2 - C (algebraMap K[X] (RatFunc K) f)

/-- The defining formula of `Polynomial.quadraticPoly`. -/
theorem quadraticPoly_def (f : K[X]) :
    quadraticPoly f = X ^ 2 - C (algebraMap K[X] (RatFunc K) f) := (rfl)

theorem monic_quadraticPoly (f : K[X]) : (quadraticPoly f).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

@[simp]
theorem natDegree_quadraticPoly (f : K[X]) : (quadraticPoly f).natDegree = 2 :=
  natDegree_X_pow_sub_C _

/-- `y² - f` is irreducible over `K(t)` exactly when `f` is not a square in `K[t]`. -/
theorem irreducible_quadraticPoly_iff {f : K[X]} :
    Irreducible (quadraticPoly f) ↔ ¬IsSquare f := by
  rw [quadraticPoly, irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two,
    ← IsIntegrallyClosedIn.isSquare_algebraMap_iff (A := RatFunc K)]
  simp only [IsSquare, sq, ne_eq, not_exists]
  exact ⟨fun h b hb ↦ h b hb.symm, fun h b hb ↦ h b hb.symm⟩

/-- **`y² - f` is irreducible for `f` of odd degree**, since a square has even degree. -/
theorem irreducible_quadraticPoly {f : K[X]} (hf : Odd f.natDegree) :
    Irreducible (quadraticPoly f) := by
  refine irreducible_quadraticPoly_iff.mpr fun ⟨g, hg⟩ ↦ ?_
  rcases eq_or_ne g 0 with rfl | hg0
  · simp_all
  · rw [hg, natDegree_mul hg0 hg0] at hf
    exact Nat.not_even_iff_odd.mpr hf ⟨_, rfl⟩

/-- The quadratic `K(t)`-algebra `L_f = K(t)[y] / (y² - f)`. It is a field when `f` is not a square
(`Polynomial.irreducible_quadraticPoly_iff`); the instance `AdjoinRoot.instField` applies once the
irreducibility is supplied as a `Fact`. -/
abbrev QuadraticFunctionField (f : K[X]) : Type _ :=
  AdjoinRoot (quadraticPoly f)

/-- The generator `y` of `L_f` is a square root of `f`. -/
theorem root_quadraticPoly_sq (f : K[X]) :
    AdjoinRoot.root (quadraticPoly f) ^ 2 =
      algebraMap (RatFunc K) (QuadraticFunctionField f) (algebraMap K[X] (RatFunc K) f) := by
  rw [AdjoinRoot.algebraMap_eq]
  exact root_X_pow_sub_C_pow 2 _

/-- `L_f` is a quadratic extension: it has dimension two over `K(t)`. -/
@[simp]
theorem finrank_quadraticFunctionField (f : K[X]) :
    Module.finrank (RatFunc K) (QuadraticFunctionField f) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_quadraticPoly f)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_quadraticPoly]

/-- **Isomorphism criterion for quadratic function fields.** Away from characteristic two, for
squarefree `f, g ∈ K[t]` the algebras `K(t)[y] / (y² - f)` and `K(t)[y] / (y² - g)` are
`K(t)`-isomorphic if and only if `g = u² f` for some nonzero constant `u`. -/
theorem nonempty_algEquiv_quadraticFunctionField_iff [NeZero (2 : K)] {f g : K[X]}
    (hf : Squarefree f) (hg : Squarefree g) :
    Nonempty (QuadraticFunctionField f ≃ₐ[RatFunc K] QuadraticFunctionField g) ↔
      ∃ u : Kˣ, g = C ((u : K) ^ 2) * f := by
  have : NeZero (2 : RatFunc K) := NeZero.nat_of_injective (n := 2)
    (f := algebraMap K (RatFunc K)) (algebraMap K (RatFunc K)).injective
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  rw [← hf.isSquare_mul_iff_exists_eq_C_sq_mul hg,
    ← IsIntegrallyClosedIn.isSquare_algebraMap_iff (A := RatFunc K), map_mul]
  exact TauCeti.nonempty_algEquiv_adjoinRoot_X_sq_sub_C_iff
    ((map_ne_zero_iff _ hinj).mpr hf.ne_zero) ((map_ne_zero_iff _ hinj).mpr hg.ne_zero)

end Polynomial
