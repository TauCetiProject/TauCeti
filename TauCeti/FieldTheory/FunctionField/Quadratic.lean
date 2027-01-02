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
import TauCeti.Algebra.QuadraticAlgebra.AdjoinRoot
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.FieldTheory.RatFunc.Polynomial.Separated
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Localization.NumDen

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
  whereas `L_f` here is indexed by `f` alone, in the Kummer form `Y² - f`.
* Away from characteristic two, two squarefree polynomials give `K(t)`-isomorphic algebras exactly
  when they differ by a square constant (`Polynomial.nonempty_algEquiv_quadraticFunctionField_iff`).
  This is the classification `QuadraticAlgebra.nonempty_algEquiv_iff_exists_eq_sq_mul` of the
  algebras `K(t)(√d)` up to unit squares, read for squarefree polynomials `d`.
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
  rw [quadraticPoly, irreducible_X_sq_sub_C_iff_not_isSquare,
    IsIntegrallyClosedIn.isSquare_algebraMap_iff]

/-- **`y² - f` is irreducible for `f` of odd degree.** -/
theorem irreducible_quadraticPoly {f : K[X]} (hf : Odd f.natDegree) :
    Irreducible (quadraticPoly f) :=
  TauCeti.irreducible_X_pow_sub_C_algebraMap_ratFunc_of_coprime_natDegree two_ne_zero
    hf.coprime_two_left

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
  -- `L_h` is the two-coordinate model `K(t)(√h)`, classified by `h` up to squares of `K(t)ˣ`.
  have e (h : K[X]) : Nonempty (QuadraticFunctionField h ≃ₐ[RatFunc K]
      QuadraticAlgebra (RatFunc K) (algebraMap K[X] (RatFunc K) h) 0) := by
    have σ := (TauCeti.QuadraticAlgebra.equivAdjoinRoot (-algebraMap K[X] (RatFunc K) h) 0).symm
    rw [neg_neg, neg_zero, C_0, zero_mul, add_zero, C_neg, ← sub_eq_add_neg,
      ← quadraticPoly_def] at σ
    exact ⟨σ⟩
  obtain ⟨ef⟩ := e f
  obtain ⟨eg⟩ := e g
  rw [(AlgEquiv.equivCongr ef eg).nonempty_congr,
    QuadraticAlgebra.nonempty_algEquiv_iff_exists_eq_sq_mul (.of_ne_zero two_ne_zero)]
  constructor
  · rintro ⟨u, hu⟩
    -- A square ratio of squarefree polynomials is the square of a constant.
    obtain ⟨v, hv, hvu⟩ := IsFractionRing.exists_isUnit_algebraMap_eq_of_sq_mul_eq hg hf hu.symm
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hv
    have hfg : f = C c ^ 2 * g := IsFractionRing.injective K[X] (RatFunc K) (by
      rw [hu, ← hvu, map_mul, map_pow])
    refine ⟨hc.unit⁻¹, ?_⟩
    rw [hfg, ← C_pow, ← mul_assoc, ← C_mul, ← mul_pow, hc.val_inv_mul, one_pow, C_1, one_mul]
  · rintro ⟨u, rfl⟩
    refine ⟨Units.map (algebraMap K (RatFunc K)).toMonoidHom u⁻¹, ?_⟩
    simp

end Polynomial
