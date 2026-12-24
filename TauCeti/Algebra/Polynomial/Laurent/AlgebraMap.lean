/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# The structure map of an algebra over Laurent polynomials

Let `A` be an algebra over `R[T;T⁻¹]`, with the compatible `R`-algebra structure. Its structure map
`R[T;T⁻¹] → A` is determined by the `R`-algebra structure and the image of `T`, which is a unit.

## Main results

* `TauCeti.algebraMap_eq_laurentEval`: the structure map is evaluation at the image of `T`.
* `TauCeti.algebraMap_laurentEval_genericUnit_pow_eq`: evaluation at `T^d`, followed by the
  structure map, is evaluation at the `d`-th power of the image of `T`.
* `TauCeti.algebraMap_T_eq_one`: if `T` maps to `1`, then so does every power of `T`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R[T;T⁻¹] A]

/-- If `T` maps to the unit `u` of an `R[T;T⁻¹]`-algebra `A`, then the structure map
`R[T;T⁻¹] → A` is evaluation at `u`. -/
theorem algebraMap_eq_laurentEval [Algebra R A] [IsScalarTower R R[T;T⁻¹] A] (u : Aˣ)
    (h : algebraMap R[T;T⁻¹] A (T 1) = u) (p : R[T;T⁻¹]) :
    algebraMap R[T;T⁻¹] A p = laurentEval u p :=
  DFunLike.congr_fun (laurentEval_unique u (IsScalarTower.toAlgHom R R[T;T⁻¹] A) h) p

/-- If `T` maps to the unit `u` of an `R[T;T⁻¹]`-algebra `A`, then evaluation at `T^d` in
`R[T;T⁻¹]`, followed by the structure map `R[T;T⁻¹] → A`, is evaluation at `u^d`. -/
theorem algebraMap_laurentEval_genericUnit_pow_eq [Algebra R A] [IsScalarTower R R[T;T⁻¹] A]
    (u : Aˣ) (h : algebraMap R[T;T⁻¹] A (T 1) = u) (d : ℕ) (p : R[T;T⁻¹]) :
    algebraMap R[T;T⁻¹] A (laurentEval (genericUnit R ^ d) p) = laurentEval (u ^ d) p := by
  have hu : Units.map (laurentEval (R := R) u : R[T;T⁻¹] →* A) (genericUnit R ^ d) = u ^ d :=
    Units.ext (by simp)
  rw [algebraMap_eq_laurentEval u h, ← AlgHom.comp_apply, comp_laurentEval, hu]

/-- If `T` maps to `1` in an `R[T;T⁻¹]`-algebra, then so does every power of `T`. -/
theorem algebraMap_T_eq_one (h : algebraMap R[T;T⁻¹] A (T 1) = 1) (n : ℤ) :
    algebraMap R[T;T⁻¹] A (T n) = 1 := by
  have hu : Units.map (algebraMap R[T;T⁻¹] A : R[T;T⁻¹] →* A) (genericUnit R) = 1 :=
    Units.ext (by simpa [genericUnit_val] using h)
  have hn := congrArg Units.val (map_zpow (Units.map (algebraMap R[T;T⁻¹] A : R[T;T⁻¹] →* A))
    (genericUnit R) n)
  rwa [hu, one_zpow, Units.val_one, Units.coe_map, genericUnit_zpow_val] at hn

end TauCeti
