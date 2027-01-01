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
* `TauCeti.algebraMap_T_eq_one`: if `T` maps to `1`, then so does every power of `T`.
* `TauCeti.map_algebraMap_eq_algebraMap_invert`: an endomorphism of `A` which fixes the
  constants and sends the image of `T` to that of `T⁻¹` restricts to `T ↦ T⁻¹` on the image of
  `R[T;T⁻¹]`.
* `TauCeti.algebraMap_laurentEval_of_eq_one`: if a unit `u` of `R[T;T⁻¹]` maps to `1`, then `p(u)`
  maps to `p(1)`.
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

/-- If `T` maps to `1` in an `R[T;T⁻¹]`-algebra, then so does every power of `T`. -/
theorem algebraMap_T_eq_one (h : algebraMap R[T;T⁻¹] A (T 1) = 1) (n : ℤ) :
    algebraMap R[T;T⁻¹] A (T n) = 1 := by
  have hu : Units.map (algebraMap R[T;T⁻¹] A : R[T;T⁻¹] →* A) (genericUnit R) = 1 :=
    Units.ext (by simpa [genericUnit_val] using h)
  have hn := congrArg Units.val (map_zpow (Units.map (algebraMap R[T;T⁻¹] A : R[T;T⁻¹] →* A))
    (genericUnit R) n)
  rwa [hu, one_zpow, Units.val_one, Units.coe_map, genericUnit_zpow_val] at hn

/-- Let `σ` be an endomorphism of an algebra `A` over `R[T;T⁻¹]`. If `σ` fixes the image of `R` and
sends the image of `T` to the image of `T⁻¹`, then it restricts to `T ↦ T⁻¹` on the image of
`R[T;T⁻¹]`. -/
theorem map_algebraMap_eq_algebraMap_invert {σ : A →+* A}
    (hC : ∀ r, σ (algebraMap R[T;T⁻¹] A (C r)) = algebraMap R[T;T⁻¹] A (C r))
    (hT : σ (algebraMap R[T;T⁻¹] A (T 1)) = algebraMap R[T;T⁻¹] A (T (-1))) (p : R[T;T⁻¹]) :
    σ (algebraMap R[T;T⁻¹] A p) = algebraMap R[T;T⁻¹] A (invert p) := by
  have h : σ.comp (algebraMap R[T;T⁻¹] A) =
      (algebraMap R[T;T⁻¹] A).comp (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv.toRingHom :=
    LaurentPolynomial.ringHom_ext' (RingHom.ext fun r => by simpa using hC r) (by simpa using hT)
  exact DFunLike.congr_fun h p

/-- If `T` maps to `1` in an `R[T;T⁻¹]`-algebra, then so does every power of the unit `T`. The
exponent is a natural number; for integer powers of `T` see `TauCeti.algebraMap_T_eq_one`. -/
theorem algebraMap_genericUnit_pow_eq_one (h : algebraMap R[T;T⁻¹] A (T 1) = 1) (n : ℕ) :
    algebraMap R[T;T⁻¹] A (genericUnit R ^ n : R[T;T⁻¹]ˣ) = 1 := by
  rw [Units.val_pow_eq_pow_val, genericUnit_val, map_pow, h, one_pow]

/-- If a unit `u` of `R[T;T⁻¹]` maps to `1` in an `R[T;T⁻¹]`-algebra, then `p(u)` maps to `p(1)`,
for every Laurent polynomial `p` over `R`. -/
theorem algebraMap_laurentEval_of_eq_one [Algebra R A] [IsScalarTower R R[T;T⁻¹] A]
    {u : R[T;T⁻¹]ˣ} (hu : algebraMap R[T;T⁻¹] A u = 1) (p : R[T;T⁻¹]) :
    algebraMap R[T;T⁻¹] A (laurentEval u p) = laurentEval (1 : Aˣ) p := by
  have h : Units.map (IsScalarTower.toAlgHom R R[T;T⁻¹] A : R[T;T⁻¹] →* A) u = 1 :=
    Units.ext (by simpa using hu)
  rw [← h, ← comp_laurentEval, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]

end TauCeti
