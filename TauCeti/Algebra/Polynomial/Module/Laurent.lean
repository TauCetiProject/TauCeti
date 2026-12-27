/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Polynomial.Module.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.Algebra.Polynomial.Module.TensorProduct

/-!
# Laurent modules as localizations of polynomial modules

For a module `M` over a commutative ring `R`, the Laurent module `M[T,T⁻¹]` is
`R[T;T⁻¹] ⊗[R] M`. The map `PolynomialModule.toLaurent R M : M[X] → M[T,T⁻¹]`, which sends `m Xⁿ` to
`Tⁿ ⊗ m`, is `R[X]`-linear and exhibits `M[T,T⁻¹]` as the localization of the polynomial module
`M[X]` at the powers of `X`. So a polynomial that acts injectively on `M[X]` acts injectively on
`M[T,T⁻¹]`. In particular `T ^ m - 1` acts injectively for every `m ≠ 0`, whatever torsion `M` has,
and the derived quotients of `M[T,T⁻¹]` by these elements are the ordinary ones. For `m = 0` this
fails for every `M ≠ 0`.

## Main definitions

* `PolynomialModule.toLaurent R M`: the `R[X]`-linear map `M[X] → R[T;T⁻¹] ⊗[R] M`.

## Main results

* `IsLocalizedModule (.powers X) (PolynomialModule.toLaurent R M)`: an instance.
* `PolynomialModule.toLaurent_map`: the map is natural in `M`.
* `PolynomialModule.toLaurent_injective`: the map is injective.
* `IsSMulRegular.toLaurent`: polynomials acting injectively on `M[X]` act
  injectively on `M[T,T⁻¹]`.
* `TauCeti.isSMulRegular_T_sub_one`: `T ^ m - 1` acts injectively on `M[T,T⁻¹]` for
  `m ≠ 0`.
-/

public section

open LaurentPolynomial Polynomial TensorProduct

namespace PolynomialModule

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The `R[X]`-linear map from the polynomial module `M[X]` to the Laurent module
`M[T,T⁻¹] = R[T;T⁻¹] ⊗[R] M`, sending `m Xⁿ` to `Tⁿ ⊗ m`. -/
noncomputable def toLaurent : PolynomialModule R M →ₗ[R[X]] R[T;T⁻¹] ⊗[R] M :=
  (AlgebraTensorModule.rTensor R M (Algebra.linearMap R[X] R[T;T⁻¹])).comp
    (polynomialTensorProductLEquivPolynomialModule R M).symm.toLinearMap

variable {R M}

/-- The map to the Laurent module sends `m Xⁿ` to `Tⁿ ⊗ m`. -/
@[simp]
theorem toLaurent_single (n : ℕ) (m : M) :
    toLaurent R M (single R n m) = T n ⊗ₜ m := by
  have : single R n m =
      polynomialTensorProductLEquivPolynomialModule R M ((X ^ n : R[X]) ⊗ₜ m) := by
    rw [polynomialTensorProductLEquivPolynomialModule_tmul, X_pow_eq_monomial,
      monomial_smul_single, add_zero, one_smul]
  rw [toLaurent, LinearMap.comp_apply, this, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  simp

/-- The map to the Laurent module is natural in the coefficient module: it commutes with the maps
induced by an `R`-linear map `φ : M → M'`. -/
@[simp]
theorem toLaurent_map {M' : Type*} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (v : PolynomialModule R M) :
    toLaurent R M' (map R φ v) = φ.lTensor R[T;T⁻¹] (toLaurent R M v) := by
  induction v using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n m => simp

/-- The Laurent module `M[T,T⁻¹]` is the localization of `M[X]` at the powers of `X`. -/
instance : IsLocalizedModule (.powers (X : R[X])) (toLaurent R M) := by
  have : IsLocalizedModule (.powers (X : R[X])) (Algebra.linearMap R[X] R[T;T⁻¹]) := inferInstance
  unfold toLaurent
  infer_instance

/-- The map from the polynomial module to the Laurent module is injective. -/
theorem toLaurent_injective : Function.Injective (toLaurent R M) :=
  (IsLocalizedModule.injective_iff_isRegular (.powers (X : R[X])) _).2 <| by
    rintro ⟨_, n, rfl⟩
    exact isSMulRegular_of_monic (monic_X_pow n)

end PolynomialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A polynomial that acts injectively on `M[X]` acts injectively on `M[T,T⁻¹]`. -/
theorem IsSMulRegular.toLaurent {p : R[X]} (hp : IsSMulRegular (PolynomialModule R M) p) :
    IsSMulRegular (R[T;T⁻¹] ⊗[R] M) (Polynomial.toLaurent p) :=
  hp.of_isLocalizedModule R[T;T⁻¹] (.powers (X : R[X])) (PolynomialModule.toLaurent R M)

namespace TauCeti

/-- For `m ≠ 0`, multiplication by `T ^ m - 1` is injective on `M[T,T⁻¹]`, for every module `M`. -/
theorem isSMulRegular_T_sub_one {m : ℤ} (hm : m ≠ 0) :
    IsSMulRegular (R[T;T⁻¹] ⊗[R] M) (T m - 1 : R[T;T⁻¹]) := by
  have h (n : ℕ) (hn : n ≠ 0) : IsSMulRegular (R[T;T⁻¹] ⊗[R] M) (T n - 1 : R[T;T⁻¹]) := by
    simpa using (PolynomialModule.isSMulRegular_X_pow_sub_one (R := R) (M := M)
      (Nat.pos_of_ne_zero hn)).toLaurent
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact h n (by simpa using hm)
  · refine IsSMulRegular.of_mul (a := -T (n : ℤ)) ?_
    have : (-T (n : ℤ) * (T (-n) - 1) : R[T;T⁻¹]) = T n - 1 := by
      rw [mul_sub, neg_mul, ← T_add, add_neg_cancel, T_zero]; ring
    rw [this]
    exact h n (by simpa using hm)

end TauCeti
