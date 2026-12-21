/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.AlgHom
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Splitting quadratic algebras

A quadratic algebra whose defining polynomial has roots `r` and `s` with unit difference
is isomorphic to `R × R`. The two coordinates evaluate its generator at those roots.
The construction reuses Mathlib's change of generator and the elementary splitting of
`QuadraticAlgebra R 0 1`, whose generator is idempotent.

When `2` is invertible and `a` is the square of a unit `u`, the roots of
`QuadraticAlgebra R a 0` are `u` and `-u`. Its inverse splitting uses the half-sum and
rescaled half-difference. None of these maps requires a field hypothesis on `R`. Under any
injective `R`-algebra map `QuadraticAlgebra R a b →ₐ[R] R × R`, the norm becomes the product of
the two coordinates, the trace becomes their sum, and the quadratic involution exchanges them.
-/

public section

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The quadratic algebra with an idempotent generator is the product algebra. -/
def algEquivProdOfIdempotent : QuadraticAlgebra R 0 1 ≃ₐ[R] R × R where
  toFun z := (z.re + z.im, z.re)
  invFun z := ⟨z.2, z.1 - z.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext <;> simp
    ring
  map_add' z w := by
    ext <;> simp
    ring
  map_smul' r z := by ext <;> simp [mul_add]

/-- Evaluation of the idempotent-generator algebra at the roots `1` and `0`. -/
@[simp]
theorem algEquivProdOfIdempotent_apply (z : QuadraticAlgebra R 0 1) :
    algEquivProdOfIdempotent z = (z.re + z.im, z.re) := by
  simp [algEquivProdOfIdempotent]

/-- The inverse idempotent splitting recovers the constant and generator coefficients. -/
@[simp]
theorem algEquivProdOfIdempotent_symm_apply (z : R × R) :
    (algEquivProdOfIdempotent (R := R)).symm z = ⟨z.2, z.1 - z.2⟩ := by
  simp [algEquivProdOfIdempotent]

/-- A quadratic algebra splits by evaluation at two roots whose difference is a unit `d`. -/
def algEquivProdOfRoots {a b : R} (r s : R)
    (d : Rˣ) (hd : (d : R) = r - s) (ha : a = -(r * s)) (hb : b = r + s) :
    QuadraticAlgebra R a b ≃ₐ[R] R × R :=
  (changeGeneratorEquiv 0 1 d s
    (by rw [hd, ha]; ring) (by rw [hd, hb]; ring)).trans
    algEquivProdOfIdempotent

/-- Splitting evaluates each element at the two roots. -/
@[simp]
theorem algEquivProdOfRoots_apply {a b : R} (r s : R)
    (d : Rˣ) (hd : (d : R) = r - s) (ha : a = -(r * s)) (hb : b = r + s)
    (z : QuadraticAlgebra R a b) :
    algEquivProdOfRoots r s d hd ha hb z = (z.re + r * z.im, z.re + s * z.im) := by
  ext <;> simp [algEquivProdOfRoots, hd] <;> ring

/-- The inverse splitting divides the coordinate difference and interpolation numerator by
the unit root difference. -/
@[simp]
theorem algEquivProdOfRoots_symm_apply {a b : R} (r s : R)
    (d : Rˣ) (hd : (d : R) = r - s) (ha : a = -(r * s)) (hb : b = r + s) (z : R × R) :
    (algEquivProdOfRoots r s d hd ha hb).symm z =
      ⟨(r * z.2 - s * z.1) * (d⁻¹ : Rˣ), (z.1 - z.2) * (d⁻¹ : Rˣ)⟩ := by
  rw [AlgEquiv.symm_apply_eq, algEquivProdOfRoots_apply]
  have hmul : (r - s) * (d⁻¹ : Rˣ) = 1 := by rw [← hd, Units.mul_inv]
  ext
  · linear_combination -z.1 * hmul
  · linear_combination -z.2 * hmul

/-- With `2` invertible, `QuadraticAlgebra R a 0` with `a = u²` for a unit `u` splits by
sending its square-root generator to `(u, -u)`. -/
def algEquivProdOfSq [Invertible (2 : R)] {a : R}
    (u : Rˣ) (ha : a = (u : R) ^ 2) : QuadraticAlgebra R a 0 ≃ₐ[R] R × R :=
  algEquivProdOfRoots (u : R) (-(u : R)) (unitOfInvertible (2 : R) * u)
    (by rw [Units.val_mul, val_unitOfInvertible]; ring) (by rw [ha]; ring) (by ring)

/-- The unit-square specialization evaluates at the two opposite square roots. -/
@[simp]
theorem algEquivProdOfSq_apply [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : QuadraticAlgebra R a 0) :
    algEquivProdOfSq u ha z = (z.re + (u : R) * z.im, z.re - (u : R) * z.im) := by
  simp [algEquivProdOfSq, sub_eq_add_neg]

/-- The inverse splitting map recovers the half-sum and rescaled half-difference. -/
@[simp]
theorem algEquivProdOfSq_symm_apply [Invertible (2 : R)] {a : R} (u : Rˣ)
    (ha : a = (u : R) ^ 2) (z : R × R) :
    (algEquivProdOfSq u ha).symm z =
      ⟨⅟(2 : R) * (z.1 + z.2), (u⁻¹ : Rˣ) * ⅟(2 : R) * (z.1 - z.2)⟩ := by
  rw [algEquivProdOfSq, algEquivProdOfRoots_symm_apply]
  have hmul : (u : R) * (u⁻¹ : Rˣ) = 1 := Units.mul_inv u
  have hinv : (((unitOfInvertible (2 : R) * u)⁻¹ : Rˣ) : R) = (u⁻¹ : Rˣ) * ⅟(2 : R) := by
    rw [mul_inv_rev, Units.val_mul, val_inv_unitOfInvertible]
  ext
  · dsimp only
    rw [hinv]
    linear_combination ⅟(2 : R) * (z.1 + z.2) * hmul
  · dsimp only
    rw [hinv]
    ring

/-- Under any injective `R`-algebra map `QuadraticAlgebra R a b →ₐ[R] R × R`, the norm is the
product of the two coordinates. -/
theorem norm_eq_fst_mul_snd_of_algHom_prod {F : Type*} {a b : R}
    [FunLike F (QuadraticAlgebra R a b) (R × R)]
    [AlgHomClass F R (QuadraticAlgebra R a b) (R × R)]
    (f : F) (hf : Function.Injective f) (z : QuadraticAlgebra R a b) :
    norm z = (f z).1 * (f z).2 := by
  let g : QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra R 0 1 :=
    algEquivProdOfIdempotent.symm.toAlgHom.comp (AlgHom.ofClass f)
  rw [← norm_algHom g (algEquivProdOfIdempotent.symm.injective.comp hf) z]
  simp [g, norm_def]
  ring

/-- Under any injective `R`-algebra map `QuadraticAlgebra R a b →ₐ[R] R × R`, the trace is the
sum of the two coordinates. -/
theorem trace_eq_fst_add_snd_of_algHom_prod {F : Type*} {a b : R}
    [FunLike F (QuadraticAlgebra R a b) (R × R)]
    [AlgHomClass F R (QuadraticAlgebra R a b) (R × R)]
    (f : F) (hf : Function.Injective f) (z : QuadraticAlgebra R a b) :
    trace z = (f z).1 + (f z).2 := by
  let g : QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra R 0 1 :=
    algEquivProdOfIdempotent.symm.toAlgHom.comp (AlgHom.ofClass f)
  rw [← trace_algHom g (algEquivProdOfIdempotent.symm.injective.comp hf) z]
  simp [g, trace_def]
  ring

/-- Any injective `R`-algebra map `QuadraticAlgebra R a b →ₐ[R] R × R` turns the quadratic
involution into exchanging the two factors. -/
@[simp]
theorem algHom_prod_star_eq_swap {F : Type*} {a b : R}
    [FunLike F (QuadraticAlgebra R a b) (R × R)]
    [AlgHomClass F R (QuadraticAlgebra R a b) (R × R)]
    (f : F) (hf : Function.Injective f) (z : QuadraticAlgebra R a b) :
    f (star z) = (f z).swap := by
  let g : QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra R 0 1 :=
    algEquivProdOfIdempotent.symm.toAlgHom.comp (AlgHom.ofClass f)
  have h := congrArg algEquivProdOfIdempotent
    (algHom_star g (algEquivProdOfIdempotent.symm.injective.comp hf) z)
  simpa [g, Prod.swap] using h

end QuadraticAlgebra
