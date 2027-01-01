/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
public import TauCeti.Algebra.QuadraticAlgebra.AdjoinRoot
public import TauCeti.Algebra.Polynomial.Coeff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The rank-two Frobenius algebras `A_{h,t}` of equivariant Khovanov homology

For a commutative ring `R` and `h t : R`, Khovanov's rank-two Frobenius algebra is
`A_{h,t} = R[X]/(X² - hX - t)`, with trace `ε(1) = 0`, `ε(X) = 1`. Equivariant Khovanov
homology puts a copy of `A_{h,t}` on every circle of every resolution of a link diagram, merging
circles by multiplication and splitting them by the comultiplication `Δ`. The specializations
`(h, t) = (0, 0)`, `(0, 1)` and `(1, 0)` are Khovanov's original theory, Lee's theory and
Bar-Natan's theory.

Here `TauCeti.Khovanov.EquivariantAlgebra R h t` is a type synonym of
`AdjoinRoot (X ^ 2 - C h * X - C t)`, and its trace is the last-coefficient functional
`AdjoinRoot.lastCoeff`. The Frobenius coalgebra structure is the one reconstructed from this
trace, `AdjoinRoot.lastCoeffCoalgebra`. It is an instance on the synonym only: `AdjoinRoot`
itself carries no coalgebra structure. No hypothesis on `R`, `h` or `t` is needed.

## Main definitions

* `TauCeti.Khovanov.EquivariantAlgebra R h t`: the algebra `A_{h,t}`, with its generator
  `EquivariantAlgebra.X`, its universal property `EquivariantAlgebra.lift`, and its basis
  `EquivariantAlgebra.basis`, which is `1, X`.
* The instance `Coalgebra R (EquivariantAlgebra R h t)`, with counit the trace `ε`; it satisfies
  the Frobenius law (`Coalgebra.IsFrobenius`) and, being commutative, is cocommutative.

## Main results

* `EquivariantAlgebra.X_sq`: the relation `X² = hX + t`.
* `EquivariantAlgebra.toMatrix₂_basis_mul_compr₂_counit` and
  `EquivariantAlgebra.det_toMatrix₂_basis_mul_compr₂_counit`: the Gram matrix of the trace pairing
  in the basis `1, X` is `[[0, 1], [1, h]]`, of determinant `-1`.
* `EquivariantAlgebra.traceDualBasis_zero`, `EquivariantAlgebra.traceDualBasis_one`: the
  trace-dual basis of `1, X` is `X - h, 1`.
* `EquivariantAlgebra.comul_one`, `EquivariantAlgebra.comul_X`: the comultiplication
  `Δ(1) = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and `Δ(X) = X ⊗ X + t (1 ⊗ 1)`.
* `EquivariantAlgebra.counit_mul_X_sub_smul_one_add_counit_smul_X`: the neck-cutting identity
  `a = ε(a(X - h)) 1 + ε(a) X`.
* `EquivariantAlgebra.handleElem_eq`, `EquivariantAlgebra.handleOp_X`,
  `EquivariantAlgebra.handleElem_sq`, `EquivariantAlgebra.counit_handleElem`: the handle element
  `mΔ(1) = 2X - h`, `mΔ(X) = hX + 2t`, `(2X - h)² = h² + 4t`, and the torus value `ε(2X - h) = 2`.

The `A`-bilinearity `Δ(ab) = (a ⊗ 1)Δ(b) = (1 ⊗ b)Δ(a)` holds in every Frobenius algebra:
`Coalgebra.IsFrobenius.comul_mul_left` and `Coalgebra.IsFrobenius.comul_mul_right`.

## References

* M. Khovanov, *Link homology and Frobenius extensions*, Fund. Math. 190 (2006), 179–190,
  formula (5) and Proposition 5 (numbering of arXiv:math/0411447v2).
-/

public section

noncomputable section

open scoped Polynomial TensorProduct

namespace TauCeti.Khovanov

variable (R : Type*) [CommRing R] (h t : R)

/-- Khovanov's rank-two Frobenius algebra `A_{h,t} = R[X]/(X² - hX - t)`, a type synonym of
`AdjoinRoot (X ^ 2 - C h * X - C t)`. Its Frobenius coalgebra structure, with trace
`ε(1) = 0`, `ε(X) = 1`, is an instance on the synonym only. The definition and its ring and
algebra structures are exposed, so that they agree by definition with those of `AdjoinRoot`
(for instance the `ℤ`-algebra structure when `R = ℤ`); use `EquivariantAlgebra.equivAdjoinRoot`
to move between the two. -/
@[expose] def EquivariantAlgebra : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t : R[X])

namespace EquivariantAlgebra

instance : CommRing (EquivariantAlgebra R h t) :=
  inferInstanceAs (CommRing (AdjoinRoot _))

instance : Algebra R (EquivariantAlgebra R h t) :=
  inferInstanceAs (Algebra R (AdjoinRoot _))

/-- The identification of `A_{h,t}` with the polynomial quotient it is a synonym of. -/
def equivAdjoinRoot : EquivariantAlgebra R h t ≃ₐ[R]
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t : R[X]) :=
  AlgEquiv.refl

/-- The generator `X` of `A_{h,t}`, the class of the variable. -/
def X : EquivariantAlgebra R h t := (equivAdjoinRoot R h t).symm (AdjoinRoot.root _)

@[simp] theorem equivAdjoinRoot_X : equivAdjoinRoot R h t (X R h t) = AdjoinRoot.root _ :=
  (equivAdjoinRoot R h t).apply_symm_apply _

@[simp] theorem equivAdjoinRoot_symm_root :
    (equivAdjoinRoot R h t).symm (AdjoinRoot.root _) = X R h t := (rfl)

/-- **The defining relation** `X² = hX + t` of `A_{h,t}`. -/
theorem X_sq :
    X R h t ^ 2 = algebraMap R _ h * X R h t + algebraMap R (EquivariantAlgebra R h t) t := by
  apply (equivAdjoinRoot R h t).injective
  have hr := AdjoinRoot.eval₂_root
    (Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t : R[X])
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at hr
  simp only [map_pow, map_add, map_mul, AlgEquiv.commutes, equivAdjoinRoot_X,
    AdjoinRoot.algebraMap_eq]
  linear_combination hr

/-! ### The universal property -/

section Lift

variable {R h t} {S : Type*} [CommRing S] [Algebra R S]

/-- **The universal property of `A_{h,t}`**: an element `x` of an `R`-algebra `S` with
`x² = hx + t` determines the `R`-algebra map `A_{h,t} → S` sending `X` to `x`. -/
def lift (x : S) (hx : x ^ 2 = algebraMap R S h * x + algebraMap R S t) :
    EquivariantAlgebra R h t →ₐ[R] S :=
  (AdjoinRoot.liftAlgHom _ (Algebra.ofId R S) x (by
    simp only [Algebra.toRingHom_ofId, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    linear_combination hx)).comp (equivAdjoinRoot R h t).toAlgHom

@[simp] theorem lift_X (x : S) (hx : x ^ 2 = algebraMap R S h * x + algebraMap R S t) :
    lift x hx (X R h t) = x := by
  simp [lift]

end Lift

/-- Two `R`-algebra maps out of `A_{h,t}` agreeing on `X` are equal. -/
@[ext] theorem algHom_ext {R : Type*} [CommRing R] {h t : R} {S : Type*} [Semiring S]
    [Algebra R S] {f g : EquivariantAlgebra R h t →ₐ[R] S}
    (hfg : f (X R h t) = g (X R h t)) : f = g := by
  have : f.comp (equivAdjoinRoot R h t).symm.toAlgHom =
      g.comp (equivAdjoinRoot R h t).symm.toAlgHom :=
    AdjoinRoot.algHom_ext (by simpa using hfg)
  ext a
  simpa using AlgHom.congr_fun this (equivAdjoinRoot R h t a)

/-! ### The basis `1, X` -/

private theorem relation_eq :
    (Polynomial.X ^ 2 + Polynomial.C (-h) * Polynomial.X + Polynomial.C (-t) : R[X]) =
      Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t := by
  simp only [Polynomial.C_neg]
  ring

/-- The basis `1, X` of `A_{h,t}` over `R`. -/
def basis : Module.Basis (Fin 2) R (EquivariantAlgebra R h t) :=
  (QuadraticAlgebra.adjoinRootBasis (-t) (-h)).map
    ((AdjoinRoot.algEquivOfEq R _ _ (relation_eq R h t)).trans
      (equivAdjoinRoot R h t).symm).toLinearEquiv

@[simp] theorem basis_zero : basis R h t 0 = 1 := by
  simp [basis]

@[simp] theorem basis_one : basis R h t 1 = X R h t := by
  simp [basis, AdjoinRoot.algEquivOfEq_root]

theorem coe_basis : ⇑(basis R h t) = ![1, X R h t] := by
  ext i
  fin_cases i <;> simp

@[simp] theorem basis_repr_one : (basis R h t).repr 1 = Finsupp.single 0 1 := by
  rw [← basis_zero, Module.Basis.repr_self]

@[simp] theorem basis_repr_X : (basis R h t).repr (X R h t) = Finsupp.single 1 1 := by
  rw [← basis_one, Module.Basis.repr_self]

instance : Module.Free R (EquivariantAlgebra R h t) := .of_basis (basis R h t)

instance : Module.Finite R (EquivariantAlgebra R h t) := .of_basis (basis R h t)

/-! ### The Frobenius structure -/

/-- The Frobenius coalgebra structure on `A_{h,t}`: the coalgebra reconstructed from the
perfect trace `AdjoinRoot.lastCoeff`, so that the counit is `ε(1) = 0`, `ε(X) = 1`. -/
instance instCoalgebra : Coalgebra R (EquivariantAlgebra R h t) :=
  AdjoinRoot.lastCoeffCoalgebra (Polynomial.monic_X_sq_sub_C_mul_X_sub_C h t)

instance instIsFrobenius : Coalgebra.IsFrobenius R (EquivariantAlgebra R h t) :=
  AdjoinRoot.lastCoeffCoalgebra_isFrobenius (Polynomial.monic_X_sq_sub_C_mul_X_sub_C h t)

/-- The counit of `A_{h,t}` is the last-coefficient trace of the polynomial quotient. -/
theorem counit_eq_lastCoeff :
    Coalgebra.counit (R := R) (A := EquivariantAlgebra R h t) =
      AdjoinRoot.lastCoeff (Polynomial.monic_X_sq_sub_C_mul_X_sub_C h t) ∘ₗ
        (equivAdjoinRoot R h t).toLinearMap := by
  ext a
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  -- `instCoalgebra` is `AdjoinRoot.lastCoeffCoalgebra` on the synonym and `equivAdjoinRoot` is
  -- `AlgEquiv.refl`, so `equivAdjoinRoot R h t a` is `a` itself and both sides are `lastCoeff a`.
  exact LinearMap.congr_fun (AdjoinRoot.lastCoeffCoalgebra_counit _) a

private theorem counit_root_pow {i : ℕ} (hi : i < 2) :
    Coalgebra.counit (R := R) (X R h t ^ i) = if i = 1 then 1 else 0 := by
  nontriviality R
  have hd := Polynomial.natDegree_X_sq_sub_C_mul_X_sub_C h t
  rw [counit_eq_lastCoeff, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_pow,
    equivAdjoinRoot_X, AdjoinRoot.lastCoeff_root_pow _ (by omega), hd]
  simp

/-- The trace vanishes on `1`. -/
@[simp] theorem counit_one : Coalgebra.counit (R := R) (1 : EquivariantAlgebra R h t) = 0 := by
  simpa using counit_root_pow R h t (i := 0) (by omega)

/-- The trace takes the value `1` on `X`. -/
@[simp] theorem counit_X : Coalgebra.counit (R := R) (X R h t) = 1 := by
  simpa using counit_root_pow R h t (i := 1) (by omega)

/-- The trace vanishes on scalars. -/
@[simp] theorem counit_algebraMap (r : R) :
    Coalgebra.counit (R := R) (algebraMap R (EquivariantAlgebra R h t) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, counit_one, smul_zero]

/-- The trace takes the value `h` on `X²`. -/
@[simp] theorem counit_X_sq : Coalgebra.counit (R := R) (X R h t ^ 2) = h := by
  rw [X_sq, map_add, counit_algebraMap, add_zero, ← Algebra.smul_def, map_smul, counit_X,
    smul_eq_mul, mul_one]

/-- **The Gram matrix of the trace pairing** of `A_{h,t}` in the basis `1, X` is
`[[0, 1], [1, h]]`. -/
theorem toMatrix₂_basis_mul_compr₂_counit :
    LinearMap.toMatrix₂ (basis R h t) (basis R h t)
        ((LinearMap.mul R (EquivariantAlgebra R h t)).compr₂ Coalgebra.counit) =
      !![0, 1; 1, h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix₂_apply, ← sq]

/-- The Gram matrix of the trace pairing of `A_{h,t}` in the basis `1, X` has determinant `-1`;
in particular the trace pairing is perfect. -/
theorem det_toMatrix₂_basis_mul_compr₂_counit :
    (LinearMap.toMatrix₂ (basis R h t) (basis R h t)
        ((LinearMap.mul R (EquivariantAlgebra R h t)).compr₂ Coalgebra.counit)).det = -1 := by
  rw [toMatrix₂_basis_mul_compr₂_counit, Matrix.det_fin_two_of]
  ring

/-- The element trace-dual to `1` is `X - h`. -/
@[simp] theorem traceDualBasis_zero :
    LinearMap.traceDualBasis Coalgebra.counit (basis R h t) 0 =
      X R h t - algebraMap R (EquivariantAlgebra R h t) h := by
  apply ((LinearMap.mul R (EquivariantAlgebra R h t)).compr₂ Coalgebra.counit).toPerfPair.injective
  apply (basis R h t).ext
  intro i
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply,
    LinearMap.traceDualBasis_mul]
  fin_cases i <;> simp [sub_mul, ← sq, ← Algebra.smul_def]

/-- The element trace-dual to `X` is `1`. -/
@[simp] theorem traceDualBasis_one :
    LinearMap.traceDualBasis Coalgebra.counit (basis R h t) 1 = 1 := by
  apply ((LinearMap.mul R (EquivariantAlgebra R h t)).compr₂ Coalgebra.counit).toPerfPair.injective
  apply (basis R h t).ext
  intro i
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply,
    LinearMap.traceDualBasis_mul]
  fin_cases i <;> simp

/-- The coordinate of `a` on `1` in the basis `1, X` is `ε(a(X - h))`. -/
theorem basis_repr_apply_zero (a : EquivariantAlgebra R h t) :
    (basis R h t).repr a 0 = Coalgebra.counit (R := R) (a * (X R h t - algebraMap R _ h)) := by
  rw [mul_comm, ← traceDualBasis_zero, LinearMap.traceDualBasis_mul]

/-- The coordinate of `a` on `X` in the basis `1, X` is the trace `ε(a)`. -/
theorem basis_repr_apply_one (a : EquivariantAlgebra R h t) :
    (basis R h t).repr a 1 = Coalgebra.counit (R := R) a := by
  simpa using (LinearMap.traceDualBasis_mul Coalgebra.counit (basis R h t) 1 a).symm

/-- **Neck cutting** in `A_{h,t}`: every element is `a = ε(a(X - h)) 1 + ε(a) X`. -/
theorem counit_mul_X_sub_smul_one_add_counit_smul_X (a : EquivariantAlgebra R h t) :
    Coalgebra.counit (R := R) (a * (X R h t - algebraMap R _ h)) • 1 +
        Coalgebra.counit (R := R) a • X R h t = a := by
  have ha := (basis R h t).sum_repr a
  rwa [Fin.sum_univ_two, basis_repr_apply_zero, basis_repr_apply_one, basis_zero,
    basis_one] at ha

/-- The comultiplication of `A_{h,t}`: `Δ(a) = 1 ⊗ (X - h)a + X ⊗ a`. -/
theorem comul_apply (a : EquivariantAlgebra R h t) :
    Coalgebra.comul (R := R) a =
      1 ⊗ₜ[R] ((X R h t - algebraMap R _ h) * a) + X R h t ⊗ₜ[R] a := by
  simp [Coalgebra.IsFrobenius.comul_eq_sum_traceDualBasis (basis R h t), Fin.sum_univ_two]

/-- **The comultiplication of `1`**: `Δ(1) = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`. -/
@[simp] theorem comul_one :
    Coalgebra.comul (R := R) (1 : EquivariantAlgebra R h t) =
      1 ⊗ₜ[R] X R h t + X R h t ⊗ₜ[R] 1 - h • ((1 : EquivariantAlgebra R h t) ⊗ₜ[R] 1) := by
  rw [comul_apply, mul_one, TensorProduct.tmul_sub, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul]
  abel

/-- **The comultiplication of `X`**: `Δ(X) = X ⊗ X + t (1 ⊗ 1)`. -/
@[simp] theorem comul_X :
    Coalgebra.comul (R := R) (X R h t) =
      X R h t ⊗ₜ[R] X R h t + t • ((1 : EquivariantAlgebra R h t) ⊗ₜ[R] 1) := by
  have hX : (X R h t - algebraMap R _ h) * X R h t = algebraMap R (EquivariantAlgebra R h t) t := by
    linear_combination X_sq R h t
  rw [comul_apply, hX, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, add_comm]

/-- **The handle element** of `A_{h,t}` is `mΔ(1) = 2X - h`. -/
theorem handleElem_eq :
    Coalgebra.handleElem R (EquivariantAlgebra R h t) = 2 * X R h t - algebraMap R _ h := by
  rw [Coalgebra.handleElem_eq_sum_mul_traceDualBasis (basis R h t), Fin.sum_univ_two]
  simp only [basis_zero, basis_one, traceDualBasis_zero, traceDualBasis_one]
  ring

/-- Attaching a handle to `X` gives `mΔ(X) = hX + 2t`. -/
theorem handleOp_X :
    Coalgebra.handleOp R (EquivariantAlgebra R h t) (X R h t) =
      algebraMap R _ h * X R h t + algebraMap R _ (2 * t) := by
  rw [Coalgebra.handleOp_apply_eq_mul_handleElem, handleElem_eq, map_mul, map_ofNat]
  linear_combination 2 * X_sq R h t

/-- The square of the handle element is the discriminant: `(2X - h)² = h² + 4t`. -/
theorem handleElem_sq :
    Coalgebra.handleElem R (EquivariantAlgebra R h t) ^ 2 = algebraMap R _ (h ^ 2 + 4 * t) := by
  rw [handleElem_eq, map_add, map_mul, map_pow, map_ofNat]
  linear_combination 4 * X_sq R h t

/-- **The torus evaluation** `ε(mΔ(1)) = 2`, for all `h` and `t`. -/
@[simp] theorem counit_handleElem :
    Coalgebra.counit (R := R) (Coalgebra.handleElem R (EquivariantAlgebra R h t)) = 2 := by
  rw [Coalgebra.counit_handleElem (basis R h t), Fintype.card_fin, Nat.cast_ofNat]

end EquivariantAlgebra

end TauCeti.Khovanov
