/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Point actions on cocharacter weights

Let `l` be a cocharacter of an affine monoid over a commutative semiring. Its generic point
`l(T)` acts on the weight space of weight `n` by multiplication by `Tⁿ`
(`BialgHom.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace`). On an arbitrary
vector, taking the coefficient of `Tʲ` after applying `l(T)` to `a Tᵏ ⊗ v` gives
`a ⊗ pⱼ₋ₖ(v)`, where `pⱼ₋ₖ` is the weight projection
(`BialgHom.rTensor_coeff_endOfPoint_genericPoint_tmul`).
The opposite cocharacter `l⁻¹` has the same weight spaces with the opposite weights
(`BialgHom.cocharacterWeightSpace_oppositeCocharacter`).

For a Hopf algebra, `l(T)⁻¹` acts on a vector of weight `n` by multiplication by `T⁻ⁿ`
(`BialgHom.endOfPoint_genericPoint_inv_tmul_of_mem_cocharacterWeightSpace`). Thus the
conjugate of a point `g` acts on this vector by applying `l(T) g` after multiplication
by `T⁻ⁿ` (`BialgHom.endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace`).
The coefficient formula then computes the action of conjugation on each weight component.
The value `l(s)` at a unit `s` of an algebra acts on a vector of weight `m` by `s ^ m`
(`BialgHom.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace`, and
`BialgHom.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace` over the base).

On a vector `v` of weight `n`, the coefficient of `Tʲ` in the action of the conjugate
`l(T) g l(T)⁻¹` is the component of `g · v` of weight `n + j`
(`BialgHom.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace`). So a
formula for these coefficients gives one for the component
(`BialgHom.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq`). Pairing with a
functional gives the coefficients of the conjugate on a matrix coefficient of `v`
(`BialgHom.coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace`).
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

/-- The vectors of weight `n` for the opposite cocharacter are those of weight `-n` for the
original one. -/
@[simp]
theorem cocharacterWeightSpace_oppositeCocharacter {R H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R H V] (n : ℤ) :
    l.oppositeCocharacter.cocharacterWeightSpace V n = l.cocharacterWeightSpace V (-n) := by
  have hle (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
      l.cocharacterWeightSpace V n ≤ l.oppositeCocharacter.cocharacterWeightSpace V (-n) := by
    intro v hv
    have h : l.oppositeCocharacter.toLinearMap =
        LaurentPolynomial.invert.toLinearMap ∘ₗ l.toLinearMap := by
      ext x : 1
      simp
    rw [mem_cocharacterWeightSpace, ← LinearMap.lTensor_def] at hv ⊢
    rw [h, LinearMap.lTensor_comp_apply, hv]
    simp
  refine le_antisymm ?_ (by simpa using hle l (-n))
  simpa using hle l.oppositeCocharacter n

section GenericPoint

variable {R H V : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The point `l(s)` with values in `A`, for a unit `s` of `A`, multiplies a vector of weight `m` by
`s ^ m`. -/
theorem endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {A : Type*} [CommSemiring A] [Algebra R A] (s : Aˣ) (a : A)
    {m : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V m) :
    Comodule.endOfPoint V (pointsHom A l s).ofConv (a ⊗ₜ[R] v) =
      (a * ((s ^ m : Aˣ) : A)) ⊗ₜ[R] v := by
  rw [pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv,
    l.endOfPoint_tmul_of_mem_cocharacterWeightSpace _ a hv, laurentEval_T]

/-- **The generic point of a cocharacter acts on a weight vector by a power of the parameter.**
The point `l(T)` with values in `A[T, T⁻¹]` multiplies a vector of weight `n` by `Tⁿ`. -/
theorem endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l).ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T n) ⊗ₜ[R] v := by
  rw [genericPoint_ofConv, l.endOfPoint_tmul_of_mem_cocharacterWeightSpace _ a hv,
    LaurentPolynomial.mapAlgHom_T]

/-- **The coefficients of the action of the generic point.** For a vector `v`, the coefficient of
`Tʲ` in `l(T) · (a Tᵏ ⊗ v)` is `a ⊗ p(v)`, with `p` the projection onto the weight space of weight
`j - k`. -/
theorem rTensor_coeff_endOfPoint_genericPoint_tmul (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : A) (k j : ℤ) (v : V) :
    (FunLike.evalLinearMap R (ℤ →₀ A) j ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).rTensor V
        (Comodule.endOfPoint V (genericPoint A l).ofConv
          ((LaurentPolynomial.C a * LaurentPolynomial.T k) ⊗ₜ[R] v)) =
      a ⊗ₜ[R] l.cocharacterWeightProj V (j - k) v := by
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace V i := by simp
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    rw [l.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace _ hv,
      LinearMap.rTensor_tmul, mul_assoc, ← LaurentPolynomial.T_add]
    by_cases hm : j - k = m
    · subst hm
      simp [l.cocharacterWeightProj_of_mem hv]
    · rw [l.cocharacterWeightProj_of_mem_of_ne hm hv, TensorProduct.tmul_zero]
      have hkm : j ≠ k + m := by omega
      simp [hkm]
  | zero => simp
  | add v w _ _ hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]

end GenericPoint

section Conjugate

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The inverse generic point `l(T)⁻¹` multiplies a vector of weight `n` by `T⁻ⁿ`. -/
theorem endOfPoint_genericPoint_inv_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (a : LaurentPolynomial A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (genericPoint A l)⁻¹.ofConv (a ⊗ₜ[R] v) =
      (a * LaurentPolynomial.T (-n)) ⊗ₜ[R] v := by
  have h := congrArg (Comodule.endOfPoint V (genericPoint A l)⁻¹.ofConv)
    (l.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace (a * LaurentPolynomial.T (-n)) hv)
  rw [← LinearMap.comp_apply, Comodule.endOfPoint_inv_comp] at h
  simpa only [LinearMap.id_apply, mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, mul_one] using h.symm

/-- **The conjugate of a point by the generic point, on a weight vector.** On a vector `v` of
weight `n`, the point `l(T) g l(T)⁻¹` acts as `l(T) g` on `T⁻ⁿ v`. -/
theorem endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v) =
      Comodule.endOfPoint V (genericPoint A l).ofConv
        (Comodule.endOfPoint V (constPoint A g).ofConv (LaurentPolynomial.T (-n) ⊗ₜ[R] v)) := by
  simp only [conjugate_apply, Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    l.endOfPoint_genericPoint_inv_tmul_of_mem_cocharacterWeightSpace _ hv, one_mul]

end Conjugate

/-- A point `l(s)` of a cocharacter `l : H →ₐc[R] R[T;T⁻¹]` acts on the `m`-weight space of
`l` by multiplication by `s ^ m`. -/
theorem basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace
    {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    [AddCommMonoid V] [Module R V] [Comodule R H V]
    (l : H →ₐc[R] LaurentPolynomial R) (s : Rˣ) {m : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V m) :
    Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom R l s) v =
      ((s ^ m : Rˣ) : R) • v := by
  rw [Comodule.basePointsRepresentation_apply,
    l.endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace s 1 hv, one_mul,
    TensorProduct.lid_tmul]

section CoeffConjugate

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **The coefficients of the action of a conjugate.** For a vector `v` of weight `n`, the
coefficient of `Tʲ` in `l(T) g l(T)⁻¹ · v` is the component of `g · v` of weight `n + j`. -/
theorem rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    (FunLike.evalLinearMap R (ℤ →₀ A) j ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).rTensor V
        (Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v)) =
      (l.cocharacterWeightProj V (n + j)).baseChange A
        (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) := by
  rw [l.endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    Comodule.endOfPoint_tmul, Comodule.endOfPoint_tmul, one_smul]
  induction Comodule.coact (R := R) (C := H) v using TensorProduct.inductionOn with
  | tmul w h =>
    have hT : (LaurentPolynomial.T (-n) : LaurentPolynomial A) •
        (LaurentPolynomial.C (g.ofConv h) ⊗ₜ[R] w) =
          (LaurentPolynomial.C (g.ofConv h) * LaurentPolynomial.T (-n)) ⊗ₜ[R] w := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
    simp [hT, rTensor_coeff_endOfPoint_genericPoint_tmul, add_comm, -Comodule.endOfPoint_tmul]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Suppose that the coefficients of `Tʲ` in the conjugate `l(T) g l(T)⁻¹` are given by a linear
map `f`. Then on a vector `v` of weight `n`, with coaction `∑ v₀ ⊗ v₁`, the component of `g · v` of
weight `n + j` is `∑ f(v₁) ⊗ v₀`. -/
theorem baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] {g : WithConv (H →ₐ[R] A)} {j : ℤ} {f : H →ₗ[R] A}
    (hf : ∀ h, ((conjugate A l g).ofConv h).coeff j = f h) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    (l.cocharacterWeightProj V (n + j)).baseChange A (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) =
      TensorProduct.comm R V A (f.lTensor V (Comodule.coact v)) := by
  have h : (FunLike.evalLinearMap R (ℤ →₀ A) j ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap) ∘ₗ
        (conjugate A l g).ofConv.toLinearMap = f := by
    ext h
    simpa using hf h
  rw [← l.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    Comodule.endOfPoint_tmul, one_smul, LinearMap.rTensor_comm, ← LinearMap.lTensor_comp_apply, h]

/-- On the matrix coefficient of a vector `v` of weight `n` against a functional `φ`, the
coefficient of `Tʲ` in the conjugate `l(T) g l(T)⁻¹` is the value of `φ` on the component of
`g · v` of weight `n + j`. -/
theorem coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type*} [CommSemiring A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
    (φ : Module.Dual R V) {n : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V n) (j : ℤ) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff j =
      Module.Dual.baseChange A φ ((l.cocharacterWeightProj V (n + j)).baseChange A
        (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[R] v))) := by
  rw [← l.rTensor_coeff_endOfPoint_conjugate_one_tmul_of_mem_cocharacterWeightSpace g hv,
    ← Comodule.baseChange_endOfPoint_one_tmul]
  -- Taking a Laurent coefficient commutes with the scalar extension of `φ`.
  induction Comodule.endOfPoint V (conjugate A l g).ofConv (1 ⊗ₜ[R] v)
    using TensorProduct.inductionOn with
  | tmul p w => simp
  | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy]

end CoeffConjugate

end BialgHom
