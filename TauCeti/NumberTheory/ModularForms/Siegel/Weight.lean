/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Analytic.PolynomialAction
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Holomorphic weights of Siegel modular forms

A Siegel modular form of degree `g` takes values in a finite-dimensional complex representation
`ρ` of `GL_g(ℂ)`, its **weight**, and transforms by `f(γ • τ) = ρ(Cτ + D) f(τ)`. For the slash
operators to preserve holomorphy, `ρ(A)` must depend holomorphically on `A`. This file sets up
these weights.

A representation `ρ` of `GL_n(R)` is extended by zero to all square matrices
(`Representation.matrixFun`), so that its matrix coefficients are functions on the space of
matrices. A **holomorphic weight** (`TauCeti.SiegelModularForm.Weight n V`) is a representation of
`GL_n(ℂ)` on a normed complex space `V` whose matrix function `A ↦ ρ(A) v` is holomorphic on the
open set of invertible matrices, for every `v`. The space of matrices carries the sup norm
`Matrix.normedAddCommGroup` (with `Matrix.normedSpace`), which statements about holomorphy
activate as local instances. Finite dimensionality of `V`, part of the classical definition, is
not needed to state holomorphy and is left to the statements that use it.

The basic weights are:

* the scalar weight `det ^ k` on `ℂ`, for `k : ℤ` (`TauCeti.SiegelModularForm.detWeight`);
* the direct sum of two weights, on the product (`TauCeti.SiegelModularForm.Weight.prod`);
* in degree two, `ρ_{k,j} = Sym^j ⊗ det^k` (`TauCeti.SiegelModularForm.rho k j`), the weights of
  vector-valued Siegel modular forms of degree two.

The weight `ρ_{k,j}` is defined through binary forms of degree `j`, on which `A ∈ GL₂(ℂ)` acts
by the substitution `Xᵢ ↦ ∑ₗ A_{l i} X_l` (`TauCeti.polynomialRep`), twisted by `(det A) ^ k`.
Its carrier is the normed space `Fin (j + 1) → ℂ` of coefficient vectors in the monomial basis
`X₀ ^ (j - i) * X₁ ^ i` (`TauCeti.binaryFormCoeffEquiv`), and the coordinate map identifies the
twisted polynomial representation with `ρ_{k,j}` (`TauCeti.SiegelModularForm.rhoEquiv`). The
diagonal matrix `diag(a, b)` scales the coordinate `i` by `(ab) ^ k a ^ (j - i) b ^ i`; in
particular `ρ_{k,j}` has highest weight `(k + j, k)`, the scalar matrix `c • 1` acts by
`c ^ (2k + j)`, and `ρ_{k,j}(-1) = (-1) ^ j`. For `j = 0` it is the scalar weight `det ^ k`.
Multiplying binary forms gives an equivariant bilinear map from `ρ_{k,j} × ρ_{k',j'}` to
`ρ_{k+k',j+j'}`, the source of the product of vector-valued forms.

## Main definitions

* `Representation.matrixFun`: a representation of `GL_n(R)` extended by zero to all matrices.
* `TauCeti.SiegelModularForm.Weight`: holomorphic representations of `GL_n(ℂ)`.
* `TauCeti.SiegelModularForm.detWeight`: the scalar weight `det ^ k`.
* `TauCeti.SiegelModularForm.Weight.prod`: the direct sum of two weights.
* `TauCeti.SiegelModularForm.rho`: the weight `ρ_{k,j} = Sym^j ⊗ det^k` of degree two.
* `TauCeti.SiegelModularForm.rhoEquiv`: `ρ_{k,j}` is the determinant twist of the representation
  on binary forms of degree `j`.
* `TauCeti.SiegelModularForm.rhoZeroEquiv`: `ρ_{k,0}` is the scalar weight `det ^ k`.
* `TauCeti.SiegelModularForm.rhoMul`: the product of binary forms, in coordinates.

## Main results

* `TauCeti.SiegelModularForm.Weight.differentiableAt_matrixFun`: the matrix function of a weight
  is holomorphic at every invertible matrix.
* `TauCeti.SiegelModularForm.rho_rep_apply_apply`: the matrix coefficients of `ρ_{k,j}`.
* `TauCeti.SiegelModularForm.rho_rep_apply_of_coe_eq_diagonal`: `diag(a, b)` scales the coordinate
  `i` by `(ab) ^ k a ^ (j - i) b ^ i`.
* `TauCeti.SiegelModularForm.rho_rep_single_zero_of_coe_eq_diagonal`: the highest weight of
  `ρ_{k,j}` is `(k + j, k)`.
* `TauCeti.SiegelModularForm.rho_rep_of_coe_eq_smul_one`,
  `TauCeti.SiegelModularForm.rho_rep_neg_one`: `c • 1` acts by `c ^ (2k + j)` and `-1` by
  `(-1) ^ j`.
* `TauCeti.SiegelModularForm.rho_zero_rep_apply`: `ρ_{k,0}` acts by `(det A) ^ k`.
* `TauCeti.SiegelModularForm.rho_rep_rhoMul`: the product of binary forms is equivariant from
  `ρ_{k,j} ⊗ ρ_{k',j'}` to `ρ_{k+k',j+j'}`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular Forms*
  (2008), §3 (the weights `ρ_{k,j} = Sym^j ⊗ det^k` in degree two).
* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), §15.5, where the
  rational representations of `GL_n` are the determinant twists of the polynomial ones.
-/

public section

open Matrix MvPolynomial

namespace Representation

variable {R n V W : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W]

open scoped Classical in
/-- The **matrix function** of a representation `ρ` of `GL_n(R)`: the endomorphism `ρ(A)` for an
invertible matrix `A`, and `0` for a singular one. Its holomorphy on the invertible matrices is
the holomorphy of the weight `ρ` of a Siegel modular form. -/
noncomputable def matrixFun (ρ : Representation R (GL n R) V) (A : Matrix n n R) :
    Module.End R V :=
  if h : IsUnit A then ρ h.unit else 0

theorem matrixFun_of_isUnit (ρ : Representation R (GL n R) V) {A : Matrix n n R}
    (h : IsUnit A) : ρ.matrixFun A = ρ h.unit := by
  simp [matrixFun, h]

theorem matrixFun_of_not_isUnit (ρ : Representation R (GL n R) V) {A : Matrix n n R}
    (h : ¬IsUnit A) : ρ.matrixFun A = 0 := by
  simp [matrixFun, h]

/-- On an invertible matrix the matrix function is the representation. -/
@[simp]
theorem matrixFun_coe (ρ : Representation R (GL n R) V) (g : GL n R) :
    ρ.matrixFun g = ρ g := by
  rw [matrixFun_of_isUnit ρ g.isUnit, IsUnit.unit_of_val_units]

/-- The matrix function of a direct sum acts componentwise. -/
theorem matrixFun_prod (ρ : Representation R (GL n R) V) (σ : Representation R (GL n R) W)
    (A : Matrix n n R) : (ρ.prod σ).matrixFun A = (ρ.matrixFun A).prodMap (σ.matrixFun A) := by
  by_cases h : IsUnit A
  · rw [matrixFun_of_isUnit _ h, matrixFun_of_isUnit _ h, matrixFun_of_isUnit _ h]
    ext <;> simp
  · rw [matrixFun_of_not_isUnit _ h, matrixFun_of_not_isUnit _ h, matrixFun_of_not_isUnit _ h]
    ext <;> simp

end Representation

namespace TauCeti.SiegelModularForm

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n V W : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A **holomorphic weight** of degree `n`: a representation `ρ` of `GL_n(ℂ)` on a normed complex
space `V` such that `A ↦ ρ(A) v` is holomorphic on the invertible matrices, for every `v ∈ V`.
Siegel modular forms of degree `g` and weight `ρ` take values in `V`, and the holomorphy of `ρ`
makes the slash operators preserve holomorphic functions. The matrices carry the sup norm. -/
@[ext]
structure Weight (n : Type*) [Fintype n] [DecidableEq n] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] where
  /-- The representation of `GL_n(ℂ)`. -/
  rep : Representation ℂ (GL n ℂ) V
  /-- The matrix function `A ↦ ρ(A) v` is holomorphic on the invertible matrices. -/
  differentiableOn_matrixFun (v : V) :
    DifferentiableOn ℂ (fun A : Matrix n n ℂ ↦ rep.matrixFun A v) {A | IsUnit A}

namespace Weight

/-- The matrix function of a holomorphic weight is holomorphic at every invertible matrix. -/
theorem differentiableAt_matrixFun (ρ : Weight n V) (v : V) (g : GL n ℂ) :
    DifferentiableAt ℂ (fun A : Matrix n n ℂ ↦ ρ.rep.matrixFun A v) (g : Matrix n n ℂ) :=
  (ρ.differentiableOn_matrixFun v).differentiableAt
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds g.isUnit)

/-- The **direct sum** `ρ ⊕ σ` of two holomorphic weights, acting componentwise on `V × W`. -/
noncomputable def prod (ρ : Weight n V) (σ : Weight n W) : Weight n (V × W) where
  rep := ρ.rep.prod σ.rep
  differentiableOn_matrixFun x := by
    simp_rw [Representation.matrixFun_prod, LinearMap.prodMap_apply]
    exact (ρ.differentiableOn_matrixFun x.1).prodMk (σ.differentiableOn_matrixFun x.2)

@[simp]
theorem prod_rep (ρ : Weight n V) (σ : Weight n W) : (ρ.prod σ).rep = ρ.rep.prod σ.rep :=
  (rfl)

end Weight

omit [DecidableEq n] in
/-- An entry of a square matrix is an analytic function of the matrix. -/
private theorem analyticAt_apply (A : Matrix n n ℂ) (i j : n) :
    AnalyticAt ℂ (fun B : Matrix n n ℂ ↦ B i j) A :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n ↦ n → ℂ) i)).analyticAt A

/-- A representation whose matrix function agrees, on the invertible matrices, with a function
that is holomorphic at every invertible matrix is a holomorphic weight. -/
private theorem differentiableOn_matrixFun_of_eqOn (ρ : Representation ℂ (GL n ℂ) V) (v : V)
    {F : Matrix n n ℂ → V} (hF : ∀ A : Matrix n n ℂ, IsUnit A → DifferentiableAt ℂ F A)
    (hρ : ∀ g : GL n ℂ, ρ g v = F g) :
    DifferentiableOn ℂ (fun A : Matrix n n ℂ ↦ ρ.matrixFun A v) {A | IsUnit A} := by
  refine DifferentiableOn.congr (fun A hA ↦ (hF A hA).differentiableWithinAt) fun A hA ↦ ?_
  obtain ⟨g, rfl⟩ := hA
  simp [hρ]

/-- The determinant to the power `k` is holomorphic at every invertible matrix. -/
private theorem differentiableAt_det_zpow (k : ℤ) {A : Matrix n n ℂ} (hA : IsUnit A) :
    DifferentiableAt ℂ (fun B : Matrix n n ℂ ↦ B.det ^ k) A :=
  (AnalyticAt.matrix_det (analyticAt_apply A)).differentiableAt.zpow
    (Or.inl ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero)

/-- The **scalar weight** `det ^ k` of degree `g`, on `ℂ`: the representation
`A ↦ (det A) ^ k` of `GL_g(ℂ)` (`TauCeti.detPowerRep`), whose matrix coefficients are
holomorphic on the invertible matrices. -/
noncomputable def detWeight (g : ℕ) (k : ℤ) : Weight (Fin g) ℂ where
  rep := detPowerRep ℂ g k
  differentiableOn_matrixFun z :=
    differentiableOn_matrixFun_of_eqOn _ z (F := fun A ↦ A.det ^ k * z)
      (fun _ hA ↦ (differentiableAt_det_zpow k hA).mul_const z) fun A ↦ by
        simp [Units.val_zpow_eq_zpow_val]

theorem detWeight_rep (g : ℕ) (k : ℤ) : (detWeight g k).rep = detPowerRep ℂ g k :=
  (rfl)

/-- The scalar weight `det ^ k` multiplies by `(det A) ^ k`. -/
@[simp]
theorem detWeight_rep_apply (g : ℕ) (k : ℤ) (A : GL (Fin g) ℂ) (z : ℂ) :
    (detWeight g k).rep A z = (A : Matrix (Fin g) (Fin g) ℂ).det ^ k * z := by
  simp [detWeight_rep, Units.val_zpow_eq_zpow_val]

/-! ### The weights `ρ_{k,j}` of degree two -/

/-- The representation `Sym^j ⊗ det^k` of `GL₂(ℂ)` on coordinates, before its holomorphy is
recorded in `rho`. -/
private noncomputable def rhoRep (k : ℤ) (j : ℕ) :
    Representation ℂ (GL (Fin 2) ℂ) (Fin (j + 1) → ℂ) :=
  Representation.charTwist (Matrix.GeneralLinearGroup.det ^ k)
    (((binaryFormCoeffEquiv ℂ j).conjAlgEquiv ℂ).toMonoidHom.comp (polynomialRep (Fin 2) ℂ j))

private theorem rhoRep_apply_apply (k : ℤ) (j : ℕ) (A : GL (Fin 2) ℂ) (v : Fin (j + 1) → ℂ)
    (i : Fin (j + 1)) :
    rhoRep k j A v i = (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ k *
      (polynomialAction (A : Matrix (Fin 2) (Fin 2) ℂ)
        ((binaryFormCoeffEquiv ℂ j).symm v : MvPolynomial (Fin 2) ℂ)).coeff
          (Finsupp.single 0 (j - i : ℕ) + Finsupp.single 1 (i : ℕ)) := by
  simp [rhoRep, binaryFormCoeffEquiv_apply, Units.val_zpow_eq_zpow_val]

/-- The weight **`ρ_{k,j} = Sym^j ⊗ det^k`** of degree two, on the coefficient vectors
`Fin (j + 1) → ℂ` of binary forms of degree `j` in the basis `X₀ ^ (j - i) * X₁ ^ i`: the matrix
`A` substitutes `Xᵢ ↦ ∑ₗ A_{l i} X_l` and multiplies by `(det A) ^ k`. It has dimension `j + 1`
and highest weight `(k + j, k)`; the pair `(k, j)` is the weight of vector-valued Siegel modular
forms of degree two in the LMFDB's normalization. -/
noncomputable def rho (k : ℤ) (j : ℕ) : Weight (Fin 2) (Fin (j + 1) → ℂ) where
  rep := rhoRep k j
  differentiableOn_matrixFun v := by
    refine differentiableOn_matrixFun_of_eqOn _ v (F := fun A i ↦ A.det ^ k *
      (polynomialAction A ((binaryFormCoeffEquiv ℂ j).symm v : MvPolynomial (Fin 2) ℂ)).coeff
        (Finsupp.single 0 (j - i : ℕ) + Finsupp.single 1 (i : ℕ))) (fun A hA ↦ ?_)
      fun g ↦ funext (rhoRep_apply_apply k j g v)
    refine differentiableAt_pi.2 fun i ↦ (differentiableAt_det_zpow k hA).mul ?_
    exact (AnalyticAt.coeff_polynomialAction (analyticAt_apply A) _ _).differentiableAt

/-- The coordinate `i` of `ρ_{k,j}(A) v` is `(det A) ^ k` times the coefficient of
`X₀ ^ (j - i) * X₁ ^ i` in `∑ₗ vₗ (A₀₀ X₀ + A₁₀ X₁) ^ (j - l) (A₀₁ X₀ + A₁₁ X₁) ^ l`. -/
theorem rho_rep_apply_apply (k : ℤ) (j : ℕ) (A : GL (Fin 2) ℂ) (v : Fin (j + 1) → ℂ)
    (i : Fin (j + 1)) :
    (rho k j).rep A v i = (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ k *
      (polynomialAction (A : Matrix (Fin 2) (Fin 2) ℂ)
        (∑ l : Fin (j + 1), v l • polynomialMonomial ℂ j l)).coeff
          (Finsupp.single 0 (j - i : ℕ) + Finsupp.single 1 (i : ℕ)) := by
  rw [← coe_binaryFormCoeffEquiv_symm_apply]
  exact rhoRep_apply_apply k j A v i

/-- `ρ_{k,j}(A)` acts on the coordinates of a binary form `P` of degree `j` as `(det A) ^ k` times
the substitution `Xᵢ ↦ ∑ₗ A_{l i} X_l`. -/
@[simp]
theorem rho_rep_binaryFormCoeffEquiv (k : ℤ) (j : ℕ) (A : GL (Fin 2) ℂ)
    (P : homogeneousSubmodule (Fin 2) ℂ j) :
    (rho k j).rep A (binaryFormCoeffEquiv ℂ j P) = binaryFormCoeffEquiv ℂ j
      (((A : Matrix (Fin 2) (Fin 2) ℂ).det ^ k) • polynomialRep (Fin 2) ℂ j A P) := by
  simp [rho, rhoRep, Units.val_zpow_eq_zpow_val]

/-- **`ρ_{k,j}` is the determinant twist of the binary forms of degree `j`**: the coordinate map
`binaryFormCoeffEquiv` carries `(det A) ^ k` times the substitution `Xᵢ ↦ ∑ₗ A_{l i} X_l` to
`ρ_{k,j}(A)`. -/
noncomputable def rhoEquiv (k : ℤ) (j : ℕ) :
    (Representation.charTwist (Matrix.GeneralLinearGroup.det ^ k)
      (polynomialRep (Fin 2) ℂ j)).Equiv (rho k j).rep :=
  .mk (binaryFormCoeffEquiv ℂ j) fun A ↦ LinearMap.ext fun P ↦ by
    simp [rho_rep_binaryFormCoeffEquiv, Units.val_zpow_eq_zpow_val]

@[simp]
theorem coe_rhoEquiv (k : ℤ) (j : ℕ) : ⇑(rhoEquiv k j) = binaryFormCoeffEquiv ℂ j :=
  (rfl)

/-- **The weights of `ρ_{k,j}`**: the diagonal matrix `diag(a, b)` multiplies the standard basis
vector `i`, the monomial `X₀ ^ (j - i) * X₁ ^ i`, by `(ab) ^ k a ^ (j - i) b ^ i`. -/
theorem rho_rep_single_of_coe_eq_diagonal (k : ℤ) (j : ℕ) {A : GL (Fin 2) ℂ} {t : Fin 2 → ℂ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = diagonal t) (i : Fin (j + 1)) :
    (rho k j).rep A (Pi.single i 1) =
      ((t 0 * t 1) ^ k * (t 0 ^ (j - i : ℕ) * t 1 ^ (i : ℕ))) • Pi.single i 1 := by
  set e := binaryFormCoeffEquiv ℂ j
  have hP : polynomialRep (Fin 2) ℂ j A (e.symm (Pi.single i 1)) =
      (t 0 ^ (j - i : ℕ) * t 1 ^ (i : ℕ)) • e.symm (Pi.single i 1) := by
    ext1
    rw [coe_polynomialRep_apply, Submodule.coe_smul, coe_binaryFormCoeffEquiv_symm_single, hA,
      polynomialAction_diagonal_polynomialMonomial]
  rw [← e.apply_symm_apply (Pi.single i 1), rho_rep_binaryFormCoeffEquiv, hP, smul_smul,
    map_smul, LinearEquiv.apply_symm_apply, hA, det_diagonal, Fin.prod_univ_two]

/-- **`ρ_{k,j}` on diagonal matrices**: `diag(a, b)` multiplies the coordinate `i` by
`(ab) ^ k a ^ (j - i) b ^ i`. -/
theorem rho_rep_apply_of_coe_eq_diagonal (k : ℤ) (j : ℕ) {A : GL (Fin 2) ℂ} {t : Fin 2 → ℂ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = diagonal t) (v : Fin (j + 1) → ℂ) (i : Fin (j + 1)) :
    (rho k j).rep A v i = (t 0 * t 1) ^ k * (t 0 ^ (j - i : ℕ) * t 1 ^ (i : ℕ)) * v i := by
  have hv : v = ∑ l, v l • Pi.single l 1 := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, rho_rep_single_of_coe_eq_diagonal k j hA, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The highest weight of `ρ_{k,j}` is `(k + j, k)`**: `diag(a, b)` multiplies the highest
weight vector `X₀ ^ j` by `a ^ (k + j) b ^ k`. -/
theorem rho_rep_single_zero_of_coe_eq_diagonal (k : ℤ) (j : ℕ) {A : GL (Fin 2) ℂ}
    {t : Fin 2 → ℂ} (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = diagonal t) :
    (rho k j).rep A (Pi.single 0 1) = (t 0 ^ (k + j) * t 1 ^ k) • Pi.single 0 1 := by
  have ht : t 0 * t 1 ≠ 0 := by
    rw [← Fin.prod_univ_two, ← det_diagonal, ← hA]
    exact (A.isUnit.map Matrix.detMonoidHom).ne_zero
  rw [rho_rep_single_of_coe_eq_diagonal k j hA, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
    mul_zpow, zpow_add₀ (left_ne_zero_of_mul ht), zpow_natCast]
  ring_nf

/-- **The central character of `ρ_{k,j}`**: the scalar matrix `c • 1` acts by `c ^ (2k + j)`. -/
theorem rho_rep_of_coe_eq_smul_one (k : ℤ) (j : ℕ) {A : GL (Fin 2) ℂ} {c : ℂ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = c • 1) :
    (rho k j).rep A = c ^ (2 * k + j) • LinearMap.id := by
  have hc : c ≠ 0 := by
    rintro rfl
    simpa [hA] using A.isUnit
  set e := binaryFormCoeffEquiv ℂ j
  refine LinearMap.ext fun v ↦ ?_
  have hP : polynomialRep (Fin 2) ℂ j A (e.symm v) = c ^ j • e.symm v := by
    ext1
    rw [coe_polynomialRep_apply, Submodule.coe_smul, hA,
      polynomialAction_eq_linearSubst_transpose, transpose_smul, transpose_one,
      (e.symm v).property.linearSubst_smul, linearSubst_one, AlgHom.id_apply]
  rw [← e.apply_symm_apply v, rho_rep_binaryFormCoeffEquiv, hP, smul_smul, map_smul, hA,
    det_smul, det_one, Fintype.card_fin, mul_one, LinearMap.smul_apply, LinearMap.id_apply,
    zpow_add₀ hc, _root_.zpow_mul, zpow_ofNat, zpow_natCast]

/-- **`ρ_{k,j}(-1) = (-1) ^ j`**: the determinant of `-1` is `1`, and `-1` acts on binary forms of
degree `j` by `(-1) ^ j`. -/
theorem rho_rep_neg_one (k : ℤ) (j : ℕ) :
    (rho k j).rep (-1) = ((-1 : ℂ) ^ j) • LinearMap.id := by
  rw [rho_rep_of_coe_eq_smul_one k j (c := -1) (by simp), zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    Even.neg_one_zpow ⟨k, two_mul k⟩, one_mul, zpow_natCast]

/-- **`ρ_{k,0}` is the scalar weight `det ^ k`**, on the one-dimensional carrier `Fin 1 → ℂ`. -/
theorem rho_zero_rep_apply (k : ℤ) (A : GL (Fin 2) ℂ) (v : Fin 1 → ℂ) :
    (rho k 0).rep A v = (A : Matrix (Fin 2) (Fin 2) ℂ).det ^ k • v := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rw [rho_rep_apply_apply, Fin.sum_univ_one]
  simp

/-- `ρ_{k,0}` and the scalar weight `det ^ k` of degree two are isomorphic, through the
identification of `Fin 1 → ℂ` with `ℂ`. -/
noncomputable def rhoZeroEquiv (k : ℤ) : (rho k 0).rep.Equiv (detWeight 2 k).rep :=
  .mk (LinearEquiv.funUnique (Fin 1) ℂ ℂ) fun A ↦ LinearMap.ext fun v ↦ by
    simp [rho_zero_rep_apply]

/-- The **product of binary forms** in coordinates: the bilinear map sending the coordinates of
binary forms `P` of degree `j` and `Q` of degree `j'` to the coordinates of `P * Q`, of degree
`j + j'`. It is equivariant from `ρ_{k,j} ⊗ ρ_{k',j'}` to `ρ_{k+k',j+j'}` (`rho_rep_rhoMul`), and
gives the product of vector-valued Siegel modular forms of degree two. -/
noncomputable def rhoMul (j j' : ℕ) :
    (Fin (j + 1) → ℂ) →ₗ[ℂ] (Fin (j' + 1) → ℂ) →ₗ[ℂ] (Fin (j + j' + 1) → ℂ) :=
  .mk₂ ℂ (fun v w ↦ binaryFormCoeffEquiv ℂ (j + j')
      ⟨((binaryFormCoeffEquiv ℂ j).symm v : MvPolynomial (Fin 2) ℂ) *
          (binaryFormCoeffEquiv ℂ j').symm w,
        (mem_homogeneousSubmodule _ _).2 <|
          ((binaryFormCoeffEquiv ℂ j).symm v).property.mul
            ((binaryFormCoeffEquiv ℂ j').symm w).property⟩)
    (fun v v' w ↦ by rw [← map_add]; congr 1; ext1; simp [add_mul])
    (fun c v w ↦ by rw [← map_smul]; congr 1; ext1; simp)
    (fun v w w' ↦ by rw [← map_add]; congr 1; ext1; simp [mul_add])
    (fun c v w ↦ by rw [← map_smul]; congr 1; ext1; simp)

/-- `rhoMul` is the product of binary forms. -/
@[simp]
theorem coe_binaryFormCoeffEquiv_symm_rhoMul {j j' : ℕ} (v : Fin (j + 1) → ℂ)
    (w : Fin (j' + 1) → ℂ) :
    ((binaryFormCoeffEquiv ℂ (j + j')).symm (rhoMul j j' v w) : MvPolynomial (Fin 2) ℂ) =
      ((binaryFormCoeffEquiv ℂ j).symm v : MvPolynomial (Fin 2) ℂ) *
        (binaryFormCoeffEquiv ℂ j').symm w := by
  simp [rhoMul]

/-- **The product of binary forms is equivariant**: `ρ_{k+k',j+j'}(A)` of the product is the
product of `ρ_{k,j}(A) v` and `ρ_{k',j'}(A) w`. -/
theorem rho_rep_rhoMul (k k' : ℤ) (j j' : ℕ) (A : GL (Fin 2) ℂ) (v : Fin (j + 1) → ℂ)
    (w : Fin (j' + 1) → ℂ) :
    (rho (k + k') (j + j')).rep A (rhoMul j j' v w) =
      rhoMul j j' ((rho k j).rep A v) ((rho k' j').rep A w) := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    (A.isUnit.map Matrix.detMonoidHom).ne_zero
  set e := binaryFormCoeffEquiv ℂ (j + j')
  obtain ⟨P, rfl⟩ := (binaryFormCoeffEquiv ℂ j).surjective v
  obtain ⟨Q, rfl⟩ := (binaryFormCoeffEquiv ℂ j').surjective w
  rw [← e.apply_symm_apply (rhoMul j j' _ _), rho_rep_binaryFormCoeffEquiv,
    rho_rep_binaryFormCoeffEquiv, rho_rep_binaryFormCoeffEquiv]
  apply e.symm.injective
  ext1
  simp only [e, LinearEquiv.symm_apply_apply, Submodule.coe_smul, coe_polynomialRep_apply,
    coe_binaryFormCoeffEquiv_symm_rhoMul, map_mul, map_smul, LinearMap.smul_apply,
    zpow_add₀ hdet, smul_smul, mul_comm]

end TauCeti.SiegelModularForm
