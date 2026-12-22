/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Data.Finsupp.Weight

/-!
# Schur coefficient polynomials and Schur jet matrices

Let `μ` be a family of Young diagrams indexed by a finite type `Φ` (in the applications the
infinite places of a number field), and let `X_τ` (`τ : Φ`) be the generic `N' × N` matrices, with
entries the variables `X (τ, b, c)`. The multi-place Schur matrix `S_μ(X)`
(`TauCeti.DualWeylModule.prodSchurMatrix`) has polynomial entries. This file studies

* its matrix coefficients, the *Schur coefficient polynomials* `P_{A,ξ} = A ⬝ᵥ S_μ(X) *ᵥ ξ`, for a
  covector `A` and a vector `ξ` in tableau coordinates;
* the *Schur jet matrix* of a power series `F`, whose entry at `(T, U)` is the jet
  `(Q(∂) F)(0)` (`MvPolynomial.jetPairing`) of `F` along the entry `Q = S_μ(X) T U`.

They determine each other: the jet of `F` along `P_{A,ξ}` is the coefficient `A ⬝ᵥ J *ᵥ ξ` of the
Schur jet matrix `J` of `F`. As `S_μ` is multiplicative, the substitution `X_τ ↦ g_τ X_τ h_τ`
moves from the polynomial to the two vectors: it sends `P_{A,ξ}` to `P_{A S_μ(g), S_μ(h) ξ}`.

## Main definitions

* `TauCeti.DualWeylModule.genericProdSchurMatrix`: the matrix `S_μ(X)` of polynomials.
* `TauCeti.DualWeylModule.prodSchurCoeffPoly`: the polynomial `P_{A,ξ}`, bilinear in `A` and `ξ`.
* `TauCeti.DualWeylModule.prodSchurJetMatrix`: the Schur jet matrix, linear in the power series.

## Main results

* `TauCeti.DualWeylModule.aeval_prodSchurCoeffPoly` and
  `TauCeti.DualWeylModule.eval_prodSchurCoeffPoly`: the value of `P_{A,ξ}` at a family of matrices
  `z` is `A ⬝ᵥ S_μ(z) *ᵥ ξ`. `TauCeti.DualWeylModule.eval_one_prodSchurCoeffPoly`: for `N' = N` its
  value at the identity matrices is `A ⬝ᵥ ξ`, so `P_{A,ξ}` is nonzero if `A ⬝ᵥ ξ` is.
* `TauCeti.DualWeylModule.linearSubst_prodSchurCoeffPoly`: the substitution `X_τ ↦ g_τ X_τ h_τ`.
* `TauCeti.DualWeylModule.isHomogeneous_prodSchurCoeffPoly`: `P_{A,ξ}` is homogeneous of degree
  `∑ τ, |μ τ|`. `TauCeti.DualWeylModule.rescale_prodSchurCoeffPoly`: rescaling all variables by `a`
  multiplies it by `a ^ ∑ τ, |μ τ|`.
* `TauCeti.DualWeylModule.jetPairing_prodSchurCoeffPoly`: the jet of `F` along `P_{A,ξ}` is a
  coefficient of the Schur jet matrix of `F`.
* `TauCeti.DualWeylModule.map_prodSchurCoeffPoly` and
  `TauCeti.DualWeylModule.prodSchurJetMatrix_map`: base change.

## Attribution

Adapted from `New.schurCoeffPoly`, `New.eval_schurCoeffPoly`, `New.dotProduct_schurJet_mulVec`,
`New.map_schurJet` and `New.isHomogeneous_schur` in
`src/Lib/Weil/CompactLift/ThetaKernelDefs.lean`, and from `New.schurJet` in
`src/Lib/Weil/Construction/ThetaJets.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC). There the coefficients are complex, the places are those of a number field and the
shapes are given by column counts; here the ring and the index type are arbitrary, and the
tableaux are those of `TauCeti.DualWeylModule.schurMatrix`.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] {N N' : ℕ} (μ : Φ → YoungDiagram)

/-! ### The generic Schur matrix -/

variable (R N N') in
/-- The multi-place Schur matrix `S_μ(X)` of the generic `N' × N` matrices `X_τ`, whose entries are
the variables `X (τ, b, c)`. -/
noncomputable def genericProdSchurMatrix :
    Matrix (∀ τ, BoundedSSYT N' (μ τ)) (∀ τ, BoundedSSYT N (μ τ))
      (MvPolynomial (Φ × Fin N' × Fin N) R) :=
  prodSchurMatrix μ fun τ ↦ Matrix.of fun b c ↦ X (τ, b, c)

variable (R N N') in
/-- `genericProdSchurMatrix` is the multi-place Schur matrix of the matrices of variables. -/
theorem genericProdSchurMatrix_def :
    genericProdSchurMatrix R N N' μ =
      prodSchurMatrix μ fun τ ↦ Matrix.of fun b c ↦ X (τ, b, c) :=
  (rfl)

/-- **Every multi-place Schur matrix is a specialisation of the generic one**, along any ring
homomorphism out of the polynomial ring. -/
theorem genericProdSchurMatrix_map {S : Type*} [CommRing S]
    (φ : MvPolynomial (Φ × Fin N' × Fin N) R →+* S) :
    (genericProdSchurMatrix R N N' μ).map φ =
      prodSchurMatrix μ fun τ ↦ Matrix.of fun b c ↦ φ (X (τ, b, c)) := by
  rw [genericProdSchurMatrix, prodSchurMatrix_map (N := fun _ ↦ N) (N' := fun _ ↦ N')]
  exact congrArg _ (funext fun τ ↦ Matrix.ext fun b c ↦ by rw [Matrix.map_apply, Matrix.of_apply,
    Matrix.of_apply])

/-- Changing the coefficients of the generic Schur matrix gives the generic Schur matrix. -/
@[simp]
theorem map_genericProdSchurMatrix_apply {S : Type*} [CommRing S] (φ : R →+* S)
    (T : ∀ τ, BoundedSSYT N' (μ τ)) (U : ∀ τ, BoundedSSYT N (μ τ)) :
    map φ (genericProdSchurMatrix R N N' μ T U) = genericProdSchurMatrix S N N' μ T U := by
  have h := genericProdSchurMatrix_map (R := R) (N := N) (N' := N') μ (map (σ := _) φ)
  simp only [map_X] at h
  exact congrFun₂ h T U

/-- Rescaling all variables by `a` multiplies the entries of the generic Schur matrix by
`a ^ ∑ τ, |μ τ|`. -/
@[simp]
theorem rescale_genericProdSchurMatrix_apply (a : R) (T : ∀ τ, BoundedSSYT N' (μ τ))
    (U : ∀ τ, BoundedSSYT N (μ τ)) :
    rescale (fun _ ↦ a) (genericProdSchurMatrix R N N' μ T U) =
      a ^ (∑ τ, (μ τ).card) • genericProdSchurMatrix R N N' μ T U := by
  have h := genericProdSchurMatrix_map (R := R) (N := N) (N' := N') μ
    (rescale (R := R) fun _ ↦ a).toRingHom
  have hsmul := prodSchurMatrix_smul (N := fun _ ↦ N) (N' := fun _ ↦ N') μ
    (fun _ ↦ (C a : MvPolynomial (Φ × Fin N' × Fin N) R))
    fun τ ↦ Matrix.of fun b c ↦ X (τ, b, c)
  have hX : (fun τ ↦ Matrix.of fun b c ↦
      (rescale (R := R) fun _ ↦ a).toRingHom (X (τ, b, c) : MvPolynomial (Φ × Fin N' × Fin N) R)) =
      fun τ ↦ (C a : MvPolynomial (Φ × Fin N' × Fin N) R) •
        Matrix.of fun (b : Fin N') (c : Fin N) ↦ X (τ, b, c) := by
    ext τ b c : 3
    simp
  rw [hX, hsmul, Finset.prod_pow_eq_pow_sum, ← C_pow] at h
  have h' := congrFun₂ h T U
  rwa [Matrix.smul_apply, smul_eq_mul, ← smul_eq_C_mul] at h'

/-- **Homogeneity.** The entries of the generic Schur matrix are homogeneous of degree
`∑ τ, |μ τ|`. -/
theorem isHomogeneous_genericProdSchurMatrix_apply (T : ∀ τ, BoundedSSYT N' (μ τ))
    (U : ∀ τ, BoundedSSYT N (μ τ)) :
    (genericProdSchurMatrix R N N' μ T U).IsHomogeneous (∑ τ, (μ τ).card) := by
  -- Over `ℤ`, rescaling by `2` detects the degree of every monomial; then change the coefficients.
  have hZ : (genericProdSchurMatrix ℤ N N' μ T U).IsHomogeneous (∑ τ, (μ τ).card) := by
    intro d hd
    have h := congrArg (·.coeff d) (rescale_genericProdSchurMatrix_apply (R := ℤ) μ 2 T U)
    rw [coeff_rescale, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Finsupp.prod_pow_eq_pow_degree] at h
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
    exact Int.pow_right_injective (by norm_num) (mul_right_cancel₀ hd h)
  simpa using hZ.map (Int.castRingHom R)

/-! ### Schur coefficient polynomials -/

variable [DecidableEq Φ]

open Classical in
/-- The **Schur coefficient polynomial** `P_{A,ξ} = A ⬝ᵥ S_μ(X) *ᵥ ξ` of a covector `A` and a vector
`ξ`, both in tableau coordinates: the matrix coefficient of the generic Schur matrix, a polynomial
in the entries of the matrices `X_τ`. It is bilinear in `A` and `ξ`. -/
noncomputable def prodSchurCoeffPoly :
    ((∀ τ, BoundedSSYT N' (μ τ)) → R) →ₗ[R] ((∀ τ, BoundedSSYT N (μ τ)) → R) →ₗ[R]
      MvPolynomial (Φ × Fin N' × Fin N) R :=
  Matrix.toLinearMap₂' R (genericProdSchurMatrix R N N' μ)

/-- `P_{A,ξ}` as a combination of the entries of the generic Schur matrix. -/
theorem prodSchurCoeffPoly_eq_sum (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    prodSchurCoeffPoly μ A ξ =
      ∑ T, ∑ U, (A T * ξ U) • genericProdSchurMatrix R N N' μ T U := by
  simp [prodSchurCoeffPoly, Matrix.toLinearMap₂'_apply, mul_smul]

/-- `P_{A,ξ} = A ⬝ᵥ S_μ(X) *ᵥ ξ`, with `A` and `ξ` read as vectors of constant polynomials. -/
theorem prodSchurCoeffPoly_apply (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    prodSchurCoeffPoly μ A ξ = C ∘ A ⬝ᵥ genericProdSchurMatrix R N N' μ *ᵥ C ∘ ξ := by
  simp only [prodSchurCoeffPoly_eq_sum, dotProduct, mulVec, Function.comp_apply, Finset.mul_sum,
    smul_eq_C_mul, C_mul]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring

/-- On basis vectors the Schur coefficient polynomials are the entries of the generic Schur
matrix. -/
@[simp]
theorem prodSchurCoeffPoly_single_single [∀ τ, DecidableEq (BoundedSSYT N' (μ τ))]
    [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (T : ∀ τ, BoundedSSYT N' (μ τ))
    (U : ∀ τ, BoundedSSYT N (μ τ)) :
    prodSchurCoeffPoly μ (Pi.single T (1 : R)) (Pi.single U 1) =
      genericProdSchurMatrix R N N' μ T U := by
  simp [prodSchurCoeffPoly_eq_sum, Pi.single_apply, ite_smul]

/-- **Values of a Schur coefficient polynomial.** At a family of matrices `z` over a
commutative `R`-algebra, `P_{A,ξ}` takes the value `A ⬝ᵥ S_μ(z) *ᵥ ξ`. -/
theorem aeval_prodSchurCoeffPoly {S : Type*} [CommRing S] [Algebra R S]
    (z : Φ × Fin N' × Fin N → S) (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    aeval z (prodSchurCoeffPoly μ A ξ) = algebraMap R S ∘ A ⬝ᵥ
      prodSchurMatrix μ (fun τ ↦ Matrix.of fun b c ↦ z (τ, b, c)) *ᵥ algebraMap R S ∘ ξ := by
  have h (T : ∀ τ, BoundedSSYT N' (μ τ)) (U : ∀ τ, BoundedSSYT N (μ τ)) :
      aeval z (genericProdSchurMatrix R N N' μ T U) =
        prodSchurMatrix μ (fun τ ↦ Matrix.of fun b c ↦ z (τ, b, c)) T U := by
    have h := congrFun₂ (genericProdSchurMatrix_map (N := N) (N' := N') μ
      (aeval (R := R) z).toRingHom) T U
    simpa using h
  simp only [prodSchurCoeffPoly_eq_sum, map_sum, map_smul, h, dotProduct, mulVec,
    Function.comp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ by
    rw [Algebra.smul_def, map_mul]; ring

/-- The value of `P_{A,ξ}` at a family of matrices `z` over `R` is `A ⬝ᵥ S_μ(z) *ᵥ ξ`. -/
theorem eval_prodSchurCoeffPoly (z : Φ × Fin N' × Fin N → R)
    (A : (∀ τ, BoundedSSYT N' (μ τ)) → R) (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    eval z (prodSchurCoeffPoly μ A ξ) =
      A ⬝ᵥ prodSchurMatrix μ (fun τ ↦ Matrix.of fun b c ↦ z (τ, b, c)) *ᵥ ξ := by
  simpa [Function.comp_def, aeval_eq_eval] using aeval_prodSchurCoeffPoly μ z A ξ

/-- For `N' = N`, the value of `P_{A,ξ}` at the identity matrices is `A ⬝ᵥ ξ`. In particular
`P_{A,ξ}` is nonzero if `A ⬝ᵥ ξ` is. -/
theorem eval_one_prodSchurCoeffPoly (A ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    eval (fun p : Φ × Fin N × Fin N ↦ (1 : Matrix (Fin N) (Fin N) R) p.2.1 p.2.2)
      (prodSchurCoeffPoly μ A ξ) = A ⬝ᵥ ξ := by
  classical
  have h : (fun _ : Φ ↦ Matrix.of fun b c ↦ (1 : Matrix (Fin N) (Fin N) R) b c) = fun _ ↦ 1 :=
    funext fun _ ↦ Matrix.ext fun b c ↦ Matrix.of_apply _ b c
  rw [eval_prodSchurCoeffPoly, h, prodSchurMatrix_one (N := fun _ ↦ N), one_mulVec]

/-- Changing the coefficients of a Schur coefficient polynomial. -/
@[simp]
theorem map_prodSchurCoeffPoly {S : Type*} [CommRing S] (φ : R →+* S)
    (A : (∀ τ, BoundedSSYT N' (μ τ)) → R) (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    map φ (prodSchurCoeffPoly μ A ξ) = prodSchurCoeffPoly μ (φ ∘ A) (φ ∘ ξ) := by
  simp [prodSchurCoeffPoly_eq_sum, smul_eq_C_mul]

/-- **Substitution on both sides.** The substitution `X_τ ↦ g_τ X_τ h_τ` sends `P_{A,ξ}` to the
Schur coefficient polynomial of `A S_μ(g)` and `S_μ(h) ξ`. -/
theorem linearSubst_prodSchurCoeffPoly (g : Φ → Matrix (Fin N') (Fin N') R)
    (h : Φ → Matrix (Fin N) (Fin N) R) (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    linearSubst (Matrix.of fun p q : Φ × Fin N' × Fin N ↦
        if p.1 = q.1 then g p.1 p.2.1 q.2.1 * h p.1 q.2.2 p.2.2 else 0)
        (prodSchurCoeffPoly μ A ξ) =
      prodSchurCoeffPoly μ (A ᵥ* prodSchurMatrix μ g) (prodSchurMatrix μ h *ᵥ ξ) := by
  -- The rows of the substitution are the entries of `g_τ X_τ h_τ`.
  have hz : (fun τ ↦ Matrix.of fun (b : Fin N') (c : Fin N) ↦ ∑ q : Φ × Fin N' × Fin N,
        C (Matrix.of (fun p q : Φ × Fin N' × Fin N ↦
          if p.1 = q.1 then g p.1 p.2.1 q.2.1 * h p.1 q.2.2 p.2.2 else 0) (τ, b, c) q) * X q) =
      fun τ ↦ (g τ).map (C (σ := Φ × Fin N' × Fin N)) *
        ((Matrix.of fun (b : Fin N') (c : Fin N) ↦ X (τ, b, c)) * (h τ).map C) := by
    ext τ b c : 2
    simp only [Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.map_apply]
    rw [Finset.sum_eq_single τ (fun σ _ hσ ↦ by simp [hσ.symm]) (by simp)]
    simp only [ite_true, C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hA : C ∘ A ᵥ* (prodSchurMatrix μ g).map (C (σ := Φ × Fin N' × Fin N)) =
      C ∘ (A ᵥ* prodSchurMatrix μ g) :=
    funext fun T ↦ (RingHom.map_vecMul C _ _ T).symm
  have hξ : (prodSchurMatrix μ h).map (C (σ := Φ × Fin N' × Fin N)) *ᵥ C ∘ ξ =
      C ∘ (prodSchurMatrix μ h *ᵥ ξ) :=
    funext fun U ↦ (RingHom.map_mulVec C _ _ U).symm
  have hS : prodSchurMatrix (N := fun _ ↦ N) (N' := fun _ ↦ N') μ
      (fun τ ↦ (g τ).map (C (σ := Φ × Fin N' × Fin N)) *
        ((Matrix.of fun (b : Fin N') (c : Fin N) ↦ X (τ, b, c)) *
          (h τ).map (C (σ := Φ × Fin N' × Fin N)))) =
      (prodSchurMatrix μ g).map C *
        (genericProdSchurMatrix R N N' μ * (prodSchurMatrix μ h).map C) := by
    rw [prodSchurMatrix_mul (N := fun _ ↦ N) (N' := fun _ ↦ N') (N'' := fun _ ↦ N'),
      prodSchurMatrix_mul (N := fun _ ↦ N) (N' := fun _ ↦ N) (N'' := fun _ ↦ N'),
      prodSchurMatrix_map (N := fun _ ↦ N') (N' := fun _ ↦ N'),
      prodSchurMatrix_map (N := fun _ ↦ N) (N' := fun _ ↦ N), genericProdSchurMatrix_def]
  rw [linearSubst_eq_aeval, aeval_prodSchurCoeffPoly, hz, hS, algebraMap_eq,
    prodSchurCoeffPoly_apply, ← hA, ← hξ]
  simp only [← mulVec_mulVec, dotProduct_mulVec]

/-- Rescaling all variables by `a` multiplies `P_{A,ξ}` by `a ^ ∑ τ, |μ τ|`. -/
@[simp]
theorem rescale_prodSchurCoeffPoly (a : R) (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    rescale (fun _ ↦ a) (prodSchurCoeffPoly μ A ξ) =
      a ^ (∑ τ, (μ τ).card) • prodSchurCoeffPoly μ A ξ := by
  simp only [prodSchurCoeffPoly_eq_sum, map_sum, map_smul, rescale_genericProdSchurMatrix_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ smul_comm _ _ _

/-- **Homogeneity.** `P_{A,ξ}` is homogeneous of degree `∑ τ, |μ τ|`. -/
theorem isHomogeneous_prodSchurCoeffPoly (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) :
    (prodSchurCoeffPoly μ A ξ).IsHomogeneous (∑ τ, (μ τ).card) := by
  rw [prodSchurCoeffPoly_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun T _ ↦ IsHomogeneous.sum _ _ _ fun U _ ↦ ?_
  exact (homogeneousSubmodule _ R _).smul_mem _ (isHomogeneous_genericProdSchurMatrix_apply μ T U)

/-! ### Schur jet matrices -/

/-- The **Schur jet matrix** of a power series `F` in the entries of the matrices `X_τ`: its entry
at `(T, U)` is the jet of `F` along the entry `S_μ(X) T U` of the generic Schur matrix. -/
noncomputable def prodSchurJetMatrix :
    MvPowerSeries (Φ × Fin N' × Fin N) R →ₗ[R]
      Matrix (∀ τ, BoundedSSYT N' (μ τ)) (∀ τ, BoundedSSYT N (μ τ)) R where
  toFun F := Matrix.of fun T U ↦ jetPairing (genericProdSchurMatrix R N N' μ T U) F
  map_add' F G := by ext; simp
  map_smul' a F := by ext; simp

omit [DecidableEq Φ] in
/-- The entries of the Schur jet matrix are jets along the entries of the generic Schur matrix. -/
@[simp]
theorem prodSchurJetMatrix_apply (F : MvPowerSeries (Φ × Fin N' × Fin N) R)
    (T : ∀ τ, BoundedSSYT N' (μ τ)) (U : ∀ τ, BoundedSSYT N (μ τ)) :
    prodSchurJetMatrix μ F T U = jetPairing (genericProdSchurMatrix R N N' μ T U) F :=
  (rfl)

/-- **Jets along Schur coefficient polynomials.** The jet of `F` along `P_{A,ξ}` is the coefficient
of the Schur jet matrix of `F` at `A` and `ξ`. -/
@[simp]
theorem jetPairing_prodSchurCoeffPoly (A : (∀ τ, BoundedSSYT N' (μ τ)) → R)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → R) (F : MvPowerSeries (Φ × Fin N' × Fin N) R) :
    jetPairing (prodSchurCoeffPoly μ A ξ) F = A ⬝ᵥ prodSchurJetMatrix μ F *ᵥ ξ := by
  simp only [prodSchurCoeffPoly_eq_sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, dotProduct, mulVec, prodSchurJetMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring

omit [DecidableEq Φ] in
/-- **Base change.** Applying a ring homomorphism to the Schur jet matrix of `F` gives the Schur jet
matrix of the series with the homomorphism applied to its coefficients. -/
@[simp]
theorem prodSchurJetMatrix_map {S : Type*} [CommRing S] (φ : R →+* S)
    (F : MvPowerSeries (Φ × Fin N' × Fin N) R) :
    (prodSchurJetMatrix μ F).map φ = prodSchurJetMatrix μ (MvPowerSeries.map φ F) := by
  ext T U
  simp [map_jetPairing]

end TauCeti.DualWeylModule
