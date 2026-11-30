/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.Algebra.Lie.EigenbasisScale
import TauCeti.LinearAlgebra.Eigenspace.Scale

/-!
# Real powers and logarithm of a positive-eigenbasis Lie automorphism

For a Lie algebra automorphism `P : L ≃ₗ⁅ℝ⁆ L` diagonal in a basis `b` with strictly positive
eigenvalues `lam i > 0`, extending `lam i ^ s` and `Real.log (lam i)` linearly via
`Module.Basis.scale` defines a one-parameter group of Lie automorphisms (`LieEquiv.rpow`) and a
Lie derivation (`LieEquiv.logDerivation`) independent of the eigenbasis and satisfying
`(log P) (σ y) = -σ ((log P) y)` whenever `σ` conjugates `P` to `P⁻¹`.

## Main definitions and results

* `LieEquiv.rpow`, `LieEquiv.rpow_apply_basis`, `LieEquiv.rpow_apply_of_eigenvector`,
  `LieEquiv.rpow_eq_of_basis`, `LieEquiv.rpow_zero`, `LieEquiv.rpow_one`,
  `LieEquiv.rpow_trans`, `LieEquiv.rpow_symm`.
* `LieEquiv.logDerivation`, `LieEquiv.logDerivation_apply_basis`,
  `LieEquiv.logDerivation_apply_of_eigenvector`, `LieEquiv.logDerivation_eq_of_basis`,
  `LieEquiv.logDerivation_apply_conj`.
-/

public section

namespace LieEquiv

open LieAlgebra

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

section Eigenbasis

variable (P : L ≃ₗ⁅ℝ⁆ L) (b : Module.Basis ι ℝ L) {lam : ι → ℝ}
  (hb : ∀ i, P (b i) = lam i • b i) (hlam : ∀ i, 0 < lam i)

/-- **Real power of a positive-eigenbasis Lie automorphism**: if `P : L ≃ₗ⁅ℝ⁆ L` acts on a basis
`b` by strictly positive eigenvalues `lam i > 0`, then extending `b i ↦ lam i ^ s • b i` linearly
yields a Lie algebra automorphism `P.rpow b hb hlam s`. -/
noncomputable def rpow (s : ℝ) : L ≃ₗ⁅ℝ⁆ L :=
  have hw (i : ι) : IsUnit (algebraMap ℝ ℝ |lam i| ^ s) :=
    (Real.rpow_pos_of_pos (abs_pos.mpr (hlam i).ne') s).ne'.isUnit
  { b.equiv (b.isUnitSMul hw) (Equiv.refl ι) with
    map_lie' {x y} := by
      simpa only [LinearEquiv.toFun_eq_coe, b.equiv_isUnitSMul_apply lam (fun t ↦ |t| ^ s) hw]
        using b.scale_lie lam (fun i ↦ by simpa using hb i) P.map_lie (fun t ↦ |t| ^ s)
          (fun a c ↦ by rw [abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg c)]) x y }

private theorem rpow_apply (s : ℝ) (x : L) :
    P.rpow b hb hlam s x = b.scale lam (fun t ↦ |t| ^ s) x :=
  b.equiv_isUnitSMul_apply lam (fun t ↦ |t| ^ s) _ x

/-- On each eigenbasis vector `b i`, `P.rpow b hb hlam s` acts by `lam i ^ s`. -/
@[simp]
theorem rpow_apply_basis (s : ℝ) (i : ι) :
    P.rpow b hb hlam s (b i) = lam i ^ s • b i := by
  rw [rpow_apply, b.scale_apply_basis, Algebra.algebraMap_self, RingHom.id_apply,
    abs_of_pos (hlam i)]

/-- On every `μ`-eigenvector of `P`, `P.rpow b hb hlam s` acts by `μ ^ s`. -/
theorem rpow_apply_of_eigenvector (s : ℝ) {v : L} {μ : ℝ} (hv : P v = μ • v) :
    P.rpow b hb hlam s v = μ ^ s • v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp fun h ↦ hv0 (b.repr.map_eq_zero_iff.mp h)
    have hμpos : 0 < μ :=
      b.eq_of_apply_eq_smul_of_repr_ne_zero (f := (P : L →ₗ[ℝ] L)) hb hv
        (by simpa using hi) ▸ hlam i
    rw [rpow_apply, b.scale_apply_of_eigenvector lam (N := (P : L →ₗ[ℝ] L))
      (fun j ↦ by simp [hb j]) (fun t ↦ |t| ^ s) (by simpa using hv)]
    simp [abs_of_pos hμpos]

/-- The zeroth power `P^0` is the identity automorphism. -/
@[simp]
theorem rpow_zero : P.rpow b hb hlam 0 = LieEquiv.refl :=
  LieEquiv.ext (LinearMap.congr_fun (b.ext fun i ↦ by simp))

/-- The first power `P^1` is `P` itself. -/
@[simp]
theorem rpow_one : P.rpow b hb hlam 1 = P :=
  LieEquiv.ext (LinearMap.congr_fun (b.ext fun i ↦ by simp [hb i]))

/-- Real powers of `P` satisfy `(P^s).trans (P^t) = P^(s + t)`. -/
theorem rpow_trans (s t : ℝ) :
    (P.rpow b hb hlam s).trans (P.rpow b hb hlam t) = P.rpow b hb hlam (s + t) :=
  LieEquiv.ext (LinearMap.congr_fun (b.ext fun i ↦ by
    simp [smul_smul, ← Real.rpow_add (hlam i)]))

/-- The inverse of `P^s` is `P^(-s)`. -/
@[simp]
theorem rpow_symm (s : ℝ) : (P.rpow b hb hlam s).symm = P.rpow b hb hlam (-s) := by
  ext x; rw [symm_apply_eq]; simp [← trans_apply, rpow_trans]

/-- **Spectral logarithm of a positive-eigenbasis Lie automorphism**: extending
`b i ↦ Real.log (lam i) • b i` linearly defines a Lie derivation of `L`. -/
noncomputable def logDerivation : LieDerivation ℝ L L where
  toLinearMap := b.scale lam Real.log
  leibniz' := b.scale_leibniz lam (fun i ↦ by simpa using hb i) P.map_lie Real.log
    (fun i j ↦ Real.log_mul (hlam i).ne' (hlam j).ne')

/-- On each eigenbasis vector `b i`, `P.logDerivation b hb hlam` scales by `Real.log (lam i)`. -/
@[simp]
theorem logDerivation_apply_basis (i : ι) :
    P.logDerivation b hb hlam (b i) = Real.log (lam i) • b i := by
  simp [logDerivation]

/-- On every `μ`-eigenvector of `P`, `P.logDerivation b hb hlam` scales by `Real.log μ`. -/
theorem logDerivation_apply_of_eigenvector {v : L} {μ : ℝ} (hv : P v = μ • v) :
    P.logDerivation b hb hlam v = Real.log μ • v := by
  simpa [logDerivation] using b.scale_apply_of_eigenvector lam (N := (P : L →ₗ[ℝ] L))
    (fun i ↦ by simp [hb i]) Real.log (by simpa using hv)

/-- If a linear map `σ` conjugates `P` to `P⁻¹` (`σ (P x) = P.symm (σ x)`), then `log P`
anticommutes with `σ`. -/
theorem logDerivation_apply_conj (σ : L →ₗ[ℝ] L) (hσ : ∀ x, σ (P x) = P.symm (σ x)) (y : L) :
    P.logDerivation b hb hlam (σ y) = -σ (P.logDerivation b hb hlam y) := by
  have hlin : (P.logDerivation b hb hlam : L →ₗ[ℝ] L).comp σ =
      -(σ.comp (P.logDerivation b hb hlam : L →ₗ[ℝ] L)) := b.ext fun i ↦ by
    have hPi := P.toLinearEquiv.apply_eq_inv_smul_of_conj σ hσ (hlam i).ne' (hb i)
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LieDerivation.coeFn_coe, logDerivation_apply_of_eigenvector P b hb hlam hPi, Real.log_inv,
      logDerivation_apply_basis, map_smul, neg_smul]
  simpa using LinearMap.congr_fun hlin y

end Eigenbasis

/-- `P.rpow` does not depend on the choice of positive eigenbasis. -/
theorem rpow_eq_of_basis {ι₁ ι₂ : Type*} (P : L ≃ₗ⁅ℝ⁆ L)
    (b₁ : Module.Basis ι₁ ℝ L) {lam₁ : ι₁ → ℝ} (hb₁ : ∀ i, P (b₁ i) = lam₁ i • b₁ i)
    (hlam₁ : ∀ i, 0 < lam₁ i) (b₂ : Module.Basis ι₂ ℝ L) {lam₂ : ι₂ → ℝ}
    (hb₂ : ∀ i, P (b₂ i) = lam₂ i • b₂ i) (hlam₂ : ∀ i, 0 < lam₂ i) (s : ℝ) :
    P.rpow b₁ hb₁ hlam₁ s = P.rpow b₂ hb₂ hlam₂ s :=
  LieEquiv.ext (LinearMap.congr_fun (b₁.ext fun i ↦ by
    simp [rpow_apply_of_eigenvector P b₂ hb₂ hlam₂ s (hb₁ i)]))

/-- `P.logDerivation` does not depend on the choice of positive eigenbasis. -/
theorem logDerivation_eq_of_basis {ι₁ ι₂ : Type*} (P : L ≃ₗ⁅ℝ⁆ L)
    (b₁ : Module.Basis ι₁ ℝ L) {lam₁ : ι₁ → ℝ} (hb₁ : ∀ i, P (b₁ i) = lam₁ i • b₁ i)
    (hlam₁ : ∀ i, 0 < lam₁ i) (b₂ : Module.Basis ι₂ ℝ L) {lam₂ : ι₂ → ℝ}
    (hb₂ : ∀ i, P (b₂ i) = lam₂ i • b₂ i) (hlam₂ : ∀ i, 0 < lam₂ i) :
    P.logDerivation b₁ hb₁ hlam₁ = P.logDerivation b₂ hb₂ hlam₂ :=
  LieDerivation.ext (LinearMap.congr_fun (b₁.ext fun i ↦ by
    simp [LieDerivation.coeFn_coe, logDerivation_apply_of_eigenvector P b₂ hb₂ hlam₂ (hb₁ i)]))

end LieEquiv
