/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial.Matrix
import TauCeti.Geometry.Lie.Tangent.Unitary

/-!
# The Chern, Chern character, Pontryagin and Euler polynomials

Let `G` be a real Lie group and `ρ` a representation of `G` by matrices, with differential `dρ` at
the identity. This file defines the invariant polynomials on the Lie algebra of `G` whose
Chern–Weil forms are the classical characteristic forms, with all factors `2π` and `i` included.

* `TauCeti.Lie.chernPolynomial ρ k`, for a complex representation: the coefficient of `T ^ k` in
  `det (1 + T (i / 2π) dρ(X))`.
* `TauCeti.Lie.chernCharacterPolynomial ρ k`, for a complex representation:
  `tr (((i / 2π) dρ(X)) ^ k) / k!`.
* `TauCeti.Lie.pontryaginPolynomial ρ k`, for a real representation: the coefficient of `T ^ (2 k)`
  in `det (1 + T dρ(X) / 2π)`, of degree `2 k`.
* `TauCeti.Lie.eulerPolynomial ρ hρ h`, for a representation by special orthogonal matrices of size
  `2 k`: the Pfaffian of `dρ(X) / 2π`, of degree `k`.

**Real values.** On the Lie algebra of a group acting by unitary matrices, `i dρ(X)` is Hermitian,
so the Chern and Chern character polynomials take real values. The real-valued polynomials
`TauCeti.Lie.realChernPolynomial` and `TauCeti.Lie.realChernCharacterPolynomial` are defined as the
real parts, and for unitary `ρ` they give back the complex ones
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernPolynomial`,
`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernCharacterPolynomial`).

**Relations.** The Pontryagin polynomial `p_k` of a real representation is `(-1) ^ k c_{2k}` of its
complexification (`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_pontryaginPolynomial`), and the
square of the Euler polynomial of a representation of size `2 k` is `p_k`
(`TauCeti.Lie.eulerPolynomial_apply_const_sq`).

**Direct sums.** For a block-diagonal representation the Chern polynomials satisfy
`c_k(X ⊕ Y) = ∑_{i + j = k} c_i(X) c_j(Y)`, the Chern character polynomials are additive and the
Euler polynomials are multiplicative. If one of the summands is a representation by orthogonal
matrices, the Pontryagin polynomials satisfy the same formula as the Chern polynomials; for other
real representations there are further terms, from odd degrees.

## References

* Johan L. Dupont, *Curvature and Characteristic Classes*, Theorem 7.3 and Theorem 7.17 (the
  Chern–Weil Chern and Pontryagin classes).
-/

public section

noncomputable section

open Finset Polynomial
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Real

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Definitions and values -/

/-- The **Chern polynomial** `c_k` of a complex representation `ρ`: the invariant polynomial of
degree `k` whose value at `X` is the coefficient of `T ^ k` in `det (1 + T (i / 2π) dρ(X))`. -/
def chernPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℂ k :=
  detInvariantPolynomial ρ (Complex.I / (2 * π)) k

theorem chernPolynomial_def (ρ : G →* Matrix n n ℂ) (k : ℕ) :
    chernPolynomial (I := I) ρ k = detInvariantPolynomial ρ (Complex.I / (2 * π)) k := (rfl)

/-- The value of the Chern polynomial `c_k` at `X`. -/
theorem chernPolynomial_apply_const (ρ : G →* Matrix n n ℂ) (k : ℕ) (X : E) :
    (chernPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : ℂ[X]) •
        ((Complex.I / (2 * π)) • mvfderiv I ρ 1 X).map C)).coeff k :=
  detInvariantPolynomial_apply_const ρ _ k X

/-- The Chern polynomial `c₀` is `1`. -/
@[simp]
theorem chernPolynomial_zero_apply (ρ : G →* Matrix n n ℂ) (v : Fin 0 → E) :
    (chernPolynomial (I := I) ρ 0).val v = 1 :=
  detInvariantPolynomial_zero_apply ρ _ v

/-- The Chern polynomial `c₁` is `(i / 2π) tr dρ(X)`. -/
theorem chernPolynomial_one_apply (ρ : G →* Matrix n n ℂ) (v : Fin 1 → E) :
    (chernPolynomial (I := I) ρ 1).val v =
      Complex.I / (2 * π) * (mvfderiv I ρ 1 (v 0)).trace :=
  detInvariantPolynomial_one_apply ρ _ v

/-- The Chern polynomials vanish in degrees above the size of the representation. -/
theorem chernPolynomial_eq_zero (ρ : G →* Matrix n n ℂ) {k : ℕ} (hk : Fintype.card n < k) :
    chernPolynomial (I := I) ρ k = 0 :=
  detInvariantPolynomial_eq_zero ρ _ hk

/-- The trace of complex matrices times a scalar `c`, as a continuous real-linear map. -/
private def scaledTrace (c : ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (c • Matrix.traceLinearMap n ℝ ℂ)

private theorem scaledTrace_apply (c : ℂ) (A : Matrix n n ℂ) :
    scaledTrace c A = c * A.trace := (rfl)

/-- The **Chern character polynomial** `ch_k` of a complex representation `ρ`: the invariant
polynomial `X ↦ tr (((i / 2π) dρ(X)) ^ k) / k!` of degree `k`. -/
def chernCharacterPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℂ k :=
  traceInvariantPolynomial ρ (scaledTrace ((Complex.I / (2 * π)) ^ k / k.factorial))
    (fun a b ↦ by rw [scaledTrace_apply, scaledTrace_apply, Matrix.trace_mul_comm]) k

/-- The value of the Chern character polynomial `ch_k` at `X`. -/
theorem chernCharacterPolynomial_apply_const (ρ : G →* Matrix n n ℂ) (k : ℕ) (X : E) :
    (chernCharacterPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (((Complex.I / (2 * π)) • mvfderiv I ρ 1 X) ^ k).trace / k.factorial := by
  rw [chernCharacterPolynomial, traceInvariantPolynomial_apply_const, scaledTrace_apply, smul_pow,
    Matrix.trace_smul, smul_eq_mul, mul_div_right_comm]

/-- The **Pontryagin polynomial** `p_k` of a real representation `ρ`: the invariant polynomial of
degree `2 k` whose value at `X` is the coefficient of `T ^ (2 k)` in `det (1 + T dρ(X) / 2π)`. -/
def pontryaginPolynomial (ρ : G →* Matrix n n ℝ) (k : ℕ) : invariantPolynomials I G ℝ (2 * k) :=
  detInvariantPolynomial ρ (1 / (2 * π)) (2 * k)

theorem pontryaginPolynomial_def (ρ : G →* Matrix n n ℝ) (k : ℕ) :
    pontryaginPolynomial (I := I) ρ k = detInvariantPolynomial ρ (1 / (2 * π)) (2 * k) := (rfl)

/-- The value of the Pontryagin polynomial `p_k` at `X`. -/
theorem pontryaginPolynomial_apply_const (ρ : G →* Matrix n n ℝ) (k : ℕ) (X : E) :
    (pontryaginPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : ℝ[X]) •
        ((1 / (2 * π)) • mvfderiv I ρ 1 X).map C)).coeff (2 * k) :=
  detInvariantPolynomial_apply_const ρ _ (2 * k) X

/-- The Pontryagin polynomial `p₀` is `1`. -/
@[simp]
theorem pontryaginPolynomial_zero_apply (ρ : G →* Matrix n n ℝ) (v : Fin (2 * 0) → E) :
    (pontryaginPolynomial (I := I) ρ 0).val v = 1 :=
  -- The degree `2 * 0` reduces to `0`.
  detInvariantPolynomial_zero_apply ρ _ v

/-- The Pontryagin polynomial `p_k` vanishes when `2 k` exceeds the size of the representation. -/
theorem pontryaginPolynomial_eq_zero (ρ : G →* Matrix n n ℝ) {k : ℕ}
    (hk : Fintype.card n < 2 * k) : pontryaginPolynomial (I := I) ρ k = 0 :=
  detInvariantPolynomial_eq_zero ρ _ hk

section Euler

variable {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ}

/-- The **Euler polynomial** of a representation `ρ` by special orthogonal matrices of size `2 k`,
indexed by a finite linear order: the invariant polynomial of degree `k` whose value at `X` is the
Pfaffian of `dρ(X) / 2π`. -/
def eulerPolynomial (ρ : G →* Matrix α α ℝ) (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ)
    (h : Fintype.card α = 2 * k) : invariantPolynomials I G ℝ k :=
  pfaffianInvariantPolynomial ρ hρ (1 / (2 * π)) h

variable {ρ : G →* Matrix α α ℝ} {hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ}

theorem eulerPolynomial_def (h : Fintype.card α = 2 * k) :
    eulerPolynomial (I := I) ρ hρ h = pfaffianInvariantPolynomial ρ hρ (1 / (2 * π)) h := (rfl)

/-- The value of the Euler polynomial at `X` is the Pfaffian of `dρ(X) / 2π`. -/
theorem eulerPolynomial_apply_const (h : Fintype.card α = 2 * k) (X : E) :
    (eulerPolynomial (I := I) ρ hρ h).val (fun _ ↦ X) =
      ((1 / (2 * π)) • mvfderiv I ρ 1 X).pfaffian :=
  pfaffianInvariantPolynomial_apply_const _ h X

/-- **The square of the Euler polynomial** of a representation of size `2 k` is the Pontryagin
polynomial `p_k`. -/
theorem eulerPolynomial_apply_const_sq (h : Fintype.card α = 2 * k) (X : E) :
    ((eulerPolynomial (I := I) ρ hρ h).val fun _ ↦ X) ^ 2 =
      (pontryaginPolynomial (I := I) ρ k).val fun _ ↦ X :=
  pfaffianInvariantPolynomial_apply_const_sq _ h X

/-- The square of the Euler polynomial, as an identity of invariant polynomials: `e · e = p_k`, with
the degree `k + k` of the product transported to `2 * k`. -/
theorem cast_eulerPolynomial_mul_self (h : Fintype.card α = 2 * k) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ invariantPolynomials I G ℝ q) (two_mul k).symm
        (invariantPolynomialMul (eulerPolynomial (I := I) ρ hρ h) (eulerPolynomial ρ hρ h)) =
      pontryaginPolynomial (I := I) ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomials_cast_apply, ← eulerPolynomial_apply_const_sq (hρ := hρ) h, sq]
    exact invariantPolynomialMul_apply_const _ _ X

end Euler

/-! ### Real values on unitary representations -/

/-- The real part of the Chern polynomial `c_k` of a complex representation, a real-valued invariant
polynomial. For a representation by unitary matrices it is `c_k` itself
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernPolynomial`). -/
def realChernPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℝ k :=
  invariantPolynomialMapCoeff Complex.reCLM (chernPolynomial ρ k)

theorem realChernPolynomial_apply (ρ : G →* Matrix n n ℂ) (k : ℕ) (v : Fin k → E) :
    (realChernPolynomial (I := I) ρ k).val v = ((chernPolynomial (I := I) ρ k).val v).re :=
  invariantPolynomialMapCoeff_apply _ _ _

/-- The real part of the Chern character polynomial `ch_k` of a complex representation, a
real-valued invariant polynomial. For a representation by unitary matrices it is `ch_k` itself
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernCharacterPolynomial`). -/
def realChernCharacterPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℝ k :=
  invariantPolynomialMapCoeff Complex.reCLM (chernCharacterPolynomial ρ k)

theorem realChernCharacterPolynomial_apply (ρ : G →* Matrix n n ℂ) (k : ℕ) (v : Fin k → E) :
    (realChernCharacterPolynomial (I := I) ρ k).val v =
      ((chernCharacterPolynomial (I := I) ρ k).val v).re :=
  invariantPolynomialMapCoeff_apply _ _ _

/-- For a representation by unitary matrices, `(i / 2π) dρ(X)` is Hermitian. -/
theorem isHermitian_smul_mvfderiv_one {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (X : E) :
    ((Complex.I / (2 * π)) • mvfderiv I ρ 1 X).IsHermitian := by
  have hc : star (Complex.I / (2 * π)) = -(Complex.I / (2 * π)) := by
    simp [neg_div]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ρ.conjTranspose_mvfderiv_one hρ X, hc,
    smul_neg, neg_smul, neg_neg]

/-- **The Chern polynomials of a unitary representation are real-valued**: the real-valued
polynomial, viewed as a complex-valued one, is `c_k`. -/
theorem invariantPolynomialMapCoeff_ofReal_realChernPolynomial {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM (realChernPolynomial (I := I) ρ k) =
      chernPolynomial ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomialMapCoeff_apply, realChernPolynomial_apply, chernPolynomial_apply_const]
    exact Complex.conj_eq_iff_re.1
      ((isHermitian_smul_mvfderiv_one hρ X).star_coeff_det_one_add_X_smul k)

/-- **The Chern character polynomials of a unitary representation are real-valued**: the real-valued
polynomial, viewed as a complex-valued one, is `ch_k`. -/
theorem invariantPolynomialMapCoeff_ofReal_realChernCharacterPolynomial {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM (realChernCharacterPolynomial (I := I) ρ k) =
      chernCharacterPolynomial ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomialMapCoeff_apply, realChernCharacterPolynomial_apply,
      chernCharacterPolynomial_apply_const]
    refine Complex.conj_eq_iff_re.1 ?_
    have h := ((isHermitian_smul_mvfderiv_one (I := I) hρ X).pow k).eq
    rw [map_div₀, Complex.conj_natCast, starRingEnd_apply, ← Matrix.trace_conjTranspose, h]

/-! ### Pontryagin polynomials and complexification -/

/-- **Pontryagin and Chern polynomials**: for a real representation `ρ` with complexification `ρ'`,
the Pontryagin polynomial `p_k` of `ρ` is `(-1) ^ k c_{2k}` of `ρ'`. -/
theorem invariantPolynomialMapCoeff_ofReal_pontryaginPolynomial {ρ : G →* Matrix n n ℝ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) ρ 1) {ρ' : G →* Matrix n n ℂ}
    (hρ' : ∀ g, ρ' g = (ρ g).map Complex.ofReal) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM (pontryaginPolynomial (I := I) ρ k) =
      (-1 : ℝ) ^ k • chernPolynomial ρ' (2 * k) := by
  have h := detInvariantPolynomial_eq_invariantPolynomialMapCoeff (I := I)
    (⟨Complex.ofRealAm, Complex.continuous_ofReal⟩ : ℝ →A[ℝ] ℂ) hρ hρ' (1 / (2 * π)) (2 * k)
  refine Eq.trans h.symm (invariantPolynomials_ext fun X ↦ ?_)
  have hc : Complex.I / (2 * π) = Complex.I * ((1 / (2 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [chernPolynomial, hc, Submodule.coe_smul, smul_apply, detInvariantPolynomial_mul_apply_const,
    pow_mul, Complex.I_sq, Complex.real_smul, ← mul_assoc]
  rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]
  rfl

/-! ### Direct sums -/

section BlockDiagonal

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁]
  [Group G₁] [LieGroup I₁ 1 G₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂]
  [Group G₂] [LieGroup I₂ 1 G₂] {φ : G₁ × G₂ →* G} {m : Type*} [Fintype m] [DecidableEq m]

section Complex

variable {ρ : G →* Matrix (n ⊕ m) (n ⊕ m) ℂ} {ρ₁ : G₁ →* Matrix n n ℂ} {ρ₂ : G₂ →* Matrix m m ℂ}

/-- **The Chern polynomials of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)`, then
`c_k(dφ(X, Y)) = ∑_{i + j = k} c_i(X) c_j(Y)`. -/
theorem chernPolynomial_apply_groupLieAlgebraMap (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (chernPolynomial (I := I) ρ k).val (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (chernPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (chernPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 :=
  detInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ _ k X

/-- **The Chern character polynomials of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)`, then
`ch_k(dφ(X, Y)) = ch_k(X) + ch_k(Y)`. -/
theorem chernCharacterPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (chernCharacterPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (chernCharacterPolynomial (I := I₁) ρ₁ k).val (fun _ ↦ X.1) +
        (chernCharacterPolynomial (I := I₂) ρ₂ k).val fun _ ↦ X.2 := by
  let j : Matrix n n ℂ × Matrix m m ℂ →A[ℝ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    { toFun := fun A ↦ Matrix.fromBlocks A.1 0 0 A.2
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun A B ↦ by simp [Matrix.fromBlocks_multiply]
      map_zero' := Matrix.fromBlocks_zero
      map_add' := fun A B ↦ by simp [Matrix.fromBlocks_add]
      commutes' := fun a ↦ by
        simp [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      cont := continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd }
  exact traceInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ j hφρ _ _ _
    (fun a ↦ by
      rw [scaledTrace_apply, scaledTrace_apply, scaledTrace_apply, ← mul_add]
      exact congrArg _ (Matrix.trace_fromBlocks a.1 0 0 a.2)) k X

/-- The real Chern polynomials of a direct sum of unitary representations satisfy the same formula
as the complex ones. -/
theorem realChernPolynomial_apply_groupLieAlgebraMap (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁U : ∀ g, ρ₁ g ∈ Matrix.unitaryGroup n ℂ) (hρ₂U : ∀ g, ρ₂ g ∈ Matrix.unitaryGroup m ℂ)
    (k : ℕ) (X : E₁ × E₂) :
    (realChernPolynomial (I := I) ρ k).val (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (realChernPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (realChernPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 := by
  have h₁ (i : ℕ) : (chernPolynomial (I := I₁) ρ₁ i).val (fun _ ↦ X.1) =
      ((realChernPolynomial (I := I₁) ρ₁ i).val fun _ ↦ X.1 : ℝ) := by
    rw [← invariantPolynomialMapCoeff_ofReal_realChernPolynomial hρ₁U]
    exact invariantPolynomialMapCoeff_apply _ _ _
  have h₂ (i : ℕ) : (chernPolynomial (I := I₂) ρ₂ i).val (fun _ ↦ X.2) =
      ((realChernPolynomial (I := I₂) ρ₂ i).val fun _ ↦ X.2 : ℝ) := by
    rw [← invariantPolynomialMapCoeff_ofReal_realChernPolynomial hρ₂U]
    exact invariantPolynomialMapCoeff_apply _ _ _
  refine ((realChernPolynomial_apply ρ k _).trans (congrArg Complex.re
    (chernPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ k X))).trans ?_
  simp only [h₁, h₂, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The real Chern character polynomials of a direct sum are additive. -/
theorem realChernCharacterPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (realChernCharacterPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (realChernCharacterPolynomial (I := I₁) ρ₁ k).val (fun _ ↦ X.1) +
        (realChernCharacterPolynomial (I := I₂) ρ₂ k).val fun _ ↦ X.2 := by
  rw [realChernCharacterPolynomial_apply, realChernCharacterPolynomial_apply, ← Complex.add_re,
    ← chernCharacterPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ k X]
  exact realChernCharacterPolynomial_apply ρ k _

end Complex

/-- **The Pontryagin polynomials of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)` and `ρ₁` is a
representation by orthogonal matrices, then
`p_k(dφ(X, Y)) = ∑_{i + j = k} p_i(X) p_j(Y)`. The terms of odd degree of the general product
formula vanish because the values of `dρ₁` are skew-symmetric; nothing is assumed on `ρ₂`. -/
theorem pontryaginPolynomial_apply_groupLieAlgebraMap
    {ρ : G →* Matrix (n ⊕ m) (n ⊕ m) ℝ} {ρ₁ : G₁ →* Matrix n n ℝ} {ρ₂ : G₂ →* Matrix m m ℝ}
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℝ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℝ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℝ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁O : ∀ g, ρ₁ g ∈ Matrix.orthogonalGroup n ℝ) (k : ℕ) (X : E₁ × E₂) :
    (pontryaginPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (pontryaginPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (pontryaginPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 := by
  refine (detInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ _ (2 * k) X).trans ?_
  -- Only the pairs `(2 i, 2 j)` contribute.
  symm
  refine sum_of_injOn (fun p ↦ (2 * p.1, 2 * p.2)) ?_ ?_ ?_ fun p _ ↦ rfl
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    have h := mem_antidiagonal.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_antidiagonal.2 (by dsimp only; omega))
  · intro p hp hnot
    rw [mem_antidiagonal] at hp
    have hodd : Odd p.1 := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨i, hi⟩
      exact hnot ⟨(i, k - i), by simp only [mem_coe, mem_antidiagonal]; omega,
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    rw [detInvariantPolynomial_eq_zero_of_odd ρ₁ hρ₁O _ hodd, Submodule.coe_zero, zero_apply,
      zero_mul]

/-- **The Euler polynomial of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)`, with the indices of
`ρ₁` listed before those of `ρ₂`, then `e(dφ(X, Y)) = e(X) e(Y)`. -/
theorem eulerPolynomial_apply_groupLieAlgebraMap {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {k k₁ k₂ : ℕ} (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    {ρ : G →* Matrix (α ⊕ₗ β) (α ⊕ₗ β) ℝ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (α ⊕ₗ β) (α ⊕ₗ β) ℝ) ρ 1)
    (hρS : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup (α ⊕ₗ β) ℝ)
    {ρ₁ : G₁ →* Matrix α α ℝ} (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix α α ℝ) ρ₁ 1)
    (hρ₁S : ∀ g, ρ₁ g ∈ Matrix.specialOrthogonalGroup α ℝ)
    {ρ₂ : G₂ →* Matrix β β ℝ} (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix β β ℝ) ρ₂ 1)
    (hρ₂S : ∀ g, ρ₂ g ∈ Matrix.specialOrthogonalGroup β ℝ)
    (hφρ : ∀ g, ρ (φ g) = (Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)).submatrix ofLex ofLex)
    (h : Fintype.card (α ⊕ₗ β) = 2 * k) (h₁ : Fintype.card α = 2 * k₁)
    (h₂ : Fintype.card β = 2 * k₂) (X : E₁ × E₂) :
    (eulerPolynomial (I := I) ρ hρS h).val (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (eulerPolynomial (I := I₁) ρ₁ hρ₁S h₁).val (fun _ ↦ X.1) *
        (eulerPolynomial (I := I₂) ρ₂ hρ₂S h₂).val fun _ ↦ X.2 :=
  pfaffianInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρS hρ₁ hρ₁S hρ₂ hρ₂S hφρ _ h h₁ h₂ X

end BlockDiagonal

end TauCeti.Lie
