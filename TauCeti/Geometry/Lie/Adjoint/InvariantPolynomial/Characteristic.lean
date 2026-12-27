/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial.Matrix
import TauCeti.Geometry.Lie.Tangent.Unitary
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.Topology.Instances.Matrix.Block

/-!
# The Chern, Chern character, Pontryagin and Euler polynomials

Let `G` be a real Lie group and `ρ` a representation of `G` by matrices, with differential `dρ` at
the identity. This file defines the invariant polynomials on the Lie algebra of `G` whose
Chern–Weil forms are the classical characteristic forms, with all factors `2π` and `i` included.

* `TauCeti.Lie.chernInvariantPolynomial ρ k`, for a complex representation: the coefficient of
  `T ^ k` in `det (1 + T (i / 2π) dρ(X))`.
* `TauCeti.Lie.chernCharacterInvariantPolynomial ρ k`, for a complex representation:
  `tr (((i / 2π) dρ(X)) ^ k) / k!`.
* `TauCeti.Lie.pontryaginInvariantPolynomial ρ k`, for a real representation: the coefficient of
  `T ^ (2 k)` in `det (1 + T dρ(X) / 2π)`, of degree `2 k`.
* `TauCeti.Lie.eulerInvariantPolynomial ρ hρ h`, for a representation by special orthogonal matrices
  of size `2 k`: the Pfaffian of `dρ(X) / 2π`, of degree `k`.

**Real values.** On the Lie algebra of a group acting by unitary matrices, `i dρ(X)` is Hermitian,
so the Chern and Chern character polynomials take real values. The real-valued polynomials
`TauCeti.Lie.realChernInvariantPolynomial` and `TauCeti.Lie.realChernCharacterInvariantPolynomial`
are defined as the real parts, and for unitary `ρ` they give back the complex ones
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial`,
`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernCharacterInvariantPolynomial`).

**Relations.** The Pontryagin polynomial `p_k` of a real representation is `(-1) ^ k c_{2k}` of its
complexification (`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_pontryaginInvariantPolynomial`),
and the square of the Euler polynomial of a representation of size `2 k` is `p_k`
(`TauCeti.Lie.eulerInvariantPolynomial_apply_const_sq`).

**Pullback.** Each of the polynomials of `ρ` pulls back along a homomorphism `φ : G' → G` to the
polynomial of `ρ ∘ φ`, for instance
`TauCeti.Lie.invariantPolynomialComap_chernInvariantPolynomial`.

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
def chernInvariantPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℂ k :=
  detInvariantPolynomial ρ (Complex.I / (2 * π)) k

theorem chernInvariantPolynomial_def (ρ : G →* Matrix n n ℂ) (k : ℕ) :
    chernInvariantPolynomial (I := I) ρ k = detInvariantPolynomial ρ (Complex.I / (2 * π)) k :=
  (rfl)

/-- The value of the Chern polynomial `c_k` at `X`. -/
@[simp]
theorem chernInvariantPolynomial_apply_const (ρ : G →* Matrix n n ℂ) (k : ℕ) (X : E) :
    (chernInvariantPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : ℂ[X]) •
        ((Complex.I / (2 * π)) • mvfderiv I ρ 1 X).map C)).coeff k :=
  detInvariantPolynomial_apply_const ρ _ k X

/-- The Chern polynomial `c₀` is `1`. -/
@[simp]
theorem chernInvariantPolynomial_zero_apply (ρ : G →* Matrix n n ℂ) (v : Fin 0 → E) :
    (chernInvariantPolynomial (I := I) ρ 0).val v = 1 :=
  detInvariantPolynomial_zero_apply ρ _ v

/-- The Chern polynomial `c₁` is `(i / 2π) tr dρ(X)`. -/
theorem chernInvariantPolynomial_one_apply (ρ : G →* Matrix n n ℂ) (v : Fin 1 → E) :
    (chernInvariantPolynomial (I := I) ρ 1).val v =
      Complex.I / (2 * π) * (mvfderiv I ρ 1 (v 0)).trace :=
  detInvariantPolynomial_one_apply ρ _ v

/-- The Chern polynomials vanish in degrees above the size of the representation. -/
theorem chernInvariantPolynomial_eq_zero (ρ : G →* Matrix n n ℂ) {k : ℕ} (hk : Fintype.card n < k) :
    chernInvariantPolynomial (I := I) ρ k = 0 :=
  detInvariantPolynomial_eq_zero ρ _ hk

/-- The trace of complex matrices times a scalar `c`, as a continuous real-linear map. -/
private def scaledTrace (c : ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (c • Matrix.traceLinearMap n ℝ ℂ)

private theorem scaledTrace_apply (c : ℂ) (A : Matrix n n ℂ) :
    scaledTrace c A = c * A.trace := (rfl)

/-- The **Chern character polynomial** `ch_k` of a complex representation `ρ`: the invariant
polynomial `X ↦ tr (((i / 2π) dρ(X)) ^ k) / k!` of degree `k`. -/
def chernCharacterInvariantPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) :
    invariantPolynomials I G ℂ k :=
  traceInvariantPolynomial ρ (scaledTrace ((Complex.I / (2 * π)) ^ k / k.factorial))
    (fun a b ↦ by rw [scaledTrace_apply, scaledTrace_apply, Matrix.trace_mul_comm]) k

/-- The value of the Chern character polynomial `ch_k` at `X`. -/
@[simp]
theorem chernCharacterInvariantPolynomial_apply_const (ρ : G →* Matrix n n ℂ) (k : ℕ) (X : E) :
    (chernCharacterInvariantPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (((Complex.I / (2 * π)) • mvfderiv I ρ 1 X) ^ k).trace / k.factorial := by
  rw [chernCharacterInvariantPolynomial, traceInvariantPolynomial_apply_const, scaledTrace_apply,
    smul_pow, Matrix.trace_smul, smul_eq_mul, mul_div_right_comm]

/-- The polarization of the Chern character polynomial `ch_k`: its value at `(X₁, …, X_k)` is
`(i / 2π) ^ k / k!` times the average of `tr (dρ X_{σ 1} * ⋯ * dρ X_{σ k})` over the
permutations `σ`. -/
theorem chernCharacterInvariantPolynomial_apply (ρ : G →* Matrix n n ℂ) (k : ℕ) (v : Fin k → E) :
    (chernCharacterInvariantPolynomial (I := I) ρ k).val v =
      (Complex.I / (2 * π)) ^ k / k.factorial * ((k.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        (List.ofFn fun i ↦ mvfderiv I ρ 1 (v (σ i))).prod.trace) := by
  rw [chernCharacterInvariantPolynomial, traceInvariantPolynomial_apply]
  simp only [scaledTrace_apply, ← mul_sum, mul_smul_comm]

/-- The Chern character polynomial `ch₀` is the size of the representation. -/
@[simp]
theorem chernCharacterInvariantPolynomial_zero_apply (ρ : G →* Matrix n n ℂ) (v : Fin 0 → E) :
    (chernCharacterInvariantPolynomial (I := I) ρ 0).val v = Fintype.card n := by
  rw [Subsingleton.elim v fun _ ↦ 0, chernCharacterInvariantPolynomial_apply_const, pow_zero,
    Matrix.trace_one, Nat.factorial_zero, Nat.cast_one, div_one]

/-- The Chern character polynomial `ch₁` is `(i / 2π) tr dρ(X)`, the Chern polynomial `c₁`. -/
theorem chernCharacterInvariantPolynomial_one_apply (ρ : G →* Matrix n n ℂ) (v : Fin 1 → E) :
    (chernCharacterInvariantPolynomial (I := I) ρ 1).val v =
      Complex.I / (2 * π) * (mvfderiv I ρ 1 (v 0)).trace := by
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  rw [hv, chernCharacterInvariantPolynomial_apply_const, pow_one, Matrix.trace_smul, smul_eq_mul,
    Nat.factorial_one, Nat.cast_one, div_one]

/-- The **Pontryagin polynomial** `p_k` of a real representation `ρ`: the invariant polynomial of
degree `2 k` whose value at `X` is the coefficient of `T ^ (2 k)` in `det (1 + T dρ(X) / 2π)`. -/
def pontryaginInvariantPolynomial (ρ : G →* Matrix n n ℝ) (k : ℕ) :
    invariantPolynomials I G ℝ (2 * k) :=
  detInvariantPolynomial ρ (1 / (2 * π)) (2 * k)

theorem pontryaginInvariantPolynomial_def (ρ : G →* Matrix n n ℝ) (k : ℕ) :
    pontryaginInvariantPolynomial (I := I) ρ k = detInvariantPolynomial ρ (1 / (2 * π)) (2 * k) :=
  (rfl)

/-- The value of the Pontryagin polynomial `p_k` at `X`. -/
@[simp]
theorem pontryaginInvariantPolynomial_apply_const (ρ : G →* Matrix n n ℝ) (k : ℕ) (X : E) :
    (pontryaginInvariantPolynomial (I := I) ρ k).val (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : ℝ[X]) •
        ((1 / (2 * π)) • mvfderiv I ρ 1 X).map C)).coeff (2 * k) :=
  detInvariantPolynomial_apply_const ρ _ (2 * k) X

/-- The Pontryagin polynomial `p₀` is `1`. -/
@[simp]
theorem pontryaginInvariantPolynomial_zero_apply (ρ : G →* Matrix n n ℝ) (v : Fin (2 * 0) → E) :
    (pontryaginInvariantPolynomial (I := I) ρ 0).val v = 1 :=
  -- The degree `2 * 0` reduces to `0`.
  detInvariantPolynomial_zero_apply ρ _ v

/-- The Pontryagin polynomial `p_k` vanishes when `2 k` exceeds the size of the representation. -/
theorem pontryaginInvariantPolynomial_eq_zero (ρ : G →* Matrix n n ℝ) {k : ℕ}
    (hk : Fintype.card n < 2 * k) : pontryaginInvariantPolynomial (I := I) ρ k = 0 :=
  detInvariantPolynomial_eq_zero ρ _ hk

section Euler

variable {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ}

/-- The **Euler polynomial** of a representation `ρ` by special orthogonal matrices of size `2 k`,
indexed by a finite linear order: the invariant polynomial of degree `k` whose value at `X` is the
Pfaffian of `dρ(X) / 2π`. -/
def eulerInvariantPolynomial (ρ : G →* Matrix α α ℝ)
    (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ)
    (h : Fintype.card α = 2 * k) : invariantPolynomials I G ℝ k :=
  pfaffianInvariantPolynomial ρ hρ (1 / (2 * π)) h

variable {ρ : G →* Matrix α α ℝ} {hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ}

theorem eulerInvariantPolynomial_def (h : Fintype.card α = 2 * k) :
    eulerInvariantPolynomial (I := I) ρ hρ h = pfaffianInvariantPolynomial ρ hρ (1 / (2 * π)) h :=
  (rfl)

/-- The value of the Euler polynomial at `X` is the Pfaffian of `dρ(X) / 2π`. -/
@[simp]
theorem eulerInvariantPolynomial_apply_const (h : Fintype.card α = 2 * k) (X : E) :
    (eulerInvariantPolynomial (I := I) ρ hρ h).val (fun _ ↦ X) =
      ((1 / (2 * π)) • mvfderiv I ρ 1 X).pfaffian :=
  pfaffianInvariantPolynomial_apply_const _ h X

/-- The polarization of the Euler polynomial: its value at `(X₁, …, X_k)` is `1 / (2 ^ k k!)` times
the value of `Matrix.pfaffianPolarization` at the matrices `dρ(Xᵢ) / 2π`. -/
theorem eulerInvariantPolynomial_apply (h : Fintype.card α = 2 * k) (v : Fin k → E) :
    (eulerInvariantPolynomial (I := I) ρ hρ h).val v = ((2 ^ k * k.factorial : ℕ) : ℝ)⁻¹ •
      Matrix.pfaffianPolarization ℝ h fun i ↦ (1 / (2 * π)) • mvfderiv I ρ 1 (v i) :=
  pfaffianInvariantPolynomial_apply _ h v

/-- **The square of the Euler polynomial** of a representation of size `2 k` is the Pontryagin
polynomial `p_k`. -/
theorem eulerInvariantPolynomial_apply_const_sq (h : Fintype.card α = 2 * k) (X : E) :
    ((eulerInvariantPolynomial (I := I) ρ hρ h).val fun _ ↦ X) ^ 2 =
      (pontryaginInvariantPolynomial (I := I) ρ k).val fun _ ↦ X :=
  pfaffianInvariantPolynomial_apply_const_sq _ h X

/-- The square of the Euler polynomial, as an identity of invariant polynomials: `e · e = p_k`, with
the degree `k + k` of the product transported to `2 * k`. -/
theorem cast_eulerInvariantPolynomial_mul_self (h : Fintype.card α = 2 * k) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ invariantPolynomials I G ℝ q) (two_mul k).symm
        (invariantPolynomialMul (eulerInvariantPolynomial (I := I) ρ hρ h)
          (eulerInvariantPolynomial ρ hρ h)) =
      pontryaginInvariantPolynomial (I := I) ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomials_cast_apply, ← eulerInvariantPolynomial_apply_const_sq (hρ := hρ) h, sq]
    exact invariantPolynomialMul_apply_const _ _ X

end Euler

/-! ### Real values on unitary representations -/

/-- The real part of the Chern polynomial `c_k` of a complex representation, a real-valued invariant
polynomial. For a representation by unitary matrices it is `c_k` itself
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial`). -/
def realChernInvariantPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) : invariantPolynomials I G ℝ k :=
  invariantPolynomialMapCoeff Complex.reCLM (chernInvariantPolynomial ρ k)

@[simp]
theorem realChernInvariantPolynomial_apply (ρ : G →* Matrix n n ℂ) (k : ℕ) (v : Fin k → E) :
    (realChernInvariantPolynomial (I := I) ρ k).val v =
      ((chernInvariantPolynomial (I := I) ρ k).val v).re :=
  invariantPolynomialMapCoeff_apply _ _ _

/-- The real Chern polynomials vanish in degrees above the size of the representation. -/
theorem realChernInvariantPolynomial_eq_zero (ρ : G →* Matrix n n ℂ) {k : ℕ}
    (hk : Fintype.card n < k) : realChernInvariantPolynomial (I := I) ρ k = 0 := by
  rw [realChernInvariantPolynomial, chernInvariantPolynomial_eq_zero ρ hk, map_zero]

/-- The real part of the Chern character polynomial `ch_k` of a complex representation, a
real-valued invariant polynomial. For a representation by unitary matrices it is `ch_k` itself
(`TauCeti.Lie.invariantPolynomialMapCoeff_ofReal_realChernCharacterInvariantPolynomial`). -/
def realChernCharacterInvariantPolynomial (ρ : G →* Matrix n n ℂ) (k : ℕ) :
    invariantPolynomials I G ℝ k :=
  invariantPolynomialMapCoeff Complex.reCLM (chernCharacterInvariantPolynomial ρ k)

@[simp]
theorem realChernCharacterInvariantPolynomial_apply (ρ : G →* Matrix n n ℂ) (k : ℕ)
    (v : Fin k → E) :
    (realChernCharacterInvariantPolynomial (I := I) ρ k).val v =
      ((chernCharacterInvariantPolynomial (I := I) ρ k).val v).re :=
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
theorem invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM (realChernInvariantPolynomial (I := I) ρ k) =
      chernInvariantPolynomial ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomialMapCoeff_apply, realChernInvariantPolynomial_apply,
      chernInvariantPolynomial_apply_const]
    exact Complex.conj_eq_iff_re.1
      ((isHermitian_smul_mvfderiv_one hρ X).star_coeff_det_one_add_X_smul k)

/-- **The Chern character polynomials of a unitary representation are real-valued**: the real-valued
polynomial, viewed as a complex-valued one, is `ch_k`. -/
theorem invariantPolynomialMapCoeff_ofReal_realChernCharacterInvariantPolynomial
    {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM
        (realChernCharacterInvariantPolynomial (I := I) ρ k) =
      chernCharacterInvariantPolynomial ρ k :=
  invariantPolynomials_ext fun X ↦ by
    rw [invariantPolynomialMapCoeff_apply, realChernCharacterInvariantPolynomial_apply,
      chernCharacterInvariantPolynomial_apply_const]
    refine Complex.conj_eq_iff_re.1 ?_
    have h := ((isHermitian_smul_mvfderiv_one (I := I) hρ X).pow k).eq
    rw [map_div₀, Complex.conj_natCast, starRingEnd_apply, ← Matrix.trace_conjTranspose, h]

/-! ### Pontryagin polynomials and complexification -/

/-- **Pontryagin and Chern polynomials**: for a real representation `ρ` with complexification `ρ'`,
the Pontryagin polynomial `p_k` of `ρ` is `(-1) ^ k c_{2k}` of `ρ'`. -/
theorem invariantPolynomialMapCoeff_ofReal_pontryaginInvariantPolynomial {ρ : G →* Matrix n n ℝ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) ρ 1) {ρ' : G →* Matrix n n ℂ}
    (hρ' : ∀ g, ρ' g = (ρ g).map Complex.ofReal) (k : ℕ) :
    invariantPolynomialMapCoeff Complex.ofRealCLM (pontryaginInvariantPolynomial (I := I) ρ k) =
      (-1 : ℝ) ^ k • chernInvariantPolynomial ρ' (2 * k) := by
  -- The continuous algebra homomorphism `ℝ → ℂ` has the values and the underlying linear map of the
  -- coercion by definition.
  have h : detInvariantPolynomial (I := I) ρ' ((1 / (2 * π) : ℝ) : ℂ) (2 * k) =
      invariantPolynomialMapCoeff Complex.ofRealCLM (pontryaginInvariantPolynomial (I := I) ρ k) :=
    detInvariantPolynomial_eq_invariantPolynomialMapCoeff
      (⟨Complex.ofRealAm, Complex.continuous_ofReal⟩ : ℝ →A[ℝ] ℂ) hρ hρ' (1 / (2 * π)) (2 * k)
  rw [← h]
  refine invariantPolynomials_ext fun X ↦ ?_
  have hc : Complex.I / (2 * π) = Complex.I * ((1 / (2 * π) : ℝ) : ℂ) := by
    push_cast
    ring
  have hsign : (((-1 : ℝ) ^ k : ℝ) : ℂ) * (-1) ^ k = 1 := by
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [chernInvariantPolynomial, hc, Submodule.coe_smul, smul_apply,
    detInvariantPolynomial_mul_apply_const, pow_mul, Complex.I_sq, Complex.real_smul, ← mul_assoc,
    hsign, one_mul]

/-! ### Pullback along homomorphisms -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
  {φ : G' →* G}

/-- The Chern polynomials of `ρ` pull back along `φ : G' → G` to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_chernInvariantPolynomial (hφ : MDifferentiableAt I' I φ 1)
    {ρ : G →* Matrix n n ℂ} (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℂ) ρ 1) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (chernInvariantPolynomial (I := I) ρ k) =
      chernInvariantPolynomial (I := I') (ρ.comp φ) k :=
  invariantPolynomialComap_detInvariantPolynomial hφ hρ _ k

/-- The Chern character polynomials of `ρ` pull back along `φ : G' → G` to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_chernCharacterInvariantPolynomial
    (hφ : MDifferentiableAt I' I φ 1) {ρ : G →* Matrix n n ℂ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℂ) ρ 1) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (chernCharacterInvariantPolynomial (I := I) ρ k) =
      chernCharacterInvariantPolynomial (I := I') (ρ.comp φ) k :=
  invariantPolynomialComap_traceInvariantPolynomial hφ hρ _ _ k

/-- The real Chern polynomials of `ρ` pull back along `φ : G' → G` to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_realChernInvariantPolynomial (hφ : MDifferentiableAt I' I φ 1)
    {ρ : G →* Matrix n n ℂ} (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℂ) ρ 1) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (realChernInvariantPolynomial (I := I) ρ k) =
      realChernInvariantPolynomial (I := I') (ρ.comp φ) k := by
  rw [realChernInvariantPolynomial, invariantPolynomialComap_invariantPolynomialMapCoeff,
    invariantPolynomialComap_chernInvariantPolynomial hφ hρ, realChernInvariantPolynomial]

/-- The real Chern character polynomials of `ρ` pull back along `φ : G' → G` to those of
`ρ ∘ φ`. -/
theorem invariantPolynomialComap_realChernCharacterInvariantPolynomial
    (hφ : MDifferentiableAt I' I φ 1) {ρ : G →* Matrix n n ℂ}
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℂ) ρ 1) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (realChernCharacterInvariantPolynomial (I := I) ρ k) =
      realChernCharacterInvariantPolynomial (I := I') (ρ.comp φ) k := by
  rw [realChernCharacterInvariantPolynomial, invariantPolynomialComap_invariantPolynomialMapCoeff,
    invariantPolynomialComap_chernCharacterInvariantPolynomial hφ hρ,
    realChernCharacterInvariantPolynomial]

/-- The Pontryagin polynomials of `ρ` pull back along `φ : G' → G` to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_pontryaginInvariantPolynomial (hφ : MDifferentiableAt I' I φ 1)
    {ρ : G →* Matrix n n ℝ} (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) ρ 1) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (pontryaginInvariantPolynomial (I := I) ρ k) =
      pontryaginInvariantPolynomial (I := I') (ρ.comp φ) k :=
  invariantPolynomialComap_detInvariantPolynomial hφ hρ _ (2 * k)

/-- The Euler polynomial of `ρ` pulls back along `φ : G' → G` to that of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_eulerInvariantPolynomial {α : Type*} [Fintype α] [LinearOrder α]
    {k : ℕ} (hφ : MDifferentiableAt I' I φ 1) {ρ : G →* Matrix α α ℝ}
    (hρd : MDifferentiableAt I 𝓘(ℝ, Matrix α α ℝ) ρ 1)
    (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ) (h : Fintype.card α = 2 * k) :
    invariantPolynomialComap (I' := I') φ (eulerInvariantPolynomial (I := I) ρ hρ h) =
      eulerInvariantPolynomial (I := I') (ρ.comp φ) (fun g ↦ hρ (φ g)) h :=
  invariantPolynomialComap_pfaffianInvariantPolynomial hφ hρd _ h

end Comap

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
theorem chernInvariantPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (chernInvariantPolynomial (I := I) ρ k).val (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (chernInvariantPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (chernInvariantPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 :=
  detInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ _ k X

/-- **The Chern character polynomials of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)`, then
`ch_k(dφ(X, Y)) = ch_k(X) + ch_k(Y)`. -/
theorem chernCharacterInvariantPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (chernCharacterInvariantPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (chernCharacterInvariantPolynomial (I := I₁) ρ₁ k).val (fun _ ↦ X.1) +
        (chernCharacterInvariantPolynomial (I := I₂) ρ₂ k).val fun _ ↦ X.2 := by
  let j : Matrix n n ℂ × Matrix m m ℂ →A[ℝ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    Matrix.fromBlocksContinuousAlgHom ℝ n m ℂ
  have hj (p : Matrix n n ℂ × Matrix m m ℂ) : j p = Matrix.fromBlocks p.1 0 0 p.2 :=
    Matrix.fromBlocksContinuousAlgHom_apply p
  exact traceInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ j
    (fun g ↦ (hφρ g).trans (hj (ρ₁ g.1, ρ₂ g.2)).symm) _ _ _
    (fun a ↦ by
      rw [scaledTrace_apply, scaledTrace_apply, scaledTrace_apply, ← mul_add, hj,
        Matrix.trace_fromBlocks]) k X

/-- The real Chern polynomials of a direct sum of unitary representations satisfy the same formula
as the complex ones. -/
theorem realChernInvariantPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁U : ∀ g, ρ₁ g ∈ Matrix.unitaryGroup n ℂ) (hρ₂U : ∀ g, ρ₂ g ∈ Matrix.unitaryGroup m ℂ)
    (k : ℕ) (X : E₁ × E₂) :
    (realChernInvariantPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (realChernInvariantPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (realChernInvariantPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 := by
  have h₁ (i : ℕ) : (chernInvariantPolynomial (I := I₁) ρ₁ i).val (fun _ ↦ X.1) =
      ((realChernInvariantPolynomial (I := I₁) ρ₁ i).val fun _ ↦ X.1 : ℝ) := by
    rw [← invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial hρ₁U]
    exact invariantPolynomialMapCoeff_apply _ _ _
  have h₂ (i : ℕ) : (chernInvariantPolynomial (I := I₂) ρ₂ i).val (fun _ ↦ X.2) =
      ((realChernInvariantPolynomial (I := I₂) ρ₂ i).val fun _ ↦ X.2 : ℝ) := by
    rw [← invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial hρ₂U]
    exact invariantPolynomialMapCoeff_apply _ _ _
  refine ((realChernInvariantPolynomial_apply ρ k _).trans (congrArg Complex.re
    (chernInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ k X))).trans ?_
  simp only [h₁, h₂, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The real Chern character polynomials of a direct sum are additive. -/
theorem realChernCharacterInvariantPolynomial_apply_groupLieAlgebraMap
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) (X : E₁ × E₂) :
    (realChernCharacterInvariantPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (realChernCharacterInvariantPolynomial (I := I₁) ρ₁ k).val (fun _ ↦ X.1) +
        (realChernCharacterInvariantPolynomial (I := I₂) ρ₂ k).val fun _ ↦ X.2 := by
  rw [realChernCharacterInvariantPolynomial_apply, realChernCharacterInvariantPolynomial_apply,
    ← Complex.add_re,
    ← chernCharacterInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρ₁ hρ₂ hφρ k X]
  exact realChernCharacterInvariantPolynomial_apply ρ k _

end Complex

/-- **The Pontryagin polynomials of a direct sum**: if `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)` and `ρ₁` is a
representation by orthogonal matrices, then
`p_k(dφ(X, Y)) = ∑_{i + j = k} p_i(X) p_j(Y)`. The terms of odd degree of the general product
formula vanish because the values of `dρ₁` are skew-symmetric; nothing is assumed on `ρ₂`. -/
theorem pontryaginInvariantPolynomial_apply_groupLieAlgebraMap
    {ρ : G →* Matrix (n ⊕ m) (n ⊕ m) ℝ} {ρ₁ : G₁ →* Matrix n n ℝ} {ρ₂ : G₂ →* Matrix m m ℝ}
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1)
    (hρ : MDifferentiableAt I 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℝ) ρ 1)
    (hρ₁ : MDifferentiableAt I₁ 𝓘(ℝ, Matrix n n ℝ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt I₂ 𝓘(ℝ, Matrix m m ℝ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁O : ∀ g, ρ₁ g ∈ Matrix.orthogonalGroup n ℝ) (k : ℕ) (X : E₁ × E₂) :
    (pontryaginInvariantPolynomial (I := I) ρ k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (pontryaginInvariantPolynomial (I := I₁) ρ₁ p.1).val (fun _ ↦ X.1) *
        (pontryaginInvariantPolynomial (I := I₂) ρ₂ p.2).val fun _ ↦ X.2 := by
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
theorem eulerInvariantPolynomial_apply_groupLieAlgebraMap {α β : Type*} [Fintype α] [LinearOrder α]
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
    (eulerInvariantPolynomial (I := I) ρ hρS h).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (eulerInvariantPolynomial (I := I₁) ρ₁ hρ₁S h₁).val (fun _ ↦ X.1) *
        (eulerInvariantPolynomial (I := I₂) ρ₂ hρ₂S h₂).val fun _ ↦ X.2 :=
  pfaffianInvariantPolynomial_apply_groupLieAlgebraMap hφ hρ hρS hρ₁ hρ₁S hρ₂ hρ₂S hφρ _ h h₁ h₂ X

end BlockDiagonal

end TauCeti.Lie
