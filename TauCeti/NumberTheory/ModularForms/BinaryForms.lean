/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.Trace
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The action of integral matrices on binary forms

Fix a commutative ring `R` and a natural number `w`. Let `V_w` be the `R`-module of binary forms
of degree `w`, modelled as `homogeneousSubmodule (Fin 2) R w` with `X = X 0` and `Y = X 1`.
Integral `2 × 2` matrices act on it on the right, `(P ∣ M)(X, Y) = P(aX + bY, cX + dY)` for
`M = !![a, b; c, d]`, so that `P ∣ (M * N) = (P ∣ M) ∣ N`. This action is the coefficient module
of both period polynomials and modular symbols of weight `w + 2`.

A linear functional `φ` on `V_w` determines the binary form `D φ` whose value at `(x, y)` is
`φ ((xY - yX)ʷ)`. This construction is compatible with the actions: the
action of `M` on `D φ` is the adjugate action on `φ`, transposed. Applied to the period functional
`P ↦ ∫₀^{i∞} f(τ) P(τ, 1) dτ` of a cusp form `f`, it produces the period polynomial
`r_f(X, Y) = ∫₀^{i∞} f(τ) (X - τY)ʷ dτ`.

Composing with `D` pairs two functionals, `(φ, ψ) ↦ φ (D ψ)`. On evaluations at two vectors it
is the `w`th power of their determinant, and an integral matrix acting on both arguments scales
it by the `w`th power of its determinant. It is defined over every commutative ring, and it pairs
the period functionals of cusp forms in the Eichler–Shimura theory.

When the binomial coefficients `w choose j` are units, for instance when `w!` is invertible, `D`
is an isomorphism, and its inverse is the invariant pairing of `V_w` with the symmetric power
(Wiese, §1.2; Pollack, §2.7): `⟨P, Q⟩ = (D⁻¹ P)(Q)`, with
`⟨(xY - yX)ʷ, (x'Y - y'X)ʷ⟩ = (xy' - yx')ʷ` and `⟨P ∣ adj M, Q⟩ = ⟨P, Q ∣ M⟩` for every integral
matrix `M`. The pairing of functionals is this pairing read through `D` on both sides,
`φ (D ψ) = ⟨D φ, D ψ⟩`, so on `V_w`-valued classes, such as the period polynomials `D φ`, it is
the invariant pairing.

## Main definitions

* `TauCeti.binaryFormRep R w`: the right action of integral matrices on binary forms of degree
  `w`, as a representation of `(Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ`.
* `TauCeti.binaryFormAdjugateRep R w`: the left action `P ↦ P ∣ adj M` of integral matrices, the
  right action precomposed with the anti-multiplicative adjugate.
* `TauCeti.linearFormPow R w x y`: the binary form `(xY - yX)ʷ`.
* `TauCeti.binaryFormDual R w`: the linear map `φ ↦ D φ` from functionals to binary forms.
* `TauCeti.binaryFormEval R w v`: evaluation of binary forms at a vector `v`, as a functional,
  over any commutative semiring.
* `TauCeti.binaryFormPairing R w`: the pairing `(φ, ψ) ↦ φ (D ψ)` of functionals.
* `TauCeti.binaryFormDualEquiv R w h`: `D` as a linear equivalence, when the binomial
  coefficients are units.
* `TauCeti.binaryFormDetPairing R w h`: the invariant pairing `⟨P, Q⟩ = (D⁻¹ P)(Q)` of binary
  forms, when the binomial coefficients are units.

## Main results

* `TauCeti.binaryFormRep_op_mul_apply`: the action is on the right, `P ∣ (M * N) =
  (P ∣ M) ∣ N`.
* `TauCeti.eval_binaryFormRep_apply`: `(P ∣ M)(x) = P(M x)`.
* `TauCeti.binaryFormRep_op_neg`, `TauCeti.binaryFormRep_op_scalar`,
  `TauCeti.binaryFormRep_upperTriangular_X_one_pow`: negated, scalar, and upper-triangular
  matrices act by `(-1)ʷ`, by the `w`th power of the scalar, and (on `Yʷ`) by `dʷ`.
* `TauCeti.binaryFormRep_zero`: every integral matrix acts trivially on the binary forms of
  degree `0`, which are the constants.
* `TauCeti.eval_one_zero_eq_binaryFormMonomialBasis_repr`,
  `TauCeti.eval_zero_one_eq_binaryFormMonomialBasis_repr`: the values of a binary form at
  `(1, 0)` and `(0, 1)` are its coefficients of `Xʷ` and `Yʷ`.
* `TauCeti.mapHomogeneousSubmodule_binaryFormRep`: changing coefficients commutes with the action.
* `TauCeti.binaryFormRep_diagonal_binaryFormMonomialBasis`,
  `TauCeti.binaryFormMonomialBasis_repr_binaryFormRep_diagonal`: the diagonal matrix
  `diag(a, d)` multiplies the monomial `Xʲ Yʷ⁻ʲ` by `aʲ dʷ⁻ʲ`.
* `TauCeti.binaryFormRep_parity_binaryFormMonomialBasis`,
  `TauCeti.binaryFormMonomialBasis_repr_binaryFormRep_parity`: the parity action
  `P(X, Y) ↦ P(-X, Y)` multiplies the monomial `Xʲ Yʷ⁻ʲ` by `(-1)ʲ`.
* `TauCeti.trace_binaryFormRep_eq_dickson_eval`: the trace is the Dickson weight polynomial
  evaluated at the matrix trace and determinant.
* `TauCeti.binaryFormRep_adjugate_linearFormPow`: `(xY - yX)ʷ ∣ adj M = (x'Y - y'X)ʷ` for
  `(x', y') = M (x, y)`; over a field, `TauCeti.binaryFormRep_adjugate_linearFormPow_neg_one`
  normalizes it: `(X - uY)ʷ ∣ adj M = (cu + d)ʷ (X - u'Y)ʷ` with `u' = (au + b) / (cu + d)`.
* `TauCeti.eval_binaryFormDual`: `D φ` takes the value `φ ((xY - yX)ʷ)` at `(x, y)`.
* `TauCeti.binaryFormRep_binaryFormDual`: `(D φ) ∣ M = D (φ ∘ (· ∣ adj M))`.
* `TauCeti.binaryFormDual_injective`: `D` is injective when the binomial coefficients
  `w choose j` are not zero divisors.
* `TauCeti.binaryFormPairing_binaryFormEval`: the evaluations at `u` and `v` pair to
  `(u₀ v₁ - u₁ v₀)ʷ`.
* `TauCeti.binaryFormPairing_comp_binaryFormRep`: an integral matrix `M` acting on both
  functionals multiplies their pairing by `(det M)ʷ`, so `SL(2, ℤ)` preserves it.
* `TauCeti.binaryFormPairing_swap`: the pairing is symmetric for even `w` and antisymmetric for
  odd `w`.
* `TauCeti.binaryFormPairing_self_of_odd`: for odd `w` every functional pairs to zero with itself,
  so the pairing is alternating, over every commutative ring.
* `TauCeti.binaryFormPairing_injective`: the pairing is nondegenerate when the binomial
  coefficients `w choose j` are not zero divisors.
* `TauCeti.binaryFormDual_surjective`: `D` is surjective when the binomial coefficients are units.
* `TauCeti.binaryFormDetPairing_linearFormPow`: `⟨(xY - yX)ʷ, (x'Y - y'X)ʷ⟩ = (xy' - yx')ʷ`.
* `TauCeti.binaryFormDetPairing_binaryFormMonomialBasis`: on monomials,
  `⟨Xⁱ Yʷ⁻ⁱ, Xʲ Yʷ⁻ʲ⟩ = (-1)ʷ⁻ⁱ / (w choose i)` if `i + j = w` and `0` otherwise.
* `TauCeti.binaryFormDetPairing_binaryFormAdjugateRep`: invariance, `⟨P ∣ adj M, Q⟩ = ⟨P, Q ∣ M⟩`
  for every integral matrix `M`.
* `TauCeti.binaryFormPairing_eq_binaryFormDetPairing`: `φ (D ψ) = ⟨D φ, D ψ⟩`.

## References

* A. Popa and D. Zagier, *An elementary proof of the Eichler--Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105--122, arXiv:1711.00327, Section 4.
* G. Wiese, *Computational arithmetic of modular forms*, course notes, arXiv:1809.04645v1 (2018),
  §1.2, "The modules `V_n(R)` and `V^χ_n(R)`", for the invariant pairing and its values.
* R. Pollack, *Overconvergent modular symbols*, Arizona Winter School 2011 lecture notes, §2.7,
  for the invariant pairing.
-/

public section

open Matrix MulOpposite MvPolynomial

namespace TauCeti

section Eval

variable (R : Type*) [CommSemiring R] (w : ℕ)

/-- Evaluation of binary forms of degree `w` at a vector `v`, as a linear functional. -/
noncomputable def binaryFormEval (v : Fin 2 → R) : homogeneousSubmodule (Fin 2) R w →ₗ[R] R :=
  (aeval v).toLinearMap ∘ₗ (homogeneousSubmodule (Fin 2) R w).subtype

variable {R w}

@[simp]
theorem binaryFormEval_apply (v : Fin 2 → R) (P : homogeneousSubmodule (Fin 2) R w) :
    binaryFormEval R w v P = eval v (P : MvPolynomial (Fin 2) R) := by
  simp [binaryFormEval]

end Eval

variable (R : Type*) [CommRing R] (w : ℕ)

/-- The right action `P ↦ P ∣ M` of integral `2 × 2` matrices on binary forms of degree `w`,
`(P ∣ M)(X, Y) = P(aX + bY, cX + dY)` for `M = !![a, b; c, d]`, as a representation of the
opposite matrix monoid. -/
noncomputable def binaryFormRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (homogeneousSubmodule (Fin 2) R w) :=
  (linearSubstRep (Fin 2) R w).comp
    (MonoidHom.op (Int.castRingHom R).mapMatrix.toMonoidHom)

variable {R w}

/-- Integral substitution is homogeneous substitution after mapping the matrix entries into
its coefficient ring. -/
theorem binaryFormRep_op (M : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryFormRep R w (op M) =
      linearSubstRep (Fin 2) R w (op (M.map (Int.castRingHom R))) := (rfl)

/-- The trace of an integral matrix on binary forms is its Dickson weight polynomial. -/
theorem trace_binaryFormRep_eq_dickson_eval {K : Type*} [CommRing K] (w : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    LinearMap.trace K (homogeneousSubmodule (Fin 2) K w) (binaryFormRep K w (op M)) =
      (Polynomial.dickson 2 (M.det : K) w).eval (M.trace : K) := by
  have hd : (M.map (Int.castRingHom K)).det = (M.det : K) := (Int.cast_det M).symm
  have ht : (M.map (Int.castRingHom K)).trace = (M.trace : K) :=
    (AddMonoidHom.map_trace (Int.castRingHom K) M).symm
  rw [binaryFormRep_op]
  simpa only [hd, ht] using
    trace_linearSubstRep_eq_dickson_eval w (M.map (Int.castRingHom K))

@[simp]
theorem coe_binaryFormRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    (binaryFormRep R w (op M) P : MvPolynomial (Fin 2) R) =
      linearSubst (M.map (Int.cast : ℤ → R)) P := by
  simp [binaryFormRep]

/-- The value of `P ∣ M` at `x` is the value of `P` at `M x`. -/
theorem eval_binaryFormRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R w) (x : Fin 2 → R) :
    eval x (binaryFormRep R w (op M) P : MvPolynomial (Fin 2) R) =
      eval (M.map (Int.cast : ℤ → R) *ᵥ x) (P : MvPolynomial (Fin 2) R) := by
  rw [coe_binaryFormRep_apply, eval_linearSubst]

/-- The action is on the right: `P ∣ (M * N) = (P ∣ M) ∣ N`. -/
theorem binaryFormRep_op_mul_apply (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    binaryFormRep R w (op (M * N)) P = binaryFormRep R w (op N) (binaryFormRep R w (op M) P) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- Negating the matrix multiplies a form of degree `w` by `(-1)ʷ`. -/
theorem binaryFormRep_op_neg (M : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryFormRep R w (op (-M)) = (-1 : R) ^ w • binaryFormRep R w (op M) := by
  refine LinearMap.ext fun P ↦ Subtype.ext ?_
  simp only [coe_binaryFormRep_apply, LinearMap.smul_apply, Submodule.coe_smul]
  rw [Matrix.map_neg _ Int.cast_neg, P.property.linearSubst_neg]

/-- For even `w`, a matrix and its negative act in the same way. -/
theorem binaryFormRep_op_neg_of_even (hw : Even w) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryFormRep R w (op (-M)) = binaryFormRep R w (op M) := by
  rw [binaryFormRep_op_neg, hw.neg_one_pow, one_smul]

variable (R w) in
/-- **The left action `P ↦ P ∣ adj M` of integral matrices on binary forms of degree `w`**, as a
representation of the matrix monoid: the adjugate is anti-multiplicative, so precomposing the
right action `TauCeti.binaryFormRep` with it gives a left action. On `SL(2, ℤ)` the adjugate is
the inverse, so this restricts to `P ↦ P ∣ γ⁻¹`; on a matrix of determinant `n` it is the action
that appears in the Hecke operators on modular symbols, where `{α, β} ⊗ P` is sent to
`{δα, δβ} ⊗ (P ∣ adj δ)`. -/
noncomputable def binaryFormAdjugateRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ) (homogeneousSubmodule (Fin 2) R w) :=
  (binaryFormRep R w).comp
    { toFun := fun M ↦ op (adjugate M)
      map_one' := by simp
      map_mul' := fun M N ↦ by simp [adjugate_mul_distrib] }

-- Low priority, so that lemmas stated at `binaryFormAdjugateRep` fire before it is unfolded to
-- the right action.
@[simp low]
theorem binaryFormAdjugateRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R w) :
    binaryFormAdjugateRep R w M P = binaryFormRep R w (op (adjugate M)) P := (rfl)

/-- For even `w`, a matrix and its negative act in the same way by adjugate substitution. -/
theorem binaryFormAdjugateRep_neg_of_even (hw : Even w) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryFormAdjugateRep R w (-M) = binaryFormAdjugateRep R w M := by
  have h : adjugate (-M) = -adjugate M := by
    rw [adjugate_fin_two, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  ext P : 1
  rw [binaryFormAdjugateRep_apply, binaryFormAdjugateRep_apply, h,
    binaryFormRep_op_neg_of_even hw]

/-- An integer scalar matrix acts on degree-`w` binary forms by its `w`th power. -/
@[simp]
theorem binaryFormRep_op_scalar (a : ℤ) :
    binaryFormRep R w (op !![a, 0; 0, a]) =
      (a : R) ^ w • (1 : Module.End R (homogeneousSubmodule (Fin 2) R w)) := by
  have hmat : (!![a, 0; 0, a] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R) =
      (a : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  simp [hmat, P.property.linearSubst_smul]

/-- Every integral matrix acts trivially on the binary forms of degree `0`, which are the
constants. -/
@[simp]
theorem binaryFormRep_zero (M : (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ) : binaryFormRep R 0 M = 1 := by
  refine LinearMap.ext fun P ↦ Subtype.ext ?_
  rw [← op_unop M, coe_binaryFormRep_apply, one_apply_eq_self,
    ← homogeneousComponent_eq_self P.property, homogeneousComponent_zero]
  exact (linearSubst _).commutes _

/-- An upper-triangular `2 × 2` integer matrix `(a b; 0 d)` scales the monomial `Y^w` by `d^w`. -/
theorem binaryFormRep_upperTriangular_X_one_pow {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M 1 0 = 0) :
    binaryFormRep R w (op M) ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ =
      (M 1 1 : R) ^ w • ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_binaryFormRep_apply]
  simp [Fin.sum_univ_two, hM, Algebra.smul_def, mul_pow]

/-! ### Binary forms attached to linear functionals -/

/-- The monomial `Xʲ Yʷ⁻ʲ` takes the value `1` at `(1, 0)` for `j = w`, and `0` otherwise. -/
theorem eval_one_zero_binaryFormMonomialBasis {R : Type*} [CommSemiring R] {w : ℕ}
    (j : Fin (w + 1)) :
    eval ![1, 0] (binaryFormMonomialBasis R w j : MvPolynomial (Fin 2) R) =
      if j = Fin.last w then 1 else 0 := by
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.isLt
  simp only [coe_binaryFormMonomialBasis, eval_mul, eval_pow, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, one_mul, zero_pow_eq, Nat.sub_eq_zero_iff_le, hj.ge_iff_eq',
    Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | omega

/-- The monomial `Xʲ Yʷ⁻ʲ` takes the value `1` at `(0, 1)` for `j = 0`, and `0` otherwise. -/
theorem eval_zero_one_binaryFormMonomialBasis {R : Type*} [CommSemiring R] {w : ℕ}
    (j : Fin (w + 1)) :
    eval ![0, 1] (binaryFormMonomialBasis R w j : MvPolynomial (Fin 2) R) =
      if j = 0 then 1 else 0 := by
  simp only [coe_binaryFormMonomialBasis, eval_mul, eval_pow, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one, zero_pow_eq, Fin.ext_iff, Fin.val_zero]

/-- The value of a binary form at `(1, 0)` is its coefficient of `Xʷ`. -/
theorem eval_one_zero_eq_binaryFormMonomialBasis_repr {R : Type*} [CommSemiring R] {w : ℕ}
    (P : homogeneousSubmodule (Fin 2) R w) :
    eval ![1, 0] (P : MvPolynomial (Fin 2) R) =
      (binaryFormMonomialBasis R w).repr P (Fin.last w) := by
  -- `coeff_single_eq_eval` evaluates at the basis vector `Pi.single 0 1`, which is `![1, 0]`
  have hv : (![1, 0] : Fin 2 → R) = Pi.single 0 1 := by ext i; fin_cases i <;> simp
  rw [hv, binaryFormMonomialBasis_repr_apply, Fin.val_last, Nat.sub_self, Finsupp.single_zero,
    add_zero, ((mem_homogeneousSubmodule _ _).1 P.property).coeff_single_eq_eval]

/-- The value of a binary form at `(0, 1)` is its coefficient of `Yʷ`. -/
theorem eval_zero_one_eq_binaryFormMonomialBasis_repr {R : Type*} [CommSemiring R] {w : ℕ}
    (P : homogeneousSubmodule (Fin 2) R w) :
    eval ![0, 1] (P : MvPolynomial (Fin 2) R) = (binaryFormMonomialBasis R w).repr P 0 := by
  -- `coeff_single_eq_eval` evaluates at the basis vector `Pi.single 1 1`, which is `![0, 1]`
  have hv : (![0, 1] : Fin 2 → R) = Pi.single 1 1 := by ext i; fin_cases i <;> simp
  rw [hv, binaryFormMonomialBasis_repr_apply, Fin.val_zero, Nat.sub_zero, Finsupp.single_zero,
    zero_add, ((mem_homogeneousSubmodule _ _).1 P.property).coeff_single_eq_eval]

/-- Changing coefficients sends the monomial basis to the monomial basis. -/
@[simp]
theorem mapHomogeneousSubmodule_binaryFormMonomialBasis {S R : Type*} [CommSemiring S]
    [CommSemiring R] (f : S →+* R) (j : Fin (w + 1)) :
    mapHomogeneousSubmodule f w (binaryFormMonomialBasis S w j) = binaryFormMonomialBasis R w j :=
  Subtype.ext <| by simp

/-- Changing coefficients commutes with the action of integral matrices. -/
theorem mapHomogeneousSubmodule_binaryFormRep {S : Type*} [CommRing S] (f : S →+* R)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) S w) :
    mapHomogeneousSubmodule f w (binaryFormRep S w (op M) P) =
      binaryFormRep R w (op M) (mapHomogeneousSubmodule f w P) := by
  apply Subtype.ext
  rw [coe_mapHomogeneousSubmodule_apply, coe_binaryFormRep_apply, map_linearSubst,
    Matrix.map_map, coe_binaryFormRep_apply, coe_mapHomogeneousSubmodule_apply]
  congr 3
  funext a
  simp

/-- The diagonal matrix `diag(a, d)` multiplies the monomial `Xʲ Yʷ⁻ʲ` by `aʲ dʷ⁻ʲ`. -/
theorem binaryFormRep_diagonal_binaryFormMonomialBasis (a d : ℤ) (j : Fin (w + 1)) :
    binaryFormRep R w (op !![a, 0; 0, d]) (binaryFormMonomialBasis R w j) =
      ((a : R) ^ (j : ℕ) * (d : R) ^ (w - j)) • binaryFormMonomialBasis R w j := by
  apply Subtype.ext
  simp [smul_eq_C_mul, linearSubst_X, mul_pow]
  ring

/-- The coordinates of `P ∣ diag(a, d)` in the monomial basis: the coefficient of `Xʲ Yʷ⁻ʲ` is
multiplied by `aʲ dʷ⁻ʲ`. -/
theorem binaryFormMonomialBasis_repr_binaryFormRep_diagonal (a d : ℤ)
    (P : homogeneousSubmodule (Fin 2) R w) (j : Fin (w + 1)) :
    (binaryFormMonomialBasis R w).repr (binaryFormRep R w (op !![a, 0; 0, d]) P) j =
      (a : R) ^ (j : ℕ) * (d : R) ^ (w - j) * (binaryFormMonomialBasis R w).repr P j := by
  conv_lhs => rw [← (binaryFormMonomialBasis R w).sum_repr P, map_sum]
  simp only [map_smul, binaryFormRep_diagonal_binaryFormMonomialBasis, smul_smul]
  rw [Module.Basis.repr_sum_self, mul_comm]

/-- The parity action `P(X, Y) ↦ P(-X, Y)` multiplies the monomial `Xʲ Yʷ⁻ʲ` by `(-1)ʲ`. -/
@[simp]
theorem binaryFormRep_parity_binaryFormMonomialBasis (j : Fin (w + 1)) :
    binaryFormRep R w (op !![-1, 0; 0, 1]) (binaryFormMonomialBasis R w j) =
      (-1 : R) ^ (j : ℕ) • binaryFormMonomialBasis R w j := by
  simpa using binaryFormRep_diagonal_binaryFormMonomialBasis (R := R) (-1) 1 j

/-- The coordinates of `P(-X, Y)` in the monomial basis: the coefficient of `Xʲ Yʷ⁻ʲ` is
multiplied by `(-1)ʲ`. -/
@[simp]
theorem binaryFormMonomialBasis_repr_binaryFormRep_parity (P : homogeneousSubmodule (Fin 2) R w)
    (j : Fin (w + 1)) :
    (binaryFormMonomialBasis R w).repr (binaryFormRep R w (op !![-1, 0; 0, 1]) P) j =
      (-1) ^ (j : ℕ) * (binaryFormMonomialBasis R w).repr P j := by
  simpa using binaryFormMonomialBasis_repr_binaryFormRep_diagonal (R := R) (-1) 1 P j

variable (R w) in
/-- The binary form `(xY - yX)ʷ` of degree `w`, the `w`th power of a linear form vanishing at
`(x, y)`. Its value at `(τ, 1)` is `(x - yτ)ʷ`. -/
noncomputable def linearFormPow (x y : R) : homogeneousSubmodule (Fin 2) R w :=
  ⟨(C x * X 1 - C y * X 0) ^ w, by
    simpa using ((isHomogeneous_C_mul_X x 1).sub (isHomogeneous_C_mul_X y 0)).pow w⟩

@[simp]
theorem coe_linearFormPow (x y : R) :
    (linearFormPow R w x y : MvPolynomial (Fin 2) R) = (C x * X 1 - C y * X 0) ^ w := (rfl)

/-- The binomial expansion of `(xY - yX)ʷ` in the monomial basis. -/
theorem linearFormPow_eq_sum (x y : R) :
    linearFormPow R w x y = ∑ j : Fin (w + 1),
      ((w.choose j : R) * (-y) ^ (j : ℕ) * x ^ (w - j)) • binaryFormMonomialBasis R w j := by
  apply Subtype.ext
  rw [coe_linearFormPow, Submodule.coe_sum, sub_eq_neg_add, add_pow,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Submodule.coe_smul, coe_binaryFormMonomialBasis, smul_eq_C_mul]
  simp only [map_mul, map_pow, map_neg, map_natCast]
  ring

/-- Substituting the adjugate of `M` into `(xY - yX)ʷ` gives `(x'Y - y'X)ʷ`, where
`(x', y') = M (x, y)`. -/
theorem binaryFormRep_adjugate_linearFormPow (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → R) :
    binaryFormRep R w (op (adjugate M)) (linearFormPow R w (v 0) (v 1)) =
      linearFormPow R w ((M.map (Int.cast : ℤ → R) *ᵥ v) 0)
        ((M.map (Int.cast : ℤ → R) *ᵥ v) 1) := by
  apply Subtype.ext
  simp only [coe_binaryFormRep_apply, coe_linearFormPow, map_pow, map_sub, map_mul,
    linearSubst_X, algHom_C, algebraMap_eq, adjugate_fin_two, Fin.sum_univ_two, mulVec,
    dotProduct, Matrix.map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Int.cast_neg]
  congr 1
  simp only [map_add, map_mul, map_neg]
  ring

/-- Scaling the zero `(x, y)` of `(xY - yX)ʷ` by `t` multiplies the form by `tʷ`. -/
theorem linearFormPow_mul_mul (t x y : R) :
    linearFormPow R w (t * x) (t * y) = t ^ w • linearFormPow R w x y := by
  apply Subtype.ext
  simp only [coe_linearFormPow, Submodule.coe_smul, smul_eq_C_mul, map_mul, map_pow]
  rw [← mul_pow]
  ring

/-- Substituting the adjugate of `M = !![a, b; c, d]` into `(X - uY)ʷ` gives
`(cu + d)ʷ (X - u'Y)ʷ` with `u' = (au + b) / (cu + d)`, the Möbius image of `u`, when
`cu + d ≠ 0`. -/
theorem binaryFormRep_adjugate_linearFormPow_neg_one {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) ℤ) {u : K} (hu : (M 1 0 : K) * u + M 1 1 ≠ 0) :
    binaryFormRep K w (op (adjugate M)) (linearFormPow K w (-u) (-1)) =
      ((M 1 0 : K) * u + M 1 1) ^ w •
        linearFormPow K w (-(((M 0 0 : K) * u + M 0 1) / ((M 1 0 : K) * u + M 1 1))) (-1) := by
  have h := binaryFormRep_adjugate_linearFormPow (R := K) (w := w) M ![-u, -1]
  have e0 : (M.map (Int.cast : ℤ → K) *ᵥ ![-u, -1]) 0 = -((M 0 0 : K) * u + M 0 1) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have e1 : (M.map (Int.cast : ℤ → K) *ᵥ ![-u, -1]) 1 = -((M 1 0 : K) * u + M 1 1) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp only [cons_val_zero, cons_val_one] at h
  rw [← linearFormPow_mul_mul, h, e0, e1, mul_neg, mul_div_cancel₀ _ hu, mul_neg, mul_one]

/-- Changing coefficients sends `(xY - yX)ʷ` to `(f(x)Y - f(y)X)ʷ`. -/
@[simp]
theorem mapHomogeneousSubmodule_linearFormPow {S : Type*} [CommRing S] (f : S →+* R) (x y : S) :
    mapHomogeneousSubmodule f w (linearFormPow S w x y) = linearFormPow R w (f x) (f y) :=
  Subtype.ext <| by simp

variable (R w) in
/-- **The binary form attached to a functional.** A linear functional `φ` on the binary forms of
degree `w` determines the binary form `D φ` whose value at `(x, y)` is `φ ((xY - yX)ʷ)`
(`TauCeti.eval_binaryFormDual`). Explicitly,
`D φ = ∑ⱼ (-1)ʷ⁻ʲ (w choose j) φ (Xʷ⁻ʲ Yʲ) Xʲ Yʷ⁻ʲ`. For the period functional
`P ↦ ∫₀^{i∞} f(τ) P(τ, 1) dτ` of a cusp form `f` this is the period polynomial
`r_f(X, Y) = ∫₀^{i∞} f(τ) (X - τY)ʷ dτ`. -/
noncomputable def binaryFormDual :
    (homogeneousSubmodule (Fin 2) R w →ₗ[R] R) →ₗ[R] homogeneousSubmodule (Fin 2) R w :=
  (binaryFormMonomialBasis R w).equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun j ↦
    ((-1 : R) ^ (w - j) * (w.choose j : R)) •
      LinearMap.applyₗ (binaryFormMonomialBasis R w (Fin.rev j))

theorem binaryFormDual_apply (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormDual R w φ = ∑ j : Fin (w + 1),
      ((-1 : R) ^ (w - j) * (w.choose j : R) * φ (binaryFormMonomialBasis R w (Fin.rev j))) •
        binaryFormMonomialBasis R w j := by
  simp [binaryFormDual, Module.Basis.equivFun_symm_apply, mul_assoc]

/-- The coordinate of `D φ` on `Xʲ Yʷ⁻ʲ` is `(-1)ʷ⁻ʲ (w choose j) φ (Xʷ⁻ʲ Yʲ)`. -/
@[simp]
theorem binaryFormMonomialBasis_repr_binaryFormDual
    (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) (j : Fin (w + 1)) :
    (binaryFormMonomialBasis R w).repr (binaryFormDual R w φ) j =
      (-1) ^ (w - j) * (w.choose j : R) * φ (binaryFormMonomialBasis R w (Fin.rev j)) := by
  simp [binaryFormDual_apply, Finsupp.single_apply]

/-- The value of `D φ` at `(x, y)` is `φ ((xY - yX)ʷ)`. -/
@[simp]
theorem eval_binaryFormDual (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) (v : Fin 2 → R) :
    eval v (binaryFormDual R w φ : MvPolynomial (Fin 2) R) = φ (linearFormPow R w (v 0) (v 1)) := by
  rw [binaryFormDual_apply, linearFormPow_eq_sum, map_sum, Submodule.coe_sum, map_sum]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.isLt
  simp only [Fin.revPerm_apply, Fin.rev_rev, Submodule.coe_smul, coe_binaryFormMonomialBasis,
    smul_eq_mul, smul_eval, map_smul, Fin.val_rev, eval_mul, eval_pow, eval_X]
  have h₁ : w + 1 - (j + 1) = w - j := by omega
  have h₂ : w - (w - j) = j := by omega
  rw [h₁, h₂, Nat.choose_symm hj, neg_pow (v 1)]
  ring

private theorem binaryFormRep_binaryFormDual_of_infinite_domain [IsDomain R] [Infinite R]
    (M : Matrix (Fin 2) (Fin 2) ℤ)
    (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormRep R w (op M) (binaryFormDual R w φ) =
      binaryFormDual R w (φ ∘ₗ binaryFormAdjugateRep R w M) := by
  apply Subtype.ext
  refine MvPolynomial.funext fun v ↦ ?_
  rw [eval_binaryFormRep_apply, eval_binaryFormDual, eval_binaryFormDual, LinearMap.comp_apply,
    binaryFormAdjugateRep_apply, binaryFormRep_adjugate_linearFormPow]

/-- **Equivariance of `D`.** For every integral matrix `M`, `(D φ) ∣ M =
`D (φ ∘ (· ∣ adj M))`: the action of `M` on the binary form attached to `φ` is the transpose of
the adjugate action on the functional. -/
theorem binaryFormRep_binaryFormDual (M : Matrix (Fin 2) (Fin 2) ℤ)
    (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormRep R w (op M) (binaryFormDual R w φ) =
      binaryFormDual R w (φ ∘ₗ binaryFormAdjugateRep R w M) := by
  classical
  let A := MvPolynomial R ℤ
  let f : A →+* R := eval₂Hom (Int.castRingHom R) id
  let φA : homogeneousSubmodule (Fin 2) A w →ₗ[A] A :=
    (binaryFormMonomialBasis A w).constr A fun j ↦ X (φ (binaryFormMonomialBasis R w j))
  have hfX (r : R) : f (X r) = r := eval₂Hom_X' (Int.castRingHom R) id r
  have hφ (P : homogeneousSubmodule (Fin 2) A w) :
      f (φA P) = φ (mapHomogeneousSubmodule f w P) := by
    have hmap : mapHomogeneousSubmodule f w P = ∑ j : Fin (w + 1),
        f ((binaryFormMonomialBasis A w).repr P j) • binaryFormMonomialBasis R w j := by
      apply (binaryFormMonomialBasis R w).repr.injective
      ext j
      have hrepr : (binaryFormMonomialBasis R w).repr (mapHomogeneousSubmodule f w P) j =
          f ((binaryFormMonomialBasis A w).repr P j) := by
        simp [binaryFormMonomialBasis_repr_apply, MvPolynomial.coeff_map]
      rw [hrepr]
      simp [Finsupp.single_apply]
    rw [hmap, map_sum]
    simp [φA, hfX]
  have hdual (ψA : homogeneousSubmodule (Fin 2) A w →ₗ[A] A)
      (ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R)
      (hψ : ∀ P, f (ψA P) = ψ (mapHomogeneousSubmodule f w P)) :
      mapHomogeneousSubmodule f w (binaryFormDual A w ψA) = binaryFormDual R w ψ := by
    rw [binaryFormDual_apply, binaryFormDual_apply]
    simp only [map_sum, map_smulₛₗ, map_mul, map_neg, map_one,
      map_pow, map_natCast, mapHomogeneousSubmodule_binaryFormMonomialBasis, hψ]
  have hcomp (P : homogeneousSubmodule (Fin 2) A w) :
      f ((φA ∘ₗ binaryFormAdjugateRep A w M) P) =
        (φ ∘ₗ binaryFormAdjugateRep R w M) (mapHomogeneousSubmodule f w P) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, binaryFormAdjugateRep_apply,
      binaryFormAdjugateRep_apply, mapHomogeneousSubmodule_binaryFormRep]
  have h := binaryFormRep_binaryFormDual_of_infinite_domain (R := A) M φA
  have := congrArg (mapHomogeneousSubmodule f w) h
  rw [mapHomogeneousSubmodule_binaryFormRep, hdual φA φ hφ,
    hdual (φA ∘ₗ binaryFormAdjugateRep A w M)
      (φ ∘ₗ binaryFormAdjugateRep R w M) hcomp] at this
  exact this

/-- `D` is injective when the binomial coefficients `w choose j` are not zero divisors, for
instance over a domain of characteristic zero or of characteristic `p > w`. -/
theorem binaryFormDual_injective (h : ∀ j ≤ w, IsRegular (w.choose j : R)) :
    Function.Injective (binaryFormDual R w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have hc (j : Fin (w + 1)) :
      (-1 : R) ^ (w - j) * (w.choose j : R) * φ (binaryFormMonomialBasis R w (Fin.rev j)) = 0 := by
    rw [← binaryFormMonomialBasis_repr_binaryFormDual, hφ, map_zero, Finsupp.zero_apply]
  refine (binaryFormMonomialBasis R w).ext fun j ↦ ?_
  have hj := hc (Fin.rev j)
  rw [Fin.rev_rev, mul_assoc, ((isUnit_neg_one (α := R)).pow _).mul_right_eq_zero] at hj
  exact ((h _ (Nat.lt_succ_iff.mp j.rev.isLt)).left.mul_left_eq_zero_iff).1 hj

variable (R w) in
/-- **The invariant pairing of functionals.** Two linear functionals `φ` and `ψ` on the binary
forms of degree `w` pair to `φ (D ψ)`, where `D ψ` is the binary form attached to `ψ`
(`TauCeti.binaryFormDual`). On the evaluations at two vectors it is the `w`th power of their
determinant (`TauCeti.binaryFormPairing_binaryFormEval`), an integral matrix `M` acting on both
functionals multiplies it by `(det M)ʷ` (`TauCeti.binaryFormPairing_comp_binaryFormRep`), it is
`(-1)ʷ`-symmetric (`TauCeti.binaryFormPairing_swap`), and for odd `w` it is alternating
(`TauCeti.binaryFormPairing_self_of_odd`). When the binomial coefficients are units it is the
invariant pairing of binary forms of Wiese, §1.2, and Pollack, §2.7, read through `D`
(`TauCeti.binaryFormPairing_eq_binaryFormDetPairing`). -/
noncomputable def binaryFormPairing :
    (homogeneousSubmodule (Fin 2) R w →ₗ[R] R) →ₗ[R]
      (homogeneousSubmodule (Fin 2) R w →ₗ[R] R) →ₗ[R] R :=
  (binaryFormDual R w).dualMap

theorem binaryFormPairing_apply (φ ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w φ ψ = φ (binaryFormDual R w ψ) :=
  LinearMap.dualMap_apply _ _ _

/-- The pairing in the monomial basis: `∑ⱼ (-1)ʷ⁻ʲ (w choose j) φ (Xʲ Yʷ⁻ʲ) ψ (Xʷ⁻ʲ Yʲ)`. -/
theorem binaryFormPairing_eq_sum (φ ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w φ ψ = ∑ j : Fin (w + 1), (-1 : R) ^ (w - j) * (w.choose j : R) *
      φ (binaryFormMonomialBasis R w j) * ψ (binaryFormMonomialBasis R w (Fin.rev j)) := by
  rw [binaryFormPairing_apply, binaryFormDual_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The coefficient `(-1)ʷ⁻ʲ (w choose j)` of `TauCeti.binaryFormPairing_eq_sum` at `rev j` is
`(-1)ʷ` times the one at `j`. -/
private theorem neg_one_pow_mul_choose_rev (j : Fin (w + 1)) :
    (-1 : R) ^ (w - (Fin.rev j : ℕ)) * (w.choose (Fin.rev j) : R) =
      (-1) ^ w * ((-1) ^ (w - j) * (w.choose j : R)) := by
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.isLt
  rw [Fin.val_rev, show w + 1 - (j + 1) = w - j by omega, Nat.choose_symm hj, ← mul_assoc,
    ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := w + (w - j)),
    show (w - (w - j)) % 2 = (w + (w - j)) % 2 by omega]

/-- Pairing with the evaluation at `v` evaluates the other functional at `(v₀ Y - v₁ X)ʷ`. -/
theorem binaryFormPairing_binaryFormEval_left (v : Fin 2 → R)
    (ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w (binaryFormEval R w v) ψ = ψ (linearFormPow R w (v 0) (v 1)) := by
  rw [binaryFormPairing_apply, binaryFormEval_apply, eval_binaryFormDual]

/-- The evaluations at `u` and `v` pair to the `w`th power of the determinant of `(u, v)`. -/
@[simp]
theorem binaryFormPairing_binaryFormEval (u v : Fin 2 → R) :
    binaryFormPairing R w (binaryFormEval R w u) (binaryFormEval R w v) =
      (u 0 * v 1 - u 1 * v 0) ^ w := by
  rw [binaryFormPairing_binaryFormEval_left, binaryFormEval_apply, coe_linearFormPow]
  simp [mul_comm]

/-- **Symmetry.** Exchanging the two functionals multiplies the pairing by `(-1)ʷ`: it is symmetric
for even `w` and antisymmetric for odd `w`. For odd `w` it is moreover alternating, even when `2` is
a zero divisor (`TauCeti.binaryFormPairing_self_of_odd`). -/
theorem binaryFormPairing_swap (φ ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w ψ φ = (-1) ^ w * binaryFormPairing R w φ ψ := by
  rw [binaryFormPairing_eq_sum, binaryFormPairing_eq_sum, Finset.mul_sum,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, neg_one_pow_mul_choose_rev]
  ring

/-- **Alternation.** For odd `w` every functional pairs to zero with itself, over every commutative
ring: in `TauCeti.binaryFormPairing_eq_sum` the summands at `j` and `w - j` cancel, and no index is
its own partner. -/
theorem binaryFormPairing_self_of_odd (hw : Odd w) (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w φ φ = 0 := by
  rw [binaryFormPairing_eq_sum]
  refine Finset.sum_involution (fun j _ ↦ Fin.rev j) (fun j _ ↦ ?_) (fun j _ _ h ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ Fin.rev_rev j)
  · rw [Fin.rev_rev, neg_one_pow_mul_choose_rev, hw.neg_one_pow]
    ring
  · have h' := congrArg Fin.val h
    rw [Fin.val_rev] at h'
    obtain ⟨m, rfl⟩ := hw
    omega

/-- **Invariance.** An integral matrix `M` acting on both functionals multiplies their pairing by
`(det M)ʷ`. In particular `SL(2, ℤ)` preserves the pairing. -/
theorem binaryFormPairing_comp_binaryFormRep (M : Matrix (Fin 2) (Fin 2) ℤ)
    (φ ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w (φ ∘ₗ binaryFormRep R w (op M)) (ψ ∘ₗ binaryFormRep R w (op M)) =
      (M.det : R) ^ w * binaryFormPairing R w φ ψ := by
  have hscalar : adjugate M * M = !![M.det, 0; 0, M.det] := by
    rw [adjugate_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hadj : (ψ ∘ₗ binaryFormRep R w (op M)) ∘ₗ binaryFormAdjugateRep R w M =
      (M.det : R) ^ w • ψ := by
    refine LinearMap.ext fun P ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, binaryFormAdjugateRep_apply,
      ← binaryFormRep_op_mul_apply, hscalar, binaryFormRep_op_scalar]
    simp
  rw [binaryFormPairing_apply, binaryFormPairing_apply, LinearMap.comp_apply,
    binaryFormRep_binaryFormDual, hadj, map_smul, map_smul, smul_eq_mul]

/-- **Nondegeneracy.** A functional pairing to zero with every functional vanishes, when the
binomial coefficients `w choose j` are not zero divisors. -/
theorem binaryFormPairing_injective (h : ∀ j ≤ w, IsRegular (w.choose j : R)) :
    Function.Injective (binaryFormPairing R w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  refine binaryFormDual_injective h ((binaryFormMonomialBasis R w).ext_elem fun j ↦ ?_)
  -- The `j`th coordinate of `D φ` is the pairing of the `j`th coordinate functional with `φ`,
  -- which vanishes by `hφ` after swapping the two functionals.
  have hj : binaryFormPairing R w ((binaryFormMonomialBasis R w).coord j) φ = 0 := by
    rw [binaryFormPairing_swap, hφ, LinearMap.zero_apply, mul_zero]
  rw [binaryFormPairing_apply, Module.Basis.coord_apply] at hj
  rw [hj, map_zero, map_zero, Finsupp.zero_apply]

/-- `D` sends the evaluation at `v` to `(v₁ X - v₀ Y)ʷ`, the `w`th power of the linear form
vanishing at `v`. -/
@[simp]
theorem binaryFormDual_binaryFormEval (v : Fin 2 → R) :
    binaryFormDual R w (binaryFormEval R w v) = linearFormPow R w (-v 0) (-v 1) := by
  rw [binaryFormDual_apply, linearFormPow_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_
  have hj : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.isLt
  rw [binaryFormEval_apply, coe_binaryFormMonomialBasis, Fin.val_rev,
    show w + 1 - (j + 1) = w - j by omega, show w - (w - j) = j by omega, neg_neg,
    neg_pow (v 0)]
  simp only [eval_mul, eval_pow, eval_X]
  ring

/-- The entry `(-1)ʷ⁻ʲ (w choose j)` of `D` in the monomial basis is a unit when the binomial
coefficients are. -/
private theorem isUnit_neg_one_pow_mul_choose (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (j : Fin (w + 1)) : IsUnit ((-1 : R) ^ (w - j) * (w.choose j : R)) :=
  ((isUnit_neg_one (α := R)).pow _).mul (h _ (Nat.lt_succ_iff.mp j.isLt))

/-- `D` is surjective when the binomial coefficients `w choose j` are units: in the monomial
basis it is anti-diagonal with the entries `(-1)ʷ⁻ʲ (w choose j)`. -/
theorem binaryFormDual_surjective (h : ∀ j ≤ w, IsUnit (w.choose j : R)) :
    Function.Surjective (binaryFormDual R w) := by
  intro P
  refine ⟨(binaryFormMonomialBasis R w).constr R fun i ↦
    Ring.inverse ((-1 : R) ^ (w - (Fin.rev i : ℕ)) * (w.choose (Fin.rev i) : R)) *
      (binaryFormMonomialBasis R w).repr P (Fin.rev i), ?_⟩
  refine (binaryFormMonomialBasis R w).ext_elem fun j ↦ ?_
  rw [binaryFormMonomialBasis_repr_binaryFormDual, Module.Basis.constr_basis, Fin.rev_rev,
    ← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_neg_one_pow_mul_choose h j), one_mul]

variable (R w) in
/-- **`D` as an isomorphism.** When the binomial coefficients `w choose j` are units, for instance
when `w!` is invertible, `D` is a linear equivalence between the functionals on the binary forms
of degree `w` and the binary forms. -/
noncomputable def binaryFormDualEquiv (h : ∀ j ≤ w, IsUnit (w.choose j : R)) :
    (homogeneousSubmodule (Fin 2) R w →ₗ[R] R) ≃ₗ[R] homogeneousSubmodule (Fin 2) R w :=
  .ofBijective (binaryFormDual R w)
    ⟨binaryFormDual_injective fun j hj ↦ (h j hj).isRegular, binaryFormDual_surjective h⟩

@[simp]
theorem coe_binaryFormDualEquiv (h : ∀ j ≤ w, IsUnit (w.choose j : R)) :
    ⇑(binaryFormDualEquiv R w h) = binaryFormDual R w :=
  (rfl)

variable (R w) in
/-- **The invariant pairing of `V_w` with the symmetric power** (Wiese, §1.2; Pollack, §2.7).
When the binomial coefficients `w choose j` are units, `⟨P, Q⟩ = (D⁻¹ P)(Q)`, so that
`P ↦ ⟨P, ·⟩` is the isomorphism of `V_w` with its dual inverse to `D`
(`TauCeti.binaryFormDetPairing_binaryFormDual`). On powers of linear forms it is the `w`th power
of the determinant (`TauCeti.binaryFormDetPairing_linearFormPow`), on monomials it is
`⟨Xⁱ Yʷ⁻ⁱ, Xʲ Yʷ⁻ʲ⟩ = (-1)ʷ⁻ⁱ / (w choose i)` if `i + j = w` and `0` otherwise
(`TauCeti.binaryFormDetPairing_binaryFormMonomialBasis`), and it is invariant,
`⟨P ∣ adj M, Q⟩ = ⟨P, Q ∣ M⟩` for every integral `M`
(`TauCeti.binaryFormDetPairing_binaryFormAdjugateRep`). Read through `D` on both sides it is the
pairing of functionals `TauCeti.binaryFormPairing`
(`TauCeti.binaryFormPairing_eq_binaryFormDetPairing`). -/
noncomputable def binaryFormDetPairing (h : ∀ j ≤ w, IsUnit (w.choose j : R)) :
    homogeneousSubmodule (Fin 2) R w →ₗ[R] homogeneousSubmodule (Fin 2) R w →ₗ[R] R :=
  (binaryFormDualEquiv R w h).symm.toLinearMap

@[simp]
theorem coe_binaryFormDualEquiv_symm (h : ∀ j ≤ w, IsUnit (w.choose j : R)) :
    ⇑(binaryFormDualEquiv R w h).symm = ⇑(binaryFormDetPairing R w h) :=
  (rfl)

@[simp]
theorem binaryFormDetPairing_binaryFormDual (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (φ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormDetPairing R w h (binaryFormDual R w φ) = φ :=
  (binaryFormDualEquiv R w h).symm_apply_apply φ

@[simp]
theorem binaryFormDual_binaryFormDetPairing (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (P : homogeneousSubmodule (Fin 2) R w) :
    binaryFormDual R w (binaryFormDetPairing R w h P) = P :=
  (binaryFormDualEquiv R w h).apply_symm_apply P

/-- The pairing of functionals is the invariant pairing of the binary forms attached to them:
`φ (D ψ) = ⟨D φ, D ψ⟩`. -/
theorem binaryFormPairing_eq_binaryFormDetPairing (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (φ ψ : homogeneousSubmodule (Fin 2) R w →ₗ[R] R) :
    binaryFormPairing R w φ ψ =
      binaryFormDetPairing R w h (binaryFormDual R w φ) (binaryFormDual R w ψ) := by
  rw [binaryFormDetPairing_binaryFormDual, binaryFormPairing_apply]

/-- The `w`th powers of two linear forms pair to the `w`th power of their determinant:
`⟨(xY - yX)ʷ, (x'Y - y'X)ʷ⟩ = (xy' - yx')ʷ`. In the coordinates `uX + vY` and `sX + tY` of the
two linear forms this is `(ut - vs)ʷ`. -/
@[simp]
theorem binaryFormDetPairing_linearFormPow (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (x y x' y' : R) :
    binaryFormDetPairing R w h (linearFormPow R w x y) (linearFormPow R w x' y') =
      (x * y' - y * x') ^ w := by
  have hx := binaryFormDual_binaryFormEval (R := R) (w := w) ![-x, -y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg] at hx
  rw [← hx, binaryFormDetPairing_binaryFormDual, binaryFormEval_apply, coe_linearFormPow]
  simp only [eval_pow, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **The pairing on monomials**: `⟨Xⁱ Yʷ⁻ⁱ, Xʲ Yʷ⁻ʲ⟩ = (-1)ʷ⁻ⁱ / (w choose i)` if `i + j = w`, and
`0` otherwise. -/
@[simp]
theorem binaryFormDetPairing_binaryFormMonomialBasis (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (i j : Fin (w + 1)) :
    binaryFormDetPairing R w h (binaryFormMonomialBasis R w i) (binaryFormMonomialBasis R w j) =
      if (i : ℕ) + j = w then (-1) ^ (w - i) * Ring.inverse (w.choose i : R) else 0 := by
  have hφ := congrArg (fun P ↦ (binaryFormMonomialBasis R w).repr P (Fin.rev j))
    (binaryFormDual_binaryFormDetPairing h (binaryFormMonomialBasis R w i))
  simp only [binaryFormMonomialBasis_repr_binaryFormDual, Fin.rev_rev, Module.Basis.repr_self,
    Finsupp.single_apply] at hφ
  have hu := isUnit_neg_one_pow_mul_choose h (Fin.rev j)
  have hij : (i : ℕ) + j = w ↔ i = Fin.rev j := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp only [← hij] at hφ
  split_ifs at hφ ⊢ with hw
  · obtain rfl := hij.1 hw
    refine hu.mul_left_cancel (hφ.trans ?_)
    rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      Ring.mul_inverse_cancel _ (h _ (Nat.lt_succ_iff.mp (Fin.rev j).isLt))]
  · exact hu.mul_right_eq_zero.1 hφ

/-- **Invariance.** `⟨P ∣ adj M, Q⟩ = ⟨P, Q ∣ M⟩` for every integral matrix `M`, with no
determinant factor. For `M = γᵀ` this is `⟨P ∣ γ, Q⟩ = ⟨P, γ · Q⟩`, where `P ∣ γ = P ∣ (adj γ)ᵀ`
is the right action on `V_w` and `γ · Q = Q ∣ γᵀ` is the left action `Q ↦ Q((X, Y) γ)` on the
symmetric power. -/
theorem binaryFormDetPairing_binaryFormAdjugateRep (h : ∀ j ≤ w, IsUnit (w.choose j : R))
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P Q : homogeneousSubmodule (Fin 2) R w) :
    binaryFormDetPairing R w h (binaryFormAdjugateRep R w M P) Q =
      binaryFormDetPairing R w h P (binaryFormRep R w (op M) Q) := by
  obtain ⟨φ, rfl⟩ := binaryFormDual_surjective h P
  rw [binaryFormAdjugateRep_apply, binaryFormRep_binaryFormDual,
    binaryFormDetPairing_binaryFormDual, binaryFormDetPairing_binaryFormDual, LinearMap.comp_apply,
    binaryFormAdjugateRep_apply, adjugate_adjugate _ (by simp)]
  simp

end TauCeti
