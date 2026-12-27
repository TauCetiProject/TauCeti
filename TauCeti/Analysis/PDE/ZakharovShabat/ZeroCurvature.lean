/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The zero-curvature form of the NLS and mKdV systems

For matrix-valued functions `U(t, x)` and `V(t, x)` the linear system `vₓ = U v`, `vₜ = V v` is
compatible when `Z = Uₜ - Vₓ + [U, V]` vanishes: this is the zero-curvature form of a Lax pair,
and `Z` is the curvature `F_{xt}` of the connection `-(U dx + V dt)` in the sense of
`TauCeti.connectionCurvature`. Here `Z` is formed from the partial derivatives of the entries, so
only those partial derivatives are needed, not differentiability jointly in `(t, x)`.

For `q, r` functions of `(t, x)` and a spectral parameter `ζ ∈ ℂ`, the Zakharov–Shabat matrix is
`U = [[-iζ, q], [r, iζ]]`. Two choices of `V = [[A, B], [C, -A]]` make `Z` independent of `ζ`:

* (NLS) `A = -2iζ² - iqr`, `B = 2ζq + iqₓ`, `C = 2ζr - irₓ`. Then `Z` has diagonal entries `0` and
  off-diagonal entries `qₜ - iqₓₓ + 2iq²r` and `rₜ + irₓₓ - 2iqr²`.
* (mKdV) `A = -4iζ³ - 2iζqr + (qₓr - qrₓ)`, `B = 4ζ²q + 2iζqₓ - qₓₓ + 2q²r` and
  `C = 4ζ²r - 2iζrₓ - rₓₓ + 2qr²`. Then `Z` has diagonal entries `0` and off-diagonal entries
  `qₜ + qₓₓₓ - 6qrqₓ` and `rₜ + rₓₓₓ - 6qrrₓ`.

So `Z = 0` exactly when `(q, r)` solves the corresponding system. Under the reduction
`r = σ conj q` with real `σ` the NLS system is the cubic Schrödinger equation
`i∂ₜq + ∂ₓ²q = 2σ|q|²q`; under `r = σq` the mKdV system is the modified Korteweg–de Vries
equation `∂ₜq + ∂ₓ³q = 6σq²∂ₓq`; and under `r = -1` it is the Korteweg–de Vries equation
`∂ₜu + ∂ₓ³u = 6u∂ₓu` for `u = -q`. The sech soliton of the focusing cubic Schrödinger equation
gives an example of a zero-curvature pair.

The functions are defined on a nontrivially normed field `𝕜` with `ℂ` a normed `𝕜`-algebra, which
covers functions of real variables; the reduction to the cubic Schrödinger equation, which involves
complex conjugation, is stated for real variables.

## Main definitions

* `TauCeti.laxPairCurvature U V t x`: the curvature `Uₜ - Vₓ + [U, V]` of a Lax pair.
* `TauCeti.ZakharovShabat.matrix ζ q r`: the Zakharov–Shabat matrix `[[-iζ, q], [r, iζ]]`.
* `TauCeti.ZakharovShabat.nlsMatrix`, `TauCeti.ZakharovShabat.mkdvMatrix`: the time parts `V` of
  the Lax pairs of the NLS and mKdV systems.

## Main statements

* `TauCeti.ZakharovShabat.laxPairCurvature_nlsMatrix`,
  `TauCeti.ZakharovShabat.laxPairCurvature_mkdvMatrix`: the zero-curvature identities.
* `TauCeti.ZakharovShabat.laxPairCurvature_nlsMatrix_eq_zero_iff`,
  `TauCeti.ZakharovShabat.laxPairCurvature_mkdvMatrix_eq_zero_iff`: `Z = 0` exactly when `(q, r)`
  solves the NLS or the mKdV system.
* `TauCeti.ZakharovShabat.laxPairCurvature_nlsMatrix_conj_eq_zero_iff`: the reduction
  `r = σ conj q` to the cubic Schrödinger equation.
* `TauCeti.ZakharovShabat.laxPairCurvature_mkdvMatrix_const_mul_eq_zero_iff`: the reduction
  `r = σq` to the modified Korteweg–de Vries equation.
* `TauCeti.ZakharovShabat.laxPairCurvature_mkdvMatrix_neg_one_eq_zero_iff`: the reduction
  `r = -1` to the Korteweg–de Vries equation.
* `TauCeti.ZakharovShabat.laxPairCurvature_nlsMatrix_sech_eq_zero`: the sech soliton
  `2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` of the focusing cubic Schrödinger
  equation gives zero curvature for `r = -conj q`.

## References

* M. J. Ablowitz, D. J. Kaup, A. C. Newell and H. Segur, *The inverse scattering transform –
  Fourier analysis for nonlinear problems*, Stud. Appl. Math. 53 (1974), 249–315, (2.2)–(2.10),
  pp. 256–259.
* M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM, 1981,
  (1.6.10)–(1.6.13), p. 55.
* V. E. Zakharov and A. B. Shabat, *Exact theory of two-dimensional self-focusing and
  one-dimensional self-modulation of waves in nonlinear media*, Sov. Phys. JETP 34 (1972), 62–69,
  (5) and (8).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexConjugate

namespace TauCeti

section LaxPairCurvature

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {n : Type*} [Fintype n]

/-- The **curvature** `Z = Uₜ - Vₓ + [U, V]` of a Lax pair of matrix-valued functions `U(t, x)`
and `V(t, x)`, at the point `(t, x)`, with `Uₜ` and `Vₓ` the entrywise partial derivatives. Its
vanishing is the compatibility condition of the linear system `vₓ = U v`, `vₜ = V v`. -/
def laxPairCurvature (U V : 𝕜 → 𝕜 → Matrix n n ℂ) (t x : 𝕜) : Matrix n n ℂ :=
  Matrix.of (fun i j ↦ deriv (fun s ↦ U s x i j) t - deriv (fun y ↦ V t y i j) x) +
    ⁅U t x, V t x⁆

@[simp]
theorem laxPairCurvature_apply (U V : 𝕜 → 𝕜 → Matrix n n ℂ) (t x : 𝕜) (i j : n) :
    laxPairCurvature U V t x i j =
      deriv (fun s ↦ U s x i j) t - deriv (fun y ↦ V t y i j) x + ⁅U t x, V t x⁆ i j :=
  (rfl)

/-- The curvature of a Lax pair from the partial derivatives `U'` of `U` in `t` and `V'` of `V` in
`x`: `Z = U' - V' + [U, V]`. -/
theorem laxPairCurvature_eq {U V : 𝕜 → 𝕜 → Matrix n n ℂ} {t x : 𝕜} {U' V' : Matrix n n ℂ}
    (hU : ∀ i j, deriv (fun s ↦ U s x i j) t = U' i j)
    (hV : ∀ i j, deriv (fun y ↦ V t y i j) x = V' i j) :
    laxPairCurvature U V t x = U' - V' + ⁅U t x, V t x⁆ := by
  ext i j
  simp [hU, hV]

end LaxPairCurvature

namespace ZakharovShabat

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The **Zakharov–Shabat matrix** `U = [[-iζ, q], [r, iζ]]`, the space part of the Lax pairs of
the NLS and mKdV systems, for the values `q, r` of the potentials and the spectral parameter
`ζ`. -/
def matrix (ζ q r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-I * ζ, q; r, I * ζ]

/-- The time part `V = [[A, B], [C, -A]]` of the Lax pair of the NLS system at `x`, with
`A = -2iζ² - iqr`, `B = 2ζq + iqₓ` and `C = 2ζr - irₓ`. -/
def nlsMatrix (ζ : ℂ) (q r : 𝕜 → ℂ) (x : 𝕜) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * I * ζ ^ 2 - I * q x * r x, 2 * ζ * q x + I * deriv q x;
    2 * ζ * r x - I * deriv r x, 2 * I * ζ ^ 2 + I * q x * r x]

/-- The time part `V = [[A, B], [C, -A]]` of the Lax pair of the mKdV system at `x`, with
`A = -4iζ³ - 2iζqr + (qₓr - qrₓ)`, `B = 4ζ²q + 2iζqₓ - qₓₓ + 2q²r` and
`C = 4ζ²r - 2iζrₓ - rₓₓ + 2qr²`. -/
def mkdvMatrix (ζ : ℂ) (q r : 𝕜 → ℂ) (x : 𝕜) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-4 * I * ζ ^ 3 - 2 * I * ζ * q x * r x + (deriv q x * r x - q x * deriv r x),
      4 * ζ ^ 2 * q x + 2 * I * ζ * deriv q x - iteratedDeriv 2 q x + 2 * q x ^ 2 * r x;
    4 * ζ ^ 2 * r x - 2 * I * ζ * deriv r x - iteratedDeriv 2 r x + 2 * q x * r x ^ 2,
      4 * I * ζ ^ 3 + 2 * I * ζ * q x * r x - (deriv q x * r x - q x * deriv r x)]

/-- The partial derivative in `t` of the Zakharov–Shabat matrix is `[[0, qₜ], [rₜ, 0]]`. -/
theorem deriv_matrix_apply (ζ : ℂ) (q r : 𝕜 → 𝕜 → ℂ) (t x : 𝕜) (i j : Fin 2) :
    deriv (fun s ↦ matrix ζ (q s x) (r s x) i j) t =
      !![0, deriv (q · x) t; deriv (r · x) t, 0] i j := by
  fin_cases i <;> fin_cases j <;> simp [matrix]

/-- The **zero-curvature identity of the NLS system**: for the Zakharov–Shabat matrix `U` and the
time part `V` of `TauCeti.ZakharovShabat.nlsMatrix`, `Uₜ - Vₓ + [U, V]` has diagonal entries `0`
and off-diagonal entries `qₜ - iqₓₓ + 2iq²r` and `rₜ + irₓₓ - 2iqr²`, for every `ζ`. -/
theorem laxPairCurvature_nlsMatrix {q r : 𝕜 → 𝕜 → ℂ} {t x : 𝕜} (ζ : ℂ)
    (hq : DifferentiableAt 𝕜 (q t) x) (hq₁ : DifferentiableAt 𝕜 (deriv (q t)) x)
    (hr : DifferentiableAt 𝕜 (r t) x) (hr₁ : DifferentiableAt 𝕜 (deriv (r t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (r t x)) (fun t ↦ nlsMatrix ζ (q t) (r t))
        t x =
      !![0, deriv (q · x) t - I * iteratedDeriv 2 (q t) x + 2 * I * q t x ^ 2 * r t x;
        deriv (r · x) t + I * iteratedDeriv 2 (r t) x - 2 * I * q t x * r t x ^ 2, 0] := by
  have hqr := (hq.hasDerivAt.const_mul I).mul hr.hasDerivAt
  rw [laxPairCurvature_eq (deriv_matrix_apply ζ q r t x) (V' := !![
      -(I * deriv (q t) x * r t x + I * q t x * deriv (r t) x),
        2 * ζ * deriv (q t) x + I * deriv (deriv (q t)) x;
      2 * ζ * deriv (r t) x - I * deriv (deriv (r t)) x,
        I * deriv (q t) x * r t x + I * q t x * deriv (r t) x])]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, nlsMatrix, Ring.lie_def, iteratedDeriv_succ] <;>
      ring_nf <;> simp only [I_sq] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [nlsMatrix, of_apply, cons_val', empty_val', cons_val_fin_one]
    · exact (hqr.const_sub _).deriv
    · exact ((hq.hasDerivAt.const_mul _).add (hq₁.hasDerivAt.const_mul I)).deriv
    · exact ((hr.hasDerivAt.const_mul _).sub (hr₁.hasDerivAt.const_mul I)).deriv
    · exact (hqr.const_add _).deriv

/-- The **zero-curvature identity of the mKdV system**: for the Zakharov–Shabat matrix `U` and the
time part `V` of `TauCeti.ZakharovShabat.mkdvMatrix`, `Uₜ - Vₓ + [U, V]` has diagonal entries `0`
and off-diagonal entries `qₜ + qₓₓₓ - 6qrqₓ` and `rₜ + rₓₓₓ - 6qrrₓ`, for every `ζ`. -/
theorem laxPairCurvature_mkdvMatrix {q r : 𝕜 → 𝕜 → ℂ} {t x : 𝕜} (ζ : ℂ)
    (hq : DifferentiableAt 𝕜 (q t) x) (hq₁ : DifferentiableAt 𝕜 (deriv (q t)) x)
    (hq₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (q t)) x)
    (hr : DifferentiableAt 𝕜 (r t) x) (hr₁ : DifferentiableAt 𝕜 (deriv (r t)) x)
    (hr₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (r t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (r t x)) (fun t ↦ mkdvMatrix ζ (q t) (r t))
        t x =
      !![0, deriv (q · x) t + iteratedDeriv 3 (q t) x - 6 * q t x * r t x * deriv (q t) x;
        deriv (r · x) t + iteratedDeriv 3 (r t) x - 6 * q t x * r t x * deriv (r t) x, 0] := by
  -- The derivatives in `x` of `A`, which is the `(0, 0)` entry and minus the `(1, 1)` entry.
  have hW := (hq₁.hasDerivAt.mul hr.hasDerivAt).sub (hq.hasDerivAt.mul hr₁.hasDerivAt)
  have hA := (((hq.hasDerivAt.const_mul (2 * I * ζ)).mul hr.hasDerivAt).const_sub
    (-4 * I * ζ ^ 3)).add hW
  have hA' := (((hq.hasDerivAt.const_mul (2 * I * ζ)).mul hr.hasDerivAt).const_add
    (4 * I * ζ ^ 3)).sub hW
  rw [laxPairCurvature_eq (deriv_matrix_apply ζ q r t x) (V' := !![
      -(2 * I * ζ * deriv (q t) x * r t x + 2 * I * ζ * q t x * deriv (r t) x) +
        (deriv (deriv (q t)) x * r t x - q t x * deriv (deriv (r t)) x),
        4 * ζ ^ 2 * deriv (q t) x + 2 * I * ζ * deriv (deriv (q t)) x -
          deriv (iteratedDeriv 2 (q t)) x +
          2 * (2 * q t x * deriv (q t) x * r t x + q t x ^ 2 * deriv (r t) x);
      4 * ζ ^ 2 * deriv (r t) x - 2 * I * ζ * deriv (deriv (r t)) x -
          deriv (iteratedDeriv 2 (r t)) x +
          2 * (deriv (q t) x * r t x ^ 2 + 2 * q t x * r t x * deriv (r t) x),
        2 * I * ζ * deriv (q t) x * r t x + 2 * I * ζ * q t x * deriv (r t) x -
          (deriv (deriv (q t)) x * r t x - q t x * deriv (deriv (r t)) x)])]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, mkdvMatrix, Ring.lie_def, iteratedDeriv_succ] <;>
      ring_nf <;> simp only [I_sq] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [mkdvMatrix, of_apply, cons_val', empty_val', cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, cons_val_zero, cons_val_one]
    · exact hA.deriv.trans (by ring)
    · exact (((((hq.hasDerivAt.const_mul (4 * ζ ^ 2)).add
        (hq₁.hasDerivAt.const_mul (2 * I * ζ))).sub hq₂.hasDerivAt).add
        (((hq.hasDerivAt.pow 2).const_mul 2).mul hr.hasDerivAt)).deriv).trans (by simp; ring)
    · exact (((((hr.hasDerivAt.const_mul (4 * ζ ^ 2)).sub
        (hr₁.hasDerivAt.const_mul (2 * I * ζ))).sub hr₂.hasDerivAt).add
        ((hq.hasDerivAt.const_mul 2).mul (hr.hasDerivAt.pow 2))).deriv).trans (by simp; ring)
    · exact hA'.deriv.trans (by ring)

/-- The zero-curvature form of the NLS system: `Uₜ - Vₓ + [U, V] = 0` for the Lax pair of
`TauCeti.ZakharovShabat.nlsMatrix` exactly when `qₜ = iqₓₓ - 2iq²r` and `rₜ = -irₓₓ + 2iqr²` at
`(t, x)`. -/
theorem laxPairCurvature_nlsMatrix_eq_zero_iff {q r : 𝕜 → 𝕜 → ℂ} {t x : 𝕜} (ζ : ℂ)
    (hq : DifferentiableAt 𝕜 (q t) x) (hq₁ : DifferentiableAt 𝕜 (deriv (q t)) x)
    (hr : DifferentiableAt 𝕜 (r t) x) (hr₁ : DifferentiableAt 𝕜 (deriv (r t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (r t x)) (fun t ↦ nlsMatrix ζ (q t) (r t))
        t x = 0 ↔
      deriv (q · x) t = I * iteratedDeriv 2 (q t) x - 2 * I * q t x ^ 2 * r t x ∧
        deriv (r · x) t = -I * iteratedDeriv 2 (r t) x + 2 * I * q t x * r t x ^ 2 := by
  rw [laxPairCurvature_nlsMatrix ζ hq hq₁ hr hr₁, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Matrix.zero_apply, true_and, and_true]
  exact and_congr (by constructor <;> intro h <;> linear_combination h)
    (by constructor <;> intro h <;> linear_combination h)

/-- The zero-curvature form of the mKdV system: `Uₜ - Vₓ + [U, V] = 0` for the Lax pair of
`TauCeti.ZakharovShabat.mkdvMatrix` exactly when `qₜ + qₓₓₓ = 6qrqₓ` and `rₜ + rₓₓₓ = 6qrrₓ` at
`(t, x)`. -/
theorem laxPairCurvature_mkdvMatrix_eq_zero_iff {q r : 𝕜 → 𝕜 → ℂ} {t x : 𝕜} (ζ : ℂ)
    (hq : DifferentiableAt 𝕜 (q t) x) (hq₁ : DifferentiableAt 𝕜 (deriv (q t)) x)
    (hq₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (q t)) x)
    (hr : DifferentiableAt 𝕜 (r t) x) (hr₁ : DifferentiableAt 𝕜 (deriv (r t)) x)
    (hr₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (r t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (r t x)) (fun t ↦ mkdvMatrix ζ (q t) (r t))
        t x = 0 ↔
      deriv (q · x) t + iteratedDeriv 3 (q t) x = 6 * q t x * r t x * deriv (q t) x ∧
        deriv (r · x) t + iteratedDeriv 3 (r t) x = 6 * q t x * r t x * deriv (r t) x := by
  rw [laxPairCurvature_mkdvMatrix ζ hq hq₁ hq₂ hr hr₁ hr₂, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Matrix.zero_apply, true_and, and_true]
  exact and_congr (by constructor <;> intro h <;> linear_combination h)
    (by constructor <;> intro h <;> linear_combination h)

/-- The reduction `r = σq` of the mKdV system: for the potentials `q` and `σq`, the curvature of the
Lax pair of `TauCeti.ZakharovShabat.mkdvMatrix` vanishes exactly when `q` solves the modified
Korteweg–de Vries equation `qₜ + qₓₓₓ = 6σq²qₓ` at `(t, x)`. -/
theorem laxPairCurvature_mkdvMatrix_const_mul_eq_zero_iff {q : 𝕜 → 𝕜 → ℂ} {t x : 𝕜}
    (σ ζ : ℂ) (hq : DifferentiableAt 𝕜 (q t) x) (hq₁ : DifferentiableAt 𝕜 (deriv (q t)) x)
    (hq₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (q t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (σ * q t x))
        (fun t ↦ mkdvMatrix ζ (q t) (fun x ↦ σ * q t x)) t x = 0 ↔
      deriv (q · x) t + iteratedDeriv 3 (q t) x = 6 * σ * q t x ^ 2 * deriv (q t) x := by
  have hd : ∀ k, iteratedDeriv k (fun y ↦ σ * q t y) = fun y ↦ σ * iteratedDeriv k (q t) y :=
    fun k ↦ funext fun y ↦ iteratedDeriv_const_mul_field σ (q t)
  have hd₁ : deriv (fun y ↦ σ * q t y) = fun y ↦ σ * deriv (q t) y := by
    simpa only [iteratedDeriv_one] using hd 1
  refine (laxPairCurvature_mkdvMatrix_eq_zero_iff ζ hq hq₁ hq₂ (hq.const_mul σ)
    (hd₁ ▸ hq₁.const_mul σ) (hd 2 ▸ hq₂.const_mul σ)).trans ?_
  rw [deriv_const_mul_field, hd₁, hd 3]
  constructor
  · exact fun h ↦ by linear_combination h.1
  · exact fun h ↦ ⟨by linear_combination h, by linear_combination σ * h⟩

/-- The reduction `r = -1` of the mKdV system to the Korteweg–de Vries equation: for the potentials
`-u` and `-1`, the curvature of the Lax pair of `TauCeti.ZakharovShabat.mkdvMatrix` vanishes exactly
when `u` solves `uₜ + uₓₓₓ = 6uuₓ` at `(t, x)`. -/
theorem laxPairCurvature_mkdvMatrix_neg_one_eq_zero_iff {u : 𝕜 → 𝕜 → ℂ} {t x : 𝕜} (ζ : ℂ)
    (hu : DifferentiableAt 𝕜 (u t) x) (hu₁ : DifferentiableAt 𝕜 (deriv (u t)) x)
    (hu₂ : DifferentiableAt 𝕜 (iteratedDeriv 2 (u t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (-u t x) (-1))
        (fun t ↦ mkdvMatrix ζ (fun x ↦ -u t x) (fun _ ↦ -1)) t x = 0 ↔
      deriv (u · x) t + iteratedDeriv 3 (u t) x = 6 * u t x * deriv (u t) x := by
  have hd : ∀ k, iteratedDeriv k (fun y ↦ -u t y) = fun y ↦ -iteratedDeriv k (u t) y :=
    fun k ↦ funext fun y ↦ iteratedDeriv_fun_neg k (u t) y
  have hd₁ : deriv (fun y ↦ -u t y) = fun y ↦ -deriv (u t) y := by
    simpa only [iteratedDeriv_one] using hd 1
  have hc (k : ℕ) (hk : k < 3) : DifferentiableAt 𝕜 (iteratedDeriv k fun _ : 𝕜 ↦ (-1 : ℂ)) x :=
    (contDiff_const (n := 3)).differentiable_iteratedDeriv k (by exact_mod_cast hk) x
  refine (laxPairCurvature_mkdvMatrix_eq_zero_iff (q := fun t x ↦ -u t x) (r := fun _ _ ↦ -1) ζ
    hu.neg (hd₁ ▸ hu₁.neg) (hd 2 ▸ hu₂.neg) (differentiableAt_const _)
    (by simpa only [iteratedDeriv_one] using hc 1 (by norm_num)) (hc 2 (by norm_num))).trans ?_
  simp only [deriv.fun_neg, hd 3, deriv_const, iteratedDeriv_const]
  constructor
  · exact fun h ↦ by linear_combination -h.1
  · exact fun h ↦ ⟨by linear_combination -h, by simp⟩

/-- The reduction `r = σ conj q` of the NLS system, for real `σ`: for the potentials `q` and
`σ conj q`, the curvature of the Lax pair of `TauCeti.ZakharovShabat.nlsMatrix` vanishes exactly
when `q` solves the cubic Schrödinger equation `iqₜ + qₓₓ = 2σ|q|²q` at `(t, x)`. -/
theorem laxPairCurvature_nlsMatrix_conj_eq_zero_iff {q : ℝ → ℝ → ℂ} {t x : ℝ} (σ : ℝ) (ζ : ℂ)
    (hq : DifferentiableAt ℝ (q t) x) (hq₁ : DifferentiableAt ℝ (deriv (q t)) x) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (σ * conj (q t x)))
        (fun t ↦ nlsMatrix ζ (q t) (fun x ↦ σ * conj (q t x))) t x = 0 ↔
      I * deriv (q · x) t + iteratedDeriv 2 (q t) x = 2 * σ * ‖q t x‖ ^ 2 * q t x := by
  have hd (f : ℝ → ℂ) : deriv (fun y ↦ σ * conj (f y)) = fun y ↦ σ * conj (deriv f y) :=
    funext fun y ↦ by
      simpa only [deriv_const_mul_field, starRingEnd_apply] using
        congrArg ((σ : ℂ) * ·) (deriv.star (f := f) (x := y))
  have hd₂ : iteratedDeriv 2 (fun y ↦ σ * conj (q t y)) x =
      σ * conj (iteratedDeriv 2 (q t) x) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  refine (laxPairCurvature_nlsMatrix_eq_zero_iff ζ hq hq₁ (hq.star.const_mul _)
    (hd (q t) ▸ hq₁.star.const_mul _)).trans ?_
  rw [hd₂, hd, ← mul_conj']
  constructor
  · exact fun h ↦ by linear_combination I * h.1 + (iteratedDeriv 2 (q t) x - 2 * σ * q t x ^ 2 *
      conj (q t x)) * I_sq
  · intro h
    have h₁ : deriv (q · x) t = I * iteratedDeriv 2 (q t) x - 2 * I * q t x ^ 2 *
        (σ * conj (q t x)) := by
      linear_combination -I * h + (deriv (q · x) t) * I_sq
    refine ⟨h₁, ?_⟩
    have h₂ := congrArg conj h₁
    simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, conj_conj, map_ofNat] at h₂
    linear_combination σ * h₂

/-! ### The sech soliton -/

/-- A travelling wave `q = p(x - x₀ + 4ξt) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` built from a real profile
with `p'' = 4η²p - 2p³` solves the focusing cubic Schrödinger equation `iqₜ + qₓₓ = -2|q|²q`. -/
private theorem focusing_nls_of_travelling_wave {p p' : ℝ → ℝ} {η ξ x₀ φ₀ : ℝ}
    (hp : ∀ y, HasDerivAt p (p' y) y)
    (hp' : ∀ y, HasDerivAt p' (4 * η ^ 2 * p y - 2 * p y ^ 3) y) {q : ℝ → ℝ → ℂ}
    (hq : ∀ t x, q t x =
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I))
    (t x : ℝ) :
    DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (deriv (q t)) x ∧
      I * deriv (q · x) t + iteratedDeriv 2 (q t) x = 2 * (-1 : ℝ) * ‖q t x‖ ^ 2 * q t x := by
  -- The derivatives in `x` at time `t`.
  have hE (x : ℝ) := ((((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
    (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀).ofReal_comp.mul_const I |>.cexp
  have hy (x : ℝ) := ((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)
  have hqx (x : ℝ) := ((hp _).comp x (hy x)).ofReal_comp.mul (hE x)
  have hqt : q t = fun x ↦
      p (x - x₀ + 4 * ξ * t) * cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) :=
    funext (hq t)
  have hdq : deriv (q t) = fun x ↦ p' (x - x₀ + 4 * ξ * t) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) +
      p (x - x₀ + 4 * ξ * t) * (cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) *
        ((-2 * ξ : ℝ) * I)) := by
    rw [hqt]
    exact funext fun x ↦ (hqx x).deriv.trans (by simp)
  have hqxx := (((hp' _).comp x (hy x)).ofReal_comp.mul (hE x)).add
    (((hp _).comp x (hy x)).ofReal_comp.mul ((hE x).mul_const ((-2 * ξ : ℝ) * I)))
  -- The derivative in `t` at `x`.
  have hqs := ((hp _).comp t (((hasDerivAt_id' t).const_mul (4 * ξ)).const_add
    (x - x₀))).ofReal_comp.mul (((((hasDerivAt_id' t).const_mul (4 * (η ^ 2 - ξ ^ 2))).const_add
      (-2 * ξ * x)).add_const φ₀).ofReal_comp.mul_const I |>.cexp)
  simp only [Function.comp_def, Pi.mul_def, Pi.add_def] at hqs hqxx
  refine ⟨hqt ▸ (hqx x).differentiableAt, hdq ▸ hqxx.differentiableAt, ?_⟩
  have hqs' : (fun s ↦ q s x) = fun s ↦ p (x - x₀ + 4 * ξ * s) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * s + φ₀ : ℝ) * I) := funext fun s ↦ hq s x
  rw [hqs', hqs.deriv, iteratedDeriv_succ, iteratedDeriv_one, hdq, hqxx.deriv, hq,
    norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs]
  generalize cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I) = E
  generalize p (x - x₀ + 4 * ξ * t) = P
  simp only [mul_one, ← ofReal_pow, sq_abs]
  push_cast
  linear_combination 4 * η ^ 2 * P * E * I_sq

/-- The **sech soliton** `q = 2η sech(2η(x - x₀ + 4ξt)) e^{i(-2ξx + 4(η² - ξ²)t + φ₀)}` of the
focusing cubic Schrödinger equation `iqₜ + qₓₓ + 2|q|²q = 0` gives a zero-curvature pair: for the
potentials `q` and `-conj q`, the curvature of the Lax pair of `TauCeti.ZakharovShabat.nlsMatrix`
vanishes at every `(t, x)` and for every `ζ`. -/
theorem laxPairCurvature_nlsMatrix_sech_eq_zero (η ξ x₀ φ₀ : ℝ) {q : ℝ → ℝ → ℂ}
    (hq : ∀ t x, q t x = (2 * η / Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) *
      cexp ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) * I)) (ζ : ℂ) (t x : ℝ) :
    laxPairCurvature (fun t x ↦ matrix ζ (q t x) (-conj (q t x)))
      (fun t ↦ nlsMatrix ζ (q t) (fun x ↦ -conj (q t x))) t x = 0 := by
  -- The profile `p(y) = 2η sech(2ηy)` satisfies `p'' = 4η²p - 2p³`.
  have hp (y : ℝ) : HasDerivAt (fun y ↦ 2 * η / Real.cosh (2 * η * y))
      (-(4 * η ^ 2 * Real.sinh (2 * η * y) / Real.cosh (2 * η * y) ^ 2)) y :=
    ((hasDerivAt_const y (2 * η)).div ((hasDerivAt_id' y).const_mul (2 * η)).cosh
      (Real.cosh_pos _).ne').congr_deriv (by field_simp; ring)
  have hp' (y : ℝ) : HasDerivAt (fun y ↦ -(4 * η ^ 2 * Real.sinh (2 * η * y) /
      Real.cosh (2 * η * y) ^ 2))
      (4 * η ^ 2 * (2 * η / Real.cosh (2 * η * y)) -
        2 * (2 * η / Real.cosh (2 * η * y)) ^ 3) y := by
    have hc := (Real.cosh_pos (2 * η * y)).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (2 * η * y)
    have h := (hasDerivAt_id' y).const_mul (2 * η)
    refine (((h.sinh.const_mul (4 * η ^ 2)).div (h.cosh.pow 2)
      (pow_ne_zero 2 hc)).neg).congr_deriv ?_
    simp only [Pi.pow_apply]
    generalize Real.cosh (2 * η * y) = c at hc hcs ⊢
    generalize Real.sinh (2 * η * y) = s at hcs ⊢
    field_simp
    norm_num
    linear_combination (-8 * η ^ 3 * c) * hcs
  obtain ⟨h₀, h₁, h⟩ := focusing_nls_of_travelling_wave hp hp' hq t x
  simpa only [ofReal_neg, ofReal_one, neg_one_mul] using
    (laxPairCurvature_nlsMatrix_conj_eq_zero_iff (-1) ζ h₀ h₁).2 h

end ZakharovShabat

end TauCeti
