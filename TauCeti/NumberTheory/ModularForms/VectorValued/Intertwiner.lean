/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Intertwiners acting on the coefficients of vector-valued forms

Let `F : ℍ → ℂ^ι` satisfy `F(h + τ) = M F(τ)` for a matrix `M` with a diagonal witness
`E⁻¹ M E = diag(exp(2πi r_j))`, where `h > 0`. The components of `E⁻¹ F` are then the
eigencomponents of `F` under translation. Assume that the gauged eigencomponents
`exponentGauge h r_j (E⁻¹ F)_j` are meromorphic at the cusp, and let `a_j` be the coefficients of
their Laurent expansions. Then, for `τ` sufficiently high in the upper half-plane,
`(E⁻¹ F)_j(τ) = exp(2πi r_j τ / h) ∑ a_j(n) exp(2πi n τ / h)`.

Let `M'` have the witness `E'⁻¹ M' E' = diag(exp(2πi s_l))`, let `P` be a matrix with
`P M = M' P`, and put `Q = E'⁻¹ P E`. Then `P F` transforms by `M'`, and under the same assumption
on `F` its gauged eigencomponents are meromorphic at the cusp and its coefficients at the exponents
`s_l` are `a'_l(n) = ∑_j Q_lj a_j(n - d_lj)`, where `d_lj = r_j - s_l` is an integer whenever
`Q_lj ≠ 0`.
The matrix `P` may be rectangular or singular, and the exponents may be any complex logarithms of
the eigenvalues.

For a form of integral weight `k` on `SL₂(ℤ)` with representation `ρ`, take `h = 1` and
`M = ρ(T)`; at a cusp of width `w`, take `h = w` and the monodromy `M` of `T ^ w` there.

## Main declarations

* `TauCeti.VectorValuedModularForm.forall_vadd_eq_mulVec_iff_periodic_exponentGauge`: `F`
  transforms by `M` under translation by `h` exactly when the gauged eigencomponents are periodic.
* `TauCeti.VectorValuedModularForm.laurentQExpansion_exponentGauge_mulVec`: the Laurent series of
  the eigencomponents of `P F`, for supplied integers `d_lj`.
* `TauCeti.VectorValuedModularForm.exists_int_laurentQExpansion_coeff_exponentGauge_mulVec`: the
  integers `d_lj` and the coefficient formula, from the equation `P M = M' P`.
* `TauCeti.VectorValuedModularForm.eq_mulVec_iff_laurentQExpansion_coeff`: conversely, for
  holomorphic `F` and `G` whose gauged eigencomponents are meromorphic at the cusp, the coefficient
  formula characterizes `G = P F`.
* `TauCeti.VectorValuedModularForm.slash_mulVec`: `P F` satisfies the slash equation of an element
  of `SL₂(ℤ)` on which `P` intertwines the two matrices.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.
* M. Knopp and G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976, §2.2.
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane Complex Function Matrix ModularForm
open scoped MatrixGroups Manifold Real

namespace TauCeti.VectorValuedModularForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The equations satisfied by `P F` -/

/-- **An intertwiner preserves the slash equation.** If `F ∣[k] γ = A F` componentwise and
`P A = A' P`, then `(P F) ∣[k] γ = A' (P F)` componentwise. -/
theorem slash_mulVec {k : ℤ} {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ} {A' : Matrix κ κ ℂ}
    {P : Matrix κ ι ℂ} (hP : P * A = A' * P) {F : ℍ → ι → ℂ}
    (hF : ∀ τ j, ((fun z ↦ F z j) ∣[k] γ) τ = (A *ᵥ F τ) j) (τ : ℍ) (l : κ) :
    ((fun z ↦ (P *ᵥ F z) l) ∣[k] γ) τ = (A' *ᵥ P *ᵥ F τ) l := by
  have h : denom γ τ ^ (-k) • F (γ • τ) = A *ᵥ F τ := by
    funext j
    rw [← hF τ j, SL_slash_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, ← h, mulVec_smul, SL_slash_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

variable [DecidableEq ι] [DecidableEq κ]
  {h : ℝ} {M : Matrix ι ι ℂ} {M' : Matrix κ κ ℂ} {E : GL ι ℂ} {E' : GL κ ℂ}
  {r : ι → ℂ} {s : κ → ℂ} {P : Matrix κ ι ℂ} {d : κ → ι → ℤ} {F : ℍ → ι → ℂ} {G : ℍ → κ → ℂ}

/-- **Eigencomponents and periodic gauges.** Let `E⁻¹ M E = diag(exp(2πi r_j))`. At nonzero width
`h`, the equation `F(h + τ) = M F(τ)` holds for all `τ` exactly when every component of `E⁻¹ F`,
gauged by its exponent `r_j`, has period `h`. -/
theorem forall_vadd_eq_mulVec_iff_periodic_exponentGauge (hh : h ≠ 0)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * M * E = diagonal fun j ↦ exp (2 * π * I * r j)) :
    (∀ τ, F (h +ᵥ τ) = M *ᵥ F τ) ↔
      ∀ j, Periodic (exponentGauge h (r j) (fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j) ∘
        ofComplex) h := by
  have hEM : (↑E⁻¹ : Matrix ι ι ℂ) * M =
      (diagonal fun j ↦ exp (2 * π * I * r j)) * (↑E⁻¹ : Matrix ι ι ℂ) :=
    (Units.eq_mul_inv_iff_mul_eq E).2 hE
  have hinj : Injective ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ ·) :=
    mulVec_injective_of_isUnit E⁻¹.isUnit
  simp only [periodic_exponentGauge_comp_ofComplex_iff hh]
  rw [forall_comm]
  refine forall_congr' fun τ ↦ ?_
  rw [← hinj.eq_iff, mulVec_mulVec, hEM, ← mulVec_mulVec, funext_iff]
  simp only [mulVec_diagonal]

/-! ### The coefficients of `P F` -/

/-- The eigencomponents of `P F` are the combinations of those of `F` by the rows of
`E'⁻¹ P E`. -/
private theorem inv_mulVec_mulVec_eq_sum (E : GL ι ℂ) (E' : GL κ ℂ) (P : Matrix κ ι ℂ)
    (F : ℍ → ι → ℂ) (l : κ) :
    (fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ F τ) l) =
      ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j •
        fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j := by
  funext τ
  rw [mulVec_mulVec, ← GeneralLinearGroup.mul_mulVec_inv_mulVec _ E, mulVec_apply_eq_sum,
    Finset.sum_apply]
  simp

/-- The gauged eigencomponents of `P F` are meromorphic at the cusp when those of `F` are, provided
`r_j = s_l + d_lj` with `d_lj ∈ ℤ` at every nonzero entry of `E'⁻¹ P E`. -/
theorem meromorphicAt_cuspFunction_exponentGauge_mulVec
    (hF : ∀ j, MeromorphicAt (cuspFunction h
      (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0)
    (hd : ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
      r j = s l + d l j) (l : κ) :
    MeromorphicAt (cuspFunction h
      (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ F τ) l)) 0 := by
  rw [inv_mulVec_mulVec_eq_sum E]
  exact meromorphicAt_cuspFunction_exponentGauge_sum_smul (fun j _ _ ↦ hF j) fun j _ ↦ hd l j

/-- **Laurent series of `P F` in diagonal coordinates.** Suppose the components of `E⁻¹ F`, gauged
by the exponents `r_j`, are meromorphic at the cusp. Let `h_j` be the Laurent series of the `j`-th
component at the exponent `r_j`, and let `Q = E'⁻¹ P E`. If `r_j = s_l + d_lj` with `d_lj ∈ ℤ`
whenever `Q_lj ≠ 0`, the Laurent series of the `l`-th component of `E'⁻¹ P F` at the exponent `s_l`
is `∑_j Q_lj X ^ d_lj h_j`. -/
theorem laurentQExpansion_exponentGauge_mulVec (hh : 0 < h)
    (hF : ∀ j, MeromorphicAt (cuspFunction h
      (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0)
    (hd : ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
      r j = s l + d l j) (l : κ) :
    laurentQExpansion h
        (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ F τ) l) =
      ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j •
        (HahnSeries.single (d l j) 1 * laurentQExpansion h
          (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) := by
  rw [inv_mulVec_mulVec_eq_sum E]
  exact laurentQExpansion_exponentGauge_sum_smul hh (fun j _ _ ↦ hF j) fun j _ ↦ hd l j

/-- **Coefficients of `P F` in diagonal coordinates.** With the notation and hypotheses of
`laurentQExpansion_exponentGauge_mulVec`, in particular that the components of `E⁻¹ F`, gauged by
the exponents `r_j`, are meromorphic at the cusp, the coefficients satisfy
`a'_l(n) = ∑_j Q_lj a_j(n - d_lj)`. -/
theorem laurentQExpansion_coeff_exponentGauge_mulVec (hh : 0 < h)
    (hF : ∀ j, MeromorphicAt (cuspFunction h
      (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0)
    (hd : ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
      r j = s l + d l j) (l : κ) (n : ℤ) :
    (laurentQExpansion h
        (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ F τ) l)).coeff n =
      ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j * (laurentQExpansion h
        (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)).coeff (n - d l j) := by
  rw [inv_mulVec_mulVec_eq_sum E]
  exact laurentQExpansion_coeff_exponentGauge_sum_smul hh (fun j _ _ ↦ hF j) (fun j _ ↦ hd l j) n

/-- **An intertwiner shifts coefficients by the exponent differences.** Let
`E⁻¹ M E = diag(exp(2πi r_j))` and `E'⁻¹ M' E' = diag(exp(2πi s_l))`, and let `P M = M' P`.
Suppose the components of `E⁻¹ F`, gauged by the exponents `r_j`, are meromorphic at the cusp. There
are integers `d_lj` with `r_j = s_l + d_lj` at every nonzero entry of `Q = E'⁻¹ P E`, and the
coefficients `a'_l` of the components of `E'⁻¹ P F` at the exponents `s_l` are
`a'_l(n) = ∑_j Q_lj a_j(n - d_lj)`, where `a_j` are the coefficients of the components of `E⁻¹ F`
at the exponents `r_j`. -/
theorem exists_int_laurentQExpansion_coeff_exponentGauge_mulVec (hh : 0 < h)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * M * E = diagonal fun j ↦ exp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix κ κ ℂ) * M' * E' = diagonal fun l ↦ exp (2 * π * I * s l))
    (hP : P * M = M' * P)
    (hF : ∀ j, MeromorphicAt (cuspFunction h
      (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0) :
    ∃ d : κ → ι → ℤ,
      (∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 → r j = s l + d l j) ∧
      ∀ l n, (laurentQExpansion h
          (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ F τ) l)).coeff n =
        ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j * (laurentQExpansion h
          (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)).coeff
            (n - d l j) := by
  have hd := (mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp hE hE' P).1 hP
  choose! d hd using hd
  exact ⟨d, hd, laurentQExpansion_coeff_exponentGauge_mulVec hh hF hd⟩

/-- **The coefficient formula characterizes `G = P F`.** Let `F` and `G` have holomorphic
components and satisfy `F(h + τ) = M F(τ)` and `G(h + τ) = M' G(τ)`, where
`E⁻¹ M E = diag(exp(2πi r_j))` and `E'⁻¹ M' E' = diag(exp(2πi s_l))`, and let their gauged
eigencomponents be meromorphic at the cusp. If `r_j = s_l + d_lj` at every nonzero entry of
`Q = E'⁻¹ P E`, then `G = P F` exactly when `a'_l(n) = ∑_j Q_lj a_j(n - d_lj)` for all `l` and `n`,
where `a_j` and `a'_l` are the coefficients of the components of `E⁻¹ F` and `E'⁻¹ G` at the
exponents `r_j` and `s_l`. -/
theorem eq_mulVec_iff_laurentQExpansion_coeff (hh : 0 < h)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * M * E = diagonal fun j ↦ exp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix κ κ ℂ) * M' * E' = diagonal fun l ↦ exp (2 * π * I * s l))
    (hd : ∀ l j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j ≠ 0 →
      r j = s l + d l j)
    (hFhol : ∀ j, MDiff fun τ ↦ F τ j) (hGhol : ∀ l, MDiff fun τ ↦ G τ l)
    (hFM : ∀ τ, F (h +ᵥ τ) = M *ᵥ F τ) (hGM : ∀ τ, G (h +ᵥ τ) = M' *ᵥ G τ)
    (hF : ∀ j, MeromorphicAt (cuspFunction h
      (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0)
    (hG : ∀ l, MeromorphicAt (cuspFunction h
      (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ G τ) l)) 0) :
    (∀ τ, G τ = P *ᵥ F τ) ↔ ∀ l n, (laurentQExpansion h
        (exponentGauge h (s l) fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ G τ) l)).coeff n =
      ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j * (laurentQExpansion h
        (exponentGauge h (r j) fun τ ↦ ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)).coeff (n - d l j) := by
  simp only [← laurentQExpansion_coeff_exponentGauge_mulVec hh hF hd]
  refine ⟨fun h l n ↦ by simp only [h], fun hcoeff ↦ ?_⟩
  have hP : P * M = M' * P := (mul_eq_mul_iff_of_inv_mul_mul_eq_diagonal_exp hE hE' P).2
    fun l j hlj ↦ ⟨d l j, hd l j hlj⟩
  have hPF (τ : ℍ) : P *ᵥ F (h +ᵥ τ) = M' *ᵥ P *ᵥ F τ := by
    rw [hFM, mulVec_mulVec, hP, mulVec_mulVec]
  -- By the `q`-expansion principle, the gauged eigencomponents of `G` and `P F` agree near `i∞`.
  have hgauge (l : κ) := (laurentQExpansion_eq_laurentQExpansion_iff hh
    ((forall_vadd_eq_mulVec_iff_periodic_exponentGauge hh.ne' hE').1 hGM l)
    ((forall_vadd_eq_mulVec_iff_periodic_exponentGauge hh.ne' hE').1 hPF l) (hG l)
    (meromorphicAt_cuspFunction_exponentGauge_mulVec hF hd l)).1
    (HahnSeries.ext (funext (hcoeff l)))
  have hev : ∀ᶠ τ in atImInfty, G τ = P *ᵥ F τ := by
    filter_upwards [Filter.eventually_all.2 hgauge] with τ hτ
    refine mulVec_injective_of_isUnit E'⁻¹.isUnit (funext fun l ↦ ?_)
    rw [← exp_mul_exponentGauge h (s l) (fun τ ↦ ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ G τ) l), hτ l,
      exp_mul_exponentGauge]
  -- Both sides are holomorphic, so they agree everywhere.
  have hPFhol (l : κ) : MDiff fun τ ↦ (P *ᵥ F τ) l := by
    have hsum : (fun τ ↦ (P *ᵥ F τ) l) = ∑ j, P l j • fun τ ↦ F τ j := by
      funext τ
      rw [mulVec_apply_eq_sum, Finset.sum_apply]
      simp
    exact hsum ▸ MDifferentiable.sum fun j _ ↦ (hFhol j).const_smul (P l j)
  intro τ
  funext l
  exact congrFun (eq_of_eventuallyEq_atImInfty
    ((UpperHalfPlane.mdifferentiable_iff.mp (hGhol l)).analyticOnNhd isOpen_upperHalfPlaneSet)
    ((UpperHalfPlane.mdifferentiable_iff.mp (hPFhol l)).analyticOnNhd isOpen_upperHalfPlaneSet)
    (hev.mono fun τ hτ ↦ congrFun hτ l)) τ

end TauCeti.VectorValuedModularForm
