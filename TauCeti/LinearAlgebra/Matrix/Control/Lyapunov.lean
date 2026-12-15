/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Eigenspaces and the observability Lyapunov equation

The equation `Dᴴ * Q + Q * D + Cᴴ * C = 0` relates the real part of each eigenvalue
of `D` to the output on its eigenspace. On the imaginary axis the output vanishes,
and `Q` maps the eigenspace into the corresponding eigenspace of `Dᴴ`.

If `Q` is positive definite and the spectrum avoids the imaginary axis, every nonzero
eigenvector has nonzero output. The Hautus test then gives observability.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [Fintype p]
  {D Q : Matrix n n ℂ} {C : Matrix p n ℂ} {μ : ℂ} {v : n → ℂ}

/-- The Lyapunov equation evaluated on an eigenvector of `D` relates its output energy
to the real part of the eigenvalue. This identity holds even for non-Hermitian `Q`. -/
theorem two_mul_re_mul_re_dotProduct_add_re_dotProduct_eq_zero_of_lyapunov
    (h : Dᴴ * Q + Q * D + Cᴴ * C = 0) (hv : D *ᵥ v = μ • v) :
    2 * μ.re * (star v ⬝ᵥ Q *ᵥ v).re + (star (C *ᵥ v) ⬝ᵥ C *ᵥ v).re = 0 := by
  have hform : star μ * (star v ⬝ᵥ Q *ᵥ v) + μ * (star v ⬝ᵥ Q *ᵥ v) +
      star (C *ᵥ v) ⬝ᵥ C *ᵥ v = 0 := by
    have e := congrArg (fun M : Matrix n n ℂ ↦ star v ⬝ᵥ M *ᵥ v) h
    simp only [add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mul_mulVec,
      zero_mulVec, dotProduct_zero] at e
    simpa only [← mulVec_mulVec, hv, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] using e
  have hre := congrArg Complex.re hform
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.zero_re] at hre
  linarith

/-- Every mode on the imaginary axis has zero output, even if the Lyapunov
weight is singular or non-Hermitian. -/
theorem mulVec_eq_zero_of_lyapunov_of_re_eq_zero
    (h : Dᴴ * Q + Q * D + Cᴴ * C = 0) (hm : μ.re = 0) (hv : D *ᵥ v = μ • v) :
    C *ᵥ v = 0 := by
  by_contra hne
  have he := two_mul_re_mul_re_dotProduct_add_re_dotProduct_eq_zero_of_lyapunov h hv
  rw [hm] at he
  linarith [(Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hne)).1]

/-- On the imaginary axis, the Lyapunov weight `Q` maps the `μ`-eigenspace of `D`
into the `-μ`-eigenspace of `Dᴴ`. -/
theorem conjTranspose_mulVec_mulVec_eq_neg_smul_of_lyapunov_of_re_eq_zero
    (h : Dᴴ * Q + Q * D + Cᴴ * C = 0) (hm : μ.re = 0) (hv : D *ᵥ v = μ • v) :
    Dᴴ *ᵥ (Q *ᵥ v) = -μ • (Q *ᵥ v) := by
  have hz := mulVec_eq_zero_of_lyapunov_of_re_eq_zero h hm hv
  have he := congrArg (fun M : Matrix n n ℂ => M *ᵥ v) h
  simp only [add_mulVec, ← mulVec_mulVec, hv, hz, mulVec_zero, add_zero, zero_mulVec,
    mulVec_smul] at he
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left he

/-- A positive definite solution of the observability Lyapunov equation guarantees
observability when the spectrum of the state matrix avoids the imaginary axis. -/
theorem isObservable_of_lyapunov_of_re_ne_zero [DecidableEq n]
    (hD : ∀ z ∈ spectrum ℂ D, z.re ≠ 0)
    (hQ : Q.PosDef) (hq : Dᴴ * Q + Q * D + Cᴴ * C = 0) : IsObservable D C := by
  rw [isObservable_iff_forall_mulVec_eq_smul]
  intro μ v hv hc
  by_contra hne
  have hn := hD μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hne, hv⟩)
  have he := two_mul_re_mul_re_dotProduct_add_re_dotProduct_eq_zero_of_lyapunov hq hv
  rw [hc, dotProduct_zero, Complex.zero_re, add_zero] at he
  have ht := (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hne)).1
  exact mul_ne_zero (mul_ne_zero two_ne_zero hn) ht.ne' he

end Matrix
