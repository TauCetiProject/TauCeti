/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace

/-!
# The Rayleigh quotient error is quadratic

Let `P` be a compact form pair with inclusion `j : V → H`, form `a` and energy `q(v) = re a(v, v)`,
and let `u` be a variational eigenvector, `a(u, w) = λ ⟪j u, j w⟫` for every `w`
(`u ∈ P.formEigenspace λ`). For every `v ∈ V`

`q(v) - λ ‖j v‖² = q(v - u) - λ ‖j (v - u)‖²`

(`TauCeti.CompactFormPair.energy_sub_mul_norm_sq_eq_of_mem_formEigenspace`): the terms linear in
`v - u` cancel because `u` is an eigenvector. For `‖j v‖ = 1` this reads
`q(v) - λ = q(v - u) - λ ‖j (v - u)‖²` (`TauCeti.CompactFormPair.rayleigh_error_eq_quadratic`).
With `v` a discrete eigenvector `u_h`, normalized in `H`, it is the identity
`λ_h - λ = ‖u - u_h‖²_a - λ ‖u - u_h‖²_H` behind the double order of convergence of Galerkin
eigenvalues: the eigenvalue error is of the order of the square of the eigenvector error.

Bounding both terms on the right gives the estimate
`|q(v) - λ ‖j v‖²| ≤ (‖a‖ + |λ| ‖j‖²) ‖v - u‖²`
(`TauCeti.CompactFormPair.abs_energy_sub_mul_norm_sq_le_of_mem_formEigenspace`), and dividing by
`‖j v‖²` its form for the Rayleigh quotient `q(v) / ‖j v‖²`, whose min–max values are the
eigenvalues (`TauCeti.CompactFormPair.abs_rayleigh_sub_le_of_mem_formEigenspace`).

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, the identity on p. 68.
* I. Babuška and J. Osborn, *Eigenvalue problems*, in *Handbook of Numerical Analysis* II,
  North-Holland, 1991, 641–787, Lemma 9.1.
-/

public section

open RCLike

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H} {lam : ℝ} {u : V}

/-- **The eigenvalue defect of an approximate eigenvector is quadratic in its error.** If `u` is a
variational eigenvector of eigenvalue `λ`, then `q(v) - λ ‖j v‖² = q(v - u) - λ ‖j (v - u)‖²` for
every `v`. -/
theorem energy_sub_mul_norm_sq_eq_of_mem_formEigenspace (hu : u ∈ P.formEigenspace lam)
    (v : V) :
    P.energy v - lam * ‖P.inclusion v‖ ^ 2 =
      P.energy (v - u) - lam * ‖P.inclusion (v - u)‖ ^ 2 := by
  have hvu : re (P.form v u) = lam * re (inner 𝕜 (P.inclusion v) (P.inclusion u)) := by
    rw [re_form_symm, mem_formEigenspace.1 hu v, re_ofReal_mul, inner_re_symm (𝕜 := 𝕜)]
  rw [energy_sub, map_sub, norm_sub_sq (𝕜 := 𝕜), hvu, energy_eq_of_mem_formEigenspace hu]
  ring

/-- **The Rayleigh quotient error is quadratic.** If `u` is a variational eigenvector of
eigenvalue `λ` and `‖j v‖ = 1`, then `q(v) - λ = q(v - u) - λ ‖j (v - u)‖²`. -/
theorem rayleigh_error_eq_quadratic (hu : u ∈ P.formEigenspace lam) {v : V}
    (hv : ‖P.inclusion v‖ = 1) :
    P.energy v - lam = P.energy (v - u) - lam * ‖P.inclusion (v - u)‖ ^ 2 := by
  simpa [hv] using energy_sub_mul_norm_sq_eq_of_mem_formEigenspace hu v

/-- If `u` is a variational eigenvector of eigenvalue `λ`, then
`|q(v) - λ ‖j v‖²| ≤ (‖a‖ + |λ| ‖j‖²) ‖v - u‖²` for every `v`. -/
theorem abs_energy_sub_mul_norm_sq_le_of_mem_formEigenspace (hu : u ∈ P.formEigenspace lam)
    (v : V) :
    |P.energy v - lam * ‖P.inclusion v‖ ^ 2| ≤
      (‖P.form‖ + |lam| * ‖P.inclusion‖ ^ 2) * ‖v - u‖ ^ 2 := by
  rw [energy_sub_mul_norm_sq_eq_of_mem_formEigenspace hu]
  have hj : ‖P.inclusion (v - u)‖ ^ 2 ≤ ‖P.inclusion‖ ^ 2 * ‖v - u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.inclusion.le_opNorm _) 2
  calc |P.energy (v - u) - lam * ‖P.inclusion (v - u)‖ ^ 2|
      ≤ |P.energy (v - u)| + |lam| * ‖P.inclusion (v - u)‖ ^ 2 := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖P.inclusion (v - u)‖)]
    _ ≤ ‖P.form‖ * ‖v - u‖ ^ 2 + |lam| * (‖P.inclusion‖ ^ 2 * ‖v - u‖ ^ 2) := by
        gcongr
        exact P.abs_energy_le _
    _ = _ := by ring

/-- **The Rayleigh quotient error is bounded by the squared error.** If `u` is a variational
eigenvector of eigenvalue `λ`, then the Rayleigh quotient of every `v` with `j v ≠ 0` satisfies
`|q(v) / ‖j v‖² - λ| ≤ (‖a‖ + |λ| ‖j‖²) ‖v - u‖² / ‖j v‖²`. -/
theorem abs_rayleigh_sub_le_of_mem_formEigenspace (hu : u ∈ P.formEigenspace lam) {v : V}
    (hv : v ≠ 0) :
    |P.energy v / ‖P.inclusion v‖ ^ 2 - lam| ≤
      (‖P.form‖ + |lam| * ‖P.inclusion‖ ^ 2) * ‖v - u‖ ^ 2 / ‖P.inclusion v‖ ^ 2 := by
  have hjv : 0 < ‖P.inclusion v‖ ^ 2 := pow_pos (P.norm_inclusion_pos hv) 2
  rw [div_sub' hjv.ne', abs_div, abs_of_pos hjv, mul_comm (‖P.inclusion v‖ ^ 2) lam]
  exact div_le_div_of_nonneg_right (abs_energy_sub_mul_norm_sq_le_of_mem_formEigenspace hu v)
    hjv.le

end CompactFormPair

end TauCeti
