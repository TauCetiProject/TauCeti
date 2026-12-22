/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smoothness of the matrix exponential

For a finite index type `m` and a complete normed algebra `R` over a nontrivially normed field `𝕜`
with continuous rational scalar multiplication (`[ContinuousSMul ℚ 𝕜]`), the matrix exponential
`NormedSpace.exp` on `Matrix m m R` is smooth of every order `k : ℕ∞ω` (including analytic
regularity `k = ω`) under the elementwise supremum norm `Matrix.Norms.Elementwise` (matching
`TauCeti.Analysis.Matrix.ContDiff`).

Under `Matrix.Norms.Operator`, `Matrix m m R` inherits completeness (`Matrix.linftyOpCompleteSpace`)
from `R` and forms a complete normed `𝕜`-algebra, so `NormedSpace.contDiff_exp` applies directly
(as it also does under `Matrix.Norms.L2Operator` for square matrices over an `RCLike` field, such
as `ℝ` or `ℂ`). Under `Matrix.Norms.Elementwise`, the entrywise supremum norm is not
submultiplicative, so `Matrix m m R` is not a `NormedRing`. However,
`Matrix.ofContinuousLinearEquiv` identifies the product space `m → m → R` (which carries the
elementwise norm) with `Matrix m m R` equipped with the `L∞` operator norm, transferring smoothness
of `NormedSpace.exp` back to `Matrix.Norms.Elementwise`.

## Main results

* `TauCeti.contDiff_matrix_exp`, `ContDiff.matrix_exp`, `ContDiffWithinAt.matrix_exp`,
  `ContDiffAt.matrix_exp`, `ContDiffOn.matrix_exp`: smoothness of `NormedSpace.exp` on square
  matrices under `Matrix.Norms.Elementwise`.

## Provenance

Adapted from `New.contDiff_matrix_exp` (originally proved for complex matrices over `ℝ`) in
`lsernau/grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean`, Apache 2.0) and
`leanprover-community/riemann-hypothesis`
(<https://github.com/leanprover-community/riemann-hypothesis>,
`src/Lib/General/Analysis/MeanValueAndTaylor.lean`, module/import updates in commits
`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`, `dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`,
`481bcab76c4f9e841bf6d88b2a21ab93098e69ee`, `5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and
`b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
-/

public section

open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {𝕜 R E m : Type*} [NontriviallyNormedField 𝕜] [ContinuousSMul ℚ 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype m] [DecidableEq m] {k : ℕ∞ω}

omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] in
/-- The exponential of square matrices is `C^k` for the elementwise supremum norm. -/
@[fun_prop]
theorem TauCeti.contDiff_matrix_exp :
    ContDiff 𝕜 k (NormedSpace.exp : Matrix m m R → Matrix m m R) := by
  -- Smoothness holds under `Matrix.Norms.Operator` via `NormedSpace.contDiff_exp`, and
  -- `Matrix.ofContinuousLinearEquiv` transfers it to `m → m → R` (using
  -- `Matrix.linftyOpTopologicalSpace_eq` so its codomain topology matches `Operator`).
  open Matrix.Norms.Operator in
    let e := (Matrix.ofContinuousLinearEquiv 𝕜 : (m → m → R) ≃L[𝕜] Matrix m m R)
    have h_exp : ContDiff 𝕜 k (NormedSpace.exp : Matrix m m R → Matrix m m R) :=
      NormedSpace.contDiff_exp 𝕜
    have h_conj : ContDiff 𝕜 k (e.symm ∘ NormedSpace.exp ∘ e) :=
      e.symm.contDiff.comp (h_exp.comp e.contDiff)
    simp only [e, Function.comp_def, Matrix.coe_ofContinuousLinearEquiv,
      Matrix.coe_ofContinuousLinearEquiv_symm] at h_conj
    -- Both `Operator` and `Elementwise` resolve `NormedSpace.exp` with the global
    -- `instTopologicalSpaceMatrix` / `Matrix.topologicalRing` instances, so the `exp` terms match
    -- syntactically. `exact h_conj` then uses that `Matrix.of` and `Matrix.of.symm` are
    -- definitionally `id` between `m → m → R` and `Matrix m m R`, and that the `Pi` normed
    -- structure on `m → m → R` is definitionally `Matrix.Norms.Elementwise` on `Matrix m m R`.
    exact h_conj

/-- The exponential of a `C^k` square-matrix family is `C^k`. -/
@[fun_prop]
theorem ContDiff.matrix_exp {f : E → Matrix m m R} (hf : ContDiff 𝕜 k f) :
    ContDiff 𝕜 k (fun x ↦ NormedSpace.exp (f x)) :=
  TauCeti.contDiff_matrix_exp.comp hf

/-- The exponential of a map `C^k` within a set at a point is `C^k` within that set at that
point. -/
@[fun_prop]
theorem ContDiffWithinAt.matrix_exp {f : E → Matrix m m R} {s : Set E} {x : E}
    (hf : ContDiffWithinAt 𝕜 k f s x) :
    ContDiffWithinAt 𝕜 k (fun y ↦ NormedSpace.exp (f y)) s x :=
  TauCeti.contDiff_matrix_exp.contDiffAt.comp_contDiffWithinAt x hf

/-- The exponential of a map `C^k` at a point is `C^k` at that point. -/
@[fun_prop]
theorem ContDiffAt.matrix_exp {f : E → Matrix m m R} {x : E} (hf : ContDiffAt 𝕜 k f x) :
    ContDiffAt 𝕜 k (fun y ↦ NormedSpace.exp (f y)) x :=
  TauCeti.contDiff_matrix_exp.contDiffAt.comp x hf

/-- The exponential of a map `C^k` on a set is `C^k` on that set. -/
@[fun_prop]
theorem ContDiffOn.matrix_exp {f : E → Matrix m m R} {s : Set E} (hf : ContDiffOn 𝕜 k f s) :
    ContDiffOn 𝕜 k (fun y ↦ NormedSpace.exp (f y)) s :=
  TauCeti.contDiff_matrix_exp.comp_contDiffOn hf
