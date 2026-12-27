/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-!
# Differentiability of characteristic coefficients

The coefficients of the characteristic polynomial of a square matrix are polynomials in its
entries, given by Mathlib's universal characteristic polynomial `Matrix.charpoly.univ`. So they are
differentiable along every family of matrices whose entries are differentiable. The entries may lie
in any commutative normed algebra over the field of differentiation, so the statement covers
real-differentiable families of complex matrices. This is the differentiable counterpart of
`Matrix.continuous_charpoly_coeff`. The statement is entrywise, so it does not depend on a choice of
norm on matrices.

## Main results

* `Matrix.differentiable_charpoly_coeff`: characteristic coefficients of a differentiable family.
-/

public section

namespace Matrix

/-- Every coefficient of the characteristic polynomial is differentiable along every family of
matrices with differentiable entries in a commutative normed `𝕜`-algebra. -/
theorem differentiable_charpoly_coeff {𝕜 R V n : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Fintype n]
    [DecidableEq n] {Z : V → Matrix n n R}
    (hZ : ∀ i j, Differentiable 𝕜 fun v ↦ Z v i j) (k : ℕ) :
    Differentiable 𝕜 fun v ↦ (Z v).charpoly.coeff k := by
  have hp : Differentiable 𝕜 fun x : n × n → R ↦
      MvPolynomial.eval x ((charpoly.univ R n).coeff k) := fun x ↦
    (AnalyticOnNhd.eval_continuousLinearMap (.id 𝕜 (n × n → R)) _ x
      (Set.mem_univ x)).differentiableAt
  have hcoeff (v : V) : (Z v).charpoly.coeff k =
      MvPolynomial.eval (fun p ↦ Z v p.1 p.2) ((charpoly.univ R n).coeff k) :=
    (charpoly.univ_coeff_eval₂Hom n (RingHom.id R) (fun p ↦ Z v p.1 p.2) k).symm
  simp only [hcoeff]
  exact hp.comp (differentiable_pi.2 fun p ↦ hZ p.1 p.2)

end Matrix
