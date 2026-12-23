/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomial trace identities from a linear intertwining identity

Adapted from the Horner induction in `New.Patching.hecke_eq_frob_on_parahoricEigenspace`,
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Matrix

/-- A trace-weighted identity for applying `U` once implies the corresponding identity for
`aeval U P`, with `P` read over the coefficient field of `F` on the matrix side. -/
theorem trace_mul_smul_aeval_eq_of_trace_mul_smul_apply_eq
    {k K V ι : Type*} [Field k] [Field K] [AddCommGroup V] [Module k V]
    [Fintype ι] [DecidableEq ι] (e : k ≃+* K) (U : Module.End k V) (y : V)
    (F T M : Matrix ι ι K)
    (h : ∀ B : Matrix ι ι K, e.symm (B * T * M).trace • U y =
      e.symm (B * F * T * M).trace • y) (P : k[X]) :
    e.symm (T * M).trace • aeval U P y =
      e.symm (aeval F (P.map e.toRingHom) * T * M).trace • y := by
  induction P using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih =>
    simp [ih, add_mul, add_smul, smul_smul, mul_comm, Algebra.algebraMap_eq_smul_one]
  | MX p _ ih =>
    nth_rw 1 [← X_mul]
    simpa [h] using congrArg U ih

end Matrix
