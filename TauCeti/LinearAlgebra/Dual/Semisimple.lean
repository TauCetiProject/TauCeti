/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.End

/-!
# Transposes of semisimple endomorphisms

Transposition is an anti-isomorphism of endomorphism algebras of a finite-dimensional vector space
(`Module.dualEndAlgEquiv`), so an endomorphism and its transpose are annihilated by the same
polynomials. Hence the transpose of a semisimple endomorphism is semisimple.

## Main results

* `Module.End.IsSemisimple.dualMap`: the transpose of a semisimple endomorphism is semisimple.
-/

public section

open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The transpose of a semisimple endomorphism is semisimple. -/
theorem IsSemisimple.dualMap {f : End K V} (hf : f.IsSemisimple) :
    IsSemisimple (R := K) (M := Module.Dual K V) f.dualMap := by
  refine isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree ?_
  rw [← MulOpposite.unop_op f, ← dualEndAlgEquiv_apply, aeval_algHom_apply, aeval_op_apply,
    MulOpposite.unop_op, minpoly.aeval, MulOpposite.op_zero, map_zero]

end Module.End
