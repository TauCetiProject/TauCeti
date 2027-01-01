/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace.Tower
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.TraceRadical

/-!
# The zero-parameter Ocneanu trace

The canonical symmetrizing traces form a Markov family with parameter zero. Thus the
Ocneanu trace at zero has trivial finite radicals, even on nonsemisimple fibres.
When `q = q⁻¹`, its restriction to each symmetric group algebra is the coefficient of the
identity. These restrictions describe the regular character of the union of the finite
symmetric groups, with the generators sent to adjacent transpositions for either sign of `q`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

namespace InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra

/-- At Markov parameter zero the Ocneanu trace restricts to the canonical trace on every
finite Hecke algebra. -/
@[simp↓]
theorem ocneanuTrace_zero_toInfinite (x : TypeAHeckeAlgebra R q n) :
    ocneanuTrace R q 0 (toInfinite R q n x) = canonicalTrace (permCoxeterSystem n) x := by
  symm
  exact eq_ocneanuTrace_toInfinite (fun m ↦ canonicalTrace (permCoxeterSystem m))
    (by simp) (fun _ ↦ canonicalTrace_strandIncl) (fun _ ↦ canonicalTrace_mul_comm _)
    (fun _ _ ↦ by simp) n x

/-- The zero-parameter trace has no finite trace radical, with no restriction on `q`. -/
@[simp]
theorem finiteRadical_ocneanuTrace_zero (q : Rˣ) (n : ℕ) :
    finiteRadical (isMarkovTrace_ocneanuTrace (q := q) 0).map_mul_comm n = ⊥ := by
  ext x
  simp only [mem_finiteRadical, ocneanuTrace_zero_toInfinite,
    forall_canonicalTrace_mul_eq_zero_iff, Ideal.mem_bot]

/-- On a group-algebra fibre the zero-parameter trace is the regular character,
normalized to take value one on the identity. -/
theorem ocneanuTrace_zero_toInfinite_eq_coeff_groupAlgebraEquiv (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q n) :
    ocneanuTrace R q 0 (toInfinite R q n x) =
      (groupAlgebraEquiv (permCoxeterSystem n) hq x).coeff 1 := by
  rw [ocneanuTrace_zero_toInfinite, canonicalTrace_apply,
    CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv _ hq]

end InfiniteTypeAHeckeAlgebra

end TauCeti
