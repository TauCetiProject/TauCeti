/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Algebra.Group.Irreducible.Defs

/-!
# Irreducible polynomials: nontriviality and degree bounds

If the polynomial ring `D[X]` has an irreducible element, then `D` is not the zero ring, since
over the zero ring every polynomial is a unit (`Irreducible.nontrivial_coeff`). Over a field `k`,
any irreducible factor of a nonzero polynomial of degree `≤ r` has degree in `Set.Icc 1 r`
(`Irreducible.natDegree_mem_Icc`).
-/

public section

open Polynomial

namespace Irreducible

/-- If `D[X]` has an irreducible element then `D` is not the zero ring. -/
theorem nontrivial_coeff {D : Type*} [Semiring D] {q : D[X]} (hq : Irreducible q) :
    Nontrivial D :=
  Polynomial.nontrivial_iff.1 hq.nontrivial

/-- An irreducible factor `f` of a nonzero polynomial `p : k[X]` of degree `≤ r` has degree in
`Set.Icc 1 r`. -/
theorem natDegree_mem_Icc {k : Type*} [Field k] {f p : k[X]} (hf : Irreducible f) (hfp : f ∣ p)
    (hp : p ≠ 0) {r : ℕ} (hr : p.natDegree ≤ r) : f.natDegree ∈ Set.Icc 1 r :=
  ⟨hf.natDegree_pos, (natDegree_le_of_dvd hfp hp).trans hr⟩

end Irreducible
