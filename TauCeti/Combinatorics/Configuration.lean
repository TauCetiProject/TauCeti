/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Configuration

/-!
# Lines of a configuration are determined by their points

In a configuration in which any two lines meet (`Configuration.HasPoints`), such as a projective
plane, two lines with the same points are equal: if `l ≠ l'` had the same points, they would have
only their intersection point `p`, and a line not through `p` would meet `l` elsewhere. Hence a
configuration of this kind with finitely many points has finitely many lines.

## Main results

* `Configuration.HasPoints.injective_setOf_mem`: a line is determined by its set of points.
* `Configuration.HasPoints.finite_lines`: finitely many points give finitely many lines.
-/

public section

namespace Configuration

variable {P L : Type*} [Membership P L]

/-- In a configuration in which any two lines meet, a line is determined by its set of points. -/
theorem HasPoints.injective_setOf_mem [HasPoints P L] :
    Function.Injective fun l : L ↦ {p : P | p ∈ l} := by
  intro l l' hll'
  by_contra hne
  obtain ⟨n, hn⟩ := Nondegenerate.exists_line (L := L) (mkPoint (P := P) hne)
  have hln : l ≠ n := fun h ↦ hn (h ▸ (mkPoint_ax hne).1)
  have hr : mkPoint (P := P) hln ∈ l' := (Set.ext_iff.1 hll' _).1 (mkPoint_ax hln).1
  have he : mkPoint (P := P) hln = mkPoint hne :=
    (existsUnique_point P L l l' hne).unique ⟨(mkPoint_ax hln).1, hr⟩ (mkPoint_ax hne)
  exact hn (he ▸ (mkPoint_ax hln).2)

/-- A configuration in which any two lines meet and which has finitely many points has finitely
many lines. -/
theorem HasPoints.finite_lines [HasPoints P L] [Finite P] : Finite L :=
  Finite.of_injective _ (injective_setOf_mem (P := P))

end Configuration
