/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Gram

/-!
# The determinant of a full sublattice

Whenever two integral lattices share their ambient rational form and the carrier of one lies
inside the carrier of the other, their invariants differ by the square of the index:

```text
det(L) = det(M) · [M : L]²,      disc(L) = disc(M) · [M : L]².
```

Nondegeneracy is not needed: in the degenerate case both determinants vanish and the equalities
are `0 = 0`.

This is the index formula for Gram determinants of bilinear forms,
`LinearMap.BilinForm.gramDet_comp_eq_relIndex_sq_mul`, applied to bases of the two carriers.

## Main results

* `TauCeti.IntegralLattice.determinant_eq_mul_relIndex_sq` and
  `TauCeti.IntegralLattice.discriminant_eq_mul_relIndex_sq`: the determinant and the discriminant
  of a full sublattice scale by the square of the index.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Matrix Module

namespace TauCeti

universe u

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

open Classical in
/-- **The signed determinant of a full sublattice scales by the square of the index.** If two
integral lattices share their ambient rational form and one carrier lies inside the other, the
determinant of the smaller carrier `L.carrier` is the determinant of the larger carrier
`M.carrier` times the square of the index `[M : L]`. -/
theorem determinant_eq_mul_relIndex_sq (L M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier) :
    L.determinant =
      M.determinant * (L.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup : ℤ) ^ 2 := by
  -- Index a basis of `L` by the index type of a basis of `M`.
  let bM := Module.Free.chooseBasis ℤ M
  let bL := (Module.Free.chooseBasis ℤ L).reindex <|
    ((Module.Free.chooseBasis ℤ L).extendOfIsFullLattice ℚ).indexEquiv (bM.extendOfIsFullLattice ℚ)
  apply Int.cast_injective (α := ℚ)
  rw [L.determinant_eq_gramDet bL, M.determinant_eq_gramDet bM, L.intCast_gramDet_eq_form_gramDet,
    Int.cast_mul, M.intCast_gramDet_eq_form_gramDet, Int.cast_pow, Int.cast_natCast, hform, mul_comm]
  simpa only [Function.comp_def, Submodule.subtype_apply, Submodule.coe_inclusion] using
    M.form.gramDet_comp_eq_relIndex_sq_mul M.carrier.subtype hle bL bM

/-- **The discriminant of a full sublattice scales by the square of the index.** -/
theorem discriminant_eq_mul_relIndex_sq (L M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier) :
    L.discriminant =
      M.discriminant * (L.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup) ^ 2 := by
  rw [discriminant_def, discriminant_def, L.determinant_eq_mul_relIndex_sq M hform hle,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

end IntegralLattice

end TauCeti
