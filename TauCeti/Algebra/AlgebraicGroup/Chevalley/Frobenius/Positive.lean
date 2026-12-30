/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Positive

/-!
# Frobenius-fixed points of the positive unipotent subgroup of a Chevalley datum

Let `D` be a Chevalley datum, `A` a commutative ring of exponential characteristic `p`, and
`f : B →+* A` a ring homomorphism whose range is the subring of `A` fixed by `x ↦ x ^ p ^ k`.
This file shows that the Frobenius-fixed points of the positive unipotent subgroup `U(A)` are
the image of `U(B)`. No injectivity of `f` is needed.

For `p` prime, `k ≠ 0`, `A` an algebraic closure of `ZMod p` and `B` the field with `q = p ^ k`
elements this is the equality `U^F = U(𝔽_q)` for the Frobenius `F`: the unipotent subgroup of the
finite group of fixed points is that of the Chevalley datum over `𝔽_q`.

The Frobenius raises each matrix entry to its `p ^ k`-th power, so the entries of a fixed point come
from `B`, and a point of `U(A)` whose entries come from `B` comes from `U(B)`
(`TauCeti.DynkinType.ChevalleyDatum.mem_map_positivePoints_of_forall_apply_mem`).

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_positivePoints_eq_inf_fixedSubgroup_frobenius`:
  the image of `U(B)` is the group of Frobenius-fixed points of `U(A)`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapters 5 and 8.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {p k : ℕ} {A : Type v} [CommRing A] [ExpChar A p]
variable {B : Type w} [CommRing B] {f : B →+* A}

/-- **The unipotent subgroup over the fixed ring maps onto the Frobenius-fixed points of the
unipotent subgroup.** If the range of `f : B →+* A` is the Frobenius-fixed subring of `A`, the
image of the positive unipotent subgroup `U(B)` is the group of Frobenius-fixed points of
`U(A)`. -/
theorem map_positivePoints_eq_inf_fixedSubgroup_frobenius
    (hf : f.range = frobeniusFixedSubring A p k) :
    (D.positivePoints B).map ((D.pointsPresentation B).map (D.pointsPresentation A) f) =
      D.positivePoints A ⊓ fixedSubgroup (D.frobenius p k A) := by
  refine le_antisymm (le_inf (D.map_positivePoints_le f) ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact D.map_mem_fixedSubgroup_frobenius hf.le g
  · rintro x ⟨hx, hfix⟩
    exact D.mem_map_positivePoints_of_forall_apply_mem hx fun i j ↦ hf.ge <|
      mem_frobeniusFixedSubring.mpr ((D.mem_fixedSubgroup_frobenius_iff p k A).mp hfix i j)

end TauCeti.DynkinType.ChevalleyDatum
