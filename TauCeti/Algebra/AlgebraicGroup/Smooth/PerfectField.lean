/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Smooth affine groups over perfect fields

Over a perfect field, a reduced algebra stays reduced after every field extension. For a
commutative Hopf algebra this makes ordinary and geometric reducedness agree, and for a
finite-type one it gives the coordinate criterion

```text
smooth over a perfect field ↔ reduced coordinate ring.
```

So the reduced subgroup of an affine group of finite type over a perfect field is smooth, which
is how smooth closed subgroups such as the reduced center are produced over such a field. Over
an imperfect field of characteristic `p` the criterion fails: for `a ∈ k` not a `p`-th power,
the closed subgroup `x ^ p = a * y ^ p` of the plane `𝔾_a × 𝔾_a` has an integral coordinate ring,
which acquires the nilpotent `x - b * y` once a `p`-th root `b` of `a` is adjoined.

## Main declarations

* `TauCeti.geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField`: over a
  perfect field, ordinary and geometric reducedness agree for commutative Hopf algebras.
* `TauCeti.smoothCommHopfAlgProperty_of_perfectField_of_isReduced`: a reduced finite-type
  commutative Hopf algebra over a perfect field is smooth.
* `TauCeti.smoothCommHopfAlgProperty_iff_isReduced_of_perfectField`: the coordinate smoothness
  criterion.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.26 and Corollary 1.27.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapters 6 and 11.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

/-- Over a perfect field, a commutative Hopf algebra is geometrically reduced exactly when its
coordinate ring is reduced. No finiteness hypothesis is needed. -/
theorem geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{v} k) :
    geometricallyReducedCommHopfAlgProperty k H ↔ IsReduced H := by
  refine ⟨fun hH ↦ hH.isReduced, fun _ ↦ ?_⟩
  rw [geometricallyReducedCommHopfAlgProperty_iff]
  intro K _ _
  infer_instance

/-- **A reduced finite-type commutative Hopf algebra over a perfect field is smooth.** -/
theorem smoothCommHopfAlgProperty_of_perfectField_of_isReduced
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] [IsReduced H] :
    smoothCommHopfAlgProperty k H :=
  smoothCommHopfAlgProperty_of_geometricallyReduced k H
    ((geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField k H).mpr ‹_›)

/-- For a finite-type commutative Hopf algebra over a perfect field, smoothness is equivalent to
reducedness of its coordinate ring. -/
theorem smoothCommHopfAlgProperty_iff_isReduced_of_perfectField
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] :
    smoothCommHopfAlgProperty k H ↔ IsReduced H := by
  rw [smoothCommHopfAlgProperty_iff_geometricallyReduced,
    geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField]

end TauCeti
