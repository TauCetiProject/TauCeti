/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.Basic
public import TauCeti.Order.Grade.PolygonFace
import Mathlib.Tactic.NoncommRing

/-!
# The cd-index of a polygon

For `m ≥ 2` the face poset `TauCeti.PolygonFace m` of an `m`-gon has rank `3` and flag h-vector
`1, m - 1, m - 1, 1` on `∅, {1}, {2}, {1, 2}`, so its ab-index is `aa + (m - 1)(ab + ba) + bb`.
This is `c² + (m - 2) d` after the substitution `c ↦ a + b`, `d ↦ ab + ba` (`TauCeti.cdSubst`).
The cd-indices of two polygons with different numbers of vertices differ by a nonzero multiple of
`d`; together with joins this produces every cd-word as a linear combination of cd-indices of
Eulerian posets.

## Main results

* `TauCeti.PolygonFace.abIndex_eq`: the ab-index of an `m`-gon is the image of `c² + (m - 2) d`.
* `TauCeti.PolygonFace.cdIndex_eq`: the cd-index of an `m`-gon is `c² + (m - 2) d`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, the proof of
  Theorem 3.17.2.
-/

public section

namespace TauCeti.PolygonFace

open Finset FreeAlgebra

/-- **The ab-index of a polygon.** For `m ≥ 2`, the ab-index of the face poset of an `m`-gon is
`aa + (m - 1)(ab + ba) + bb`, the image of `c² + (m - 2) d` under the substitution
`c ↦ a + b`, `d ↦ ab + ba`. -/
theorem abIndex_eq {m : ℕ} [NeZero m] (hm : 2 ≤ m) (R : Type*) [CommRing R] :
    abIndex (PolygonFace m) R = cdSubst R (ι R 0 ^ 2 + ((m : R) - 2) • ι R 1) := by
  rw [abIndex_def, grade_top, show (Ioo 0 3).powerset = {∅, {1}, {2}, {1, 2}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [flagH_empty, abWord_def, notMem_empty, ↓reduceIte,
    show List.Ico 1 3 = [1, 2] from rfl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_smul, flagH_singleton_one, mem_singleton, OfNat.ofNat_ne_one, zsmul_eq_mul,
    Int.cast_sub, Int.cast_natCast, Int.cast_one, flagH_singleton_two, OfNat.one_ne_ofNat,
    flagH_pair_one_two hm, mem_insert, or_false, or_true, Algebra.smul_def, map_sub, map_natCast,
    map_ofNat, map_add, map_pow, cdSubst_ι_zero, map_mul, cdSubst_ι_one]
  noncomm_ring

/-- **The cd-index of a polygon.** For `m ≥ 2`, the cd-index of the face poset of an `m`-gon is
`c² + (m - 2) d`. -/
theorem cdIndex_eq {m : ℕ} [NeZero m] (hm : 2 ≤ m) (R : Type*) [CommRing R] :
    cdIndex (PolygonFace m) R = ι R 0 ^ 2 + ((m : R) - 2) • ι R 1 :=
  cdIndex_eq_of_cdSubst_eq (abIndex_eq hm R).symm

end TauCeti.PolygonFace
