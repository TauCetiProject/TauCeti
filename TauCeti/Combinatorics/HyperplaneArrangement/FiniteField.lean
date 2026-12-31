/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finiteness
public import TauCeti.Combinatorics.HyperplaneArrangement.Whitney

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Arrangements over a finite field

Let `K` be a finite field with `q` elements and `A` a hyperplane arrangement in `d → K`. A nonempty
flat of `A` is a coset of its direction, so it has `q ^ dim` points. Inclusion–exclusion over the
hyperplanes therefore counts the points of the complement by the same alternating sum as Whitney's
formula, and that count is the value `χ_A(q)`. Equivalently, `χ_A(q)` is `q ^ |d|` minus the number
of points that lie on at least one hyperplane.

## Main results

* `TauCeti.Arrangement.card_flat_of_nonempty`: a nonempty flat has `q ^ dim` points.
* `TauCeti.Arrangement.card_complement_eq_sum`: inclusion–exclusion for the complement.
* `TauCeti.Arrangement.card_complement_eq_eval_charPoly`: the number of points on no hyperplane
  is `χ_A(q)`.
* `TauCeti.Arrangement.card_complement_eq_card_pow_sub_ncard_compl` and
  `TauCeti.Arrangement.eval_charPoly_eq_card_pow_sub_ncard_compl`: the number of points on no
  hyperplane, and hence `χ_A(q)`, is `q ^ |d|` minus the number of points on some hyperplane.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Theorem 3.11.10.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  enumerative combinatorics*, CRC Press, 2015, Theorem 6.2.1 (3).
-/

public section

open Finset Polynomial

namespace TauCeti.Arrangement

section Semiring

variable {K ι d : Type*} [Semiring K] [Fintype d] (A : Arrangement K ι d)

open Classical in
/-- The points of the complement, as a finite intersection of the complements of the
hyperplanes. -/
private theorem toFinset_complement [Fintype K] [Fintype ι] :
    A.complement.toFinset = (univ : Finset ι).inf fun i ↦ (A.hyperplane i).toFinsetᶜ := by
  ext x
  simp [mem_complement, mem_hyperplane, mem_inf]

open Classical in
/-- The intersection of the hyperplanes indexed by `B`, as a finset, is the flat of `B`. -/
private theorem inf_toFinset_hyperplane [Fintype K] (B : Finset ι) :
    B.inf (fun i ↦ (A.hyperplane i).toFinset) = (A.flat B).toFinset := by
  ext x
  simp [mem_flat, mem_hyperplane, mem_inf]

variable [Finite K]

/-- **Inclusion–exclusion for the complement.** Over a finite semiring `K`, for an arrangement
`A` with finitely many hyperplanes, indexed by `ι`, the number of points on no hyperplane is the
alternating sum over all sets `B` of indices of the numbers of points of the flat `A.flat B`, the
intersection of the hyperplanes indexed by `B`. -/
theorem card_complement_eq_sum [Fintype ι] :
    (Nat.card A.complement : ℤ) =
      ∑ B ∈ (univ : Finset (Finset ι)), (-1 : ℤ) ^ #B * Nat.card (A.flat B) := by
  classical
  have := Fintype.ofFinite K
  have hcard (s : Set (d → K)) : (Nat.card s : ℤ) = #s.toFinset := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [hcard A.complement, toFinset_complement, inclusion_exclusion_card_inf_compl, powerset_univ]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [inf_toFinset_hyperplane, ← hcard]

/-- Over a finite semiring `K`, the number of points of `d → K` on no hyperplane of `A` is
`|K| ^ |d|`, the number of all points, minus the number of points of `A.complementᶜ` on at least
one hyperplane. -/
theorem card_complement_eq_card_pow_sub_ncard_compl :
    Nat.card A.complement =
      Nat.card K ^ Fintype.card d - A.complementᶜ.ncard := by
  have h := Set.ncard_compl A.complementᶜ
  rwa [compl_compl, Nat.card_fun, Nat.card_eq_fintype_card (α := d),
    ← Nat.card_coe_set_eq] at h

end Semiring

section Field

variable {K ι d : Type*} [Field K] [Fintype d] (A : Arrangement K ι d)

/-- **A nonempty flat.** Over a field `K`, if the flat `A.flat B`, the intersection of the
hyperplanes of `A` indexed by the finite set `B`, is nonempty, then its number of points is
`Nat.card K` raised to the dimension of its direction `vectorSpan K (A.flat B)`. For a finite field
with `q` elements this is `q` to that dimension. The equality also holds for an infinite field,
where `Nat.card` takes the value `0` on infinite types. -/
theorem card_flat_of_nonempty {B : Finset ι} (hB : (A.flat B).Nonempty) :
    Nat.card (A.flat B) = Nat.card K ^ Module.finrank K (vectorSpan K (A.flat B)) := by
  obtain ⟨x₀, hx₀⟩ := hB
  let S : AffineSubspace K (d → K) := AffineSubspace.mk' x₀ (vectorSpan K (A.flat B))
  have hflat : A.flat B = (S : Set (d → K)) := by
    ext x
    simp only [S, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      mem_vectorSpan_flat_iff A hx₀, mem_flat, dotProduct_sub]
    refine forall₂_congr fun i hi ↦ ?_
    rw [mem_flat.1 hx₀ i hi, sub_eq_zero]
  let p : S := ⟨x₀, AffineSubspace.self_mem_mk' _ _⟩
  calc
    Nat.card (A.flat B) = Nat.card S := Nat.card_congr (Set.equivOfEq hflat)
    _ = Nat.card S.direction := Nat.card_congr (Equiv.vaddConst p).symm
    _ = Nat.card (vectorSpan K (A.flat B)) := by rw [AffineSubspace.direction_mk']
    _ = _ := Module.natCard_eq_pow_finrank

variable [Finite K] [Finite ι]

/-- **The finite field method, point count.** If `K` is a finite field with `q` elements and `A`
is an arrangement in `d → K` with finitely many hyperplanes, the number of points of `d → K` that
lie on no hyperplane of `A` is the value at `q` of the characteristic polynomial `χ_A`. -/
theorem card_complement_eq_eval_charPoly :
    (Nat.card A.complement : ℤ) = A.charPoly.eval (Nat.card K : ℤ) := by
  classical
  have := Fintype.ofFinite ι
  rw [card_complement_eq_sum, charPoly_eq_sum, eval_finsetSum]
  have hterm (B : Finset ι) :
      ((-1) ^ #B * X ^ Module.finrank K (vectorSpan K (A.flat B))).eval (Nat.card K : ℤ) =
        (-1) ^ #B * (Nat.card K : ℤ) ^ Module.finrank K (vectorSpan K (A.flat B)) := by
    simp [eval_mul, eval_pow]
  simp_rw [hterm]
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) fun B ↦ (A.flat B).Nonempty]
  refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun B hB ↦ ?_) ?_) (add_zero _)
  · rw [card_flat_of_nonempty A (mem_filter.1 hB).2, Nat.cast_pow]
  · refine sum_eq_zero fun B hB ↦ ?_
    have hnot : ¬(A.flat B).Nonempty := (mem_filter.1 hB).2
    rw [Set.not_nonempty_iff_eq_empty.1 hnot, Nat.card_coe_set_eq, Set.ncard_empty,
      Nat.cast_zero, mul_zero]

/-- If `K` is a finite field with `q` elements and `A` is an arrangement in `d → K` with finitely
many hyperplanes, then `χ_A(q)` equals `q ^ |d|`, the number of all points of `d → K`, minus the
number of points that lie on at least one hyperplane of `A`. -/
theorem eval_charPoly_eq_card_pow_sub_ncard_compl :
    A.charPoly.eval (Nat.card K : ℤ) =
      (Nat.card K : ℤ) ^ Fintype.card d - A.complementᶜ.ncard := by
  rw [← card_complement_eq_eval_charPoly, card_complement_eq_card_pow_sub_ncard_compl]
  have hle : A.complementᶜ.ncard ≤ Nat.card K ^ Fintype.card d := by
    rw [← Nat.card_eq_fintype_card (α := d), ← Nat.card_fun, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  rw [Nat.cast_sub hle, Nat.cast_pow]

end Field

end TauCeti.Arrangement
