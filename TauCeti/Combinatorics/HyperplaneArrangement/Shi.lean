/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Braid
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Shi arrangement

The Shi arrangement `TauCeti.Arrangement.shiArrangement K n` in `Kⁿ` consists of the hyperplanes
`x i - x j = 0` and `x i - x j = 1` for `i < j`. The first ones form the braid arrangement
`TauCeti.Arrangement.braidArrangement K n`, and the second ones are parallel to them.

Over every nontrivial ring these `n (n - 1)` hyperplanes are pairwise distinct. The normal vectors
are those of the braid arrangement. They span the space of the vectors with coordinate sum zero,
which has dimension `n - 1` over a field, and over every ring with the strong rank condition.

A point lies on no hyperplane when `x i ≠ x j` and `x i ≠ x j + 1` for all `i < j`. Over `ℤ/p`,
`p ≥ 2`, this is a condition on `n` points placed on a circle of `p` points: they are distinct, and
if the point of `i` directly follows that of `j`, then `j < i`.

## Main definitions

* `TauCeti.Arrangement.shiArrangement`: the Shi arrangement.

## Main results

* `TauCeti.Arrangement.mem_complement_shiArrangement_iff`: the points on no hyperplane.
* `TauCeti.Arrangement.hyperplane_shiArrangement_injective`,
  `TauCeti.Arrangement.ncard_range_hyperplane_shiArrangement`: the hyperplanes are pairwise
  distinct, and there are `n (n - 1)` of them.
* `TauCeti.Arrangement.finrank_span_normal_shiArrangement`: the normals span a space of dimension
  `n - 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.11.12.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015, §6.4, item 7.
* C. Defant, *EnumerativeCombinatorics*, https://github.com/AxiomMath/EnumerativeCombinatorics,
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0), file
  `EnumerativeCombinatorics/HyperplaneArrangement/Shi.lean`. The statements on the equations of the
  hyperplanes, their distinctness and number, the rank and the complement are adapted from
  `mem_shi_hyperplaneOver_iff`, `shi_hyperplaneOver_injective`, `card_hyperplanes_shi`, `rank_shi`
  and `shi_complement_eq` there, and the proof of distinctness from that of
  `shi_hyperplaneOver_injective`.
-/

public section

open Finset Module Submodule

namespace TauCeti.Arrangement

/-- The Shi arrangement in `Fin n → K`: the hyperplanes `x i - x j = 0` and `x i - x j = 1` for
`i < j`, with normal vectors `e_i - e_j`. The index `((i, j), c)` gives the hyperplane
`x i - x j = c`. -/
def shiArrangement (K : Type*) [Ring K] [Nontrivial K] (n : ℕ) :
    Arrangement K ({p : Fin n × Fin n // p.fst < p.snd} × Fin 2) (Fin n) where
  normal p := completeGraphVector K (Fin n) p.fst
  offset p := (p.snd : ℕ)
  normal_ne_zero p := by simpa using (braidArrangement K n).normal_ne_zero p.fst

section Ring

variable {K : Type*} [Ring K] [Nontrivial K] {n : ℕ}

@[simp]
theorem shiArrangement_normal (p : {p : Fin n × Fin n // p.fst < p.snd} × Fin 2) :
    (shiArrangement K n).normal p = completeGraphVector K (Fin n) p.fst :=
  (rfl)

@[simp]
theorem shiArrangement_offset (p : {p : Fin n × Fin n // p.fst < p.snd} × Fin 2) :
    (shiArrangement K n).offset p = (p.snd : ℕ) :=
  (rfl)

/-- The hyperplane indexed by `i < j` and `c` is `x i - x j = c`. -/
@[simp high]
theorem mem_hyperplane_shiArrangement_iff {p : {p : Fin n × Fin n // p.fst < p.snd} × Fin 2}
    {x : Fin n → K} :
    x ∈ (shiArrangement K n).hyperplane p ↔
      x p.fst.val.fst - x p.fst.val.snd = (p.snd : ℕ) := by
  simp [completeGraphVector_def, sub_dotProduct]

/-- The hyperplanes of the Shi arrangement with right-hand side `0` are those of the braid
arrangement. -/
@[simp]
theorem hyperplane_shiArrangement_zero (p : {p : Fin n × Fin n // p.fst < p.snd}) :
    (shiArrangement K n).hyperplane (p, 0) = (braidArrangement K n).hyperplane p := by
  ext x
  simp [-mem_hyperplane, sub_eq_zero]

/-- The flat of a set of indices consists of the tuples that satisfy the equation `x i - x j = c`
of each of them. -/
@[simp high]
theorem mem_flat_shiArrangement_iff
    {B : Finset ({p : Fin n × Fin n // p.fst < p.snd} × Fin 2)} {x : Fin n → K} :
    x ∈ (shiArrangement K n).flat B ↔
      ∀ p ∈ B, x p.fst.val.fst - x p.fst.val.snd = (p.snd : ℕ) := by
  simp [completeGraphVector_def, sub_dotProduct]

/-- The points on no hyperplane of the Shi arrangement are the tuples `x` with `x i ≠ x j` and
`x i ≠ x j + 1` for all `i < j`. -/
@[simp high]
theorem mem_complement_shiArrangement_iff {x : Fin n → K} :
    x ∈ (shiArrangement K n).complement ↔ ∀ ⦃i j⦄, i < j → x i ≠ x j ∧ x i ≠ x j + 1 := by
  simp [completeGraphVector_def, sub_dotProduct, sub_eq_iff_eq_add']

/-- The points on no hyperplane of the Shi arrangement have distinct coordinates, so they lie on no
hyperplane of the braid arrangement. -/
theorem complement_shiArrangement_subset_complement_braidArrangement :
    (shiArrangement K n).complement ⊆ (braidArrangement K n).complement := fun _ hx ↦
  mem_complement_braidArrangement_iff.2 <| Function.Injective.of_lt_imp_ne fun _ _ hij ↦
    (mem_complement_shiArrangement_iff.1 hx hij).1

/-- **The hyperplanes of the Shi arrangement are pairwise distinct**, over every nontrivial
ring. -/
theorem hyperplane_shiArrangement_injective :
    Function.Injective (shiArrangement K n).hyperplane := by
  rintro ⟨⟨⟨i, j⟩, hij : i < j⟩, c⟩ ⟨⟨⟨k, l⟩, hkl : k < l⟩, d⟩ h
  have key (x : Fin n → K) : x i - x j = (c : ℕ) ↔ x k - x l = (d : ℕ) := by
    simpa only [mem_hyperplane_shiArrangement_iff] using Set.ext_iff.1 h x
  have h₀ := (key (Pi.single i (c : ℕ))).1 (by simp [hij.ne'])
  -- Equal hyperplanes have the same direction: a vector with `v i = v j` has `v k = v l`.
  have hdir (v : Fin n → K) (hv : v i = v j) : v k = v l := by
    have hv' := (key (Pi.single i (c : ℕ) + v)).1 (by simp [hij.ne', hv])
    rwa [Pi.add_apply, Pi.add_apply, add_sub_add_comm, h₀, add_eq_left, sub_eq_zero] at hv'
  have hk : k = i ∨ k = j := by
    by_contra! hk
    simpa [hk.1.symm, hk.2.symm, hkl.ne'] using hdir (Pi.single k 1)
  have hl : l = i ∨ l = j := by
    by_contra! hl
    simpa [hl.1.symm, hl.2.symm, hkl.ne] using hdir (Pi.single l 1)
  obtain ⟨rfl, rfl⟩ : k = i ∧ l = j := by grind
  have hcd : ((c : ℕ) : K) = (d : ℕ) := by simpa [hij.ne'] using h₀
  fin_cases c <;> fin_cases d <;> simp_all

variable (K n) in
/-- **The Shi arrangement has `n (n - 1)` hyperplanes.** -/
@[simp]
theorem ncard_range_hyperplane_shiArrangement :
    (Set.range (shiArrangement K n).hyperplane).ncard = n * (n - 1) := by
  rw [Set.ncard_range_of_injective hyperplane_shiArrangement_injective, Nat.card_prod,
    Fintype.natCard_subtype_lt, Nat.card_fin, Fintype.card_fin, mul_comm, Nat.two_mul_choose_two]

variable (K n) in
/-- The Shi arrangement and the braid arrangement have the same normals `e_i - e_j`, `i < j`. -/
theorem range_normal_shiArrangement :
    Set.range (shiArrangement K n).normal = Set.range (completeGraphVector K (Fin n)) := by
  ext v
  simp

end Ring

/-- **The rank of the Shi arrangement**: its normals span a space of dimension `n - 1`. For `n = 0`
there are no normals and the dimension is `0`. -/
@[simp]
theorem finrank_span_normal_shiArrangement (K : Type*) [Ring K] [StrongRankCondition K] (n : ℕ) :
    finrank K (span K (Set.range (shiArrangement K n).normal)) = n - 1 := by
  rw [range_normal_shiArrangement, span_range_completeGraphVector,
    finrank_singleParityCheckCode, Fintype.card_fin]

end TauCeti.Arrangement
