/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.FreeIntegers
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.OfRowLens
import Mathlib.Tactic.Ring

/-!
# Free Young diagrams

A Young diagram `μ` with at most `N` rows is *free up to `B`* if its beta-numbers
`μ.rowLen j + (N - 1 - j)`, `j < N`, have no small relations: a sum of at most `B` of them, taken
with multiplicity, together with the number of its terms, determines the multiplicities
(`TauCeti.HasNoSmallRelations`). For `B ≥ 2` this excludes the empty diagram as soon as `N ≥ 3`.
As a highest weight of `GL_N`, such a diagram is in general position.

Row lengths are *rapidly decreasing* for `B` if their beta-numbers decrease by a factor of more
than `B` at each step. A diagram with such row lengths is free up to `B`, so free diagrams exist for
all `B` and `N`. Unlike freeness, rapid decrease is preserved when the first row gets longer.

## Main definitions

* `YoungDiagram.IsFree`: `μ.IsFree B N` says that `μ` has at most `N` rows and that its
  beta-numbers relative to `N` have no small relations up to `B`.
* `TauCeti.IsRapidlyDecreasingRowLens`: `IsRapidlyDecreasingRowLens B d` says that the row lengths
  `d : Fin N → ℕ` are weakly decreasing and that their beta-numbers decrease by a factor of more
  than `B` at each step.

## Main results

* `TauCeti.IsRapidlyDecreasingRowLens.isFree_ofRowLensFin`: a diagram with rapidly decreasing row
  lengths is free.
* `TauCeti.IsRapidlyDecreasingRowLens.add_single_zero`: rapidly decreasing row lengths stay so when
  the first one is raised by one.
* `TauCeti.exists_isRapidlyDecreasingRowLens`: rapidly decreasing row lengths exist.
* `YoungDiagram.exists_isFree`: for all `B` and `N` there is a free diagram.

## References

The rapidly decreasing row lengths are those of `New.mem_uniformClosure_weylRep_coeff` in
`src/Lib/GaloisRep/WeightCongruence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open TauCeti

namespace YoungDiagram

variable {μ : YoungDiagram} {B N : ℕ}

/-- A Young diagram is **free** up to `B`, relative to `N`, if it has at most `N` rows and its
beta-numbers `μ.rowLen j + (N - 1 - j)`, `j < N`, have no small relations up to `B`. -/
@[mk_iff isFree_iff]
structure IsFree (B N : ℕ) (μ : YoungDiagram) : Prop where
  /-- A free diagram has at most `N` rows. -/
  colLen_zero_le : μ.colLen 0 ≤ N
  /-- The beta-numbers of a free diagram have no small relations up to `B`. -/
  hasNoSmallRelations : HasNoSmallRelations B fun j : Fin N ↦ (μ.betaNumber N j : ℤ)

/-- Freeness passes to smaller bounds. -/
theorem IsFree.mono {B' : ℕ} (hμ : μ.IsFree B N) (h : B' ≤ B) : μ.IsFree B' N :=
  ⟨hμ.colLen_zero_le, hμ.hasNoSmallRelations.mono h⟩

/-- Relative to `0`, only the empty diagram is free, up to every bound. -/
@[simp]
theorem isFree_zero_right : μ.IsFree B 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_)
    have hc' : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le c.2) hc
    exact absurd (YoungDiagram.mem_iff_lt_colLen.1 hc') (by simp [Nat.le_zero.1 h.colLen_zero_le])
  · rintro rfl
    exact ⟨by simp, hasNoSmallRelations_iff.2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

end YoungDiagram

namespace TauCeti

variable {B N : ℕ}

/-- Row lengths `d : Fin N → ℕ` are **rapidly decreasing** for `B` if they are weakly decreasing and
their beta-numbers `d j + (N - 1 - j)` decrease by a factor of more than `B` at each step. -/
@[mk_iff isRapidlyDecreasingRowLens_iff]
structure IsRapidlyDecreasingRowLens (B : ℕ) (d : Fin N → ℕ) : Prop where
  /-- Rapidly decreasing row lengths are weakly decreasing. -/
  antitone : Antitone d
  /-- Each beta-number is more than `B` times every later one. -/
  mul_lt (i j : Fin N) (hij : i < j) : B * (d j + (N - 1 - j)) < d i + (N - 1 - i)

namespace IsRapidlyDecreasingRowLens

variable {d : Fin N → ℕ}

/-- Rapid decrease passes to smaller bounds. -/
theorem mono {B' : ℕ} (hd : IsRapidlyDecreasingRowLens B d) (h : B' ≤ B) :
    IsRapidlyDecreasingRowLens B' d :=
  ⟨hd.antitone, fun i j hij ↦ (Nat.mul_le_mul_right _ h).trans_lt (hd.mul_lt i j hij)⟩

/-- Raising the first row length by one keeps the row lengths rapidly decreasing. -/
theorem add_single_zero [NeZero N] (hd : IsRapidlyDecreasingRowLens B d) :
    IsRapidlyDecreasingRowLens B (d + Pi.single 0 1) := by
  have hle (i : Fin N) : d i ≤ (d + Pi.single 0 1 : Fin N → ℕ) i := Nat.le_add_right _ _
  have heq {i j : Fin N} (hij : i < j) : (d + Pi.single 0 1 : Fin N → ℕ) j = d j := by
    simp [((Fin.zero_le i).trans_lt hij).ne']
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (heq hij).trans_le ((hd.antitone hij.le).trans (hle i))
  · rw [heq hij]
    exact (hd.mul_lt i j hij).trans_le (Nat.add_le_add_right (hle i) _)

/-- **Diagrams with rapidly decreasing row lengths are free.** If the row lengths `d` are rapidly
decreasing for `B`, then the diagram with row lengths `d` is free up to `B`. -/
theorem isFree_ofRowLensFin (hd : IsRapidlyDecreasingRowLens B d) :
    (YoungDiagram.ofRowLensFin d hd.antitone).IsFree B N := by
  refine ⟨YoungDiagram.colLen_zero_ofRowLensFin_le d hd.antitone,
    hasNoSmallRelations_of_rapid_decrease (fun _ ↦ Int.natCast_nonneg _) fun i j hij ↦ ?_⟩
  simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin]
  exact_mod_cast hd.mul_lt i j hij

/-- Rapidly decreasing row lengths are the row lengths of a free diagram. -/
theorem exists_isFree_rowLen_eq (hd : IsRapidlyDecreasingRowLens B d) :
    ∃ μ : YoungDiagram, μ.IsFree B N ∧ ∀ i : Fin N, μ.rowLen i = d i :=
  ⟨YoungDiagram.ofRowLensFin d hd.antitone, hd.isFree_ofRowLensFin,
    YoungDiagram.rowLen_ofRowLensFin d hd.antitone⟩

end IsRapidlyDecreasingRowLens

/-- **Rapidly decreasing row lengths exist** for all `B` and `N`, for example the powers
`(B * (N + 1) + 1) ^ (N - i)`. -/
theorem exists_isRapidlyDecreasingRowLens (B N : ℕ) :
    ∃ d : Fin N → ℕ, IsRapidlyDecreasingRowLens B d := by
  let c := B * (N + 1) + 1
  have hc : 1 ≤ c := Nat.le_add_left _ _
  refine ⟨fun i ↦ c ^ (N - (i : ℕ)), fun i j hij ↦ Nat.pow_le_pow_right hc (by grind),
    fun i j hij ↦ ?_⟩
  have hpow : 1 ≤ c ^ (N - (j : ℕ)) := Nat.one_le_pow _ _ hc
  calc B * (c ^ (N - (j : ℕ)) + (N - 1 - j))
      ≤ B * (c ^ (N - (j : ℕ)) + N * c ^ (N - (j : ℕ))) := by
        gcongr
        exact (by grind : N - 1 - (j : ℕ) ≤ N).trans (Nat.le_mul_of_pos_right N hpow)
    _ = B * (N + 1) * c ^ (N - (j : ℕ)) := by ring
    _ < c * c ^ (N - (j : ℕ)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpow
    _ = c ^ (N - (j : ℕ) + 1) := (pow_succ' _ _).symm
    _ ≤ c ^ (N - (i : ℕ)) := Nat.pow_le_pow_right hc (by grind)
    _ ≤ c ^ (N - (i : ℕ)) + (N - 1 - i) := Nat.le_add_right _ _

end TauCeti

/-- **Free diagrams exist** for all `B` and `N`. -/
theorem YoungDiagram.exists_isFree (B N : ℕ) : ∃ μ : YoungDiagram, μ.IsFree B N :=
  let ⟨_, hd⟩ := exists_isRapidlyDecreasingRowLens B N
  ⟨_, hd.isFree_ofRowLensFin⟩
