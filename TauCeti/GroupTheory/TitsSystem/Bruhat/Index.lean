/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.TitsSystem.WeylDistance
public import TauCeti.GroupTheory.TitsSystem.Coxeter
import Mathlib.Algebra.Group.Pointwise.Set.Card
import TauCeti.GroupTheory.DoubleCoset.Index
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic

/-!
# The number of cosets in a Bruhat cell

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W`, simple reflections `S` and length
function `ℓ`. The Bruhat cell `B w B` of `w ∈ W` is a union of left cosets of `B`, and this file
studies their number `q_w = [B w B : B]`. It is the index of `B ∩ g B g⁻¹` in `B` for every `g` in
the cell, and the number of points of `G ⧸ B` at Weyl distance `w` from any given point.

If `ℓ (u v) = ℓ u + ℓ v`, then `q_(u v) = q_u q_v`, because the product of the two cells is exact
(`DoubleCoset.IsExactMul.relIndex_toConjAct_mul_smul`). So `q_w` is the product of the numbers `q_s`
along every reduced expression of `w`. In particular `q_(w⁻¹) = q_w`, and `q_w = q ^ ℓ w` if all the
`q_s` are equal to `q`. No finiteness is assumed; an infinite number of cosets is counted as `0`.

## Main definitions

* `TauCeti.TitsSystem.cellIndex`: the number `q_w` of left cosets of `B` in the cell of `w`.

## Main results

* `TauCeti.TitsSystem.cellIndex_eq_relIndex`: `q_w` as the index of `B ∩ g B g⁻¹` in `B`.
* `TauCeti.TitsSystem.natCard_weylDist_eq`: `q_w` counts the points at Weyl distance `w`.
* `TauCeti.TitsSystem.cellIndex_mul`: `q_(u v) = q_u q_v` when lengths add.
* `TauCeti.TitsSystem.cellIndex_wordProd`: `q_w` along a reduced expression of `w`.
* `TauCeti.TitsSystem.cellIndex_inv`: `q_(w⁻¹) = q_w`.
* `TauCeti.TitsSystem.cellIndex_eq_pow`: `q_w = q ^ ℓ w` if all the `q_s` are equal to `q`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2, Exercises 22--24.
-/

public section

open DoubleCoset
open scoped Pointwise

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

/-- The number `q_w = [B w B : B]` of left cosets of `B` in the Bruhat cell of `w`, or `0` if there
are infinitely many. -/
noncomputable def cellIndex (w : T.WeylGroup) : ℕ :=
  Nat.card (QuotientGroup.mk '' T.bruhatCell w : Set (G ⧸ T.subgroupB))

/-- The number `q_w` is the cardinality of the image of the Bruhat cell of `w` in `G ⧸ B`. -/
theorem cellIndex_def (w : T.WeylGroup) :
    T.cellIndex w = Nat.card (QuotientGroup.mk '' T.bruhatCell w : Set (G ⧸ T.subgroupB)) :=
  (rfl)

/-- The number of left cosets in the Bruhat cell of `g` is the index of `B ∩ g B g⁻¹` in `B`. -/
theorem cellIndex_eq_relIndex {w : T.WeylGroup} {g : G} (hg : g ∈ T.bruhatCell w) :
    T.cellIndex w = (ConjAct.toConjAct g • T.subgroupB).relIndex T.subgroupB := by
  have h := Subgroup.isCosetSystem_out_mul T.subgroupB T.subgroupB g
  rw [cellIndex_def, T.bruhatCell_eq_doubleCoset hg, ← h.natCard_eq, h.natCard_eq_relIndex]

/-- The cell of the identity is the single coset `B`. -/
@[simp]
theorem cellIndex_one : T.cellIndex 1 = 1 := by
  rw [T.cellIndex_eq_relIndex (g := 1) (by simp [one_mem]), map_one, one_smul,
    Subgroup.relIndex_self]

/-- The number of points of `G ⧸ B` at Weyl distance `w` from any given point is `q_w`. -/
theorem natCard_weylDist_eq (p : G ⧸ T.subgroupB) (w : T.WeylGroup) :
    Nat.card {q // T.weylDist p q = w} = T.cellIndex w := by
  induction p using QuotientGroup.induction_on with | _ g
  rw [cellIndex_def, Nat.card_coe_set_eq, ← Set.ncard_smul_set g, ← T.setOf_weylDist_mk_eq,
    Set.ncard_ofPred]

variable {T} in
/-- **The numbers of cosets multiply where lengths add**: if `ℓ (u v) = ℓ u + ℓ v`, then
`q_(u v) = q_u q_v`. -/
theorem cellIndex_mul {u v : T.WeylGroup} (h : ℓ (u * v) = ℓ u + ℓ v) :
    T.cellIndex (u * v) = T.cellIndex u * T.cellIndex v := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective v
  rw [← QuotientGroup.mk_mul, T.cellIndex_eq_relIndex (T.coe_mem_bruhatCell_mk (n * m)),
    T.cellIndex_eq_relIndex (T.coe_mem_bruhatCell_mk n),
    T.cellIndex_eq_relIndex (T.coe_mem_bruhatCell_mk m), Subgroup.coe_mul]
  exact (T.isExactMul_of_wordLength_mul h).relIndex_toConjAct_mul_smul

/-- The number of cosets in the cell of `w` is the product of the `q_s` along every reduced
expression of `w`. -/
theorem cellIndex_wordProd {ω : List T.simple} (hω : T.coxeterSystem.IsReduced ω) :
    T.cellIndex (T.coxeterSystem.wordProd ω) =
      (ω.map fun s : T.simple ↦ T.cellIndex s).prod := by
  simpa only [coxeterSystem_simple] using hω.map_wordProd_eq_prod_map T.cellIndex_one
    fun s _ h ↦ cellIndex_mul (by
      rw [← coxeterSystem_length, h, coxeterSystem_length, coxeterSystem_simple,
        T.wordLength_simple s.property, add_comm])

/-- The cells of `w` and `w⁻¹` contain equally many left cosets of `B`. -/
@[simp]
theorem cellIndex_inv (w : T.WeylGroup) : T.cellIndex w⁻¹ = T.cellIndex w := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  rw [← CoxeterSystem.wordProd_reverse, T.cellIndex_wordProd hω.reverse, T.cellIndex_wordProd hω,
    List.map_reverse, (List.reverse_perm _).prod_eq]

/-- **The Iwahori–Matsumoto index formula.** If `q_s = q` for every simple reflection `s`, then
`q_w = q ^ ℓ w` for every `w`. This includes the case `q = 0`, in which the cells of the simple
reflections contain infinitely many cosets. -/
theorem cellIndex_eq_pow {q : ℕ} (hq : ∀ s ∈ T.simple, T.cellIndex s = q) (w : T.WeylGroup) :
    T.cellIndex w = q ^ ℓ w := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  rw [T.cellIndex_wordProd hω, ← coxeterSystem_length, hω.eq,
    List.map_congr_left (g := fun _ ↦ q) fun (s : T.simple) _ ↦ hq s s.property, List.map_const',
    List.prod_replicate]

end TauCeti.TitsSystem
