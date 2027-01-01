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
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic

/-!
# The number of cosets in a Bruhat cell

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W`, simple reflections `S` and length
function `ℓ`. The Bruhat cell `B w B` of `w ∈ W` is a union of left cosets of `B`, and this file
studies their number `q_w = [B w B : B]`. It is the index of `B ∩ g B g⁻¹` in `B` for every `g` in
the cell, and the number of points of `G ⧸ B` at Weyl distance `w` from any given point.

If `ℓ (u v) = ℓ u + ℓ v`, then `q_(u v) = q_u q_v`: a point at distance `u v` from `p` has exactly
one predecessor at distance `u` from `p`. So `q_w` is the product of the numbers `q_s` along every
reduced expression of `w`, and it is `q ^ ℓ w` if all the `q_s` are equal to `q`. No finiteness is
assumed; an infinite number of cosets is counted as `0`.

## Main definitions

* `TauCeti.TitsSystem.cellIndex`: the number `q_w` of left cosets of `B` in the cell of `w`.

## Main results

* `TauCeti.TitsSystem.cellIndex_eq_relIndex`: `q_w` as the index of `B ∩ g B g⁻¹` in `B`.
* `TauCeti.TitsSystem.natCard_weylDist_eq`: `q_w` counts the points at Weyl distance `w`.
* `TauCeti.TitsSystem.cellIndex_mul`: `q_(u v) = q_u q_v` when lengths add.
* `TauCeti.TitsSystem.cellIndex_wordProd`: `q_w` along a reduced expression of `w`.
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
  let p : G ⧸ T.subgroupB := (1 : G)
  -- A point at distance `u v` from `p` has a unique predecessor at distance `u` from `p`.
  let f : (Σ r : {r // T.weylDist p r = u}, {q // T.weylDist r.val q = v}) →
      {q // T.weylDist p q = u * v} :=
    fun x ↦ ⟨x.2, T.weylDist_eq_mul_of_wordLength_mul h x.1.property x.2.property⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · rintro ⟨⟨r, hr⟩, q, hq⟩ ⟨⟨r', hr'⟩, q', hq'⟩ hqq'
      obtain rfl : q = q' := congrArg Subtype.val hqq'
      obtain rfl := (T.existsUnique_weylDist_eq_of_wordLength_mul h
        (T.weylDist_eq_mul_of_wordLength_mul h hr hq)).unique ⟨hr, hq⟩ ⟨hr', hq'⟩
      rfl
    · obtain ⟨r, ⟨hr, hrq⟩, -⟩ := T.existsUnique_weylDist_eq_of_wordLength_mul h hq
      exact ⟨⟨⟨r, hr⟩, q, hrq⟩, rfl⟩
  have e (r : G ⧸ T.subgroupB) :
      Nonempty ({q // T.weylDist r q = v} ≃ {q // T.weylDist p q = v}) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G p r
    exact ⟨((MulAction.toPerm g).subtypeEquiv fun q ↦ by simp).symm⟩
  let e' : (Σ r : {r // T.weylDist p r = u}, {q // T.weylDist r.val q = v}) ≃
      {r // T.weylDist p r = u} × {q // T.weylDist p q = v} :=
    (Equiv.sigmaCongrRight fun r : {r // T.weylDist p r = u} ↦ (e r.val).some).trans
      (Equiv.sigmaEquivProd _ _)
  rw [← T.natCard_weylDist_eq p (u * v), ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr e', Nat.card_prod, natCard_weylDist_eq, natCard_weylDist_eq]

/-- The number of cosets in the cell of `w` is the product of the `q_s` along every reduced
expression of `w`. -/
theorem cellIndex_wordProd {ω : List T.simple} (hω : T.coxeterSystem.IsReduced ω) :
    T.cellIndex (T.coxeterSystem.wordProd ω) =
      (ω.map fun s : T.simple ↦ T.cellIndex s).prod := by
  simpa only [coxeterSystem_simple] using hω.map_wordProd_eq_prod_map T.cellIndex_one
    fun _ _ h ↦ cellIndex_mul (by simpa only [coxeterSystem_length] using h)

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
