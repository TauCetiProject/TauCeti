/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Step

/-!
# Relative CW approximation above a prescribed dimension

Hatcher's model of an `n`-connected CW pair uses only relative cells of dimension greater
than `n`. We construct the finite stages for a map `f : Z ⟶ X`, a point `z` of `Z` and `n ≥ 1`.
Each `TopCat.Hom.delayedCWStage` records a space, a base point and a map to `X`. Stage zero
is `Z` itself. The inclusion
`TopCat.Hom.delayedCWStageIncl` from stage `m` to stage `m + 1` attaches `(n + m + 1)`-cells
by `TauCeti.cwApproximationStep`. It preserves the base point and commutes with the maps to `X`.

All comparisons are at the chosen point and its images. The map of stage `m` is surjective
in degree `n + m` whenever `m > 0`. At stage zero this requires surjectivity of `f` on `πₙ`
(`TopCat.Hom.surjective_homotopyGroupMap_delayedCWStage`).

For Hausdorff `Z`, `TopCat.Hom.bijective_homotopyGroupMap_delayedCWStage_of_lt` gives
bijectivity in each degree `i < n + m`. Below `n` it assumes bijectivity of `f` in degree
`i` alone, including when `i = 0`. At `n` it assumes surjectivity of `f` on `πₙ`.
Above `n` it requires no initial comparison.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Propositions 4.13 (CW approximation) and 4.15 (the model of an `n`-connected pair).
-/

public section

noncomputable section

universe u

open CategoryTheory Topology TauCeti

namespace TopCat.Hom

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z) (n : ℕ) [NeZero n]

-- Write the step index as `m + n` so that at `n = 1` it reduces to `m + 1` in the relative
-- tower. Exposing the recursion lets `cellAttachmentAttachCells` apply directly to its inclusions.
-- Implicit reducibility lets `simp` identify the domain of the stage-zero map with `Z`.
/-- The space, base point and map to `X` after `m` steps of CW approximation of `f` at `z`.
The first step attaches `(n + 1)`-cells. -/
@[expose, implicit_reducible] def delayedCWStage : ℕ → Σ Y : TopCat.{u}, Y × (Y ⟶ X)
  | 0 => ⟨Z, z, f⟩
  | m + 1 =>
    let s := delayedCWStage m
    ⟨cwApproximationStep s.2.2 s.2.1 (m + n), cwApproximationStepIncl _ _ _ s.2.1,
      cwApproximationStepMap _ _ _⟩

/-- Stage zero is the original pointed space over `X`. -/
@[simp]
lemma delayedCWStage_zero : delayedCWStage f z n 0 = ⟨Z, z, f⟩ :=
  (rfl)

/-- Stage zero retains both the chosen point and the original map. -/
@[simp]
lemma delayedCWStage_zero_snd : (delayedCWStage f z n 0).2 = (z, f) :=
  (rfl)

/-- The passage from stage `m` to stage `m + 1` attaches cells of dimension `n + m + 1`. -/
lemma delayedCWStage_succ (m : ℕ) :
    delayedCWStage f z n (m + 1) =
      ⟨cwApproximationStep (delayedCWStage f z n m).2.2 (delayedCWStage f z n m).2.1 (n + m),
        cwApproximationStepIncl _ _ _ (delayedCWStage f z n m).2.1,
        cwApproximationStepMap _ _ _⟩ := by
  rw [delayedCWStage]
  -- The step also depends on the proof that its index is nonzero.
  rw! [Nat.add_comm m n]
  rfl

/-- The inclusion of stage `m` into the next stage, reducibly the inclusion for an attachment
of `(m + n + 1)`-cells. -/
abbrev delayedCWStageIncl (m : ℕ) :
    (delayedCWStage f z n m).1 ⟶ (delayedCWStage f z n (m + 1)).1 :=
  cwApproximationStepIncl _ _ _

/-- The inclusion takes the base point of each stage to that of the next. -/
@[simp]
lemma delayedCWStageIncl_basepoint (m : ℕ) :
    delayedCWStageIncl f z n m (delayedCWStage f z n m).2.1 =
      (delayedCWStage f z n (m + 1)).2.1 :=
  (rfl)

/-- The first inclusion sends `z` to the base point of stage one. -/
@[simp]
lemma delayedCWStageIncl_zero_apply :
    delayedCWStageIncl f z n 0 z = (delayedCWStage f z n 1).2.1 := by
  simpa only [delayedCWStage_zero_snd] using delayedCWStageIncl_basepoint f z n 0

/-- The map to `X` at each successor stage extends the preceding map. -/
@[reassoc (attr := simp)]
lemma delayedCWStageIncl_comp (m : ℕ) :
    delayedCWStageIncl f z n m ≫ (delayedCWStage f z n (m + 1)).2.2 =
      (delayedCWStage f z n m).2.2 :=
  -- The successor map is definitionally the step map, with the same domain as the inclusion's
  -- codomain. Rewriting the successor alone would change this intermediate object.
  cwApproximationStepIncl_comp_cwApproximationStepMap _ _ _

/-- The successor map agrees with the previous map at every point of stage `m`. -/
@[simp]
lemma delayedCWStage_map_delayedCWStageIncl_apply (m : ℕ) (a : (delayedCWStage f z n m).1) :
    (delayedCWStage f z n (m + 1)).2.2 (delayedCWStageIncl f z n m a) =
      (delayedCWStage f z n m).2.2 a := by
  exact cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ a

/-- The base point of each stage maps to `f z`. -/
@[simp]
lemma delayedCWStage_map_basepoint (m : ℕ) :
    (delayedCWStage f z n m).2.2 (delayedCWStage f z n m).2.1 = f z := by
  induction m with
  | zero => rw [delayedCWStage_zero]
  | succ m ih => rw [delayedCWStage_succ, cwApproximationStepMap_cwApproximationStepIncl_apply, ih]

/-- If the initial space `Z` is Hausdorff, then so is every stage. -/
instance instT2SpaceDelayedCWStage [T2Space Z] (m : ℕ) :
    T2Space (delayedCWStage f z n m).1 := by
  induction m with
  | zero => rw [delayedCWStage_zero]; infer_instance
  | succ m ih => rw [delayedCWStage_succ]; exact instT2SpaceCellAttachment _

/-- The map of stage `m` is surjective in degree `n + m` at its base point.
Only stage zero requires surjectivity of `f` on `πₙ` at `z`. -/
theorem surjective_homotopyGroupMap_delayedCWStage (m : ℕ)
    (htop : m = 0 → Function.Surjective (HomotopyGroup.map (N := Fin n) (x := z) f.hom rfl)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (n + m))
      (x := (delayedCWStage f z n m).2.1) (delayedCWStage f z n m).2.2.hom rfl) := by
  cases m with
  | zero =>
    rw [delayedCWStage_zero, Nat.add_zero]
    exact htop rfl
  | succ m =>
    rw [delayedCWStage_succ, Nat.add_succ]
    exact (HomotopyGroup.surjective_map_congr rfl _ rfl).1
      (surjective_homotopyGroupMap_cwApproximationStepMap_succ _ _ _)

/-- For Hausdorff `Z`, the map of stage `m` is bijective in degree `i < n + m` at its base
point under the following conditions on `f` at `z`. Below `n` assume bijectivity in degree
`i` alone, and at `n` assume surjectivity. Above `n` no initial comparison is needed. -/
theorem bijective_homotopyGroupMap_delayedCWStage_of_lt [T2Space Z]
    (m i : ℕ) (him : i < n + m)
    (hlo : i < n → Function.Bijective (HomotopyGroup.map (N := Fin i) (x := z) f.hom rfl))
    (htop : i = n → Function.Surjective (HomotopyGroup.map (N := Fin n) (x := z) f.hom rfl)) :
    Function.Bijective (HomotopyGroup.map (N := Fin i)
      (x := (delayedCWStage f z n m).2.1) (delayedCWStage f z n m).2.2.hom rfl) := by
  induction m with
  | zero =>
    rw [delayedCWStage_zero]
    rw [Nat.add_zero] at him
    exact hlo him
  | succ m ih =>
    rw [delayedCWStage_succ]
    refine (HomotopyGroup.bijective_map_congr rfl
      (cwApproximationStepMap_cwApproximationStepIncl_apply _ _ _ _) rfl).1 ?_
    rw [Nat.add_succ, Nat.lt_succ_iff] at him
    rcases him.lt_or_eq with h | rfl
    · exact (bijective_homotopyGroupMap_cwApproximationStepMap_iff_of_lt _ _ _
        (by simpa only [Nat.card_fin] using h)).2 (ih h)
    · exact (bijective_homotopyGroupMap_cwApproximationStepMap_iff_surjective _ _ _).2
        (surjective_homotopyGroupMap_delayedCWStage f z n m fun hm ↦
          htop (by rw [hm, Nat.add_zero]))

end TopCat.Hom
