/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Tensor
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Associativity
import all TauCeti.Combinatorics.PlanarMatching.Tensor

/-!
# Diagram-level duality, nested-arc identities, and mates

This file develops the diagram-level gluing identities underlying the rigid and pivotal structure
of the Temperley–Lieb diagram category:

* Composing `TauCeti.TLDiagram.nestedCup n` and `TauCeti.TLDiagram.nestedCap n` closes `n`
  circles (`TauCeti.TLDiagram.nestedCup_comp_nestedCap`).
* Bending a bottom or top boundary of a diagram `f : n → m` via `nestedCup` or `nestedCap`
  preserves or rotates its matching (`TauCeti.TLDiagram.nestedCup_comp_tensor_id`,
  `TauCeti.TLDiagram.tensor_id_comp_nestedCap`, `TauCeti.TLDiagram.nestedCup_comp_id_tensor`,
  `TauCeti.TLDiagram.id_tensor_comp_nestedCap`), and nesting cups or caps adds their strand counts
  (`TauCeti.TLDiagram.id_tensor_nestedCap_comp_nestedCap`,
  `TauCeti.TLDiagram.nestedCup_comp_id_tensor_nestedCup`).
* Bending the bottom of a diagram `f : n → m` up on the right and its top down on the left yields
  its 180-degree rotation `verticalReflect n m (reflect n m f)` (`TauCeti.TLDiagram.rightMate_eq`),
  which specializes to the left and right zigzag identities (`TauCeti.TLDiagram.zigzag_left`,
  `TauCeti.TLDiagram.zigzag_right`).

## Main results

* `TauCeti.TLDiagram.nestedCup_comp_nestedCap`: composing the nested cup and cap produces `n`
  closed circles.
* `TauCeti.TLDiagram.nestedCup_comp_tensor_id`, `TauCeti.TLDiagram.tensor_id_comp_nestedCap`,
  `TauCeti.TLDiagram.nestedCup_comp_id_tensor`, `TauCeti.TLDiagram.id_tensor_comp_nestedCap`:
  bending a diagram's bottom or top boundary to the right or to the left.
* `TauCeti.TLDiagram.rightMate_eq`, `TauCeti.TLDiagram.zigzag_right`,
  `TauCeti.TLDiagram.zigzag_left`: the diagram-level mate and zigzag identities.
* `TauCeti.TLDiagram.id_tensor_nestedCap_comp_nestedCap`,
  `TauCeti.TLDiagram.nestedCup_comp_id_tensor_nestedCup`: nesting nested caps and cups.

## Implementation notes

As in `TauCeti.Combinatorics.PlanarMatching.Associativity` and
`TauCeti.Combinatorics.PlanarMatching.Tensor`, the gluing computations work on the `ℕ → ℕ` partner
functions `pv` and the contraction recursion `glueFn` / `glueCircles`, using `import all` on
`Glue`, `Associativity`, and `Tensor`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open Equiv

namespace TauCeti

/-! ### Partner-function helpers for rotations and nested blocks -/

namespace PlanarMatching

section DualityHelpers

private theorem add_sub_one_mod {K x : ℕ} (hx0 : x ≠ 0) (hx : x < K) :
    (x + K - 1) % K = x - 1 := by
  rw [show x + K - 1 = (x - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem pv_rotate_eq {K : ℕ} (x : PlanarMatching K) (hK : 0 < K) {q : ℕ} (hq : q < K) :
    pv (rotate K x) q = (pv x ((q + K - 1) % K) + 1) % K := by
  rw [pv_of_lt _ hq, pv_of_lt _ (Nat.mod_lt _ hK)]
  have hpre : finRotate K ⟨(q + K - 1) % K, Nat.mod_lt _ hK⟩ = ⟨q, hq⟩ := by
    apply Fin.ext
    rw [Fin.coe_finRotate_eq_ite]
    by_cases hq0 : q = 0
    · subst hq0
      have hm : (0 + K - 1) % K = K - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]; split_ifs <;> omega
    · simp only [add_sub_one_mod hq0 hq]; split_ifs <;> omega
  have h := congrArg Fin.val (rotate_apply_val_apply x ⟨(q + K - 1) % K, Nat.mod_lt _ hK⟩)
  rw [hpre, Fin.coe_finRotate_eq_ite] at h
  rw [h]
  set v := (x.val.val ⟨(q + K - 1) % K, Nat.mod_lt _ hK⟩ : ℕ)
  have hv : v < K := Fin.isLt _
  split_ifs with hv1
  · rw [hv1, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem pv_rotate_symm_eq {K : ℕ} (x : PlanarMatching K) (hK : 0 < K) {q : ℕ}
    (hq : q < K) :
    pv ((rotate K).symm x) q = (pv x ((q + 1) % K) + K - 1) % K := by
  have h := pv_rotate_eq ((rotate K).symm x) hK (q := (q + 1) % K) (Nat.mod_lt _ hK)
  rw [Equiv.apply_symm_apply] at h
  have hq' : ((q + 1) % K + K - 1) % K = q := by
    by_cases hq1 : q + 1 = K
    · rw [hq1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : q + 1 < K), add_sub_one_mod (by omega) (by omega)]; omega
  rw [hq'] at h
  have hv : pv ((rotate K).symm x) q < K := pv_lt _ hq
  rw [h]
  by_cases hv1 : pv ((rotate K).symm x) q + 1 = K
  · rw [hv1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : pv ((rotate K).symm x) q + 1 < K),
      add_sub_one_mod (by omega) (by omega)]; omega

/-! ### Nested-block contractions and rotations -/

private theorem glueFn_nested_append {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueFn n n (pv ((nested n).append x)) = pv x ∧
    glueCircles n n (pv ((nested n).append x)) = 0 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg pv (glueMiddle_nested_append x)
    rwa [pv_glueMiddle] at h
  · have h := glueMiddleCircles_nested_append x
    rwa [glueMiddleCircles_eq] at h

private theorem glueFn_append_nested {n p : ℕ} (x : PlanarMatching (n + p)) :
    glueFn n p (pv (x.append (nested p))) = pv x ∧
    glueCircles n p (pv (x.append (nested p))) = 0 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg pv (glueMiddle_append_nested x)
    rwa [pv_glueMiddle] at h
  · have h := glueMiddleCircles_append_nested x
    rwa [glueMiddleCircles_eq] at h

private theorem glueFn_insFn_nested_right {n m : ℕ} (f : PlanarMatching (n + m)) :
    glueFn 0 n (insFn n (n + n) (pv f) (pv (nested n))) = pv f ∧
    glueCircles 0 n (insFn n (n + n) (pv f) (pv (nested n))) = 0 := by
  let x : PlanarMatching (0 + n + (n + (n + m))) :=
    cast (by omega) ((cast (by omega) f : PlanarMatching (n + m)).insertBlock (nested n))
  have hpx : pv x = insFn n (n + n) (pv f) (pv (nested n)) := by
    rw [pv_cast_eq, pv_insertBlock, pv_cast_eq]
  have hnis : IsNestedInsert x (cast (Nat.zero_add (n + m)).symm f) (0 + n) n := by
    refine ⟨by omega, by omega, fun s hs => ?_, fun q _hq => ?_⟩
    · rw [hpx, show 0 + n + s = n + s by omega, insFn_add _ _ (by omega), pv_nested _ (by omega)]
      omega
    · rw [hpx, Nat.zero_add, show 2 * n = n + n by omega, insFn_ins, pv_cast_eq]
  have h := glueMiddle_of_isNestedInsert_left (n := 0) (p := n + m)
    (f := cast (Nat.zero_add (n + m)).symm f) n x hnis
  refine ⟨?_, ?_⟩
  · have h₁ := congrArg pv h.1
    rwa [pv_glueMiddle, hpx, pv_cast_eq] at h₁
  · have h₂ := h.2
    rwa [glueMiddleCircles_eq, hpx] at h₂

private theorem insFn_of_lt_pv_nested {j K q : ℕ} (hq : q < j) :
    ins j K (pv (nested j) q) = j + j - 1 - q + K := by
  rw [pv_nested j (by omega), ins_of_le (by omega)]

private theorem insFn_of_gt_pv_nested {j K q : ℕ} (hq₁ : j + K ≤ q) (hq₂ : q < j + j + K) :
    ins j K (pv (nested j) (q - K)) = j + j - 1 - (q - K) := by
  rw [pv_nested j (by omega), ins_of_lt (by omega)]

private theorem insFn_of_ge_pv_nested {j K q : ℕ} (hq : j + j + K ≤ q) :
    ins j K (pv (nested j) (q - K)) = q := by
  rw [pv_of_le (nested j) (by omega), ins_of_le (by omega)]
  omega

/-- Inner-block case (`j ≤ q < j + K`) of `contractFn_insert_nested_left`: contracting the pair at
`j` rotates the inserted matching `g` backwards by one step (`(rotate K).symm g`). -/
private theorem contractFn_insert_nested_left_inner {K : ℕ} (hK : 0 < K) (j : ℕ)
    (g : PlanarMatching K) {q : ℕ} (hq₁ : ¬q < j) (hq₂ : q < j + K) :
    contractFn j (insFn (j + 1) K (pv (nested (j + 1))) (pv g)) q =
      insFn j K (pv (nested j)) (pv ((rotate K).symm g)) q := by
  have h1 : insFn (j + 1) K (pv (nested (j + 1))) (pv g) j = j + 1 + K := by
    simp only [insFn, show j < j + 1 by omega, ↓reduceIte,
      pv_nested _ (by omega : j < j + 1 + (j + 1))]
    rw [ins_of_le (by omega)]
    omega
  have h2 : insFn (j + 1) K (pv (nested (j + 1))) (pv g) (j + 1) = j + 1 + pv g 0 := by
    simp only [insFn, show ¬j + 1 < j + 1 by omega, show j + 1 < j + 1 + K by omega, ↓reduceIte,
      Nat.sub_self]
  have hs : skipN j q ≠ j ∧ skipN j q ≠ j + 1 := by simp only [skipN, hq₁, ↓reduceIte]; omega
  have hqK : q - j < K := by omega
  simp only [contractFn, erasePair_apply, splice_of_ne _ hs.1 hs.2]
  rw [skipN_of_le (by omega)]
  simp only [insFn, show ¬q + 2 < j + 1 by omega, hq₁, hq₂, ↓reduceIte,
    pv_rotate_symm_eq g hK hqK]
  by_cases hlast : q - j + 1 = K
  · -- `q + 2` is the outer point `j + 1 + K` paired with `j`, which rejoins to `j + 1 + pv g 0`.
    have hqeq : q + 2 = j + 1 + K := by omega
    have hgm : (q - j + 1) % K = 0 := by rw [hlast, Nat.mod_self]
    have hgv0 := pv_lt g hK
    have hgv0' := pv_ne g hK
    rw [hqeq, ite_eq_right (by omega : ¬j + 1 + K < j + 1 + K),
      show j + 1 + K - K = j + 1 by omega, pv_nested _ (by omega : j + 1 < j + 1 + (j + 1)),
      ins_of_lt (by omega), hgm]
    unfold rejoin
    rw [h1, h2, add_sub_one_mod hgv0' hgv0]
    simp only [unskipN]
    split_ifs <;> omega
  · -- `q + 2` lies inside the block `g` at offset `q - j + 1`.
    have hgm : (q - j + 1) % K = q - j + 1 := Nat.mod_eq_of_lt (by omega)
    have hsub : q + 2 - (j + 1) = q - j + 1 := by omega
    have hgv := pv_lt g (by omega : q - j + 1 < K)
    rw [ite_eq_left (by omega : q + 2 < j + 1 + K), hsub, hgm]
    unfold rejoin
    rw [h1, h2]
    by_cases hv0 : pv g (q - j + 1) = 0
    · rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [unskipN]; split_ifs <;> omega
    · rw [add_sub_one_mod hv0 hgv]
      simp only [unskipN]; split_ifs <;> omega

/-- Contracting one pair on the left of `nested (j + 1)` wrapped around a nonempty matching `g`
rotates `g` backwards by one step and closes no circle. -/
private theorem contractFn_insert_nested_left {K : ℕ} (hK : 0 < K) (j : ℕ) (g : PlanarMatching K) :
    contractFn j (insFn (j + 1) K (pv (nested (j + 1))) (pv g)) =
      insFn j K (pv (nested j)) (pv ((rotate K).symm g)) ∧
    circleInd j (insFn (j + 1) K (pv (nested (j + 1))) (pv g)) = 0 := by
  have h1 : insFn (j + 1) K (pv (nested (j + 1))) (pv g) j = j + 1 + K := by
    simp only [insFn, show j < j + 1 by omega, ↓reduceIte,
      pv_nested _ (by omega : j < j + 1 + (j + 1))]
    rw [ins_of_le (by omega)]
    omega
  have h2 : insFn (j + 1) K (pv (nested (j + 1))) (pv g) (j + 1) = j + 1 + pv g 0 := by
    simp only [insFn, show ¬j + 1 < j + 1 by omega, show j + 1 < j + 1 + K by omega, ↓reduceIte,
      Nat.sub_self]
  refine ⟨?_, by simp only [circleInd, h1]; split_ifs <;> omega⟩
  funext q
  by_cases hq₂ : q < j + K
  · by_cases hq₁ : q < j
    · -- Outer strands before the inserted block (`q < j`).
      have hs : skipN j q ≠ j ∧ skipN j q ≠ j + 1 := by simp only [skipN, hq₁, ↓reduceIte]; omega
      simp only [contractFn, erasePair_apply, splice_of_ne _ hs.1 hs.2]
      rw [skipN_of_lt hq₁]
      simp only [insFn, show q < j + 1 by omega, hq₁, ↓reduceIte,
        insFn_of_lt_pv_nested (by omega : q < j + 1), insFn_of_lt_pv_nested hq₁]
      unfold rejoin
      rw [h1, h2]
      simp only [unskipN]
      split_ifs <;> omega
    · exact contractFn_insert_nested_left_inner hK j g hq₁ hq₂
  · -- Outer strands above the inserted block (`j + K ≤ q`).
    have hs : skipN j q ≠ j ∧ skipN j q ≠ j + 1 := by simp only [skipN]; split_ifs <;> omega
    have := pv_lt g hK
    simp only [contractFn, erasePair_apply, splice_of_ne _ hs.1 hs.2]
    rw [skipN_of_le (by omega)]
    by_cases hq₃ : q < j + j + K
    · simp only [insFn, show ¬q + 2 < j + 1 by omega, show ¬q + 2 < j + 1 + K by omega,
        show ¬q < j by omega, hq₂, ↓reduceIte,
        insFn_of_gt_pv_nested (by omega : j + 1 + K ≤ q + 2) (by omega),
        insFn_of_gt_pv_nested (by omega : j + K ≤ q) hq₃]
      unfold rejoin
      rw [h1, h2]
      simp only [unskipN]
      split_ifs <;> omega
    · simp only [insFn, show ¬q + 2 < j + 1 by omega, show ¬q + 2 < j + 1 + K by omega,
        show ¬q < j by omega, hq₂, ↓reduceIte,
        insFn_of_ge_pv_nested (by omega : j + 1 + (j + 1) + K ≤ q + 2),
        insFn_of_ge_pv_nested (by omega : j + j + K ≤ q)]
      unfold rejoin
      rw [h1, h2]
      simp only [unskipN]
      split_ifs <;> omega

/-- Contracting `j` pairs on the left of `nested j` wrapped around a nonempty matching `g` rotates
`g` backwards `j` times and closes no circle. -/
private theorem glueFn_insert_nested_left {K : ℕ} (hK : 0 < K) :
    ∀ (j : ℕ) (g : PlanarMatching K),
      glueFn 0 j (insFn j K (pv (nested j)) (pv g)) = pv (((rotate K).symm ^ j) g) ∧
      glueCircles 0 j (insFn j K (pv (nested j)) (pv g)) = 0
  | 0, g => by
    refine ⟨?_, rfl⟩
    funext q
    simp only [glueFn, pow_zero, Perm.one_apply, insFn, Nat.not_lt_zero, Nat.zero_add, ite_false]
    by_cases hq : q < K
    · rw [ite_eq_left hq, Nat.sub_zero]
    · rw [ite_eq_right hq, pv_of_le g (by omega), pv_of_le (nested 0) (Nat.zero_le _),
        ins_of_le (Nat.zero_le _), Nat.sub_add_cancel (by omega)]
  | j + 1, g => by
    obtain ⟨h₁, h₂⟩ := contractFn_insert_nested_left hK j g
    obtain ⟨ih₁, ih₂⟩ := glueFn_insert_nested_left hK j ((rotate K).symm g)
    simp only [glueFn, glueCircles, Nat.zero_add]
    rw [h₁, h₂, ih₁, ih₂, pow_succ, Perm.mul_apply]
    exact ⟨rfl, rfl⟩

/-- Contracting `j` pairs on the right of `nested j` wrapped around a nonempty matching `g` rotates
`g` forwards `j` times and closes no circle. -/
private theorem glueFn_insert_nested_right {K : ℕ} (hK : 0 < K) (j : ℕ) (g : PlanarMatching K) :
    glueFn K j (insFn j K (pv (nested j)) (pv g)) = pv ((rotate K ^ j) g) ∧
    glueCircles K j (insFn j K (pv (nested j)) (pv g)) = 0 := by
  set x : PlanarMatching (K + j + (j + 0)) :=
    cast (by omega) ((cast (by omega) (nested j) : PlanarMatching (j + j)).insertBlock g)
  have hpx : pv x = insFn j K (pv (nested j)) (pv g) := by
    rw [pv_cast_eq, pv_insertBlock, pv_cast_eq]
  set rx : PlanarMatching (0 + j + (j + K)) :=
    cast (by omega) (reflect (K + j + (j + 0)) x)
  have hprx : pv rx = insFn j K (pv (nested j)) (pv (reflect K g)) := by
    funext q
    by_cases hq : q < 0 + j + (j + K)
    · rw [pv_cast_eq, pv_reflect _ (by omega : q < K + j + (j + 0)), hpx]
      by_cases h₁ : q < j
      · have hsub1 : K + j + (j + 0) - 1 - q ≥ j + K := by omega
        have hsub2 : K + j + (j + 0) - 1 - q < j + j + K := by omega
        simp only [insFn, show ¬K + j + (j + 0) - 1 - q < j by omega,
          show ¬K + j + (j + 0) - 1 - q < j + K by omega, h₁, ite_false, ite_true]
        rw [insFn_of_gt_pv_nested hsub1 hsub2, insFn_of_lt_pv_nested h₁]
        omega
      by_cases h₂ : q < j + K
      · have hgv := pv_lt g (by omega : K - 1 - (q - j) < K)
        have hsub : K + j + (j + 0) - 1 - q - j = K - 1 - (q - j) := by omega
        simp only [insFn, show ¬K + j + (j + 0) - 1 - q < j by omega,
          show K + j + (j + 0) - 1 - q < j + K by omega, h₁, h₂, ite_false, ite_true, hsub]
        rw [pv_reflect g (by omega : q - j < K)]
        omega
      · have hsub1 : K + j + (j + 0) - 1 - q < j := by omega
        simp only [insFn, hsub1, h₁, h₂, ite_false, ite_true]
        rw [insFn_of_lt_pv_nested hsub1, insFn_of_gt_pv_nested (by omega) (by omega)]
        omega
    · rw [pv_of_le rx (by omega), insFn,
        ite_eq_right (by omega : ¬q < j), ite_eq_right (by omega : ¬q < j + K),
        insFn_of_ge_pv_nested (by omega : j + j + K ≤ q)]
  obtain ⟨hL₁, hL₂⟩ := glueFn_insert_nested_left hK j (reflect K g)
  rw [← hprx] at hL₁ hL₂
  have hgm := glueMiddle_reflect (n := K) (p := 0) j x
  have hgc := glueMiddleCircles_reflect (n := K) (p := 0) j x
  have hgmL : glueMiddle j rx =
      cast (Nat.zero_add K).symm (((rotate K).symm ^ j) (reflect K g)) :=
    eq_of_pv_eq (by rw [pv_glueMiddle, hL₁, pv_cast_eq])
  have hgm' := congrArg (reflect (K + 0)) (congrArg (cast (Nat.add_comm 0 K)) hgm)
  rw [cast_cast, cast_refl, Equiv.refl_apply, reflect_reflect, ← cast_reflect, hgmL,
    ← cast_reflect, cast_cast, cast_refl, Equiv.refl_apply, ← Perm.inv_def, inv_pow,
    ← reflect_rotate_pow, reflect_reflect] at hgm'
  refine ⟨?_, ?_⟩
  · have hp := congrArg pv hgm'
    rw [pv_glueMiddle, hpx] at hp
    exact hp.symm
  · rw [← hpx, ← glueMiddleCircles_eq, ← hgc, glueMiddleCircles_eq, hL₂]

/-- Gluing the two halves of the fully nested matching of `2n` points closes `n` circles. -/
private theorem glueCircles_nested : ∀ n : ℕ, glueCircles 0 n (pv (nested n)) = n
  | 0 => rfl
  | n + 1 => by
    simp only [glueCircles, Nat.zero_add]
    have hc : circleInd n (pv (nested (n + 1))) = 1 := by
      simp only [circleInd, pv_nested (n + 1) (by omega : n < n + 1 + (n + 1))]
      simp
    have hcf : contractFn n (pv (nested (n + 1))) = pv (nested n) := by
      funext q
      simp only [contractFn, erasePair_apply, skipN]
      by_cases hq : q < n
      · rw [ite_eq_left hq, splice_of_ne _ (by omega) (by omega),
          pv_nested (n + 1) (by omega), pv_nested n (by omega),
          rejoin_of_ne _ (by omega) (by omega)]
        simp only [unskipN]; split_ifs <;> omega
      · rw [ite_eq_right hq, splice_of_ne _ (by omega) (by omega)]
        by_cases hq' : q < n + n
        · rw [pv_nested (n + 1) (by omega), pv_nested n hq',
            rejoin_of_ne _ (by omega) (by omega)]
          simp only [unskipN]; split_ifs <;> omega
        · rw [pv_of_le _ (by omega : n + 1 + (n + 1) ≤ q + 2),
            pv_of_le _ (by omega : n + n ≤ q), rejoin_of_ne _ (by omega) (by omega)]
          simp only [unskipN]; split_ifs <;> omega
    rw [hcf, hc, glueCircles_nested n]

end DualityHelpers

end PlanarMatching

/-! ### Diagram-level nested cups and caps, mates and zigzags -/

namespace TLDiagram

section NestedCupsCaps

variable {n m : ℕ}

open PlanarMatching in
private theorem pv_append_cast {k₁ k₂ l₁ l₂ : ℕ} (hk : k₁ = k₂) (hl : l₁ = l₂)
    (x : PlanarMatching k₁) (y : PlanarMatching l₁) :
    pv ((PlanarMatching.cast hk x).append (PlanarMatching.cast hl y)) = pv (x.append y) := by
  rw [append_cast hk hl, pv_cast_eq]

open PlanarMatching in
private theorem pv_append_cast_symm {k₁ k₂ l₁ l₂ : ℕ} (hk : k₁ = k₂) (hl : l₂ = l₁)
    (x : PlanarMatching k₁) (y : PlanarMatching l₁) :
    pv ((PlanarMatching.cast hk x).append y) = pv (x.append (PlanarMatching.cast hl.symm y)) := by
  rw [← pv_append_cast hk hl x (PlanarMatching.cast hl.symm y), PlanarMatching.cast_cast,
    PlanarMatching.cast_refl, Equiv.refl_apply]

open PlanarMatching in
private theorem pv_append_cast_left {k₁ k₂ l : ℕ} (hk : k₁ = k₂)
    (x : PlanarMatching k₁) (y : PlanarMatching l) :
    pv ((PlanarMatching.cast hk x).append y) = pv (x.append y) := by
  simpa using pv_append_cast hk rfl x y

open PlanarMatching in
/-- **A nested cup followed by a nested cap closes `n` circles.** -/
theorem nestedCup_comp_nestedCap (n : ℕ) :
    (nestedCup n).comp (nestedCap n) = ⟨PlanarMatching.nested 0, n⟩ := by
  ext : 1
  · exact PlanarMatching.ext fun i => Fin.elim0 i
  · have hna := glueFn_nested_append (n := n) (p := n) (nested n)
    have hcast : pv ((nestedCup n).matching.append (nestedCap n).matching) =
        pv ((nested n).append (nested n)) := by
      rw [matching_nestedCup, matching_nestedCap]
      simpa using pv_append_cast (Nat.zero_add (n + n)).symm rfl (nested n) (nested n)
    have hadd := glueFn_add 0 n n (pv ((nested n).append (nested n)))
    simp only [circles_comp, circles_nestedCup, circles_nestedCap, glueMiddleCircles_eq,
      Nat.zero_add, Nat.add_zero, hcast, hadd.2, hna.1, hna.2, glueCircles_nested]

open PlanarMatching in
/-- **Bending the bottom boundary up to the right**: composing `nestedCup n` with `f ⊗ id n`
preserves the matching of `f` (cast to `0 → m + n`) and closes no new circle. -/
theorem nestedCup_comp_tensor_id (f : TLDiagram n m) :
    (nestedCup n).comp (f.tensor (id n)) =
      ⟨PlanarMatching.cast (by omega) f.matching, f.circles⟩ := by
  have hy_dim : n + n + (m + n) = n + (n + m + n) := by omega
  have hna := glueFn_nested_append (n := n) (p := n + m + n)
    (PlanarMatching.cast hy_dim (f.tensor (id n)).matching)
  have hcast : pv ((nestedCup n).matching.append (f.tensor (id n)).matching) =
      pv ((nested n).append (PlanarMatching.cast hy_dim (f.tensor (id n)).matching)) := by
    rw [matching_nestedCup]
    exact pv_append_cast_symm (Nat.zero_add (n + n)).symm hy_dim.symm (nested n) _
  have hins := glueFn_insFn_nested_right f.matching
  have hy : pv (f.tensor (id n)).matching = insFn n (n + n) (pv f.matching) (pv (nested n)) := by
    rw [pv_matching_tensor, matching_id]
  rw [pv_cast_eq] at hna
  have hadd := glueFn_add 0 n n
    (pv ((nested n).append (PlanarMatching.cast hy_dim (f.tensor (id n)).matching)))
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_comp, pv_glueMiddle, hcast, hadd.1, Nat.zero_add, hna.1, hy, hins.1,
      pv_cast_eq]
  · simp only [circles_comp, circles_nestedCup, circles_tensor, circles_id, glueMiddleCircles_eq]
    rw [hcast, hadd.2, Nat.zero_add n, hna.1, hna.2, hy, hins.2]
    omega

/-- **Bending the top boundary down to the right**: composing `f ⊗ id m` with `nestedCap m`
preserves the matching of `f` (cast to `n + m → 0`) and closes no new circle. -/
theorem tensor_id_comp_nestedCap (f : TLDiagram n m) :
    (f.tensor (id m)).comp (nestedCap m) =
      ⟨PlanarMatching.cast (by omega) f.matching, f.circles⟩ := by
  have h := congrArg (verticalReflect 0 (n + m))
    (nestedCup_comp_tensor_id (verticalReflect n m f))
  rw [verticalReflect_comp, verticalReflect_tensor, verticalReflect_nestedCup,
    verticalReflect_id, verticalReflect_verticalReflect] at h
  rw [h]
  ext : 1
  · rw [matching_verticalReflect, matching_verticalReflect, ← PlanarMatching.cast_reflect,
      PlanarMatching.cast_cast, ← PlanarMatching.cast_reflect, PlanarMatching.reflect_reflect,
      PlanarMatching.cast_cast]
  · simp

open PlanarMatching in
/-- **Bending the bottom boundary up to the left**: composing `nestedCup n` with `id n ⊗ f`
rotates the matching of `f` by `m` steps (equivalently `-n` steps) and closes no new circle. -/
theorem nestedCup_comp_id_tensor (f : TLDiagram n m) :
    (nestedCup n).comp ((id n).tensor f) =
      ⟨PlanarMatching.cast (by omega) ((PlanarMatching.rotate (n + m) ^ m) f.matching),
        f.circles⟩ := by
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn hm
    ext : 1
    · exact PlanarMatching.ext fun i => Fin.elim0 i
    · simp
  have hy_dim : n + n + (n + m) = n + (n + n + m) := by omega
  have hna := glueFn_nested_append (n := n) (p := n + n + m)
    (PlanarMatching.cast hy_dim ((id n).tensor f).matching)
  have hcast : pv ((nestedCup n).matching.append ((id n).tensor f).matching) =
      pv ((nested n).append (PlanarMatching.cast hy_dim ((id n).tensor f).matching)) := by
    rw [matching_nestedCup]
    exact pv_append_cast_symm (Nat.zero_add (n + n)).symm hy_dim.symm (nested n) _
  rw [pv_cast_eq] at hna
  have hrot_step := glueFn_insert_nested_left hpos n f.matching
  have hrot : ((PlanarMatching.rotate (n + m)).symm ^ n) f.matching =
      (PlanarMatching.rotate (n + m) ^ m) f.matching := by
    rw [← Perm.inv_def, inv_pow, PlanarMatching.rotate_pow_add_inv]
  have hadd := glueFn_add 0 n n
    (pv ((nested n).append (PlanarMatching.cast hy_dim ((id n).tensor f).matching)))
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_comp, pv_glueMiddle, hcast, hadd.1, Nat.zero_add, hna.1, pv_matching_tensor,
      matching_id, hrot_step.1, hrot, pv_cast_eq]
  · simp only [circles_comp, circles_nestedCup, circles_tensor, circles_id, glueMiddleCircles_eq]
    rw [hcast, hadd.2, Nat.zero_add n, hna.1, hna.2, pv_matching_tensor, matching_id,
      hrot_step.2]
    omega

/-- **Bending the top boundary down to the left**: composing `id m ⊗ f` with `nestedCap m`
rotates the matching of `f` by `m` steps and closes no new circle. -/
theorem id_tensor_comp_nestedCap (f : TLDiagram n m) :
    ((id m).tensor f).comp (nestedCap m) =
      ⟨PlanarMatching.cast (by omega) ((PlanarMatching.rotate (n + m) ^ m) f.matching),
        f.circles⟩ := by
  have h := congrArg (verticalReflect 0 (m + n))
    (nestedCup_comp_id_tensor (verticalReflect n m f))
  rw [verticalReflect_comp, verticalReflect_tensor, verticalReflect_nestedCup,
    verticalReflect_id, verticalReflect_verticalReflect] at h
  rw [h]
  ext : 1
  · have hinv : (PlanarMatching.rotate (m + n) ^ n)⁻¹ = PlanarMatching.rotate (m + n) ^ m := by
      simpa using (congrArg Inv.inv (PlanarMatching.rotate_pow_add_inv m n)).symm
    rw [matching_verticalReflect, matching_verticalReflect, ← PlanarMatching.cast_reflect,
      PlanarMatching.cast_cast, PlanarMatching.reflect_rotate_pow, hinv,
      ← PlanarMatching.cast_reflect, PlanarMatching.reflect_reflect,
      ← PlanarMatching.cast_rotate_pow (h := Nat.add_comm n m),
      PlanarMatching.cast_cast]
  · simp

open PlanarMatching in
/-- First contraction stage of `rightMate_eq`: gluing the `m` cap contractions on the right of
`L.append R` leaves `L.append (nested n)` with no extra circles. -/
private theorem rightMate_stage1 (m n : ℕ)
    (L : PlanarMatching (m + 0 + (m + (m + n))))
    (R : PlanarMatching (m + (m + n) + (0 + n)))
    (hpR : pv R = appendFn (m + m) (n + n) (pv (nested m)) (pv (nested n))) :
    glueFn (2 * m + n) m (pv (L.append R)) = pv (L.append (nested n)) ∧
    glueCircles (2 * m + n) m (pv (L.append R)) = 0 := by
  have hL_app : pv (L.append R) =
      appendFn (m + 0 + (m + (m + n)) + (m + m)) (n + n)
        (pv (L.append (nested m))) (pv (nested n)) := by
    rw [pv_append_eq, hpR, show m + (m + n) + (0 + n) = m + m + (n + n) by omega,
      ← appendFn_assoc, ← pv_append_eq]
  have hstep1 := glueFn_appendFn_left (n := 2 * m + n) (r := n + n) (nested n) m
    (m + 0 + (m + (m + n)) + (m + m)) (L.append (nested m)) (by omega)
  have hLdim : m + 0 + (m + (m + n)) = (2 * m + n) + m := by omega
  have han1 := glueFn_append_nested (n := 2 * m + n) (p := m) (PlanarMatching.cast hLdim L)
  rw [pv_append_cast_left hLdim L (nested m), pv_cast_eq] at han1
  refine ⟨?_, by rw [hL_app, hstep1.2, han1.2]⟩
  rw [hL_app, ← hstep1.1, han1.1,
    show m + 0 + (m + (m + n)) + (m + m) - 2 * m = m + 0 + (m + (m + n)) by omega, pv_append_eq]

open PlanarMatching in
/-- Second contraction stage of `rightMate_eq`: contracting the `m` inserted identity arcs in
`L.append (nested n)` rotates `x` forward by `m` steps and closes no circle. -/
private theorem rightMate_stage2 {n m : ℕ} (hpos : 0 < n + m)
    (x : PlanarMatching (n + m)) (L : PlanarMatching (m + 0 + (m + (m + n))))
    (hpL : pv L = insFn m (n + m) (pv (nested m)) (pv x)) :
    glueFn (n + m) m (pv (L.append (nested n))) =
      pv (((PlanarMatching.rotate (n + m) ^ m) x).append (nested n)) ∧
    glueCircles (n + m) m (pv (L.append (nested n))) = 0 := by
  have hstep2 := glueFn_appendFn_left (n := n + m) (r := n + n) (nested n) m
    (m + 0 + (m + (m + n))) L (by omega)
  have hrot2 := glueFn_insert_nested_right hpos m x
  refine ⟨?_, by rw [pv_append_eq, hstep2.2, hpL, hrot2.2]⟩
  rw [pv_append_eq, ← hstep2.1, hpL, hrot2.1,
    show m + 0 + (m + (m + n)) - 2 * m = n + m by omega, pv_append_eq]

open PlanarMatching in
/-- **Diagram formula for the right adjoint mate**: bending the bottom of `f : n → m` up on
the right and the top down on the left produces its 180-degree rotation
`verticalReflect n m (reflect n m f)`. -/
theorem rightMate_eq (f : TLDiagram n m) :
    cast (Nat.add_zero m) (Nat.zero_add n)
      (((id m).tensor ((nestedCup n).comp (f.tensor (id n)))).comp
        (cast (Nat.add_assoc m m n) rfl ((nestedCap m).tensor (id n)))) =
      verticalReflect n m (reflect n m f) := by
  have hvrf : (verticalReflect n m (reflect n m f)).matching =
      PlanarMatching.cast (Nat.add_comm n m) ((PlanarMatching.rotate (n + m) ^ m) f.matching) := by
    rw [matching_verticalReflect, matching_reflect, PlanarMatching.reflect_rotate_pow,
      PlanarMatching.reflect_reflect, PlanarMatching.rotate_pow_add_inv]
  rcases Nat.eq_zero_or_pos (n + m) with h0 | hpos
  · have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn hm
    ext : 1
    · exact PlanarMatching.ext fun i => Fin.elim0 i
    · simp
  -- Step 1: bend the bottom of `f` up via `nestedCup n` to get `f' : 0 → m + n`.
  set f' : TLDiagram 0 (m + n) := ⟨PlanarMatching.cast (by omega) f.matching, f.circles⟩
  rw [nestedCup_comp_tensor_id f]
  set L : PlanarMatching (m + 0 + (m + (m + n))) := ((id m).tensor f').matching
  set R : PlanarMatching (m + (m + n) + (0 + n)) :=
    (cast (Nat.add_assoc m m n) rfl ((nestedCap m).tensor (id n))).matching
  have hpL : pv L = insFn m (n + m) (pv (nested m)) (pv f.matching) := by
    rw [pv_matching_tensor, matching_id, pv_cast_eq, show 0 + (m + n) = n + m by omega]
  have hpR : pv R = appendFn (m + m) (n + n) (pv (nested m)) (pv (nested n)) := by
    dsimp only [R]
    rw [matching_cast, pv_cast_eq, pv_matching_tensor, matching_nestedCap, matching_id]
    exact insFn_self_eq_appendFn (nested m) (nested n)
  -- Step 2: peel the `m` cap contractions off the right, then rotate `f.matching` by `m` steps.
  obtain ⟨hmid1_fn, hmid1_c⟩ := rightMate_stage1 m n L R hpR
  obtain ⟨hmid2_fn, hmid2_c⟩ := rightMate_stage2 hpos f.matching L hpL
  -- Step 3: absorb the remaining trailing `nested n` block on the right.
  set rf : PlanarMatching (n + m) := (PlanarMatching.rotate (n + m) ^ m) f.matching
  have han3 := glueFn_append_nested (n := m) (p := n) (PlanarMatching.cast (Nat.add_comm n m) rf)
  rw [pv_append_cast_left (Nat.add_comm n m) rf (nested n), pv_cast_eq] at han3
  have hadd1 := glueFn_add m (n + m) m (pv (L.append R))
  have hadd2 := glueFn_add m n m (glueFn (2 * m + n) m (pv (L.append R)))
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_cast, pv_cast_eq, matching_comp, pv_glueMiddle, hvrf, pv_cast_eq,
      show glueFn (m + 0) (m + (m + n)) = glueFn m (n + m + m) by congr 1; omega,
      hadd1.1, show m + (n + m) = 2 * m + n by omega, hadd2.1,
      show glueFn (m + n) m = glueFn (n + m) m by rw [Nat.add_comm],
      hmid1_fn, hmid2_fn, han3.1]
  · simp only [circles_cast, circles_comp, circles_tensor, circles_id, circles_nestedCap,
      circles_verticalReflect, circles_reflect, glueMiddleCircles_eq]
    rw [show glueCircles (m + 0) (m + (m + n)) = glueCircles m (n + m + m) by
        congr 1; omega,
      hadd1.2, show m + (n + m) = 2 * m + n by omega, hadd2.2,
      show glueFn (m + n) m = glueFn (n + m) m by rw [Nat.add_comm],
      show glueCircles (m + n) m = glueCircles (n + m) m by rw [Nat.add_comm],
      hmid1_fn, hmid1_c, hmid2_fn, hmid2_c, han3.2]
    omega

/-- **Right zigzag identity** for the nested cup and cap on `n` strands:
`(id n ⊗ nestedCup n) ≫ (nestedCap n ⊗ id n) = id n`. -/
theorem zigzag_right (n : ℕ) :
    ((id n).tensor (nestedCup n)).comp
      (cast (Nat.add_assoc n n n) rfl ((nestedCap n).tensor (id n))) =
      cast (Nat.add_zero n).symm (Nat.zero_add n).symm (id n) := by
  have h := rightMate_eq (id n)
  rw [id_tensor_id, comp_id, reflect_id, verticalReflect_id] at h
  have h' := congrArg (cast (Nat.add_zero n).symm (Nat.zero_add n).symm) h
  rw [cast_cast, cast_refl, Equiv.refl_apply] at h'
  exact h'

/-- **Left zigzag identity** for the nested cup and cap on `n` strands:
`(nestedCup n ⊗ id n) ≫ (id n ⊗ nestedCap n) = id n`. -/
theorem zigzag_left (n : ℕ) :
    ((nestedCup n).tensor (id n)).comp
      (cast (Nat.add_assoc n n n).symm rfl ((id n).tensor (nestedCap n))) =
      cast (Nat.zero_add n).symm (Nat.add_zero n).symm (id n) := by
  have h := congrArg (verticalReflect (n + 0) (0 + n)) (zigzag_right n)
  rw [verticalReflect_comp, cast_verticalReflect, verticalReflect_tensor, verticalReflect_tensor,
    verticalReflect_id, verticalReflect_nestedCup, verticalReflect_nestedCap,
    cast_verticalReflect, verticalReflect_id, comp_cast_mid] at h
  exact h

/-- Nesting `nestedCap m` inside `nestedCap n` gives `nestedCap (n + m)`. -/
theorem id_tensor_nestedCap_comp_nestedCap (n m : ℕ) :
    ((id n).tensor ((nestedCap m).tensor (id n))).comp
      (cast (show n + n = n + (0 + n) by omega) rfl (nestedCap n)) =
      cast (show (n + m) + (n + m) = n + (m + m + n) by omega) rfl (nestedCap (n + m)) := by
  have h1 : (id n).tensor ((nestedCap m).tensor (id n)) =
      cast (Nat.add_assoc n (m + m) n) rfl
        (cast rfl (Nat.add_assoc n 0 n) (((id n).tensor (nestedCap m)).tensor (id n))) := by
    rw [cast_cast, tensor_assoc, cast_cast, cast_refl, Equiv.refl_apply]
  rw [h1, cast_comp, comp_cast_mid, cast_cast, cast_refl, Equiv.refl_apply]
  -- `id n ⊗ nestedCap m` has top boundary `n + 0 ≡ n`, so `tensor_id_comp_nestedCap` applies
  -- directly at `nestedCap n` without an explicit endpoint rewrite.
  have h2 : cast (Nat.add_assoc n (m + m) n) rfl
      ((((id n).tensor (nestedCap m)).tensor (id n)).comp (nestedCap n)) =
      cast (Nat.add_assoc n (m + m) n) rfl
        ⟨PlanarMatching.cast (by omega) ((id n).tensor (nestedCap m)).matching,
          ((id n).tensor (nestedCap m)).circles⟩ :=
    congrArg (cast (Nat.add_assoc n (m + m) n) rfl)
      (tensor_id_comp_nestedCap ((id n).tensor (nestedCap m)))
  refine h2.trans ?_
  ext : 1
  · simp only [matching_cast, matching_tensor, matching_id, matching_nestedCap,
      PlanarMatching.insertBlock_nested_nested, PlanarMatching.cast_cast]
  · simp

/-- Nesting `nestedCup m` inside `nestedCup n` gives `nestedCup (n + m)`. -/
theorem nestedCup_comp_id_tensor_nestedCup (n m : ℕ) :
    (cast rfl (show n + n = n + (0 + n) by omega) (nestedCup n)).comp
      ((id n).tensor ((nestedCup m).tensor (id n))) =
      cast rfl (show (n + m) + (n + m) = n + (m + m + n) by omega) (nestedCup (n + m)) := by
  have h := congrArg (verticalReflect (n + (m + m + n)) 0)
    (id_tensor_nestedCap_comp_nestedCap n m)
  simpa [verticalReflect_comp, cast_verticalReflect, verticalReflect_tensor,
    verticalReflect_id, verticalReflect_nestedCap] using h

end NestedCupsCaps

end TLDiagram

end TauCeti
