/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Monoidal
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Associativity
import all TauCeti.Combinatorics.PlanarMatching.Tensor
import all TauCeti.Combinatorics.PlanarMatching.Rigid
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Corner-dragging is composition with a cup

Dragging the bottom-right corner of a Temperley–Lieb diagram `f : n + 1 → m` up to the top
boundary, `TauCeti.TLDiagram.dragRight n m f : n → m + 1`, relabels no boundary point. This file
proves that it is the composite of `f` with the cup of the self-duality of a single strand:

`dragRight n m f = (𝟙_n ⊗ cup) ≫ (f ⊗ 𝟙_1)`,

with no circle closed (`TauCeti.TLDiagram.dragRight_eq_comp`). Dually, dragging the top-right
corner down is composing with a cap (`TauCeti.TLDiagram.dragRight_symm_eq_comp`), and on the left
dragging the bottom-left corner up or the top-left corner down is composing with a cup or a cap on
the left (`TauCeti.TLDiagram.dragLeft_eq_comp`, `TauCeti.TLDiagram.dragLeft_symm_eq_comp`). This is
Frobenius reciprocity for the self-duality of one strand, read on diagrams: the bijections between
the morphisms `n + 1 → m` and `n → m + 1` given by composing with cups and caps are the
corner-dragging relabellings.

The formulas come from naturality of the drag in the far boundary (`dragRight_comp`,
`dragRight_symm_comp`, `dragLeft_comp`, `dragLeft_symm_comp`): dragging a corner of `f ≫ g` drags
the corner of `f` and lets the dragged point pass `g` along a straight strand. Applied to `f` the
identity diagram, whose dragged version is a cup or a cap next to straight strands
(`dragRight_id`, `dragRight_symm_id`, `dragLeft_id`, `dragLeft_symm_id`), naturality gives the
formulas. The statements for the bottom corners are computed on partner functions; those for the
top corners follow from them by vertical reflection, which exchanges the drag of a bottom corner
with that of the top corner above it and is monoidal (`TauCeti.TLDiagram.verticalReflect_tensor`).
The same statements in the diagram category `TauCeti.TLDiagCat` are
`TauCeti.TLDiagCat.Hom.mk_dragRight`, `TauCeti.TLDiagCat.Hom.mk_dragRight_symm`,
`TauCeti.TLDiagCat.Hom.mk_dragLeft` and `TauCeti.TLDiagCat.Hom.mk_dragLeft_symm`.

## Main results

* `TauCeti.TLDiagram.dragRight_comp`, `TauCeti.TLDiagram.dragRight_symm_comp`,
  `TauCeti.TLDiagram.dragLeft_comp`, `TauCeti.TLDiagram.dragLeft_symm_comp`: corner-dragging is
  natural in the boundary it does not touch, and so is dragging several points
  (`TauCeti.TLDiagram.dragRightN_comp`, `TauCeti.TLDiagram.dragLeftN_comp`).
* `TauCeti.TLDiagram.dragRight_id`, `TauCeti.TLDiagram.dragRight_symm_id`,
  `TauCeti.TLDiagram.dragLeft_id`, `TauCeti.TLDiagram.dragLeft_symm_id`: dragging a corner of the
  identity diagram.
* `TauCeti.TLDiagram.dragRight_eq_comp`, `TauCeti.TLDiagram.dragRight_symm_eq_comp`,
  `TauCeti.TLDiagram.dragLeft_eq_comp`, `TauCeti.TLDiagram.dragLeft_symm_eq_comp`: dragging a
  corner is composing with a cup or a cap.
* `TauCeti.TLDiagCat.Hom.mk_dragRight`, `TauCeti.TLDiagCat.Hom.mk_dragRight_symm`,
  `TauCeti.TLDiagCat.Hom.mk_dragLeft`, `TauCeti.TLDiagCat.Hom.mk_dragLeft_symm`: the same formulas
  with the unitors and whiskerings of the monoidal category `TLDiagCat`.

## Implementation notes

The composites for the bottom corners are computed on partner functions, with the machinery of
`TauCeti.Combinatorics.PlanarMatching.Associativity` and
`TauCeti.Combinatorics.PlanarMatching.Tensor` and the partner functions of nested matchings from
`TauCeti.Combinatorics.PlanarMatching.Rigid`, imported with `import all`. In the juxtaposition of
a dragged diagram with a diagram next to a straight strand, the straight strand is a single arc
inserted next to the glued boundary. Gluing the other pairs does not see it, and the last
contraction pulls it straight, as for the nested blocks of
`TauCeti.Combinatorics.PlanarMatching.Glue`. For the bottom-left corner the dragged diagram is a
rotation of `f`, and gluing commutes with the rotation as long as the glued pairs avoid the seam
of the rotation.

The statements on the right write the cup `(id n).tensor cup : TLDiagram (n + 0) (n + 2)` where a
diagram `n → n + 1 + 1` is expected: the numbers of points agree by definition, as `n + 0` reduces
to `n` and `n + 2` to `n + 1 + 1`, just as in the strict monoidal category `TLDiagCat` the tensor
product of objects adds their numbers of points. On the left the numbers of points `1 + n` and
`n + 1` differ syntactically, and the statements transport along `TauCeti.TLDiagram.cast`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

namespace TauCeti

namespace TLDiagram

open PlanarMatching

/-! ### Partner functions next to a single arc -/

private theorem pv_nested_one_zero : pv (nested 1) 0 = 1 := pv_nested 1 (by omega)

private theorem pv_nested_one_one : pv (nested 1) 1 = 0 := pv_nested 1 (by omega)

/-- A single arc inserted after the first `a` points of a matching `G` is a nested block of one
arc inserted there. -/
private theorem isNestedInsert_insertBlock_nested_one {a b : ℕ} (G : PlanarMatching (a + b)) :
    IsNestedInsert (G.insertBlock (nested 1)) G a 1 where
  card_eq := by omega
  le := by omega
  block s hs := by
    rw [pv_insertBlock, insFn_add _ _ (by omega), pv_nested 1 (by omega)]
    omega
  outside q _ := by rw [pv_insertBlock, insFn_ins]

/-- **Pulling a strand straight from the left.** Joining a point `c` to the first point of a
single arc inserted right after it gives back the partner function, and closes no circle. -/
private theorem contractFn_insFn_succ_nested {N : ℕ} (G : PlanarMatching N) {c : ℕ} (hc : c < N) :
    contractFn c (insFn (c + 1) 2 (pv G) (pv (nested 1))) = pv G ∧
      circleInd c (insFn (c + 1) 2 (pv G) (pv (nested 1))) = 0 := by
  set G' := PlanarMatching.cast (show N = c + 1 + (N - (c + 1)) by omega) G
  obtain ⟨h, hne⟩ := ((isNestedInsert_insertBlock_nested_one G').cast
    (K' := N + 2) (by omega)).contract_left ⟨c, by omega⟩ rfl rfl
  set X := PlanarMatching.cast (show c + 1 + 2 + (N - (c + 1)) = N + 2 by omega)
    (G'.insertBlock (nested 1))
  have hx : pv X = insFn (c + 1) 2 (pv G) (pv (nested 1)) := by
    rw [pv_cast_eq, pv_insertBlock, pv_cast_eq]
  have hX : contractFn c (pv X) = pv (X.contract ⟨c, by omega⟩) :=
    (pv_contract_eq (k := N) X ⟨c, by omega⟩).symm
  rw [← hx, hX, h.eq_cast, pv_cast_eq, pv_cast_eq]
  exact ⟨rfl, ite_eq_right hne⟩


/-! ### Inverse rotation of partner functions -/

/-- The number of the point after `q` on a circle of `K` points. -/
private def incN (K q : ℕ) : ℕ := if q + 1 = K then 0 else q + 1

/-- The number of the point before `r` on a circle of `K` points. -/
private def decN (K r : ℕ) : ℕ := if r = 0 then K - 1 else r - 1

/-- The partner function of the inverse rotation of a matching of `K` points with partner function
`φ`: every label decreases by one modulo `K`. -/
private def rotDownFn (K : ℕ) (φ : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q < K then decN K (φ (incN K q)) else q

/-- The partner function of the inverse rotation of a planar matching. -/
private theorem pv_rotate_symm {K : ℕ} (x : PlanarMatching K) :
    pv ((PlanarMatching.rotate K).symm x) = rotDownFn K (pv x) := by
  funext q
  rw [rotDownFn]
  split_ifs with hq
  · set i : Fin K := ⟨q, hq⟩
    have h : ((PlanarMatching.rotate K).symm x).val.val i =
        (finRotate K).symm (x.val.val (finRotate K i)) := by
      rw [coe_rotate_symm_apply, PerfectMatching.congr_val_apply, Equiv.symm_symm]
    set b := (finRotate K).symm (x.val.val (finRotate K i))
    have h₁ : ((finRotate K i : Fin K) : ℕ) = incN K q := (Fin.coe_finRotate_eq_ite i).trans rfl
    have h₂ : ((finRotate K b : Fin K) : ℕ) = incN K b := (Fin.coe_finRotate_eq_ite b).trans rfl
    rw [Equiv.apply_symm_apply] at h₂
    rw [pv_of_lt _ hq, h, ← h₁, pv_coe, h₂]
    have hb := b.isLt
    clear_value b
    generalize (b : ℕ) = c at hb ⊢
    simp only [decN, incN]
    split_ifs <;> first | omega | contradiction
  · exact pv_of_le _ (by omega)

private theorem rotDownFn_of_lt {K q : ℕ} (φ : ℕ → ℕ) (hq : q < K) :
    rotDownFn K φ q = decN K (φ (incN K q)) := ite_eq_left hq

/-- Contracting a pair of consecutive points away from the seam commutes with the inverse
rotation. -/
private theorem contractFn_rotDownFn {K a : ℕ} (x : PlanarMatching K) (ha : a + 3 ≤ K) :
    contractFn a (rotDownFn K (pv x)) = rotDownFn (K - 2) (contractFn (a + 1) (pv x)) ∧
      circleInd a (rotDownFn K (pv x)) = circleInd (a + 1) (pv x) := by
  have hlt : ∀ q < K, pv x q < K := fun q hq => pv_lt x hq
  have hRa : rotDownFn K (pv x) a = decN K (pv x (a + 1)) := by
    rw [rotDownFn_of_lt _ (by omega), incN, ite_eq_right (by omega)]
  have hRa₁ : rotDownFn K (pv x) (a + 1) = decN K (pv x (a + 1 + 1)) := by
    rw [rotDownFn_of_lt _ (by omega), incN, ite_eq_right (by omega)]
  have hdec : ∀ w < K, ∀ v, v + 1 < K → (decN K w = v ↔ w = v + 1) := fun w hw v hv => by
    simp only [decN]; split_ifs <;> omega
  have key : ∀ w < K, rejoin (rotDownFn K (pv x)) a (decN K w) =
      decN K (rejoin (pv x) (a + 1) w) := fun w hw => by
    rcases (show w = a + 1 ∨ w = a + 1 + 1 ∨ (w ≠ a + 1 ∧ w ≠ a + 1 + 1) by omega) with
      h | h | ⟨h₁, h₂⟩
    · rw [rejoin_of_eq_left _ ((hdec w hw a (by omega)).mpr h), rejoin_of_eq_left _ h, hRa₁]
    · rw [rejoin_of_eq_right _ ((hdec w hw (a + 1) (by omega)).mpr h), rejoin_of_eq_right _ h,
        hRa]
    · rw [rejoin_of_ne _ (fun h => h₁ ((hdec w hw a (by omega)).mp h))
        (fun h => h₂ ((hdec w hw (a + 1) (by omega)).mp h)), rejoin_of_ne _ h₁ h₂]
  refine ⟨funext fun q => ?_, ?_⟩
  · rw [contractFn_apply]
    by_cases hq : q < K - 2
    · have hs : incN K (skipN a q) = skipN (a + 1) (incN (K - 2) q) := by
        simp only [incN, skipN]; split_ifs <;> omega
      have hsk : skipN (a + 1) (incN (K - 2) q) < K := by
        simp only [incN, skipN]; split_ifs <;> omega
      have hr := rejoin_ne x (c := a + 1) (q := incN (K - 2) q) (by omega)
      have hw := hlt _ hsk
      rw [rotDownFn_of_lt _ (show skipN a q < K by simp only [skipN]; split_ifs <;> omega), hs,
        key _ hw, rotDownFn_of_lt _ hq, contractFn_apply]
      have hrK : rejoin (pv x) (a + 1) (pv x (skipN (a + 1) (incN (K - 2) q))) < K := by
        simp only [rejoin]
        split_ifs
        · exact hlt _ (by omega)
        · exact hlt _ (by omega)
        · exact hw
      generalize rejoin (pv x) (a + 1) (pv x (skipN (a + 1) (incN (K - 2) q))) = r at hr hrK
      simp only [decN, unskipN]
      split_ifs <;> omega
    · rw [skipN_of_le (by omega), rotDownFn, ite_eq_right (by omega), rejoin_of_ne _ (by omega)
        (by omega), unskipN_of_le (by omega), rotDownFn, ite_eq_right hq]
      omega
  · have h₁ := hlt (a + 1) (by omega)
    simp only [circleInd, hRa, decN]
    split_ifs <;> omega

/-- Gluing a block of nested pairs away from the seam commutes with the inverse rotation. -/
private theorem glueFn_rotDownFn (c : ℕ) :
    ∀ (j K : ℕ) (x : PlanarMatching K), c + 2 * j + 1 ≤ K →
      glueFn c j (rotDownFn K (pv x)) = rotDownFn (K - 2 * j) (glueFn (c + 1) j (pv x)) ∧
        glueCircles c j (rotDownFn K (pv x)) = glueCircles (c + 1) j (pv x)
  | 0, K, x, _ => ⟨rfl, rfl⟩
  | j + 1, K, x, hK => by
    obtain ⟨y, hy⟩ := exists_pv_eq_contractFn x (a := c + j + 1) (by omega)
    obtain ⟨h₁, h₂⟩ := contractFn_rotDownFn x (a := c + j) (by omega)
    obtain ⟨ih₁, ih₂⟩ := glueFn_rotDownFn c j (K - 2) y (by omega)
    simp only [glueFn, glueCircles]
    rw [h₁, ← hy, ih₁, h₂, ih₂, show K - 2 - 2 * j = K - 2 * (j + 1) by omega,
      show c + 1 + j = c + j + 1 by omega, ← hy]
    exact ⟨rfl, rfl⟩

/-- The values of the juxtaposition of an inversely rotated partner function `φ` on `k + 1` points
with a single arc around a partner function `ψ` on `M` points. -/
private theorem appendFn_rotDownFn_insFn_apply {k M : ℕ} (φ ψ : ℕ → ℕ) :
    let Φ := appendFn (k + 1) (1 + M + 1) (rotDownFn (k + 1) φ) (insFn 1 M (pv (nested 1)) ψ)
    (∀ q < k, Φ q = decN (k + 1) (φ (q + 1))) ∧ Φ k = decN (k + 1) (φ 0) ∧
      Φ (k + 1) = k + M + 2 ∧ (∀ t < M, Φ (k + 1 + 1 + t) = k + 2 + ψ t) ∧
      Φ (k + 1 + M + 1) = k + 1 := by
  refine ⟨fun q hq => ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · rw [appendFn_of_lt _ _ (by omega), rotDownFn_of_lt _ (by omega), incN,
      ite_eq_right (by omega)]
  · rw [appendFn_of_lt _ _ (by omega), rotDownFn_of_lt _ (by omega), incN, ite_eq_left rfl]
  · rw [appendFn_of_le_of_lt _ _ le_rfl (by omega), Nat.sub_self,
      (ins_of_lt (c := 1) (l := M) Nat.one_pos).symm, insFn_ins, pv_nested_one_zero,
      ins_of_le le_rfl]
    omega
  · rw [appendFn_of_le_of_lt _ _ (by omega) (by omega),
      show k + 1 + 1 + t - (k + 1) = 1 + t by omega, insFn_add _ _ ht]
    omega
  · rw [appendFn_of_le_of_lt _ _ (by omega) (by omega),
      show k + 1 + M + 1 - (k + 1) = ins 1 M 1 by rw [ins_of_le le_rfl]; omega, insFn_ins,
      pv_nested_one_one, ins_of_lt (by omega)]

/-- Joining the last point of an inversely rotated matching to the first point of a single arc
around a matching `ψ` pulls the strand straight: the result is the inverse rotation of the
juxtaposition, and no circle is closed. -/
private theorem contractFn_appendFn_rotDownFn {k M : ℕ} (x : PlanarMatching (k + 1))
    (y : PlanarMatching M) :
    contractFn k (appendFn (k + 1) (1 + M + 1) (rotDownFn (k + 1) (pv x))
        (insFn 1 M (pv (nested 1)) (pv y))) =
      rotDownFn (k + 1 + M) (appendFn (k + 1) M (pv x) (pv y)) ∧
    circleInd k (appendFn (k + 1) (1 + M + 1) (rotDownFn (k + 1) (pv x))
        (insFn 1 M (pv (nested 1)) (pv y))) = 0 := by
  obtain ⟨hΦlt, hΦk, hΦk₁, hΦmid, hΦend⟩ :=
    appendFn_rotDownFn_insFn_apply (k := k) (M := M) (pv x) (pv y)
  set Φ := appendFn (k + 1) (1 + M + 1) (rotDownFn (k + 1) (pv x))
    (insFn 1 M (pv (nested 1)) (pv y)) with hΦ
  have hx0 := pv_ne x (show 0 < k + 1 by omega)
  have hx0' := pv_lt x (show 0 < k + 1 by omega)
  refine ⟨funext fun q => ?_, ?_⟩
  · rw [contractFn_apply]
    rcases (show q < k ∨ (k ≤ q ∧ q < k + M) ∨ q = k + M ∨ k + M < q by omega) with
      hq | ⟨hq₁, hq₂⟩ | rfl | hq
    · have := pv_lt x (show q + 1 < k + 1 by omega)
      rw [skipN_of_lt hq, hΦlt q hq, rotDownFn_of_lt _ (by omega), incN, ite_eq_right (by omega),
        appendFn_of_lt _ _ (by omega)]
      generalize pv x (q + 1) = w at this
      simp only [rejoin, hΦk₁, hΦk, decN, unskipN]
      split_ifs <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, q = k + t := ⟨q - k, by omega⟩
      have := pv_lt y (show t < M by omega)
      rw [skipN_of_le hq₁, show k + t + 2 = k + 1 + 1 + t by omega, hΦmid t (by omega),
        rotDownFn_of_lt _ (by omega), incN, ite_eq_right (by omega),
        appendFn_of_le_of_lt _ _ (by omega) (by omega), show k + t + 1 - (k + 1) = t by omega]
      generalize pv y t = w at this
      simp only [rejoin, decN, unskipN]
      split_ifs <;> omega
    · rw [skipN_of_le (by omega), show k + M + 2 = k + 1 + M + 1 by omega, hΦend,
        rejoin_of_eq_right _ rfl, hΦk, rotDownFn_of_lt _ (by omega), incN, ite_eq_left (by omega),
        appendFn_of_lt _ _ (by omega)]
      generalize pv x 0 = w at hx0 hx0'
      simp only [decN, unskipN]
      split_ifs <;> omega
    · have h₁ : Φ (q + 2) = q + 2 := by rw [hΦ, appendFn_of_le _ _ (by omega)]
      rw [skipN_of_le (by omega), h₁, rejoin_of_ne _ (by omega) (by omega),
        unskipN_of_le (by omega), rotDownFn, ite_eq_right (by omega)]
      omega
  · simp only [circleInd, hΦk, decN]
    split_ifs <;> omega

variable {n m p : ℕ}

/-! ### Dragging the bottom-right corner -/

/-- **Dragging the bottom-right corner up is natural in the top boundary**: dragging the
bottom-right corner of a composite `f ≫ g` up is dragging that of `f` up and then stacking `g`,
with a straight strand on its right that carries the dragged point. -/
theorem dragRight_comp (f : TLDiagram (n + 1) m) (g : TLDiagram m p) :
    dragRight n p (f.comp g) = (dragRight n m f).comp (g.tensor (id 1)) := by
  set x := f.matching.append g.matching
  have hA : pv ((dragRight n m f).matching.append (g.tensor (id 1)).matching) =
      insFn (n + 1 + 2 * m) 2 (pv x) (pv (nested 1)) := by
    rw [pv_append_eq, pv_matching_tensor, matching_dragRight, pv_cast_eq, matching_id,
      show m + 1 + (p + 1) = m + p + (1 + 1) by omega,
      appendFn_insFn_right (K := n + (m + 1)) (K' := m + p) (c := m) (l := 1 + 1)
        (pv f.matching) (pv (nested 1)) (pv g.matching) (by omega)
        (fun q hq => by have := pv_lt f.matching (show q < n + 1 + m by omega); omega),
      pv_append_eq, show n + (m + 1) + m = n + 1 + 2 * m by omega,
      show n + (m + 1) = n + 1 + m by omega]
  have hB := glueFn_insFn_of_lt (c := n + 1) (l := 2) (pv (nested 1)) m (n + 1 + m + (m + p)) x
    (by omega)
  have hC := glueFn_add n 1 m (insFn (n + 1 + 2 * m) 2 (pv x) (pv (nested 1)))
  rw [← pv_glueMiddle] at hB
  obtain ⟨hD, hD'⟩ := contractFn_insFn_succ_nested (glueMiddle m x) (c := n) (by omega)
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_comp, pv_glueMiddle, hA, show m + 1 = 1 + m by omega, hC.1, hB.1]
    simp only [glueFn, Nat.add_zero]
    rw [hD, matching_dragRight, pv_cast_eq, matching_comp]
  · rw [circles_comp, circles_dragRight, circles_dragRight, circles_comp, circles_tensor,
      circles_id, glueMiddleCircles_eq (m + 1), hA, show m + 1 = 1 + m by omega, hC.2, hB.2, hB.1]
    simp only [glueCircles, Nat.add_zero]
    rw [hD', glueMiddleCircles_eq]
    rfl

/-- **Dragging the top-right corner down is natural in the bottom boundary**: dragging the
top-right corner of a composite `f ≫ g` down is stacking `g` with its top-right corner dragged
down on `f`, with a straight strand on its right that carries the dragged point. -/
theorem dragRight_symm_comp (f : TLDiagram n m) (g : TLDiagram m (p + 1)) :
    (dragRight n p).symm (f.comp g) = (f.tensor (id 1)).comp ((dragRight m p).symm g) := by
  -- Turning the diagrams upside down exchanges the two corner drags on the right.
  apply (verticalReflect (n + 1) p).injective
  rw [verticalReflect_dragRight_symm, verticalReflect_comp, dragRight_comp, verticalReflect_comp,
    verticalReflect_dragRight_symm, verticalReflect_tensor, verticalReflect_id]

/-- Dragging the bottom-right corner of the identity on `n + 1` strands up gives `n` straight
strands with a cup on their right. -/
theorem dragRight_id (n : ℕ) : dragRight n (n + 1) (id (n + 1)) = (id n).tensor cup := by
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_dragRight, matching_tensor, cup_matching, matching_id, matching_id,
      nested_insertBlock]
    simp only [pv_cast_eq]
  · simp

/-- Dragging the top-right corner of the identity on `n + 1` strands down gives `n` straight
strands with a cap on their right. -/
theorem dragRight_symm_id (n : ℕ) :
    (dragRight (n + 1) n).symm (id (n + 1)) = (id n).tensor cap := by
  apply (verticalReflect (n + 1 + 1) n).injective
  rw [verticalReflect_dragRight_symm, verticalReflect_id, dragRight_id]
  exact ((verticalReflect_tensor (id n) cap).trans
    (by rw [verticalReflect_id, verticalReflect_cap])).symm

/-- **Dragging the bottom-right corner up is composing with a cup**: for `f : n + 1 → m`, it is
the cup on the right of `n` straight strands followed by `f` next to a straight strand. -/
theorem dragRight_eq_comp (f : TLDiagram (n + 1) m) :
    dragRight n m f = ((id n).tensor cup).comp (f.tensor (id 1)) := by
  have h := dragRight_comp (id (n + 1)) f
  rw [id_comp] at h
  rw [h, dragRight_id]

/-- **Dragging the top-right corner down is composing with a cap**: for `g : n → m + 1`, it is
`g` next to a straight strand followed by the cap on the right of `m` straight strands. -/
theorem dragRight_symm_eq_comp (g : TLDiagram n (m + 1)) :
    (dragRight n m).symm g = (g.tensor (id 1)).comp ((id m).tensor cap) := by
  have h := dragRight_symm_comp g (id (m + 1))
  rw [comp_id] at h
  rw [h, dragRight_symm_id]

/-- **Dragging several points past the bottom-right corner is natural in the top boundary**:
dragging the last `k` bottom points of `f ≫ g` up past the bottom-right corner drags those of `f`,
and lets them pass `g` along `k` straight strands on its right. -/
theorem dragRightN_comp (k : ℕ) {a : ℕ} (f : TLDiagram (a + k) m) (g : TLDiagram m p) :
    dragRightN k (f.comp g) = (dragRightN k f).comp (g.tensor (id k)) := by
  induction k generalizing a with
  | zero => rw [dragRightN_zero, dragRightN_zero, tensor_id_zero]
  | succ k ih =>
    rw [dragRightN_succ, dragRightN_succ, ← cast_comp, ih, dragRight_comp,
      tensor_id_tensor_id_one]

/-! ### Dragging the bottom-left corner -/

/-- **Dragging the bottom-left corner up is natural in the top boundary**: dragging the
bottom-left corner of a composite `f ≫ g` up is dragging that of `f` up and then stacking `g`,
with a straight strand on its left that carries the dragged point. -/
theorem dragLeft_comp (f : TLDiagram (n + 1) m) (g : TLDiagram m p) :
    dragLeft n p (f.comp g) = (dragLeft n m f).comp
      (cast (Nat.add_comm 1 m) (Nat.add_comm 1 p) ((id 1).tensor g)) := by
  set x := f.matching.append g.matching
  have hA := contractFn_appendFn_rotDownFn (k := n + m) (M := m + p)
    (PlanarMatching.cast (show n + 1 + m = n + m + 1 by omega) f.matching) g.matching
  simp only [pv_cast_eq] at hA
  rw [show n + m + 1 = n + 1 + m by omega] at hA
  have hB := glueFn_rotDownFn n m (n + 1 + m + (m + p)) x (by omega)
  rw [pv_append_eq] at hB
  have hP : pv ((dragLeft n m f).matching.append
      (cast (Nat.add_comm 1 m) (Nat.add_comm 1 p) ((id 1).tensor g)).matching) =
      appendFn (n + 1 + m) (1 + (m + p) + 1) (rotDownFn (n + 1 + m) (pv f.matching))
        (insFn 1 (m + p) (pv (nested 1)) (pv g.matching)) := by
    rw [pv_append_eq, matching_cast, pv_cast_eq, pv_matching_tensor, matching_dragLeft,
      pv_cast_eq, pv_rotate_symm, matching_id, show n + (m + 1) = n + 1 + m by omega,
      show m + 1 + (p + 1) = 1 + (m + p) + 1 by omega]
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_comp, pv_glueMiddle, hP]
    simp only [glueFn]
    rw [hA.1, hB.1, matching_dragLeft, pv_cast_eq, pv_rotate_symm, matching_comp, pv_glueMiddle,
      pv_append_eq, show n + 1 + m + (m + p) - 2 * m = n + 1 + p by omega]
  · rw [circles_comp, circles_dragLeft, circles_dragLeft, circles_comp, circles_cast,
      circles_tensor, circles_id, glueMiddleCircles_eq (m + 1), hP]
    simp only [glueCircles]
    rw [hA.1, hA.2, hB.2, glueMiddleCircles_eq, pv_append_eq]
    omega

/-- Dragging the bottom-left corner of the identity on `n + 1` strands up gives a cup on the
left of `n` straight strands. -/
theorem dragLeft_id (n : ℕ) :
    dragLeft n (n + 1) (id (n + 1)) = cast (Nat.zero_add n) (by omega) (cup.tensor (id n)) := by
  ext : 1
  · apply eq_of_pv_eq
    rw [matching_dragLeft, pv_cast_eq, pv_rotate_symm, matching_cast, pv_cast_eq,
      pv_matching_tensor, cup_matching, matching_id, matching_id]
    funext q
    simp only [pv_nested_eq, rotDownFn, insFn, ins, decN, incN, nestedFn]
    split_ifs <;> omega
  · simp

/-- **Dragging the bottom-left corner up is composing with a cup**: for `f : n + 1 → m`, it is
the cup on the left of `n` straight strands followed by `f` next to a straight strand on its left,
up to the relabellings of the numbers of points. -/
theorem dragLeft_eq_comp (f : TLDiagram (n + 1) m) :
    dragLeft n m f = cast (Nat.zero_add n) rfl
      ((cup.tensor (id n)).comp (cast (by omega) (Nat.add_comm 1 m) ((id 1).tensor f))) := by
  have h := dragLeft_comp (id (n + 1)) f
  rw [id_comp, dragLeft_id, ← cast_cast (show 1 + (n + 1) = 2 + n by omega) rfl (by omega)
    (Nat.add_comm 1 m), cast_comp_cast] at h
  rw [h, ← cast_cast (show 1 + (n + 1) = 2 + n by omega) rfl rfl (Nat.add_comm 1 m), comp_cast,
    cast_cast]

/-- **Dragging the top-left corner down is natural in the bottom boundary**: dragging the
top-left corner of a composite `f ≫ g` down is stacking `g` with its top-left corner dragged down
on `f`, with a straight strand on its left that carries the dragged point. -/
theorem dragLeft_symm_comp (f : TLDiagram n m) (g : TLDiagram m (p + 1)) :
    (dragLeft n p).symm (f.comp g) =
      (cast (Nat.add_comm 1 n) (Nat.add_comm 1 m) ((id 1).tensor f)).comp
        ((dragLeft m p).symm g) := by
  -- Turning the diagrams upside down exchanges the two corner drags on the left.
  apply (verticalReflect (n + 1) p).injective
  rw [verticalReflect_dragLeft_symm, verticalReflect_comp, dragLeft_comp, verticalReflect_comp,
    verticalReflect_dragLeft_symm, verticalReflect_cast, verticalReflect_tensor, verticalReflect_id]

/-- Dragging the top-left corner of the identity on `n + 1` strands down gives a cap on the left
of `n` straight strands. -/
theorem dragLeft_symm_id (n : ℕ) :
    (dragLeft (n + 1) n).symm (id (n + 1)) =
      cast (by omega) (Nat.zero_add n) (cap.tensor (id n)) := by
  apply (verticalReflect (n + 1 + 1) n).injective
  rw [verticalReflect_dragLeft_symm, verticalReflect_id, dragLeft_id, verticalReflect_cast,
    verticalReflect_tensor, verticalReflect_cap, verticalReflect_id]

/-- **Dragging the top-left corner down is composing with a cap**: for `g : n → m + 1`, it is `g`
next to a straight strand on its left followed by the cap on the left of `m` straight strands, up
to the relabellings of the numbers of points. -/
theorem dragLeft_symm_eq_comp (g : TLDiagram n (m + 1)) :
    (dragLeft n m).symm g = cast (Nat.add_comm 1 n) rfl
      (((id 1).tensor g).comp (cast (by omega) (Nat.zero_add m) (cap.tensor (id m)))) := by
  have h := dragLeft_symm_comp g (id (m + 1))
  rw [comp_id, dragLeft_symm_id, ← cast_cast (show 2 + m = 1 + (m + 1) by omega) (Nat.zero_add m)
    (Nat.add_comm 1 (m + 1)) rfl, cast_comp_cast] at h
  exact h

/-- **Dragging several points past the bottom-left corner is natural in the top boundary**:
dragging the first `k` bottom points of `f ≫ g` up past the bottom-left corner drags those of `f`,
and lets them pass `g` along `k` straight strands on its left. -/
theorem dragLeftN_comp (k : ℕ) {a : ℕ} (f : TLDiagram (a + k) m) (g : TLDiagram m p) :
    dragLeftN k (f.comp g) =
      (dragLeftN k f).comp (cast (Nat.add_comm k m) (Nat.add_comm k p) ((id k).tensor g)) := by
  induction k generalizing m p with
  | zero =>
    simp only [dragLeftN_zero, id_zero_tensor, cast_cast, cast_refl, Equiv.refl_apply]
  | succ k ih =>
    rw [dragLeftN_succ, dragLeftN_succ]
    rw [dragLeft_comp, ih, ← comp_cast, cast_comp_eq_comp_cast, tensor_cast,
      show (id k).tensor ((id 1).tensor g) =
        cast (Nat.add_assoc k 1 m) (Nat.add_assoc k 1 p) ((id (k + 1)).tensor g) by
        rw [← id_tensor_id, tensor_assoc, cast_cast, cast_refl, Equiv.refl_apply]]
    simp only [cast_cast]

end TLDiagram

open CategoryTheory MonoidalCategory

namespace TLDiagCat

/-- **Corner-dragging in the diagram category, on the right**: the diagram `f : of (n + 1) ⟶ of m`
with its bottom-right corner dragged up is `f` precomposed with the cup on the right of `of n`. -/
theorem Hom.mk_dragRight (f : of (n + 1) ⟶ of m) :
    Hom.mk (TLDiagram.dragRight n m f.diagram) =
      (ρ_ (of n)).inv ≫ of n ◁ cup ≫ f ▷ of 1 := by
  ext1
  simp [rightUnitor_inv, TLDiagram.dragRight_eq_comp]

/-- The diagram `g : of n ⟶ of (m + 1)` with its top-right corner dragged down is `g` postcomposed
with the cap on the right of `of m`. -/
theorem Hom.mk_dragRight_symm (g : of n ⟶ of (m + 1)) :
    Hom.mk ((TLDiagram.dragRight n m).symm g.diagram) =
      g ▷ of 1 ≫ of m ◁ cap ≫ (ρ_ (of m)).hom := by
  ext1
  simp [rightUnitor_hom, TLDiagram.dragRight_symm_eq_comp]


/-- **Corner-dragging in the diagram category, on the left**: the diagram `f : of (n + 1) ⟶ of m`
with its bottom-left corner dragged up is `f` precomposed with the cup on the left of `of n`, up to
the identifications `of 2 ⊗ of n = of 1 ⊗ of (n + 1)` and `of 1 ⊗ of m = of (m + 1)`. -/
theorem Hom.mk_dragLeft (f : of (n + 1) ⟶ of m) :
    Hom.mk (TLDiagram.dragLeft n m f.diagram) =
      (λ_ (of n)).inv ≫ cup ▷ of n ≫ eqToHom (TLDiagCat.ext (by simp; omega)) ≫
        of 1 ◁ f ≫ eqToHom (TLDiagCat.ext (by simp; omega)) := by
  ext1
  simp [leftUnitor_inv, TLDiagram.dragLeft_eq_comp]

/-- The diagram `g : of n ⟶ of (m + 1)` with its top-left corner dragged down is `g` postcomposed
with the cap on the left of `of m`, up to the identifications `of (n + 1) = of 1 ⊗ of n` and
`of 1 ⊗ of (m + 1) = of 2 ⊗ of m`. -/
theorem Hom.mk_dragLeft_symm (g : of n ⟶ of (m + 1)) :
    Hom.mk ((TLDiagram.dragLeft n m).symm g.diagram) =
      eqToHom (TLDiagCat.ext (by simp; omega)) ≫ of 1 ◁ g ≫
        eqToHom (TLDiagCat.ext (by simp; omega)) ≫ cap ▷ of m ≫ (λ_ (of m)).hom := by
  ext1
  simp [leftUnitor_hom, TLDiagram.dragLeft_symm_eq_comp]

end TLDiagCat

end TauCeti
