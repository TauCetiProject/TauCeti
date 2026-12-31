/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Promotion.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.ShapeTriangle

/-!
# Promotion and evacuation on the triangle of shapes

Let `T` be a standard tableau with `n` cells. The diagram `T.shapeTriangle k j` is the shape of the
insertion tableau of the entries of `T` in `[k, j)`. This file computes the triangles of shapes of
the promotion `∂T` and of the evacuation `εT`, which are defined through linear extensions of the
poset of cells:

* the triangle of `∂T`, for `j < n`, is that of `T` without its first row: the diagram at `(k, j)`
  is that of `T` at `(k + 1, j + 1)`;
* the triangle of `εT` is the reflection of that of `T`: the diagram at `(k, j)` is that of `T` at
  `(n - j, n - k)`.

By the second statement, evacuation of linear extensions gives the tableau that Fomin describes by
reflecting the triangle, and it is the insertion tableau of the reverse complement of the reading
word of `T`.

## Implementation notes

The operator `τ_i` on linear extensions changes only one of the diagrams at `(0, 0), …, (0, n)`, the
one at `(0, i + 1)`. It becomes the other diagram between its two neighbours, if there is one. By
the local rule for the triangle of shapes, the operators `τ_0, …, τ_(n-2)`, applied in this order,
replace the diagrams at `(0, 1), …, (0, n - 1)` one after the other by those at
`(1, 2), …, (1, n)`. No slides of tableaux are used.

## Main results

* `TauCeti.StandardYoungTableau.shapeTriangle_promotion`: the triangle of the promotion.
* `TauCeti.StandardYoungTableau.shapeTriangle_evacuation`: the triangle of the evacuation.
* `TauCeti.StandardYoungTableau.toRows_evacuation`: evacuation by insertion of the reverse
  complement.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999), Appendix 1
  by S. Fomin, pp. 425--428 (the triangle of shapes, evacuation and the reverse complement).
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, §2 (the
  operators `τ_i`, promotion and evacuation).
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The files named here are in
  `EnumerativeCombinatorics/YoungTableau/Evacuation/`. There evacuation of tableaux is defined by
  slides, and `EnumerativeCombinatorics.evac_ofSSYT_entry` of `PosetEvacuation.lean` compares it
  with the evacuation of linear extensions by following the path of each slide.
  `TauCeti.StandardYoungTableau.evacuation_apply_lt_iff` corresponds to
  `EnumerativeCombinatorics.evac_entry_lt_iff` of `DeltaOperator.lean`, where the diagram is the set
  of cells of a tableau obtained by repeated slides, and
  `TauCeti.StandardYoungTableau.toRows_evacuation` to
  `EnumerativeCombinatorics.ofRows_rsk_permSharp_fst` of `PermSharpRSK.lean`. The proofs here are
  different.
-/

public section

namespace TauCeti.StandardYoungTableau

open List

variable {μ : YoungDiagram} {T U : StandardYoungTableau μ}

/-! ### The operators `τ_i` and the first row of the triangle -/

/-- For `j ≠ i + 1`, `τ_i` does not change the diagram at `(0, j)`. -/
private theorem shapeTriangle_zero_left_of_tau_of_ne {i j : ℕ}
    (hU : linearExtensionEquiv U = LinExt.tau (linearExtensionEquiv T) i) (hj : j ≠ i + 1) :
    U.shapeTriangle 0 j = T.shapeTriangle 0 j := by
  have h := LinExt.symm_val_tau_lt_iff_of_ne (linearExtensionEquiv T) hj
  simp only [← hU, coe_linearExtensionEquiv_apply, Equiv.symm_symm, toTableau_apply] at h
  ext c
  simp [h]

/-- If exactly the diagram at `(0, i + 1)` and `κ`, which may coincide, lie between the diagrams at
`(0, i)` and `(0, i + 2)`, then `τ_i` puts `κ` at `(0, i + 1)`. -/
private theorem shapeTriangle_zero_left_of_tau {i : ℕ}
    (hU : linearExtensionEquiv U = LinExt.tau (linearExtensionEquiv T) i) {κ : YoungDiagram}
    (h : ∀ ν, T.shapeTriangle 0 i ⋖ ν ∧ ν ⋖ T.shapeTriangle 0 (i + 2) ↔
      ν = T.shapeTriangle 0 (i + 1) ∨ ν = κ) :
    U.shapeTriangle 0 (i + 1) = κ := by
  have hi : i + 1 < μ.card := by
    by_contra! hi
    have hcov := ((h _).mpr (.inl rfl)).2
    rw [T.shapeTriangle_zero_left_of_card_le hi,
      T.shapeTriangle_zero_left_of_card_le (hi.trans (Nat.le_succ _))] at hcov
    exact hcov.ne rfl
  have hne {j : ℕ} (hj : j ≠ i + 1) := shapeTriangle_zero_left_of_tau_of_ne hU hj
  obtain hUT | hUκ := (h (U.shapeTriangle 0 (i + 1))).mp <| by
    rw [← hne (by omega), ← hne (by omega)]
    exact ⟨U.shapeTriangle_covBy_succ_right i.zero_le (by omega),
      U.shapeTriangle_covBy_succ_right (by omega) hi⟩
  swap
  · exact hUκ
  -- if `τ_i` changes nothing, the cell labelled `i` is smaller than the one labelled `i + 1`
  have hTU : U = T := eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j _ => by
    obtain rfl | hj := eq_or_ne j (i + 1)
    · exact hUT
    · exact hne hj
  have hlt := (LinExt.tau_eq_self_iff _ hi).mp (hTU ▸ hU).symm
  rw [coe_linearExtensionEquiv_apply] at hlt
  -- so the latter cannot be added first, and only one diagram lies in between
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  let S := (SkewStandardYoungTableau.botEquiv μ).symm T
  let a : Fin (μ.card - (⊥ : YoungDiagram).card) := ⟨i, by omega⟩
  let b : Fin (μ.card - (⊥ : YoungDiagram).card) := ⟨i + 1, by omega⟩
  have ha : (S.initialDiagram i).IsAddable (S.labeling.symm a) := S.isAddable_initialDiagram a
  have hb : (S.initialDiagram (i + 1)).IsAddable (S.labeling.symm b) := S.isAddable_initialDiagram b
  have hSa : (S.initialDiagram i).addCell (S.labeling.symm a) = S.initialDiagram (i + 1) :=
    S.addCell_initialDiagram a
  have hSb : (S.initialDiagram (i + 1)).addCell (S.labeling.symm b) = S.initialDiagram (i + 2) :=
    S.addCell_initialDiagram b
  have hκ := (h κ).mpr (.inr rfl)
  rw [← hSa] at hb hSb
  rw [shapeTriangle_zero_left, shapeTriangle_zero_left, ← hSb,
    ha.covBy_and_covBy_addCell_addCell_iff hb] at hκ
  obtain hκ | ⟨hκ, -⟩ := hκ
  · rw [hUT, hκ, shapeTriangle_zero_left, hSa]
  · refine absurd (hκ.mem_of_lt ?_) ha.notMem
    simpa only [S, a, b, SkewStandardYoungTableau.coe_labeling_symm_botEquiv_symm, Fin.cast_mk,
      Subtype.coe_lt_coe] using hlt

/-- The operators `τ_0, …, τ_(m-1)`, applied in this order, replace the diagrams at
`(0, 1), …, (0, m)` by those at `(1, 2), …, (1, m + 1)`. -/
private theorem shapeTriangle_zero_left_of_foldl_tau_range {m : ℕ} (hm : m < μ.card)
    (hU : linearExtensionEquiv U = (range m).foldl LinExt.tau (linearExtensionEquiv T)) (j : ℕ) :
    U.shapeTriangle 0 j =
      if j ≤ m then T.shapeTriangle 1 (j + 1) else T.shapeTriangle 0 j := by
  induction m generalizing U j with
  | zero =>
    obtain rfl : U = T := linearExtensionEquiv.injective hU
    obtain rfl | hj := j.eq_zero_or_pos
    · simp
    · simp [hj.ne']
  | succ m ih =>
    obtain ⟨V, hV⟩ := linearExtensionEquiv.surjective
      ((range m).foldl LinExt.tau (linearExtensionEquiv T))
    replace ih := ih (by omega) hV
    rw [range_succ, foldl_append, foldl_cons, foldl_nil, ← hV] at hU
    obtain rfl | hj := eq_or_ne j (m + 1)
    · rw [ite_eq_left le_rfl]
      refine shapeTriangle_zero_left_of_tau hU fun ν => ?_
      simpa [ih] using T.covBy_and_covBy_shapeTriangle_iff m.succ_pos hm ν
    · rw [shapeTriangle_zero_left_of_tau_of_ne hU hj, ih]
      exact if_congr (by omega) rfl rfl

/-- After the operators `τ_0, …, τ_(m-1)`, the triangle up to `j = m` is the given one without its
first row. -/
private theorem shapeTriangle_of_foldl_tau_range {m : ℕ} (hm : m < μ.card)
    (hU : linearExtensionEquiv U = (range m).foldl LinExt.tau (linearExtensionEquiv T)) (k : ℕ)
    {j : ℕ} (hj : j ≤ m) : U.shapeTriangle k j = T.shapeTriangle (k + 1) (j + 1) := by
  simp only [shapeTriangle_def]
  refine shapeTriangle_eq_shapeTriangle_add_of_forall_le (fun i hi => ?_) k hj
  simpa only [← shapeTriangle_def, ite_eq_left hi] using
    shapeTriangle_zero_left_of_foldl_tau_range hm hU i

/-- The operators of the word `(τ_0 ⋯ τ_(r-1)) (τ_0 ⋯ τ_(r-2)) ⋯ (τ_0)`, applied from left to right,
replace the diagram at `(0, j)`, for `j ≤ r + 1`, by the one at `(r + 1 - j, r + 1)`. -/
private theorem shapeTriangle_zero_left_of_foldl_tau_flatMap {r : ℕ} (hr : r < μ.card)
    (hU : linearExtensionEquiv U =
      ((range r).reverse.flatMap fun i => range (i + 1)).foldl LinExt.tau (linearExtensionEquiv T))
    (j : ℕ) :
    U.shapeTriangle 0 j =
      if j ≤ r + 1 then T.shapeTriangle (r + 1 - j) (r + 1) else T.shapeTriangle 0 j := by
  induction r generalizing T j with
  | zero =>
    obtain rfl : U = T := linearExtensionEquiv.injective hU
    obtain rfl | rfl | hj : j = 0 ∨ j = 1 ∨ 1 < j := by omega
    · simp
    · simp
    · simp [hj.not_ge]
  | succ r ih =>
    obtain ⟨V, hV⟩ := linearExtensionEquiv.surjective
      ((range (r + 1)).foldl LinExt.tau (linearExtensionEquiv T))
    rw [range_succ, reverse_append, reverse_singleton, singleton_append, flatMap_cons,
      foldl_append, ← hV] at hU
    rw [ih (by omega) hU]
    obtain hj | rfl | hj := lt_trichotomy j (r + 2)
    · rw [ite_eq_left (by omega), ite_eq_left (by omega),
        shapeTriangle_of_foldl_tau_range hr hV _ le_rfl, ← Nat.sub_add_comm (by omega)]
    · simp [shapeTriangle_zero_left_of_foldl_tau_range hr hV]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        shapeTriangle_zero_left_of_foldl_tau_range hr hV, ite_eq_right (by omega)]

/-! ### Promotion and evacuation -/

variable (T)

/-- **Promotion removes the first row of the triangle of shapes**: for `j` less than the number of
cells, the diagram at `(k, j)` in the triangle of `∂T` is the one at `(k + 1, j + 1)` in the
triangle of `T`. -/
@[simp]
theorem shapeTriangle_promotion (k : ℕ) {j : ℕ} (hj : j < μ.card) :
    (promotion μ T).shapeTriangle k j = T.shapeTriangle (k + 1) (j + 1) :=
  shapeTriangle_of_foldl_tau_range (m := μ.card - 1) (by omega)
    (by rw [linearExtensionEquiv_promotion, LinExt.promotion_apply]) k (by omega)

/-- **Evacuation reflects the triangle of shapes**: for a tableau `T` with `n` cells, the diagram at
`(k, j)` in the triangle of `εT` is the one at `(n - j, n - k)` in the triangle of `T`. -/
@[simp]
theorem shapeTriangle_evacuation (k j : ℕ) :
    (evacuation μ T).shapeTriangle k j = T.shapeTriangle (μ.card - j) (μ.card - k) := by
  obtain ⟨E, hE, -⟩ := T.existsUnique_shapeTriangle_reflect
  have hT : evacuation μ T = E := eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j hj => by
    have h := shapeTriangle_zero_left_of_foldl_tau_flatMap (T := T) (r := μ.card - 1) (by omega)
      (by rw [linearExtensionEquiv_evacuation, LinExt.evacuation_apply]) j
    rw [Nat.sub_add_cancel (by omega), ite_eq_left hj.le] at h
    rw [h, hE 0 j j.zero_le hj.le, Nat.sub_zero]
  rw [hT, shapeTriangle_eq_reflect_of_toRows_eq (forall_shapeTriangle_eq_reflect_iff.mp hE)]

/-- **Evacuation by insertion**: the rows of `εT` are those of the insertion tableau of the reverse
complement of the reading word of `T`, in which the letters `x` are replaced by `n - 1 - x` and the
result is read backwards. Here `n` is the number of cells. -/
theorem toRows_evacuation : (evacuation μ T).toRows =
    (robinsonSchensted (T.toRows.rowsKnuthReadingWord.map Fin.rev).reverse).1 :=
  forall_shapeTriangle_eq_reflect_iff.mp fun k j _ _ => T.shapeTriangle_evacuation k j

/-- **The labels of the promotion**: for `j` less than the number of cells, the cells labelled below
`j` in `∂T` are those of the diagram at `(1, j + 1)` in the triangle of `T`. -/
theorem promotion_apply_lt_iff (c : ↥μ.cells) {j : ℕ} (hj : j < μ.card) :
    (promotion μ T c : ℕ) < j ↔ (c : ℕ × ℕ) ∈ T.shapeTriangle 1 (j + 1) := by
  have h := congr((c : ℕ × ℕ) ∈ $(T.shapeTriangle_promotion 0 hj))
  rw [mem_shapeTriangle_zero_left, zero_add] at h
  simpa using h

/-- **The labels of the evacuation**: for a tableau `T` with `n` cells, the cells labelled below `j`
in `εT` are those of the diagram at `(n - j, n)` in the triangle of `T`. -/
theorem evacuation_apply_lt_iff (c : ↥μ.cells) (j : ℕ) :
    (evacuation μ T c : ℕ) < j ↔ (c : ℕ × ℕ) ∈ T.shapeTriangle (μ.card - j) μ.card := by
  have h := congr((c : ℕ × ℕ) ∈ $(T.shapeTriangle_evacuation 0 j))
  rw [mem_shapeTriangle_zero_left, Nat.sub_zero] at h
  simpa using h

end TauCeti.StandardYoungTableau
