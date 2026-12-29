/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# Vector action of the floor subgroups `𝒩_{<l}` and `H_l`

An element of `𝒩_{<l} = TauCeti.unipotentBelow ϱ T l` agrees with `1` on every entry whose column
has collapsed level at most that of the row, so outside the rows `e_c` with `c < l` it fixes every
vector vanishing at `e*_c` for `c < l` (`TauCeti.mulVec_apply_of_mem_unipotentBelow`).

An element of `H_l = TauCeti.floorFixingSubgroup ϱ T l` does not change the coordinates of a vector
at `e_a` and `e*_a` for `a < l` (`TauCeti.mulVec_apply_inl_of_mem_floorFixingSubgroup`,
`TauCeti.mulVec_apply_eStar_of_mem_floorFixingSubgroup`), and `H_l` normalises `𝒩_{<l}`
(`TauCeti.conj_mem_unipotentBelow_of_mem_floorFixingSubgroup`). Conjugation of `𝒩_{<l}` by
`H_{l+1}` preserves the superdiagonal frame entries and their sum `σ₀`
(`TauCeti.conj_apply_besselFrame_castSucc_succ_of_mem_floorFixingSubgroup`,
`TauCeti.besselSimpleRootSum_conj_of_mem_floorFixingSubgroup`). An element of `H_ϱ`, which fixes
every hyperbolic pair, is determined by its middle block
(`TauCeti.eq_iff_toBlocks₂₂_toBlocks₁₁_eq_of_mem_floorFixingSubgroup`).

The group `H_{l+1}` normalises `𝒩_l = TauCeti.floorUnipotent ϱ T l`
(`TauCeti.conj_mem_floorUnipotent`). On `𝒩_a` the entries just above the diagonal of the frame block
vanish except for the entry `(e_a, f_{a+1})`
(`TauCeti.apply_besselFrame_castSucc_besselFrame_succ_eq_zero_of_mem_floorUnipotent_of_ne`), which
is therefore their sum `σ₀` (`TauCeti.besselSimpleRootSum_of_mem_floorUnipotent`).

## Attribution

The statements on `H_l` are adapted from leanprover-community/riemann-hypothesis at commit
bc0e48a9c6 (Apache 2.0, descended from https://github.com/lsernau/grh-lean), files
`src/New/Spanning/Frames/Depth.lean`
(`New.Floors.mulVec_apply_inl_of_mem_floorGroup`) and
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`
(`New.Floors.FloorGroups.conj_mem_unipotentBelow`, `New.Floors.FloorGroups.superdiag_conj_eq`);
that an element of `H_ϱ` is determined by its middle block is a step of
`New.Filling.link_weylElem_mul_eq_iff` in `src/New/Spanning/Unfolding/Link.lean` there.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- An element `ν` of `𝒩_{<l}` does not change the entries, outside the rows `e_c` with `c < l`,
of a vector vanishing at the `e*_c` with `c < l`. -/
theorem mulVec_apply_of_mem_unipotentBelow {l : ℕ} {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ unipotentBelow ϱ T l) {w : BesselIndex ϱ κ → R}
    (hw : ∀ c : Fin ϱ, (c : ℕ) < l → w (.inr (.inr c)) = 0) {i : BesselIndex ϱ κ}
    (hi : ∀ c : Fin ϱ, (c : ℕ) < l → i ≠ .inl c) : (ν.val.val *ᵥ w) i = w i := by
  -- Outside the rows `e_c`, `c < l`, row `i` has collapsed level at least `ϱ`, while the support
  -- of `w` has collapsed level at most `ϱ`, so row `i` of `ν` agrees with `1` on the support.
  have hi_lvl : ϱ ≤ if besselFloor i < l then splitLevel i else ϱ := by
    split_ifs with hfi
    · by_contra hlt
      obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.1 hlt) le_rfl
      rw [besselFloor_inl] at hfi
      exact hi c hfi rfl
    · exact le_rfl
  have hrow (j : BesselIndex ϱ κ) : ν.val.val i j * w j = (1 : Matrix _ _ R) i j * w j := by
    by_cases hj : w j = 0
    · rw [hj, mul_zero, mul_zero]
    have hj_lvl : (if besselFloor j < l then splitLevel j else ϱ) ≤ ϱ := by
      split_ifs with hfj
      · by_contra hlt
        obtain ⟨c, rfl⟩ := exists_eq_eStar_of_lt_splitLevel (not_le.1 hlt)
        rw [besselFloor_eStar] at hfj
        exact hj (hw c hfj)
      · exact le_rfl
    rw [mem_unipotentBelow.1 hν i j (hj_lvl.trans hi_lvl)]
  calc (ν.val.val *ᵥ w) i = ∑ j, ν.val.val i j * w j := Matrix.mulVec_apply_eq_sum _ _ _
    _ = ∑ j, (1 : Matrix _ _ R) i j * w j := Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = w i := by simp [Matrix.one_apply]

/-- An element of `H_l` does not change the coordinate at `e_a`, `a < l`, of a vector. -/
theorem mulVec_apply_inl_of_mem_floorFixingSubgroup {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) {a : Fin ϱ} (ha : (a : ℕ) < l) (v : BesselIndex ϱ κ → R) :
    (((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ v) (.inl a) =
      v (.inl a) := by
  simp only [mulVec, dotProduct, apply_inl_row_of_mem_floorFixingSubgroup hs ha]
  exact congrFun (one_mulVec v) _

/-- An element of `H_l` does not change the coordinate at `e*_a`, `a < l`, of a vector. -/
theorem mulVec_apply_eStar_of_mem_floorFixingSubgroup {l : ℕ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T l) {a : Fin ϱ} (ha : (a : ℕ) < l) (v : BesselIndex ϱ κ → R) :
    (((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ v)
      (.inr (.inr a)) = v (.inr (.inr a)) := by
  simp only [mulVec, dotProduct, apply_eStar_of_mem_floorFixingSubgroup hs ha]
  exact congrFun (one_mulVec v) _

/-- An element of `H_ϱ` is determined by its middle block: it is `diag(1, σ₀, 1)`. -/
theorem eq_iff_toBlocks₂₂_toBlocks₁₁_eq_of_mem_floorFixingSubgroup
    {σ τ : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T ϱ) (hτ : τ ∈ floorFixingSubgroup ϱ T ϱ) :
    σ = τ ↔ ((σ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).toBlocks₂₂.toBlocks₁₁ =
      ((τ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).toBlocks₂₂.toBlocks₁₁ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hmid ↦ Subtype.ext <| Units.ext ?_⟩
  ext i j
  rcases i with a | i | a
  · rw [apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt,
      apply_inl_row_of_mem_floorFixingSubgroup hτ a.isLt]
  · rcases j with b | j | b
    · rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ (.inl b) (by simp),
        (mem_floorFixingSubgroup ϱ T).1 hτ _ (.inl b) (by simp)]
    · exact congrFun₂ hmid i j
    · rw [(mem_floorFixingSubgroup ϱ T).1 hσ _ (.inr (.inr b)) (by simp),
        (mem_floorFixingSubgroup ϱ T).1 hτ _ (.inr (.inr b)) (by simp)]
  · rw [apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt,
      apply_eStar_of_mem_floorFixingSubgroup hτ a.isLt]

/-- **`H_l` normalises `𝒩_{<l}`.** -/
theorem conj_mem_unipotentBelow_of_mem_floorFixingSubgroup {l : ℕ}
    {s ν : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l)
    (hν : ν ∈ unipotentBelow ϱ T l) : s * ν * s⁻¹ ∈ unipotentBelow ϱ T l := by
  have h_block {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l) :
      (s : GL (BesselIndex ϱ κ) R) ∈ blockTriangularGroup R
        fun i : BesselIndex ϱ κ ↦ if besselFloor i < l then splitLevel i else ϱ := by
    refine mem_blockTriangularGroup_iff.2 fun i j hij ↦ ?_
    have h_ne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hij
    rw [← Matrix.one_apply_ne h_ne]
    by_cases hj : besselFloor j < l
    · exact (mem_floorFixingSubgroup ϱ T).1 hs i j hj
    · -- `i` has floor below `l` and level above `ϱ`, so it is some `e*_a` with `a < l`
      have hi : besselFloor i < l := by
        by_contra hi
        simp [hi, hj] at hij
      simp only [hi, hj, ite_true, ite_false] at hij
      obtain ⟨a, rfl⟩ := exists_eq_eStar_of_lt_splitLevel hij
      exact apply_eStar_of_mem_floorFixingSubgroup hs (by simpa using hi) j
  have h := conj_mem_unitriangularSubgroup (h_block (inv_mem hs))
    ((mem_unitriangularSubgroup _).2 (blockUnitriangular_iff_forall_le.2 (mem_unipotentBelow.1 hν)))
  rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at h
  refine mem_unipotentBelow.2 fun i k hik ↦ ?_
  simpa using h i k hik

/-- Conjugating `g ∈ 𝒩_{<l}` by `s ∈ H_{l+1}` preserves every superdiagonal entry
`(f_a, f_{a+1})` on the frame.

Adapted from `New.Floors.FloorGroups.superdiag_conj_eq` in
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean` of `leanprover-community/riemann-hypothesis`
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, descended from
https://github.com/lsernau/grh-lean). -/
theorem conj_apply_besselFrame_castSucc_succ_of_mem_floorFixingSubgroup {l : ℕ}
    {s g : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T (l + 1)) (hg : g ∈ unipotentBelow ϱ T l) (a : Fin ϱ) :
    (((s * g * s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (besselFrame a.castSucc) (besselFrame a.succ) =
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (besselFrame a.castSucc) (besselFrame a.succ) := by
  by_cases ha : (a : ℕ) < l
  · have hs_inv : (((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R)) ∈
        columnRowFixingSubgroup R {j | besselFloor j < l + 1} ∅ :=
      mem_columnRowFixingSubgroup_iff.2
        ⟨fun j hj i ↦ (mem_floorFixingSubgroup ϱ T).1 (inv_mem hs) i j hj, fun _ h ↦ h.elim⟩
    have h_right := mul_coe_apply_of_mem_columnRowFixingSubgroup hs_inv
      (((s * g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (besselFrame a.castSucc) (j := besselFrame a.succ)
      (by simpa [besselFloor_besselFrame] using Nat.succ_lt_succ ha)
    have h_left := mulVec_apply_inl_of_mem_floorFixingSubgroup hs (a := a) (by omega)
      (fun k ↦ ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        k (besselFrame a.succ))
    rw [Subgroup.coe_mul, Units.val_mul, h_right, Subgroup.coe_mul, Units.val_mul,
      besselFrame_castSucc]
    simpa only [mulVec, dotProduct, Matrix.mul_apply] using h_left
  · have hs' : s ∈ floorFixingSubgroup ϱ T l := floorFixingSubgroup_antitone l.le_succ hs
    have hconj : s * g * s⁻¹ ∈ unipotentBelow ϱ T l :=
      conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hs' hg
    have h_not_lt : ¬ (besselFloor (besselFrame (κ := κ) a.castSucc) < l) := by
      rw [besselFloor_besselFrame]
      exact ha
    have h_ge : (if besselFloor (besselFrame (κ := κ) a.succ) < l
          then splitLevel (besselFrame (κ := κ) a.succ) else ϱ) ≤
        if besselFloor (besselFrame (κ := κ) a.castSucc) < l
          then splitLevel (besselFrame (κ := κ) a.castSucc) else ϱ := by
      simp only [h_not_lt, ↓reduceIte]
      split_ifs
      · rw [splitLevel_besselFrame]
        exact Nat.le_of_lt_succ a.succ.isLt
      · exact le_rfl
    rw [(mem_unipotentBelow.1 hconj) _ _ h_ge, (mem_unipotentBelow.1 hg) _ _ h_ge]

/-- Conjugating `g ∈ 𝒩_{<l}` by `s ∈ H_{l+1}` preserves the simple root sum `σ₀`. -/
theorem besselSimpleRootSum_conj_of_mem_floorFixingSubgroup {l : ℕ}
    {s g : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T (l + 1))
    (hg : g ∈ unipotentBelow ϱ T l) :
    besselSimpleRootSum (s * g * s⁻¹) = besselSimpleRootSum g := by
  rw [besselSimpleRootSum_def, besselSimpleRootSum_def]
  exact Finset.sum_congr rfl fun a _ ↦
    conj_apply_besselFrame_castSucc_succ_of_mem_floorFixingSubgroup hs hg a

/-- `H_{l+1}` normalises `𝒩_l`. -/
theorem conj_mem_floorUnipotent {l : ℕ} {s n : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorFixingSubgroup ϱ T (l + 1)) (hn : n ∈ floorUnipotent ϱ T l) :
    s * n * s⁻¹ ∈ floorUnipotent ϱ T l := by
  obtain ⟨hH, hU⟩ := mem_floorUnipotent.1 hn
  have hs' : s ∈ floorFixingSubgroup ϱ T l := floorFixingSubgroup_antitone (Nat.le_succ _) hs
  exact mem_floorUnipotent.2 ⟨mul_mem (mul_mem hs' hH) (inv_mem hs'),
    conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hs hU⟩

/-- For `s ∈ 𝒩_a` and `b ≠ a`, the entry `(f_b, f_{b+1})` of `s`, just above the diagonal of the
frame block, is `0`. -/
theorem apply_besselFrame_castSucc_besselFrame_succ_eq_zero_of_mem_floorUnipotent_of_ne
    {a b : Fin ϱ} {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a)
    (hba : b ≠ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (besselFrame b.castSucc) (besselFrame b.succ) = 0 := by
  obtain ⟨hH, hU⟩ := mem_floorUnipotent.1 hs
  have h_ne : besselFrame (κ := κ) b.castSucc ≠ besselFrame b.succ :=
    besselFrame_injective.ne (Fin.castSucc_lt_succ (i := b)).ne
  rcases lt_or_gt_of_ne hba with hlt | hgt
  · -- the row `f_b = e_b`, `b < a`, is that of `1`
    exact (apply_row_of_mem_floorFixingSubgroup a.isLt.le hH (by simpa using hlt) _).trans
      (Matrix.one_apply_ne h_ne)
  · -- both basis vectors have floor above `a`, where `𝒩_{<a+1}` agrees with `1`
    refine (mem_unipotentBelow.1 hU _ _ ?_).trans (Matrix.one_apply_ne h_ne)
    have h₁ : ¬besselFloor (besselFrame (κ := κ) b.succ) < a + 1 := by
      rw [besselFloor_besselFrame]
      simp only [Fin.val_succ]
      omega
    have h₂ : ¬besselFloor (besselFrame (κ := κ) b.castSucc) < a + 1 := by
      rw [besselFloor_besselFrame]
      simp only [Fin.val_castSucc]
      omega
    simp only [h₁, h₂, ite_false, le_refl]

/-- On `𝒩_a` the sum `σ₀` of the entries just above the diagonal of the frame block is its entry
`(e_a, f_{a+1})`. -/
theorem besselSimpleRootSum_of_mem_floorUnipotent {a : Fin ϱ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorUnipotent ϱ T a) :
    besselSimpleRootSum s =
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a)
        (besselFrame a.succ) := by
  rw [besselSimpleRootSum_def, Finset.sum_eq_single a
    (fun b _ hba ↦
      apply_besselFrame_castSucc_besselFrame_succ_eq_zero_of_mem_floorUnipotent_of_ne hs hba)
    (by simp), besselFrame_castSucc]

end TauCeti
