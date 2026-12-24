/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Volume
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The rows of the unipotent Bessel group `U`

Let `U = TauCeti.besselU ϱ T` be the unipotent Bessel group of the split form with middle block
`T`, with its free entries (`Matrix.besselUFreeEntries`): the entries of the rows `e_a` at the free
positions, and the imaginary parts of the entries at `(e_a, e*_a)`.

Right multiplication by `g ∈ U` acts on the free entries by an affine map
(`TauCeti.besselUFreeEntries_coe_mul`). For invertible `T`, its linear part fixes the free entries
of the row `e_a` when the free entries of `g` vanish in the rows `e_b`, `b > a`, and the entries of
`g` at `(e_b, e*_b)`, `b > a`, are real; it fixes the imaginary part at `(e_a, e*_a)` when the free
entries of `g` vanish in the rows `e_b`, `b ≥ a`. Then right multiplication by `g` adds the free
entries of the row `e_a` of `g`, and its imaginary part at `(e_a, e*_a)`. The reason is that, by
the isometry relation `g J⁻¹ gᴴ = J⁻¹` (`TauCeti.val_mul_splitGram_inv_mul_conjTranspose`), such
a `g` agrees with `1` at the entries that the linear part reads
(`TauCeti.apply_eq_one_apply_of_forall_isBesselUFreePos`,
`TauCeti.apply_eStar_eq_one_apply_of_forall_isBesselUFreePos`).

For a finite type `ν` of places, the free entries of `u : ν → U` grouped by rows
(`TauCeti.besselURowFree`, `TauCeti.besselURowIm`) carry the product of the measures `μ_U` to
Lebesgue measure, for the split form of `diag(1_κ, -N)` with `N` real and nonzero. So a box of row
coordinates (`TauCeti.besselURowBox`) has the product of the volumes of its sides as its measure
(`TauCeti.measure_besselURowBox`). This is the setting of the reduction of `ν → U` modulo a
discrete subgroup row by row, from the last row up.

## Main definitions

* `TauCeti.besselURowCoords`: the free coordinates at all places, grouped by rows.
* `TauCeti.besselURowFree`, `TauCeti.besselURowIm`: the row coordinates of `u : ν → U`.
* `TauCeti.besselURowBox`: the box of row coordinates over given sides.

## Main results

* `TauCeti.apply_eq_one_apply_of_forall_isBesselUFreePos`,
  `TauCeti.apply_eStar_eq_one_apply_of_forall_isBesselUFreePos`: the entries of `g` read by the
  linear part of right multiplication on the row `e_a` are those of `1`.
* `TauCeti.besselUFreeEntries_mul_fst_eq_add`, `TauCeti.besselUFreeEntries_mul_snd_eq_add`: right
  multiplication adds the free entries of a row, and the imaginary part at `(e_a, e*_a)`.
* `TauCeti.besselURowFree_mul`, `TauCeti.besselURowIm_mul`: the same at all places.
* `TauCeti.eq_one_of_besselURowFree_eq_zero_of_besselURowIm_eq_zero`: an element of `ν → U`
  whose row coordinates all vanish is `1`, for the split form of `diag(1_κ, -N)` with `N ≠ 0`.
* `TauCeti.measurePreserving_besselURowCoords`,
  `TauCeti.measurePreserving_besselURowFree_besselURowIm`: the row coordinates preserve measure.
* `TauCeti.measurableSet_besselURowBox`: a box of row coordinates over measurable sides is
  measurable.
* `TauCeti.measure_besselURowBox`: the measure of a box of row coordinates is the product of the
  volumes of its sides.

## References

* The row additivity follows `New.Filling.besselU_mul_apply_eq_add`, and the row coordinates
  `New.Filling.rowCoords` and `New.Filling.measurePreserving_rowCoords`, in
  `src/New/Spanning/Unfolding/CutoffIntegral.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There they
  are stated for the measure `besselHaar` and the source's own free entries; here they are stated
  for `Matrix.besselUFreeEntries` and `TauCeti.besselUVolume`, and the row additivity is derived
  from the affine action `TauCeti.besselUFreeEntries_mul`.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

universe u v

section Rows

variable {ϱ : ℕ} {κ : Type u} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}

local notation "𝟙" => (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
local notation "mat[" g "]" =>
  ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ}

/-- The entry `(k, e_c)` of `G J Gᴴ = J`, for `J` the Gram matrix of a split form, when the row
`e_c` of `G` agrees with that of `1` off the columns `e*_d` and the columns `e_d` of `G` agree with
those of `1` in the row `k`. -/
private theorem apply_eStar_add_sum (hGJ : G * (splitGram ϱ T * Gᴴ) = splitGram ϱ T)
    {c : Fin ϱ} (hc_inl : ∀ d, G (.inl c) (.inl d) = 𝟙 (.inl c) (.inl d))
    (hc_mid : ∀ i, G (.inl c) (.inr (.inl i)) = 0) {k : BesselIndex ϱ κ}
    (hk : ∀ d, G k (.inl d) = 𝟙 k (.inl d)) :
    (∑ d, 𝟙 k (.inl d) * star (G (.inl c) (.inr (.inr d)))) +
        G k (.inr (.inr c)) =
      𝟙 k (.inr (.inr c)) := by
  have h := congrFun (congrFun hGJ k) (.inl c)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply, hk] at h
  rcases k with b | i | b <;>
    simpa [hc_inl, hc_mid, Matrix.one_apply, Finset.sum_ite_eq', apply_ite star] using h

omit [Fintype κ] in
/-- The row `e_c` of `G` agrees with that of `1` off the columns `e*_d` when its free entries
vanish. -/
private theorem row_inl_eq_one_apply (hG : G.BlockUnitriangular splitLevel) {c : Fin ϱ}
    (hc : ∀ l, IsBesselUFreePos (c, l) → G (.inl c) l = 0) :
    (∀ d, G (.inl c) (.inl d) = 𝟙 (.inl c) (.inl d)) ∧ ∀ i, G (.inl c) (.inr (.inl i)) = 0 := by
  refine ⟨fun d ↦ ?_, fun i ↦ hc _ (isBesselUFreePos_iff.2 ⟨by simp, by simp; omega⟩)⟩
  rcases le_or_gt d c with hdc | hdc
  · exact blockUnitriangular_iff_forall_le.1 hG _ _ (by simpa using hdc)
  · rw [hc _ (isBesselUFreePos_iff.2 ⟨by simpa using hdc, by simp; omega⟩)]
    simp [hdc.ne]

omit [Fintype κ] in
/-- The columns `e_d` of `G` in the rows of level above `a` are those of `1`, when the free
entries of `G` vanish in the rows `e_b`, `b > a`. -/
private theorem apply_inl_eq_one_apply (hG : G.BlockUnitriangular splitLevel) {a : Fin ϱ}
    (hf : ∀ b k, a < b → IsBesselUFreePos (b, k) → G (.inl b) k = 0)
    {k : BesselIndex ϱ κ} (hk : (a : ℕ) < splitLevel k) (d : Fin ϱ) :
    G k (.inl d) = 𝟙 k (.inl d) := by
  rcases k with b | i | b
  · exact (row_inl_eq_one_apply hG fun l ↦ hf b l (by simpa using hk)).1 d
  all_goals exact blockUnitriangular_iff_forall_le.1 hG _ _ (by first | simp; done | simp; omega)

/-- The column `e*_c` of `G`, with vanishing free entries in the row `e_c`, agrees
with that of `1` in the rows of level above `a`; the entry at `(e_c, e*_c)` is assumed real when
`c > a`. -/
private theorem apply_eStar_eq_one_apply (hG : G.BlockUnitriangular splitLevel)
    (hGJ : G * (splitGram ϱ T * Gᴴ) = splitGram ϱ T) {a : Fin ϱ}
    (hf : ∀ b k, a < b → IsBesselUFreePos (b, k) → G (.inl b) k = 0) {c : Fin ϱ}
    (hi : a < c → (G (.inl c) (.inr (.inr c))).im = 0)
    (hc : ∀ l, IsBesselUFreePos (c, l) → G (.inl c) l = 0)
    {k : BesselIndex ϱ κ} (hk : (a : ℕ) < splitLevel k) :
    G k (.inr (.inr c)) = 𝟙 k (.inr (.inr c)) := by
  have h := apply_eStar_add_sum hGJ (row_inl_eq_one_apply hG hc).1
    (row_inl_eq_one_apply hG hc).2 (apply_inl_eq_one_apply hG hf hk)
  rcases k with b | i' | b
  · have hb : a < b := by simpa using hk
    simp only [Matrix.one_apply, Sum.inl.injEq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, reduceCtorEq] at h ⊢
    rcases lt_trichotomy b c with hbc | rfl | hbc
    · exact hf b _ hb (isBesselUFreePos_iff.2 ⟨by simp; omega, by simp; omega⟩)
    · -- the entry `(e_b, e*_b)` is purely imaginary and real
      have h_re : (G (.inl b) (.inr (.inr b))).re = 0 := by
        simpa using congrArg Complex.re h
      exact Complex.ext (by simpa using h_re) (by simpa using hi hb)
    · rw [hc _ (isBesselUFreePos_iff.2 ⟨by simp; omega, by simp; omega⟩),
        star_zero, zero_add] at h
      exact h
  all_goals simpa [Matrix.one_apply] using h

/-- **Rows of `U` below a row.** Let `G` be block unitriangular for the levels with
`G J Gᴴ = J` for the Gram matrix `J` of a split form, with free entries vanishing in the rows
`e_b`, `b > a`, and with real entries at `(e_b, e*_b)`, `b > a`. Then `G` agrees with `1` at
`(k, j)` for `k` of level above `a` and `j` of level below `2ϱ - a`. -/
theorem apply_eq_one_apply_of_forall_isBesselUFreePos (hG : G.BlockUnitriangular splitLevel)
    (hGJ : G * (splitGram ϱ T * Gᴴ) = splitGram ϱ T) {a : Fin ϱ}
    (hf : ∀ b k, a < b → IsBesselUFreePos (b, k) → G (.inl b) k = 0)
    (hi : ∀ b, a < b → (G (.inl b) (.inr (.inr b))).im = 0)
    {k j : BesselIndex ϱ κ} (hk : (a : ℕ) < splitLevel k) (hj : splitLevel j < 2 * ϱ - a) :
    G k j = 𝟙 k j := by
  rcases j with d | i | c
  · exact apply_inl_eq_one_apply hG hf hk d
  · rcases k with b | i' | b
    · rw [(row_inl_eq_one_apply hG fun l ↦ hf b l (by simpa using hk)).2 i]
      simp
    all_goals exact blockUnitriangular_iff_forall_le.1 hG _ _ (by first | simp; done | simp; omega)
  · -- the column `e*_c`, with `c > a`
    have hca : a < c := by
      simp at hj
      omega
    exact apply_eStar_eq_one_apply hG hGJ hf (fun _ ↦ hi c hca) (fun l hl ↦ hf c l hca hl)
      hk

/-- **The column `e*_a` of `U` below the row `e_a`.** Let `G` be block unitriangular for the
levels with `G J Gᴴ = J` for the Gram matrix `J` of a split form, with free entries vanishing in
the rows `e_b`, `b ≥ a`. Then `G` agrees with `1` at `(k, e*_a)` for `k` of level above `a`. -/
theorem apply_eStar_eq_one_apply_of_forall_isBesselUFreePos
    (hG : G.BlockUnitriangular splitLevel) (hGJ : G * (splitGram ϱ T * Gᴴ) = splitGram ϱ T)
    {a : Fin ϱ} (hf : ∀ b k, a ≤ b → IsBesselUFreePos (b, k) → G (.inl b) k = 0)
    {k : BesselIndex ϱ κ} (hk : (a : ℕ) < splitLevel k) :
    G k (.inr (.inr a)) = 𝟙 k (.inr (.inr a)) :=
  apply_eStar_eq_one_apply hG hGJ (fun b l hab ↦ hf b l hab.le) (fun h ↦ absurd h (lt_irrefl a))
    (hf a · le_rfl) hk

/-- The free entries of `g ∈ U` in the rows `e_b`, `b > a` (or `b ≥ a`), read on its free
coordinates. -/
private theorem apply_eq_zero_of_besselUFreeEntries {g : besselU ϱ T} {p : Fin ϱ → Prop}
    (hf : ∀ y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y}, p y.val.1 →
      (besselUFreeEntries mat[g]).1 y = 0) (b : Fin ϱ) (l : BesselIndex ϱ κ) (hb : p b)
    (hl : IsBesselUFreePos (b, l)) : mat[g] (.inl b) l = 0 :=
  (besselUFreeEntries_fst_apply _ ⟨(b, l), hl⟩).symm.trans (hf _ hb)

/-- **Right multiplication adds the free entries of a row.** Let the middle block `T` be
invertible, and let `g ∈ U` have vanishing free entries in the rows `e_b`, `b > a`, and real
entries at `(e_b, e*_b)`, `b > a`. Then for every `x ∈ U` the free entries of `x g` in the row
`e_a` are the sums of those of `x` and `g`. -/
theorem besselUFreeEntries_mul_fst_eq_add (hT : IsUnit T) {x g : besselU ϱ T} {a : Fin ϱ}
    (hf : ∀ y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y}, a < y.val.1 →
      (besselUFreeEntries mat[g]).1 y = 0)
    (hi : ∀ b, a < b → (besselUFreeEntries mat[g]).2 b = 0)
    (y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y}) (hy : y.val.1 = a) :
    (besselUFreeEntries mat[(x * g : besselU ϱ T)]).1 y =
      (besselUFreeEntries mat[x]).1 y + (besselUFreeEntries mat[g]).1 y := by
  rw [besselUFreeEntries_coe_mul, Prod.fst_add, Pi.add_apply, besselUFreeCoordsMulRight_fst,
    add_left_inj, mulVec, dotProduct]
  simp only [besselUFreeMulRightMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_eq_left]
  refine Finset.sum_eq_zero fun y' _ ↦ ?_
  split_ifs with h
  · rw [Matrix.sub_apply, sub_eq_zero.2 (apply_eq_one_apply_of_forall_isBesselUFreePos
      ((mem_besselU ϱ _).1 g.property) (val_mul_splitGram_inv_mul_conjTranspose hT g.val)
      (apply_eq_zero_of_besselUFreeEntries hf)
      (fun b hb ↦ (besselUFreeEntries_snd_apply _ b).symm.trans (hi b hb))
      (by rw [← hy, ← h]; exact (isBesselUFreePos_iff.1 y'.property).1)
      (hy ▸ (isBesselUFreePos_iff.1 y.property).2)), zero_mul]
  · rfl

/-- **Right multiplication adds the imaginary part at `(e_a, e*_a)`.** Let the middle block `T`
be invertible, and let `g ∈ U` have vanishing free entries in the rows `e_b`, `b ≥ a`. Then for
every `x ∈ U` the imaginary part of the entry of `x g` at `(e_a, e*_a)` is the sum of those of `x`
and `g`. -/
theorem besselUFreeEntries_mul_snd_eq_add (hT : IsUnit T) {x g : besselU ϱ T} {a : Fin ϱ}
    (hf : ∀ y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y}, a ≤ y.val.1 →
      (besselUFreeEntries mat[g]).1 y = 0) :
    (besselUFreeEntries mat[(x * g : besselU ϱ T)]).2 a =
      (besselUFreeEntries mat[x]).2 a + (besselUFreeEntries mat[g]).2 a := by
  rw [besselUFreeEntries_coe_mul, Prod.snd_add, Pi.add_apply, besselUFreeCoordsMulRight_snd]
  have h0 : ((fun y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y} ↦
      if y.val.1 = a then (mat[g] - 1) y.val.2 (.inr (.inr a)) else 0) ⬝ᵥ
        (besselUFreeEntries mat[x]).1) = 0 := by
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    dsimp only
    split_ifs with h
    · rw [Matrix.sub_apply, sub_eq_zero.2 (apply_eStar_eq_one_apply_of_forall_isBesselUFreePos
        ((mem_besselU ϱ _).1 g.property) (val_mul_splitGram_inv_mul_conjTranspose hT g.val)
        (apply_eq_zero_of_besselUFreeEntries hf)
        (by rw [← h]; exact (isBesselUFreePos_iff.1 y'.property).1)), zero_mul]
    · exact zero_mul _
  rw [h0, Complex.zero_im, add_zero]

end Rows

section Places

variable {ϱ : ℕ} {κ : Type u} [Fintype κ] {ν : Type v}

variable (ϱ κ ν) in
/-- The coordinates of `ν → U` grouped by rows: for each row `e_a`, the free entries at all
places, and for each `a` the imaginary parts at `(e_a, e*_a)` at all places. -/
abbrev BesselURowCoords : Type _ :=
  (∀ a : Fin ϱ, {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ) × (Fin ϱ → ν → ℝ)

/-- The free coordinates at all places, grouped by rows. -/
def besselURowCoords (q : ν → BesselUFreeCoords ϱ κ) : BesselURowCoords ϱ κ ν :=
  (fun a j v ↦ (q v).1 ⟨(a, j.val), j.property⟩, fun a v ↦ (q v).2 a)

omit [Fintype κ] in
/-- The free entries of the row `e_a` in `TauCeti.besselURowCoords q`. -/
@[simp]
theorem besselURowCoords_fst_apply (q : ν → BesselUFreeCoords ϱ κ) (a : Fin ϱ)
    (j : {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)}) (v : ν) :
    (besselURowCoords q).1 a j v = (q v).1 ⟨(a, j.val), j.property⟩ :=
  (rfl)

omit [Fintype κ] in
/-- The imaginary parts at `(e_a, e*_a)` in `TauCeti.besselURowCoords q`. -/
@[simp]
theorem besselURowCoords_snd_apply (q : ν → BesselUFreeCoords ϱ κ) (a : Fin ϱ) (v : ν) :
    (besselURowCoords q).2 a v = (q v).2 a :=
  (rfl)

/-- **Grouping the free coordinates by rows preserves Lebesgue measure.** -/
theorem measurePreserving_besselURowCoords [Fintype ν] :
    MeasurePreserving (besselURowCoords (ϱ := ϱ) (κ := κ) (ν := ν)) := by
  set e : (Σ a : Fin ϱ, {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)}) ≃
      {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} :=
    (Equiv.subtypeProdEquivSigmaSubtype fun a j ↦ IsBesselUFreePos (a, j)).symm
  have h_regroup : MeasurePreserving
      (fun (f : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ν → ℂ) (a : Fin ϱ)
        (j : {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)}) ↦ f ⟨(a, j.val), j.property⟩) := by
    have h1 := (measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure (ν → ℂ))) e).symm _
    have h2 := measurePreserving_piCurry
      fun (a : Fin ϱ) (_ : {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)}) ↦
        (volume : Measure (ν → ℂ))
    convert h2.comp h1 using 1
    funext f
    ext a j
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCurry, Sigma.curry,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.piCongrLeft_symm_apply]
    rfl
  convert (h_regroup.comp (measurePreserving_flip fun _ _ ↦ (volume : Measure ℂ))).prod
    (measurePreserving_flip fun _ _ ↦ (volume : Measure ℝ)) |>.comp
    (volume_measurePreserving_arrowProdEquivProdArrow
      ({x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ℂ) (Fin ϱ → ℝ) ν) using 1
  funext q
  refine Prod.ext (funext fun a ↦ funext fun j ↦ funext fun v ↦ ?_)
    (funext fun a ↦ funext fun v ↦ ?_)
  · simp [MeasurableEquiv.arrowProdEquivProdArrow, flip]
  · simp [MeasurableEquiv.arrowProdEquivProdArrow, flip]

end Places

section PlacesRows

variable {ϱ : ℕ} {κ : Type u} [Fintype κ] [DecidableEq κ] {ν : Type v}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}

local notation "mat[" g "]" =>
  ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The free entries of the row `e_a` of `u : ν → U`, at all places. -/
def besselURowFree (u : ν → besselU ϱ T) (a : Fin ϱ) :
    {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ :=
  (besselURowCoords fun v ↦ besselUFreeEntries mat[u v]).1 a

/-- The imaginary parts of the entries at `(e_a, e*_a)` of `u : ν → U`, at all places. -/
def besselURowIm (u : ν → besselU ϱ T) (a : Fin ϱ) : ν → ℝ :=
  (besselURowCoords fun v ↦ besselUFreeEntries mat[u v]).2 a

/-- The entries of `TauCeti.besselURowFree u a` are the entries of the row `e_a` of the `u v`. -/
@[simp]
theorem besselURowFree_apply (u : ν → besselU ϱ T) (a : Fin ϱ)
    (j : {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)}) (v : ν) :
    besselURowFree u a j v = mat[u v] (.inl a) j := by
  rw [besselURowFree, besselURowCoords_fst_apply, besselUFreeEntries_fst_apply]

/-- The entries of `TauCeti.besselURowIm u a` are the imaginary parts of the entries at
`(e_a, e*_a)` of the `u v`. -/
@[simp]
theorem besselURowIm_apply (u : ν → besselU ϱ T) (a : Fin ϱ) (v : ν) :
    besselURowIm u a v = (mat[u v] (.inl a) (.inr (.inr a))).im := by
  rw [besselURowIm, besselURowCoords_snd_apply, besselUFreeEntries_snd_apply]

/-- The row coordinates of `u` are the free coordinates of the `u v` grouped by rows. -/
private theorem besselURowFree_besselURowIm_eq (u : ν → besselU ϱ T) :
    (besselURowFree u, besselURowIm u) = besselURowCoords fun v ↦ besselUFreeEntries mat[u v] :=
  (rfl)

/-- The complex free entries of `u v` are the row coordinates of `u`. -/
theorem besselUFreeEntries_fst_eq_besselURowFree (u : ν → besselU ϱ T)
    (y : {y : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos y}) (v : ν) :
    (besselUFreeEntries mat[u v]).1 y = besselURowFree u y.val.1 ⟨y.val.2, y.property⟩ v := by
  rw [besselURowFree_apply, besselUFreeEntries_fst_apply]

/-- The real free entries of `u v` are the row coordinates of `u`. -/
theorem besselUFreeEntries_snd_eq_besselURowIm (u : ν → besselU ϱ T) (a : Fin ϱ) (v : ν) :
    (besselUFreeEntries mat[u v]).2 a = besselURowIm u a v := by
  rw [besselURowIm_apply, besselUFreeEntries_snd_apply]

/-- The free entries of the rows of `1` vanish. -/
@[simp] theorem besselURowFree_one (a : Fin ϱ) :
    besselURowFree (1 : ν → besselU ϱ T) a = 0 := by
  funext j v
  simp [inl_ne_of_isBesselUFreePos j.property]

/-- The imaginary parts at `(e_a, e*_a)` of `1` vanish. -/
@[simp] theorem besselURowIm_one (a : Fin ϱ) : besselURowIm (1 : ν → besselU ϱ T) a = 0 := by
  funext v
  simp

/-- **Right multiplication adds the free entries of a row**, at all places, for an invertible
middle block: if the free entries and the imaginary parts at `(e_b, e*_b)` of `γ` vanish in the
rows `e_b`, `b > a`. -/
theorem besselURowFree_mul (hT : IsUnit T) {x γ : ν → besselU ϱ T} {a : Fin ϱ}
    (hf : ∀ b, a < b → besselURowFree γ b = 0) (hi : ∀ b, a < b → besselURowIm γ b = 0) :
    besselURowFree (x * γ) a = besselURowFree γ a + besselURowFree x a := by
  funext j v
  rw [Pi.add_apply, Pi.add_apply, add_comm, besselURowFree_apply, besselURowFree_apply,
    besselURowFree_apply, ← besselUFreeEntries_fst_apply mat[(x * γ) v] ⟨(a, j.val), j.property⟩,
    ← besselUFreeEntries_fst_apply mat[x v] ⟨(a, j.val), j.property⟩,
    ← besselUFreeEntries_fst_apply mat[γ v] ⟨(a, j.val), j.property⟩]
  exact besselUFreeEntries_mul_fst_eq_add hT
    (fun y hy ↦ (besselUFreeEntries_fst_eq_besselURowFree _ y v).trans
      (congrFun (congrFun (hf y.val.1 hy) ⟨y.val.2, y.property⟩) v))
    (fun b hb ↦ (besselUFreeEntries_snd_eq_besselURowIm _ b v).trans (congrFun (hi b hb) v))
    ⟨(a, j.val), j.property⟩ rfl

/-- **Right multiplication adds the imaginary parts at `(e_a, e*_a)`**, at all places, for an
invertible middle block: if the free entries of `γ` vanish in the rows `e_b`, `b ≥ a`. -/
theorem besselURowIm_mul (hT : IsUnit T) {x γ : ν → besselU ϱ T} {a : Fin ϱ}
    (hf : ∀ b, a ≤ b → besselURowFree γ b = 0) :
    besselURowIm (x * γ) a = besselURowIm γ a + besselURowIm x a := by
  funext v
  rw [Pi.add_apply, add_comm, ← besselUFreeEntries_snd_eq_besselURowIm,
    ← besselUFreeEntries_snd_eq_besselURowIm, ← besselUFreeEntries_snd_eq_besselURowIm]
  exact besselUFreeEntries_mul_snd_eq_add hT
    (fun y hy ↦ (besselUFreeEntries_fst_eq_besselURowFree _ y v).trans
      (congrFun (congrFun (hf y.val.1 hy) ⟨y.val.2, y.property⟩) v))

/-- An element of `ν → U` whose row coordinates vanish is `1`, for the split form of
`diag(1_κ, -N)` with `N ≠ 0`. -/
theorem eq_one_of_besselURowFree_eq_zero_of_besselURowIm_eq_zero {N : ℂ} (hN : N ≠ 0)
    {γ : ν → besselU ϱ (middleGram (κ := κ) N)} (hf : ∀ a, besselURowFree γ a = 0)
    (hi : ∀ a, besselURowIm γ a = 0) : γ = 1 := by
  funext v
  refine eq_one_of_besselUFreeEntries_eq_zero hN (Prod.ext (funext fun y ↦ ?_)
    (funext fun a ↦ ?_))
  · exact (besselUFreeEntries_fst_eq_besselURowFree _ y v).trans
      (congrFun (congrFun (hf y.val.1) ⟨y.val.2, y.property⟩) v)
  · exact (besselUFreeEntries_snd_eq_besselURowIm _ a v).trans (congrFun (hi a) v)

/-- The box of row coordinates over the sides `F a` and `F' a`: the `u : ν → U` whose free entries
in each row `e_a` lie in `F a` and whose imaginary parts at each `(e_a, e*_a)` lie in `F' a`. -/
def besselURowBox (F : ∀ a : Fin ϱ, Set ({j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ))
    (F' : Fin ϱ → Set (ν → ℝ)) : Set (ν → besselU ϱ T) :=
  {u | (∀ a, besselURowFree u a ∈ F a) ∧ ∀ a, besselURowIm u a ∈ F' a}

/-- Membership in the box of row coordinates. -/
@[simp]
theorem mem_besselURowBox
    {F : ∀ a : Fin ϱ, Set ({j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ)}
    {F' : Fin ϱ → Set (ν → ℝ)} {u : ν → besselU ϱ T} :
    u ∈ besselURowBox F F' ↔ (∀ a, besselURowFree u a ∈ F a) ∧ ∀ a, besselURowIm u a ∈ F' a :=
  Iff.rfl

/-- The box of row coordinates is the preimage of a product of boxes under the row
coordinates. -/
private theorem besselURowBox_eq_preimage
    {F : ∀ a : Fin ϱ, Set ({j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ)}
    {F' : Fin ϱ → Set (ν → ℝ)} :
    besselURowBox (T := T) F F' =
      (fun u : ν → besselU ϱ T ↦ (besselURowFree u, besselURowIm u)) ⁻¹'
        (Set.univ.pi F ×ˢ Set.univ.pi F') := by
  ext u
  simp

/-- A box of row coordinates over measurable sides is measurable. -/
theorem measurableSet_besselURowBox [MeasurableSpace (besselU ϱ T)] [BorelSpace (besselU ϱ T)]
    {F : ∀ a : Fin ϱ, Set ({j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ)}
    {F' : Fin ϱ → Set (ν → ℝ)} (hF : ∀ a, MeasurableSet (F a)) (hF' : ∀ a, MeasurableSet (F' a)) :
    MeasurableSet (besselURowBox (T := T) F F') := by
  have hc : Measurable (besselURowCoords (ϱ := ϱ) (κ := κ) (ν := ν)) :=
    (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun v ↦
      (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply v))).prod
    (measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun v ↦
      (measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply v)))
  have hm : Measurable fun u : ν → besselU ϱ T ↦ (besselURowFree u, besselURowIm u) := by
    simp only [besselURowFree_besselURowIm_eq]
    exact hc.comp (measurable_pi_iff.2 fun v ↦
      continuous_besselUFreeEntries_besselU.measurable.comp (measurable_pi_apply v))
  rw [besselURowBox_eq_preimage]
  exact hm ((MeasurableSet.univ_pi hF).prod (.univ_pi hF'))

section Measure

variable [Fintype ν] {N : ℂ} [NeZero N] [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

/-- The row coordinates of `u : ν → U` carry the product of the measures `μ_U` to Lebesgue
measure, for the split form of `diag(1_κ, -N)` with `N` real and nonzero. -/
theorem measurePreserving_besselURowFree_besselURowIm (hNs : star N = N) :
    MeasurePreserving
      (fun u : ν → besselU ϱ (middleGram (κ := κ) N) ↦ (besselURowFree u, besselURowIm u))
      (Measure.pi fun _ ↦ besselUVolume ϱ κ N) volume := by
  have h := measurePreserving_pi (fun _ : ν ↦ besselUVolume ϱ κ N) (fun _ ↦ volume) fun _ ↦
    measurePreserving_besselUFreeEntriesMeasurableEquiv (ϱ := ϱ) (κ := κ) hNs
  simp only [besselUFreeEntriesMeasurableEquiv_apply] at h
  simp only [besselURowFree_besselURowIm_eq]
  exact measurePreserving_besselURowCoords.comp h

omit [Fintype ν] [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))] in
/-- The row coordinates determine `u : ν → U`, for the split form of `diag(1_κ, -N)` with
`N ≠ 0`. -/
private theorem injective_besselURowFree_besselURowIm :
    Function.Injective
      fun u : ν → besselU ϱ (middleGram (κ := κ) N) ↦ (besselURowFree u, besselURowIm u) := by
  intro u u' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  funext v
  refine injective_besselUFreeEntries (NeZero.ne N) (Prod.ext (funext fun y ↦ ?_)
    (funext fun a ↦ ?_))
  · simp only [besselUFreeEntries_fst_eq_besselURowFree, h1]
  · simp only [besselUFreeEntries_snd_eq_besselURowIm, h2]

/-- **The measure of a box of row coordinates** in `ν → U`, for the product of the measures
`μ_U`, is the product of the volumes of its sides, which need not be measurable. -/
theorem measure_besselURowBox (hNs : star N = N)
    {F : ∀ a : Fin ϱ, Set ({j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ)}
    {F' : Fin ϱ → Set (ν → ℝ)} :
    Measure.pi (fun _ ↦ besselUVolume ϱ κ N) (besselURowBox (T := middleGram (κ := κ) N) F F') =
      (∏ a, volume (F a)) * ∏ a, volume (F' a) := by
  have h := measurePreserving_besselURowFree_besselURowIm (ν := ν) (ϱ := ϱ) (κ := κ) hNs
  -- the row coordinates are countably separated, being a standard Borel space
  have : StandardBorelSpace
      (∀ a : Fin ϱ, {j : BesselIndex ϱ κ // IsBesselUFreePos (a, j)} → ν → ℂ) := inferInstance
  have : StandardBorelSpace (Fin ϱ → ν → ℝ) := inferInstance
  have : StandardBorelSpace (BesselURowCoords ϱ κ ν) := StandardBorelSpace.prod
  -- an injective measurable map out of a standard Borel space is a measurable embedding
  rw [besselURowBox_eq_preimage,
    h.measure_preimage_emb (h.measurable.measurableEmbedding injective_besselURowFree_besselURowIm),
    Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]

end Measure

end PlacesRows

end TauCeti
