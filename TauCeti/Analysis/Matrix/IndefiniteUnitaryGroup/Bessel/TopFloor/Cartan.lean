/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The Cartan decomposition of the top floor of the split unitary group over `ℂ`

Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` over `ℂ`, on the basis
`e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}`, and let `k₀ ∈ κ`. For `1 ≤ |a|` the
**boost** `b(a)` acts on the plane spanned by `x_{k₀}` and `z` by the matrix
`((conj a, s), (-s, -a))` with `s = √(|a|² - 1)`, and fixes the other basis vectors. The chart
`w_l(c)` of the floor `l` is the boost at `c / min(1, |c|)` on the top floor `l = ϱ` for `c ≠ 0`,
the Weyl element of the floor `l < ϱ` with parameter `c ≠ 0`, and `1` in the remaining cases.

The boosts are the radial part of the Cartan decomposition of the group `H_ϱ` of the elements of
`G₁` fixing the hyperbolic pairs, the unitary group of `X₀ ⊕ ℂ z` of signature `(#κ, 1)`: every
`σ ∈ H_ϱ` is `ι(h) w_ϱ(c) ι(h')` with `h, h' ∈ U(κ)` and `c = h(z, σ z)`, where
`ι = TauCeti.splitInclusion ϱ 1`.

## Main definitions

* `TauCeti.splitBoost ϱ k₀ a ha`: the boost `b(a)`, for `1 ≤ ‖a‖`.
* `TauCeti.floorChart ϱ k₀ l c`: the chart `w_l(c)` of the floor `l`.

## Main results

* `TauCeti.splitBoost_mem_floorFixingSubgroup`: `b(a) ∈ H_ϱ`.
* `TauCeti.splitBoost_mulVec_single_z`: `b(a) z = s x_{k₀} - a z`.
* `TauCeti.frameGram_splitBoost_last_last`: `h(z, b(a) z) = a`.
* `TauCeti.floorChart_top`, `TauCeti.floorChart_of_lt`: the chart on the floors `l ≤ ϱ`.
* `TauCeti.continuousOn_floorChart`, `TauCeti.injOn_floorChart_top`,
  `TauCeti.injective_floorChart_of_lt`: continuity of the floor chart on `ℂ \ {0}`, injectivity of
  the top floor on `{c | 1 ≤ ‖c‖}`, and injectivity of lower floors on `ℂ`.
* `TauCeti.frameGram_floorChart_top_last_last`: `h(z, w_ϱ(c) z) = c` for `1 ≤ |c|`.
* `TauCeti.one_le_norm_frameGram_of_mem_floorFixingSubgroup`: `1 ≤ |h(z, σ z)|` for `σ ∈ H_ϱ`.
* `TauCeti.exists_eq_splitInclusion_mul_floorChart_mul`: the Cartan decomposition: every
  `σ ∈ H_ϱ` is `ι(h) w_ϱ(c) ι(h')` with `c = h(z, σ z)`.

## References

* A. W. Knapp, *Lie groups beyond an introduction*, 2nd ed., Theorem 7.39, for the Cartan
  decomposition `G = K A K`.
* S. Helgason, *Groups and geometric analysis*, Ch. I, §5, for the rank one case.

## Attribution

The definitions and the statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean`,
declarations `New.Floors.cellBoost`, `New.Floors.cellChart`, `New.Floors.cellChart_top_of_one_le`,
`New.Floors.realFrameGram_cellChart` and `New.Floors.cartan_decomposition`. Here the
decomposition holds without the hypothesis `1 < |c|` there, since `1 ≤ |c|` follows from
`σ ∈ H_ϱ`.
-/

public section

open Matrix ComplexConjugate Topology

namespace TauCeti

variable (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The matrix of the **boost** `b(a)`: on the plane spanned by `x_{k₀}` and `z` it is
`((conj a, s), (-s, -a))` with `s = √(‖a‖² - 1)`, and it fixes the other basis vectors. -/
noncomputable def splitBoostMatrix (k₀ : κ) (a : ℂ) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ :=
  fromBlocks 1 0 0 (fromBlocks (fromBlocks (diagonal (Function.update 1 k₀ (conj a)))
    (replicateCol Unit (Pi.single k₀ (√(‖a‖ ^ 2 - 1) : ℂ)))
    (-replicateRow Unit (Pi.single k₀ (√(‖a‖ ^ 2 - 1) : ℂ))) (of fun _ _ ↦ -a)) 0 0 1)

omit [Fintype κ] in
/-- The block form of the boost matrix, in the blocks `e`, `(x, z)`, `e*`. -/
theorem splitBoostMatrix_def (k₀ : κ) (a : ℂ) :
    splitBoostMatrix ϱ k₀ a =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks (diagonal (Function.update 1 k₀ (conj a)))
        (replicateCol Unit (Pi.single k₀ (√(‖a‖ ^ 2 - 1) : ℂ)))
        (-replicateRow Unit (Pi.single k₀ (√(‖a‖ ^ 2 - 1) : ℂ))) (of fun _ _ ↦ -a)) 0 0 1) :=
  (rfl)

omit [Fintype κ] in
/-- The boost matrix `a ↦ splitBoostMatrix ϱ k₀ a` is continuous. -/
@[fun_prop]
theorem continuous_splitBoostMatrix (k₀ : κ) :
    Continuous (splitBoostMatrix ϱ k₀) := by
  unfold splitBoostMatrix
  have hsqrt : Continuous fun a : ℂ ↦ ((√(‖a‖ ^ 2 - 1) : ℝ) : ℂ) := by fun_prop
  have hsing : Continuous fun a : ℂ ↦ (Pi.single k₀ ((√(‖a‖ ^ 2 - 1) : ℝ) : ℂ) : κ → ℂ) :=
    (continuous_single (A := fun _ : κ ↦ ℂ) k₀).comp hsqrt
  exact continuous_const.matrix_fromBlocks continuous_const continuous_const
    (((continuous_const.update k₀ Complex.continuous_conj).matrix_diagonal.matrix_fromBlocks
      hsing.matrix_replicateCol hsing.matrix_replicateRow.neg
      (continuous_matrix fun _ _ ↦ continuous_neg)).matrix_fromBlocks
        continuous_const continuous_const continuous_const)

/-- The boost matrix preserves the split form of `diag(1_κ, -1)` when `1 ≤ ‖a‖`. -/
theorem star_splitBoostMatrix_mul_mul (k₀ : κ) {a : ℂ} (ha : 1 ≤ ‖a‖) :
    star (splitBoostMatrix ϱ k₀ a) * splitGram ϱ (middleGram 1) * splitBoostMatrix ϱ k₀ a =
      splitGram ϱ (middleGram 1) := by
  have hs : ((√(‖a‖ ^ 2 - 1) : ℝ) : ℂ) * (√(‖a‖ ^ 2 - 1) : ℝ) = ‖a‖ ^ 2 - 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a])]
    push_cast; ring
  ext (b | (i | ⟨⟩) | b) (d | (j | ⟨⟩) | d) <;>
    simp [splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      diagonal_apply, Function.update_apply, Pi.single_apply, apply_ite conj] <;>
    grind [Complex.conj_mul']

/-- The **boost** `b(a)` of the split unitary group of `diag(1_κ, -1)` over `ℂ`, for `1 ≤ ‖a‖`:
with `s = √(‖a‖² - 1)` it sends `x_{k₀} ↦ conj a x_{k₀} - s z` and `z ↦ s x_{k₀} - a z`, and it
fixes the other basis vectors. -/
noncomputable def splitBoost (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  unitaryGroupOf.ofMatrix (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
    (splitBoostMatrix ϱ k₀ a) (star_splitBoostMatrix_mul_mul ϱ k₀ ha)

variable {ϱ}

/-- The matrix of the boost `b(a)` is `TauCeti.splitBoostMatrix ϱ k₀ a`. -/
@[simp]
theorem coe_splitBoost (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    ((splitBoost ϱ k₀ a ha : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = splitBoostMatrix ϱ k₀ a :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The boost fixes the hyperbolic pairs, so it lies in the top floor group `H_ϱ`. -/
@[simp high]
theorem splitBoost_mem_floorFixingSubgroup (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    splitBoost ϱ k₀ a ha ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ := by
  rw [mem_floorFixingSubgroup]
  rintro (c | (m | ⟨⟩) | c) (b | (j | ⟨⟩) | b) hj <;>
    simp [splitBoostMatrix, Matrix.one_apply] at hj ⊢

/-- The boost sends `z` to `s x_{k₀} - a z`, with `s = √(‖a‖² - 1)`. -/
theorem splitBoost_mulVec_single_z (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    ((splitBoost ϱ k₀ a ha : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ Pi.single (BesselIndex.z ϱ κ) 1 =
      Pi.single (.inr (.inl (.inl k₀))) ((√(‖a‖ ^ 2 - 1) : ℝ) : ℂ) -
        Pi.single (BesselIndex.z ϱ κ) a := by
  ext (b | (i | ⟨⟩) | b) <;> simp [splitBoostMatrix, Pi.single_apply]

/-- **The boost has `h(z, b(a) z) = a`**: the corner of `z` in its frame Gram matrix is `a`. -/
theorem frameGram_splitBoost_last_last (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    frameGram (middleGram 1) ((splitBoost ϱ k₀ a ha : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = a := by
  simp [splitBoostMatrix, Fintype.sum_sum_type]

/-- For `c ≠ 0` the point `c / min(1, ‖c‖)` lies outside the open unit disc. -/
theorem one_le_norm_div_min {c : ℂ} (hc : c ≠ 0) : 1 ≤ ‖c / (min 1 ‖c‖ : ℝ)‖ := by
  have h_pos : 0 < min 1 ‖c‖ := lt_min one_pos (norm_pos_iff.2 hc)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h_pos.le, one_le_div h_pos]
  exact min_le_right _ _

variable (ϱ) in
/-- The **chart `w_l(c)` of the floor `l`**: on the top floor `l = ϱ` and for `c ≠ 0` it is the
boost at `c / min(1, ‖c‖)`; for `l < ϱ` and `c ≠ 0` it is the Weyl element `w_l(c)` of the floor
`l`. In the remaining cases (`c = 0`, or `l > ϱ`) it is the junk value `1`. -/
noncomputable def floorChart (k₀ : κ) (l : ℕ) (c : ℂ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  if h : l = ϱ ∧ c ≠ 0 then splitBoost ϱ k₀ _ (one_le_norm_div_min h.2)
  else if h' : l < ϱ ∧ c ≠ 0 then floorWeylElement (middleGram 1) ⟨l, h'.1⟩ (Units.mk0 c h'.2)
  else 1

/-- On the top floor and for `c ≠ 0` the chart is the boost at `c / min(1, ‖c‖)`. -/
theorem floorChart_top (k₀ : κ) {c : ℂ} (hc : c ≠ 0) :
    floorChart ϱ k₀ ϱ c = splitBoost ϱ k₀ (c / (min 1 ‖c‖ : ℝ)) (one_le_norm_div_min hc) := by
  simp [floorChart, hc]

/-- On the top floor and for `1 ≤ ‖c‖` the chart is the boost at `c`. -/
theorem floorChart_top_of_one_le (k₀ : κ) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    floorChart ϱ k₀ ϱ c = splitBoost ϱ k₀ c hc := by
  rw [floorChart_top k₀ (norm_pos_iff.1 (one_pos.trans_le hc))]
  congr 1; rw [min_eq_left hc, Complex.ofReal_one, div_one]

/-- Below the top floor and for `c ≠ 0` the chart is the Weyl element `w_l(c)` of the floor. -/
theorem floorChart_of_lt (k₀ : κ) {l : ℕ} {c : ℂ} (hl : l < ϱ) (hc : c ≠ 0) :
    floorChart ϱ k₀ l c = floorWeylElement (middleGram 1) ⟨l, hl⟩ (Units.mk0 c hc) := by
  simp [floorChart, hl.ne, hl, hc]

/-- At `c = 0` the chart is the junk value `1`. -/
@[simp] theorem floorChart_zero (k₀ : κ) (l : ℕ) : floorChart ϱ k₀ l 0 = 1 := by simp [floorChart]

/-- Above the top floor the chart is the junk value `1`. -/
theorem floorChart_of_gt (k₀ : κ) {l : ℕ} (c : ℂ) (hl : ϱ < l) : floorChart ϱ k₀ l c = 1 := by
  simp [floorChart, hl.ne', lt_asymm hl]

/-- **The chart of the top floor has `h(z, w_ϱ(c) z) = c`** for `1 ≤ ‖c‖`. -/
theorem frameGram_floorChart_top_last_last (k₀ : κ) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    frameGram (middleGram 1) ((floorChart ϱ k₀ ϱ c : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = c := by
  rw [floorChart_top_of_one_le k₀ hc, frameGram_splitBoost_last_last]

private theorem floorChart_of_lt_entry (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ)
    {c : ℂ} (hc : c ≠ 0) (i j : BesselIndex ϱ κ) :
    ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j =
      if j = .inl ⟨l, hlt⟩ then if i = .inr (.inr ⟨l, hlt⟩) then c else 0
      else if j = .inr (.inr ⟨l, hlt⟩) then if i = .inl ⟨l, hlt⟩ then (star c)⁻¹ else 0
      else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j := by
  set a : Fin ϱ := ⟨l, hlt⟩
  rw [floorChart_of_lt k₀ hlt hc]
  have hcol (k : BesselIndex ϱ κ) :
      ((floorWeylElement (middleGram (κ := κ) (1 : ℂ)) a (Units.mk0 c hc) :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i k =
      (((floorWeylElement (middleGram (κ := κ) (1 : ℂ)) a (Units.mk0 c hc) :
        GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
        Pi.single k 1) i := by
    rw [mulVec_single_one, col_apply]
  by_cases hj1 : j = .inl a
  · subst hj1; rw [hcol, floorWeylElement_mulVec_single_inl]; simp [Pi.single_apply]
  · by_cases hj2 : j = .inr (.inr a)
    · subst hj2; rw [hcol, floorWeylElement_mulVec_single_eStar]; simp [hj1, Pi.single_apply]
    · rw [hcol, floorWeylElement_mulVec_single_of_ne a _ hj1 hj2]
      simp [hj1, hj2, Pi.single_apply, Matrix.one_apply]

/-- The floor chart `c ↦ floorChart ϱ k₀ l c` is continuous on `ℂ \ {0}`. -/
theorem continuousOn_floorChart (ϱ : ℕ) (k₀ : κ) (l : ℕ) :
    ContinuousOn (floorChart ϱ k₀ l) {0}ᶜ := by
  have hind : IsInducing fun (u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) ↦
      ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
    Matrix.unitaryGroupOf.isInducing_val (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one))
  rw [hind.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
  rcases lt_trichotomy ϱ l with hgt | rfl | hlt
  · exact (continuous_const (y := 1)).congr fun c ↦ by simp [floorChart_of_gt k₀ c.val hgt]
  · have hdiv : Continuous fun c : ({0}ᶜ : Set ℂ) ↦ c.val / ((min 1 ‖c.val‖ : ℝ) : ℂ) :=
      continuous_subtypeVal.div
        (Complex.continuous_ofReal.comp
          (continuous_const.min (continuous_norm.comp continuous_subtypeVal)))
        fun c ↦ Complex.ofReal_ne_zero.2 (ne_of_gt (lt_min zero_lt_one (norm_pos_iff.2 c.property)))
    exact ((continuous_splitBoostMatrix ϱ k₀).comp hdiv).congr fun c ↦ by
      simp [floorChart_top k₀ c.property]
  · refine continuous_matrix fun i j ↦ ?_
    have hfun : (fun c : ({0}ᶜ : Set ℂ) ↦
          (({0}ᶜ : Set ℂ).domRestrict
            ((fun u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ↦
              ((u : GL (BesselIndex ϱ κ) ℂ) :
                Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) ∘ floorChart ϱ k₀ l) c) i j) =
        fun c ↦ if j = .inl ⟨l, hlt⟩ then if i = .inr (.inr ⟨l, hlt⟩) then c.val else 0
          else if j = .inr (.inr ⟨l, hlt⟩) then if i = .inl ⟨l, hlt⟩ then (star c.val)⁻¹ else 0
          else (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j :=
      funext fun c ↦ by
        simpa only [Set.domRestrict_apply, Function.comp_apply] using
          floorChart_of_lt_entry ϱ k₀ hlt c.property i j
    rw [hfun]
    split_ifs <;> try exact continuous_const
    · exact continuous_subtypeVal
    · exact (continuous_star.comp continuous_subtypeVal).inv₀ fun c ↦ star_ne_zero.2 c.property

/-- On `{c | 1 ≤ ‖c‖}`, the top-floor chart `floorChart ϱ k₀ ϱ` is injective. -/
theorem injOn_floorChart_top (ϱ : ℕ) (k₀ : κ) :
    Set.InjOn (floorChart ϱ k₀ ϱ) {c : ℂ | 1 ≤ ‖c‖} := by
  intro c₁ hc₁ c₂ hc₂ h
  rw [← frameGram_floorChart_top_last_last k₀ hc₁,
    ← frameGram_floorChart_top_last_last k₀ hc₂, h]

/-- For `l < ϱ`, the lower-floor chart `floorChart ϱ k₀ l` is injective on `ℂ`. -/
theorem injective_floorChart_of_lt (ϱ : ℕ) (k₀ : κ) {l : ℕ} (hlt : l < ϱ) :
    Function.Injective (floorChart ϱ k₀ l) := by
  intro c₁ c₂ h
  have hentry (c : ℂ) :
      ((floorChart ϱ k₀ l c : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
          (.inr (.inr ⟨l, hlt⟩)) (.inl ⟨l, hlt⟩) = c := by
    by_cases hc : c = 0
    · subst hc; simp
    · simp [floorChart_of_lt_entry ϱ k₀ hlt hc]
  rw [← hentry c₁, ← hentry c₂, h]

section TopFloor

variable {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}

/-- For the split form of `diag(1_κ, -1)`, `h(z, γ z) = -γ_{z z}`. -/
private theorem apply_z_z_eq_neg_frameGram (G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    G (BesselIndex.z ϱ κ) (BesselIndex.z ϱ κ) =
      -frameGram (middleGram 1) G (Fin.last ϱ) (Fin.last ϱ) := by
  simp [Fintype.sum_sum_type]

/-- For `σ ∈ H_ϱ`, the part of `σ z` in `X₀` has squared norm `‖h(z, σ z)‖² - 1`, since
`h(σ z, σ z) = -1`. -/
theorem sum_norm_sq_apply_z_of_mem_floorFixingSubgroup
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) :
    ∑ i, ‖((σ : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        (.inr (.inl (.inl i))) (BesselIndex.z ϱ κ)‖ ^ 2 =
      ‖frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ)‖ ^ 2 - 1 := by
  have he (a : Fin ϱ) := apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
  have hes (a : Fin ϱ) := apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
  have hiso := congrFun₂ (unitaryGroupOf.conjTranspose_mul_mul_cancel σ) (BesselIndex.z ϱ κ)
    (BesselIndex.z ϱ κ)
  rw [← norm_neg, ← apply_z_z_eq_neg_frameGram]
  simp only [BesselIndex.z] at he hes hiso ⊢
  apply Complex.ofReal_injective
  simp [Matrix.mul_apply, Fintype.sum_sum_type, he, hes, Matrix.one_apply,
    Complex.conj_mul'] at hiso
  push_cast
  linear_combination hiso

/-- For `σ ∈ H_ϱ`, `1 ≤ ‖h(z, σ z)‖`. -/
theorem one_le_norm_frameGram_of_mem_floorFixingSubgroup
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ) :
    1 ≤ ‖frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ)‖ := by
  have h := sum_norm_sq_apply_z_of_mem_floorFixingSubgroup hσ
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg
    ‖((σ : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
      (.inr (.inl (.inl i))) (BesselIndex.z ϱ κ)‖
  nlinarith [norm_nonneg (frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ))]

/-- **Cartan decomposition of the top floor group.** Every `σ ∈ H_ϱ`, the group of the elements of
`G₁` fixing the hyperbolic pairs, is `ι(h) w_ϱ(c) ι(h')` for some `h, h' ∈ U(κ)`, where
`c = h(z, σ z)` and `w_ϱ(c)` is the chart of the top floor, here the boost at `c`. -/
theorem exists_eq_splitInclusion_mul_floorChart_mul (k₀ : κ) {c : ℂ}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    (hc : frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = c) :
    ∃ h h' : unitaryGroup κ ℂ,
      σ = splitInclusion ϱ 1 h * floorChart ϱ k₀ ϱ c * splitInclusion ϱ 1 h' := by
  set G := ((σ : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) with hG
  have hc1 : 1 ≤ ‖c‖ := hc ▸ one_le_norm_frameGram_of_mem_floorFixingSubgroup hσ
  obtain ⟨u, hu, huv⟩ := exists_mem_unitaryGroup_mulVec_single_eq k₀
    fun i ↦ G (.inr (.inl (.inl i))) (BesselIndex.z ϱ κ)
  have hn := sum_norm_sq_apply_z_of_mem_floorFixingSubgroup hσ
  rw [← hG, hc] at hn
  rw [hn] at huv
  set g := splitInclusion ϱ 1 ⟨u, hu⟩ * splitBoost ϱ k₀ c hc1 with hg
  -- `g` and `σ` agree on `z`: on `X₀` by the choice of `u`, at `z` both are `-c`.
  have hcol : ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
      Pi.single (BesselIndex.z ϱ κ) 1 = G *ᵥ Pi.single (BesselIndex.z ϱ κ) 1 := by
    rw [hg, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, splitBoost_mulVec_single_z,
      mulVec_single_one]
    have he (a : Fin ϱ) := apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
    have hes (a : Fin ϱ) := apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
    have hzz := hc ▸ apply_z_z_eq_neg_frameGram G
    simp only [← hG, BesselIndex.z] at he hes hzz
    ext (a | (i | ⟨⟩) | a)
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, he, Matrix.one_apply]
    · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] using congrFun huv i
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, hzz]
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, hes, Matrix.one_apply]
  have hgH : g ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ :=
    mul_mem (floorFixingSubgroup_antitone (Nat.le_succ ϱ)
      (splitInclusion_mem_floorFixingSubgroup 1 _)) (splitBoost_mem_floorFixingSubgroup k₀ c hc1)
  obtain ⟨h', hh'⟩ := (range_splitInclusion isRegular_one.left).ge
    (inv_mul_mem_floorFixingSubgroup_succ_of_mulVec_z hσ hgH hcol)
  refine ⟨⟨u, hu⟩, h', ?_⟩
  rw [floorChart_top_of_one_le k₀ hc1, ← hg, hh', mul_inv_cancel_left]

end TopFloor

end TauCeti
