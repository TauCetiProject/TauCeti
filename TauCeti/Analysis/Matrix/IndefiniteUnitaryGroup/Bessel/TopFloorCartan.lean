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
import TauCeti.Data.Matrix.Mul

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
* `TauCeti.frameGram_splitBoost`: `h(z, b(a) z) = a`.
* `TauCeti.frameGram_floorChart_top`: `h(z, w_ϱ(c) z) = c` for `1 ≤ |c|`.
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

open Matrix ComplexConjugate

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
theorem splitBoost_mem_floorFixingSubgroup (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    splitBoost ϱ k₀ a ha ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ := by
  rw [mem_floorFixingSubgroup]
  rintro i (b | (j | ⟨⟩) | b) hj
  · rcases i with c | (m | ⟨⟩) | c <;> simp [splitBoostMatrix, Matrix.one_apply]
  · simp at hj
  · simp at hj
  · rcases i with c | (m | ⟨⟩) | c <;> simp [splitBoostMatrix, Matrix.one_apply]

/-- **The boost has `h(z, b(a) z) = a`**: the corner of `z` in its frame Gram matrix is `a`. -/
theorem frameGram_splitBoost (k₀ : κ) (a : ℂ) (ha : 1 ≤ ‖a‖) :
    frameGram (middleGram 1) ((splitBoost ϱ k₀ a ha : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = a := by
  simp [splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

/-- For `c ≠ 0` the point `c / min(1, ‖c‖)` lies outside the open unit disc. -/
theorem one_le_norm_div_min {c : ℂ} (hc : c ≠ 0) : 1 ≤ ‖c / (min 1 ‖c‖ : ℝ)‖ := by
  have h_pos : 0 < min 1 ‖c‖ := lt_min one_pos (norm_pos_iff.2 hc)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h_pos.le, one_le_div h_pos]
  exact min_le_right _ _

variable (ϱ) in
/-- The **chart `w_l(c)` of the floor `l`**: on the top floor `l = ϱ` and for `c ≠ 0` it is the
boost at `c / min(1, ‖c‖)`; for `l < ϱ` and `c ≠ 0` it is the Weyl element `w_l(c)` of the floor
`l`; in the remaining cases it is `1`. -/
noncomputable def floorChart (k₀ : κ) (l : ℕ) (c : ℂ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) :=
  if h : l = ϱ ∧ c ≠ 0 then splitBoost ϱ k₀ _ (one_le_norm_div_min h.2)
  else if h' : l < ϱ ∧ c ≠ 0 then floorWeylElement (middleGram 1) ⟨l, h'.1⟩ (Units.mk0 c h'.2)
  else 1

/-- On the top floor and for `1 ≤ ‖c‖` the chart is the boost at `c`. -/
theorem floorChart_top_of_one_le (k₀ : κ) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    floorChart ϱ k₀ ϱ c = splitBoost ϱ k₀ c hc := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hc)
  simp only [floorChart, ne_eq, hc0, not_false_eq_true, and_self, ↓reduceDIte]
  congr 1
  rw [min_eq_left hc, Complex.ofReal_one, div_one]

/-- **The chart of the top floor has `h(z, w_ϱ(c) z) = c`** for `1 ≤ ‖c‖`. -/
theorem frameGram_floorChart_top (k₀ : κ) {c : ℂ} (hc : 1 ≤ ‖c‖) :
    frameGram (middleGram 1) ((floorChart ϱ k₀ ϱ c : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = c := by
  rw [floorChart_top_of_one_le k₀ hc, frameGram_splitBoost]

/-- **Cartan decomposition of the top floor group.** Every `σ ∈ H_ϱ`, the group of the elements of
`G₁` fixing the hyperbolic pairs, is `ι(h) w_ϱ(c) ι(h')` for some `h, h' ∈ U(κ)`, where
`c = h(z, σ z)` and `w_ϱ(c)` is the chart of the top floor, here the boost at `c`. -/
theorem exists_eq_splitInclusion_mul_floorChart_mul (k₀ : κ) {c : ℂ}
    {σ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hσ : σ ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ)
    (hc : frameGram (middleGram 1) ((σ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (Fin.last ϱ) (Fin.last ϱ) = c) :
    ∃ h h' : unitaryGroup κ ℂ,
      σ = splitInclusion ϱ 1 h * floorChart ϱ k₀ ϱ c * splitInclusion ϱ 1 h' := by
  set G := ((σ : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) with hG
  set v : κ → ℂ := fun i ↦ G (.inr (.inl (.inl i))) (BesselIndex.z ϱ κ)
  -- The column of `σ` at `z` is `v - c z` with `v ∈ X₀`, and `h(σ z, σ z) = -1`.
  have hzz : G (BesselIndex.z ϱ κ) (BesselIndex.z ϱ κ) = -c := by
    have : -G (BesselIndex.z ϱ κ) (BesselIndex.z ϱ κ) = c := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hc
    rw [← this, neg_neg]
  have he (a : Fin ϱ) : G (.inl a) (BesselIndex.z ϱ κ) = 0 := by
    simpa [Matrix.one_apply] using
      apply_inl_row_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
  have hes (a : Fin ϱ) : G (.inr (.inr a)) (BesselIndex.z ϱ κ) = 0 := by
    simpa [Matrix.one_apply] using
      apply_eStar_of_mem_floorFixingSubgroup hσ a.isLt (BesselIndex.z ϱ κ)
  have hiso := congrFun₂ (unitaryGroupOf.conjTranspose_mul_mul_cancel σ) (BesselIndex.z ϱ κ)
    (BesselIndex.z ϱ κ)
  simp only [BesselIndex.z] at hzz he hes
  have hnorm : ∑ i, ‖v i‖ ^ 2 = ‖c‖ ^ 2 - 1 := by
    have : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = ((‖c‖ ^ 2 - 1 : ℝ) : ℂ) := by
      simp [← hG, Matrix.mul_apply, Fintype.sum_sum_type, he, hes, hzz, Matrix.one_apply,
        Complex.conj_mul'] at hiso
      push_cast
      linear_combination hiso
    exact_mod_cast this
  have hc1 : 1 ≤ ‖c‖ := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖v i‖
    nlinarith [norm_nonneg c]
  obtain ⟨u, hu, huv⟩ := exists_mem_unitaryGroup_mulVec_eq
    (x := Pi.single k₀ ((√(‖c‖ ^ 2 - 1) : ℝ) : ℂ)) (y := v) (by
      rw [Finset.sum_eq_single k₀ (fun i _ hi ↦ by simp [hi]) (by simp), hnorm]
      simp [Real.sq_sqrt (by nlinarith [norm_nonneg c] : (0 : ℝ) ≤ ‖c‖ ^ 2 - 1)])
  set g := splitInclusion ϱ 1 ⟨u, hu⟩ * splitBoost ϱ k₀ c hc1 with hg
  -- `g` and `σ` agree on `z`.
  have hcol : ∀ i, ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
      i (BesselIndex.z ϱ κ) = G i (BesselIndex.z ϱ κ) := by
    rintro (a | (i | ⟨⟩) | a)
    · simp [hg, he, splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
    · simpa [hg, splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type, mulVec,
        dotProduct] using congrFun huv i
    · simp [hg, hzz, splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [hg, hes, splitBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  have hgH : g ∈ floorFixingSubgroup ϱ (middleGram 1) ϱ :=
    mul_mem (floorFixingSubgroup_antitone (Nat.le_succ ϱ)
      (splitInclusion_mem_floorFixingSubgroup 1 _)) (splitBoost_mem_floorFixingSubgroup k₀ c hc1)
  have hmem : g⁻¹ * σ ∈ floorFixingSubgroup ϱ (middleGram 1) (ϱ + 1) := by
    refine mem_floorFixingSubgroup_succ_of_apply_z (mul_mem (inv_mem hgH) hσ)
      (mulVec_single_one_eq_single_one_iff.1 ?_)
    have hσg : G *ᵥ Pi.single (BesselIndex.z ϱ κ) 1 =
        ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *ᵥ
          Pi.single (BesselIndex.z ϱ κ) 1 := by
      ext i
      rw [mulVec_single_one, mulVec_single_one, col_apply, col_apply, hcol]
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← hG, hσg, mulVec_mulVec,
      Subgroup.coe_inv, Units.inv_mul, one_mulVec]
  obtain ⟨h', hh'⟩ := (range_splitInclusion isRegular_one.left).ge hmem
  refine ⟨⟨u, hu⟩, h', ?_⟩
  rw [floorChart_top_of_one_le k₀ hc1, ← hg, hh', mul_inv_cancel_left]

end TauCeti
