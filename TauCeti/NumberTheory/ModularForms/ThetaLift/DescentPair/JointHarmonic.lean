/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Staircase
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Fock
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Edge
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Cyclic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Fin.StrictAnti
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Exists
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Uniqueness
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.LowestKType

/-!
# The joint harmonic of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with spaces `W` of rank `r` and
`V = I_n`, column counts `k⁺`, `k⁻` and doubled target parameter `l_O = O.paramV`, and let `l` be
a doubled parameter on `W` that fits `O` (`TauCeti.ThetaLift.DescentPair.FitsParams`).

At each infinite place `τ`, the staircase product `P_τ = TauCeti.staircaseProd` in the variables
`Fin n × r` with signs `1` on the rows, `O.signs` on the columns, keys `l_O τ`, `l τ`, and
exponents `k⁺ τ` (sign `1`) and `k⁻ τ` (sign `-1`) is a joint harmonic for the dual pair of
`(V, W)` with shifts `r₋ = O.negCount` and `⌊n / 2⌋ + e_μ(τ)`
(`TauCeti.ThetaLift.DescentPair.FitsParams.isJointHarmonic_staircaseProd`). Its column weight
identifies the lowest `K`-type of `l τ` at each basis vector of `W`
(`TauCeti.ThetaLift.DescentPair.FitsParams.lowestKType_eq`).

Globally, the Fock polynomial `O.fockPoly` of the highest vector `v⁺` of the weight of `V` for
`l_O` is the product over the infinite places of the renamed staircase products `P_τ`
(`TauCeti.ThetaLift.DescentPair.FitsParams.fockPoly_highestVector`), and is therefore a nonzero
scalar multiple of the chosen joint harmonic `TauCeti.jointHarmonic`
(`TauCeti.ThetaLift.DescentPair.FitsParams.exists_fockPoly_highestVector_eq_smul_jointHarmonic`).

## Main results

* `TauCeti.ThetaLift.DescentPair.FitsParams.isJointHarmonic_staircaseProd`: at every infinite
  place, the staircase product of `k⁺`, `k⁻` is a joint harmonic for `l_O τ` and `l τ`.
* `TauCeti.ThetaLift.DescentPair.FitsParams.lowestKType_eq`: the lowest `K`-type of `l τ` in
  terms of `k⁺`, `k⁻` and the weight of `O`.
* `TauCeti.ThetaLift.DescentPair.FitsParams.fockPoly_highestVector`: `O.fockPoly v⁺` is the
  product over the infinite places of the renamed staircase products.
* `TauCeti.ThetaLift.DescentPair.FitsParams.exists_fockPoly_highestVector_eq_smul_jointHarmonic`:
  `O.fockPoly v⁺` is a nonzero scalar multiple of `TauCeti.jointHarmonic`.

## Attribution

Adapted from `New.DescentPair.fockPoly_highestVector`,
`New.DescentPair.FitsParams.isJointHighest_productOfMinors`,
`New.DescentPair.FitsParams.lowestKType_eq_staircaseWeight`,
`New.DescentPair.FitsParams.isJointHarmonic_productOfMinors`, and
`New.DescentPair.FitsParams.exists_isJointHarmonic` in
`src/New/UpperBound/Objects/AuxiliaryPair.lean` of `leanprover-community/riemann-hypothesis`
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
product of minors at an infinite place is `TauCeti.staircaseProd`, and the joint harmonics follow
the convention of `TauCeti.IsJointHarmonic`.
-/

public noncomputable section

open Finset Fintype Matrix MvPolynomial NumberField TauCeti.DiscreteSeries TauCeti.DualWeylModule

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The number of columns of `W` whose sign is not `1` is `O.negCount`. -/
private theorem card_filter_decide_signs_eq_false :
    #{c : r | decide (O.signs c = 1) = false} = O.negCount := by
  rw [negCount_def, Fintype.card_subtype]
  congr 1; ext c; simp [Int.units_ne_iff_mul_eq_neg_one]

/-- The numbers of basis vectors of `W` of sign `1` and of sign `-1` add up to the rank. -/
private theorem card_signs_eq_one_add_negCount :
    Fintype.card {c // O.signs c = 1} + O.negCount = Fintype.card r := by
  rw [negCount_def, Fintype.card_subtype, Fintype.card_subtype]
  simpa [Int.units_ne_iff_mul_eq_neg_one] using
    Finset.card_filter_add_card_filter_not (s := univ) (p := fun c : r ↦ O.signs c = 1)

/-- The gap of the block rule is at least the difference of the ranks. -/
private theorem sub_le_five_hundred_mul_add_pow_three (a b : ℕ) : a - b ≤ 500 * (a + b) ^ 3 :=
  ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))

open Classical in
/-- Applying `O.fockMatrix` to the highest vector for `O.paramV` gives the tensor of the
evaluation vectors of `1` for `O.plusShape` and of the reversal matrix for `O.minusShape`. -/
private theorem fockMatrix_mulVec_highestVector :
    O.fockMatrix.map (Int.cast : ℤ → ℂ) *ᵥ
        highestVector (N := fun _ ↦ n) ℂ O.colLen_zero_weightShape_le O.paramV =
      fun p ↦ (∏ τ, evalVector (O.plusShape τ)
          (YoungDiagram.le_rect_iff.mp (O.plusShape_le_rect τ)).1 1 (p.1 τ)) *
        (∏ τ, evalVector (O.minusShape τ)
          (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1
          (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) (p.2 τ)) := by
  funext p
  have hha (τ : InfinitePlace E) : highestArray ℂ (O.paramV τ) = 1 :=
    highestArray_of_strictAnti ℂ (O.strictAnti_paramV τ)
  have h1 := fun τ ↦ mixedCartanMatrix_mulVec_evalVector_one (R := ℂ)
    (O.rowLen_zero_complementShape τ) (O.colLen_complementShape_add_colLen_minusShape τ)
    (O.rowLen_weightShape τ) (O.colLen_zero_weightShape_le τ)
  simp only [mulVec, dotProduct, Matrix.map_apply, fockMatrix_apply, Int.cast_prod,
    highestVector_def, prodEvalVector_apply, hha, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun τ (u : BoundedSSYT n (O.weightShape τ)) ↦
    ((mixedCartanMatrix (O.rowLen_zero_complementShape τ)
      (O.colLen_complementShape_add_colLen_minusShape τ) (O.rowLen_weightShape τ)
      (p.1 τ, p.2 τ) u : ℤ) : ℂ) *
      evalVector (O.weightShape τ) (O.colLen_zero_weightShape_le τ) 1 u)]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa [mulVec, dotProduct, Matrix.map_apply] using congrFun (h1 τ) (p.1 τ, p.2 τ)

namespace FitsParams

variable {O} {l : InfinitePlace E → r → ℤ}

/-- At a basis vector of sign `1`, `O.numbering c` is its position among positive basis vectors
in decreasing order of `l τ`. -/
private theorem card_filter_pos_eq_numbering (h : O.FitsParams l) (τ : InfinitePlace E) {c : r}
    (hc : O.signs c = 1) :
    #{d : r | decide (O.signs d = 1) ∧ l τ c < l τ d} = O.numbering c := by
  rw [h.numbering_eq τ c, hc]; congr 1; ext d; simp

/-- At a basis vector of sign `-1`, `O.numbering c` is its position among negative basis vectors
in increasing order of `l τ`. -/
private theorem card_filter_neg_eq_numbering (h : O.FitsParams l) (τ : InfinitePlace E) {c : r}
    (hc : O.signs c = -1) :
    #{d : r | decide (O.signs d = 1) = false ∧ l τ d < l τ c} = O.numbering c := by
  rw [h.numbering_eq τ c, hc]
  congr 1; ext d; simp [Int.units_ne_iff_mul_eq_neg_one]

/-- The row weight of `staircaseProd` for `k⁺`, `k⁻` agrees with the shifted lowest `K`-type of
`O.paramV τ`. -/
private theorem isKHighest_fockRowHom_staircaseProd (h : O.FitsParams l) (τ : InfinitePlace E) :
    IsKHighest (fockRowHom ℂ (fun _ : Fin n ↦ true) (fun c ↦ decide (O.signs c = 1)))
      (fun _ : Fin n ↦ true) (O.paramV τ)
      (fun a ↦ (lowestKType (fun _ : Fin n ↦ true) (O.paramV τ) a : ℂ) -
        (O.negCount : ℤ) + (Fintype.card r : ℂ) / 2)
      (staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
        fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) := by
  have hk : ∀ η : Bool, ∀ p < Fintype.card (Fin n),
      #{c : r | decide (O.signs c = 1) = η} < p →
        (if η then O.colsPlus τ p else O.colsMinus τ p) = 0 := by
    rintro (_ | _) p _ hp
    · apply h.colsMinus_eq_zero τ p
      rwa [← O.card_filter_decide_signs_eq_false]
    · apply h.colsPlus_eq_zero τ p
      rw [Fintype.card_subtype]; convert hp using 2; ext c; simp
  convert TauCeti.isKHighest_fockRowHom_staircaseProd (K := ℂ)
    (ε' := fun c ↦ decide (O.signs c = 1)) (l' := O.paramV τ) (h.isBlockRule τ).left.injective
    hk using 1
  funext a
  have hsignsC : (#{c : r | decide (O.signs c = 1) = true} : ℂ) + (O.negCount : ℂ) =
      (Fintype.card r : ℂ) := by
    simpa [Fintype.card_subtype] using
      congrArg (Nat.cast : ℕ → ℂ) O.card_signs_eq_one_add_negCount
  have hreflect : ∑ j ∈ Ioo (a : ℕ) n, (O.colsMinus τ (n - j) : ℂ) =
      ∑ j ∈ Ico 1 (n - (a : ℕ)), (O.colsMinus τ j : ℂ) := by
    rw [← Ico_add_one_left_eq_Ioo,
      sum_Ico_reflect (fun j ↦ (O.colsMinus τ j : ℂ)) (a + 1) (Nat.le_succ n),
      Nat.add_sub_cancel_left, Nat.add_sub_add_right]
  have hsplit : ∑ j ∈ Ico 1 (n - (a : ℕ)), (O.colsMinus τ j : ℂ) +
      ∑ j ∈ Ioo (n - 1 - (a : ℕ)) n, (O.colsMinus τ j : ℂ) =
      ∑ j ∈ Ico 1 n, (O.colsMinus τ j : ℂ) := by
    rw [← Ico_add_one_left_eq_Ioo (n - 1 - (a : ℕ)),
      show n - 1 - (a : ℕ) + 1 = n - (a : ℕ) by omega]
    exact sum_Ico_consecutive _ (by omega) (Nat.sub_le n a)
  rw [(O.isDoubledHCParameter_paramV τ).lowestKType_const true a, columnHighestWeight_def,
    Fintype.card_fin, (O.strictAnti_paramV τ).card_filter_lt_apply a,
    (O.strictAnti_paramV τ).card_filter_apply_lt a, O.detWeight_def,
    O.card_filter_decide_signs_eq_false]
  have hsum : ∑ j ∈ Ioo (a : ℕ) n, (O.columnWeight τ j : ℂ) =
      ∑ j ∈ Ioo (a : ℕ) n, (O.colsPlus τ j : ℂ) +
        ∑ j ∈ Ioo (a : ℕ) n, (O.colsMinus τ (n - j) : ℂ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [O.columnWeight_def, Nat.cast_add]
  simp only [↓reduceIte, Bool.false_eq_true]; push_cast; rw [hsum, hreflect]
  linear_combination -(hsignsC / 2) + hsplit

/-- The staircase product is termwise harmonic for the columns of `W`, because `r < n`. -/
private theorem isColTermwiseHarmonic_staircaseProd (h : O.FitsParams l) (τ : InfinitePlace E) :
    IsColTermwiseHarmonic (fun c ↦ decide (O.signs c = 1))
      (staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
        fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) := by
  refine TauCeti.isColTermwiseHarmonic_staircaseProd
    (O.isDoubledHCParameter_paramV τ).injective fun i _ j _ hij ↦ ?_
  have hsigns := O.card_signs_eq_one_add_negCount
  have hrank : Fintype.card r < n := O.card_lt
  rw [Fintype.card_fin] at hij
  by_cases hi : Fintype.card {c // O.signs c = 1} < i
  · exact Or.inl (h.colsPlus_eq_zero τ i hi)
  · exact Or.inr (h.colsMinus_eq_zero τ j (by omega))

/-- The column weight of `staircaseProd` for `k⁺`, `k⁻`, in terms of the numbering of the basis
of `W`. -/
private theorem isKHighest_fockColHom_staircaseProd (h : O.FitsParams l) (τ : InfinitePlace E) :
    IsKHighest (fockColHom ℂ (fun _ : Fin n ↦ true) (fun c ↦ decide (O.signs c = 1)))
      (fun c ↦ decide (O.signs c = 1)) (l τ)
      (fun c ↦ if O.signs c = 1 then
          (n : ℂ) / 2 + ∑ j ∈ Ioo (O.numbering c) n, (O.colsPlus τ j : ℂ)
        else -((n : ℂ) / 2 + ∑ j ∈ Ioo (O.numbering c) n, (O.colsMinus τ j : ℂ)))
      (staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
        fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) := by
  convert TauCeti.isKHighest_fockColHom_staircaseProd (K := ℂ)
    (ε' := fun c ↦ decide (O.signs c = 1)) (l := l τ) (O.isDoubledHCParameter_paramV τ).injective
    (fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) using 1
  funext c
  by_cases hc : O.signs c = 1
  · simp only [hc, ↓reduceIte, decide_true, Fintype.card_fin, h.card_filter_pos_eq_numbering τ hc]
  · have hc' : O.signs c = -1 := by simpa [Int.units_ne_iff_mul_eq_neg_one] using hc
    simp only [hc, ↓reduceIte, decide_false, Bool.false_eq_true, Fintype.card_fin,
      h.card_filter_neg_eq_numbering τ hc']

/-- **The lowest `K`-type of a fitting parameter.** At an infinite place `τ` and basis vector `c`
of `W`, the lowest `K`-type of `l τ` is `⌊n / 2⌋ + e_μ(τ) + ∑_{o(c) < j < n} k⁺(τ, j)` when `c`
has sign `1`, and `⌊n / 2⌋ + e_μ(τ) - n - ∑_{o(c) < j < n} k⁻(τ, j)` when `c` has sign `-1`,
where `o(c) = O.numbering c`. -/
theorem lowestKType_eq (h : O.FitsParams l) (τ : InfinitePlace E) (c : r) :
    lowestKType (fun d ↦ decide (O.signs d = 1)) (l τ) c =
      if O.signs c = 1 then
        ((n / 2 : ℕ) : ℤ) + O.weight τ + ∑ j ∈ Ioo (O.numbering c) n, (O.colsPlus τ j : ℤ)
      else
        ((n / 2 : ℕ) : ℤ) + O.weight τ - n -
          ∑ j ∈ Ioo (O.numbering c) n, (O.colsMinus τ j : ℤ) := by
  set P := staircaseProd (fun d ↦ decide (O.signs d = 1)) (O.paramV τ) (l τ) ℂ
    fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p
  have hm := h.paramsCorrespond.symm.isMatching τ
  obtain ⟨Φ, hΦ⟩ := hm.exists_isJointHarmonic
  have h1sign : (fun a : Fin n ↦ decide ((1 : Fin n → ℤˣ) a = 1)) = fun _ ↦ true := by ext; simp
  have hcol := h.isKHighest_fockColHom_staircaseProd τ
  obtain ⟨a, ha⟩ := hm.exists_eq_smul_of_row_weight
    (sub_le_five_hundred_mul_add_pow_three _ _) hΦ
    (h1sign ▸ isRowTermwiseHarmonic_const true P) (h.isColTermwiseHarmonic_staircaseProd τ)
    (h1sign ▸ h.isKHighest_fockRowHom_staircaseProd τ)
    (fun _ _ hcd hlt ↦ h1sign ▸ hcol.map_single_apply_eq_zero hcd hlt)
  have hPne : P ≠ 0 := staircaseProd_ne_zero _ ℂ (O.isDoubledHCParameter_paramV τ).injective
    (h.isBlockRule τ).left.injective _
  have heigen := hcol.map_single_self_apply c
  have h2 := hΦ.isKHighest_fockColHom.map_single_self_apply c
  rw [h1sign] at h2
  rw [ha, map_smul, h2, smul_comm, ← ha] at heigen
  have heq := ((smul_left_inj hPne).mp heigen).symm
  apply Int.cast_injective (α := ℂ)
  split_ifs at heq ⊢ <;> rw [Fintype.card_fin] at heq <;> push_cast at heq ⊢ <;>
    linear_combination -heq

/-- **The staircase product of a descent pair is a joint harmonic.** At every infinite place `τ`,
the staircase product for `O.paramV τ`, `l τ` and exponents `k⁺ τ`, `k⁻ τ` is a joint harmonic
for the dual pair of `(V, W)` with shifts `O.negCount` and `⌊n / 2⌋ + O.weight τ`. -/
theorem isJointHarmonic_staircaseProd (h : O.FitsParams l) (τ : InfinitePlace E) :
    IsJointHarmonic ℂ (fun _ : Fin n ↦ true) (fun c ↦ decide (O.signs c = 1))
      O.negCount ((n / 2 : ℕ) + O.weight τ) (O.paramV τ) (l τ)
      (staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
        fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) where
  ne_zero := staircaseProd_ne_zero _ ℂ (O.isDoubledHCParameter_paramV τ).injective
    (h.isBlockRule τ).left.injective _
  isRowTermwiseHarmonic := isRowTermwiseHarmonic_const _ _
  isColTermwiseHarmonic := h.isColTermwiseHarmonic_staircaseProd τ
  isKHighest_fockRowHom := h.isKHighest_fockRowHom_staircaseProd τ
  isKHighest_fockColHom := by
    convert h.isKHighest_fockColHom_staircaseProd τ using 1
    funext c
    rw [h.lowestKType_eq τ c, Fintype.card_fin]
    split_ifs <;> push_cast <;> ring

/-- Evaluating `O.fockLetters ε` at `τ` on the minor of the matrix of variables on the first `p`
rows in the decreasing order of `ε l_O` and the first `p` columns gives the renamed staircase minor
for the columns of sign `ε` and the keys `ε l_O`, `ε l`, if `W` has at least `p` basis vectors of
sign `ε`. -/
private theorem fockLetters_rename_mvPolynomialMinor (h : O.FitsParams l) (τ : InfinitePlace E)
    (ε : ℤˣ) {p : ℕ} (hpn : p ≤ n) (hp : p ≤ Fintype.card {c // O.signs c = ε})
    {row : Fin p → Fin n}
    (hrow : ∀ b, #{a | (ε : ℤ) * O.paramV τ (row b) < ε * O.paramV τ a} = (b : ℕ)) :
    O.fockLetters ε (rename (Sigma.mk τ) (mvPolynomialMinor ℂ row (Fin.castLE hpn))) =
      rename (Prod.mk τ) (staircaseMinor (fun c ↦ decide (O.signs c = ε))
        (fun a ↦ (ε : ℤ) * O.paramV τ a) (fun c ↦ (ε : ℤ) * l τ c) ℂ p) := by
  choose col hcol hcol_uniq using fun b : Fin p ↦ h.existsUnique_numbering ε (b.isLt.trans_le hp)
  have hε : Function.Injective fun x : ℤ ↦ (ε : ℤ) * x := mul_right_injective₀ ε.ne_zero
  rw [staircaseMinor_eq_mvPolynomialMinor ℂ (l' := fun a ↦ (ε : ℤ) * O.paramV τ a)
    (l := fun c ↦ (ε : ℤ) * l τ c) (hε.comp (O.strictAnti_paramV τ).injective)
    (hε.comp (h.isBlockRule τ).left.injective).injOn (row := row) (col := col)
    (fun b ↦ decide_eq_true (hcol b).1) hrow fun b ↦ ?_]
  · simp only [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
    congr 1
    ext1 a b
    have hfilter : ({c | O.signs c = ε ∧ O.numbering c = b} : Finset r) = {col b} := by
      ext c
      simpa using ⟨hcol_uniq b c, fun hc ↦ hc ▸ hcol b⟩
    simp [hfilter]
  · rw [← (hcol b).2, h.numbering_eq τ, (hcol b).1]
    simp

/-- Evaluating `O.fockLetters 1` on a highest-weight column minor of height `p ≤ r₊` at `τ` gives
the renamed positive staircase minor `M_{+,p}`. -/
private theorem fockLetters_one_rename_columnMinor (h : O.FitsParams l) (τ : InfinitePlace E)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {j : ℕ}
    (hp : μ.colLen j ≤ Fintype.card {c // O.signs c = 1}) :
    O.fockLetters 1 (rename (Sigma.mk τ)
        (columnMinor ℂ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hμ)) j)) =
      rename (Prod.mk τ)
        (staircaseMinor (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ (μ.colLen j)) := by
  rw [columnMinor_highestWeight, h.fockLetters_rename_mvPolynomialMinor τ 1 _ hp]
  · simp only [Units.val_one, one_mul]
  · simp [(O.strictAnti_paramV τ).card_filter_lt_apply]

/-- Evaluating `O.fockLetters (-1)` on the row-reversed highest-weight column minor of height
`p ≤ r₋` at `τ` gives the renamed negative staircase minor `M_{-,p}`. -/
private theorem fockLetters_neg_one_rename_columnMinor (h : O.FitsParams l) (τ : InfinitePlace E)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {j : ℕ} (hp : μ.colLen j ≤ O.negCount) :
    O.fockLetters (-1) (rename (Sigma.mk τ)
        (mvPolynomialMulLeft (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ)ᵀ
          (columnMinor ℂ μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hμ)) j))) =
      rename (Prod.mk τ)
        (staircaseMinor (fun c ↦ !decide (O.signs c = 1)) (-O.paramV τ) (-l τ) ℂ (μ.colLen j)) := by
  have hrev (k : ℕ) (hk : k ≤ n) :
      mvPolynomialMulLeft (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ)ᵀ
          (mvPolynomialMinor ℂ (Fin.castLE hk) (Fin.castLE hk)) =
        mvPolynomialMinor ℂ (fun a ↦ (Fin.castLE hk a).rev) (Fin.castLE hk) := by
    simp only [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
    congr 1
    ext1 a b
    simp [PEquiv.toMatrix_apply, apply_ite C, ite_mul]
  have hsign (c : r) : decide (O.signs c = -1) = !decide (O.signs c = 1) := by
    rcases Int.units_eq_one_or (O.signs c) with hc | hc <;> simp [hc]
  rw [columnMinor_highestWeight, hrev,
    h.fockLetters_rename_mvPolynomialMinor τ (-1) _ (O.negCount_def ▸ hp)]
  · simp only [hsign, Units.val_neg, Units.val_one, neg_one_mul, Pi.neg_def]
  · intro b
    simp only [Units.val_neg, Units.val_one, neg_one_mul, neg_lt_neg_iff]
    rw [(O.strictAnti_paramV τ).card_filter_apply_lt, Fin.val_rev, Fin.val_castLE]
    have := b.isLt.trans_le ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)
    omega

/-- **The Fock polynomial of the highest vector.** For a fitting parameter `l`, `O.fockPoly` of
the highest vector for `O.paramV` is the product over the infinite places of the renamed staircase
products of `k⁺` and `k⁻`. -/
theorem fockPoly_highestVector (h : O.FitsParams l) :
    O.fockPoly (highestVector (N := fun _ ↦ n) ℂ O.colLen_zero_weightShape_le O.paramV) =
      ∏ τ : InfinitePlace E, rename (Prod.mk τ)
        (staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
          fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) := by
  classical
  have hIoo {k : ℕ → ℕ} (hk : ∀ i ∉ Set.Ioo 0 n, k i = 0)
      (f : ℕ → MvPolynomial (InfinitePlace E × Fin n × r) ℂ) :
      ∏ p ∈ Ioo 0 n, f p ^ k p = ∏ p ∈ range n, f p ^ k p :=
    prod_subset (fun p hp ↦ mem_range.mpr (mem_Ioo.mp hp).2) fun p _ hp ↦ by
      rw [hk p (by simpa using hp), pow_zero]
  have hplus_le (τ : InfinitePlace E) : (O.plusShape τ).colLen 0 ≤ n :=
    (YoungDiagram.le_rect_iff.mp (O.plusShape_le_rect τ)).1
  have hminus_le (τ : InfinitePlace E) : (O.minusShape τ).colLen 0 ≤ n :=
    (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1
  rw [fockPoly_apply, O.fockMatrix_mulVec_highestVector, O.tensorPoly_apply_mul
    (fun T ↦ ∏ τ, evalVector (O.plusShape τ) (hplus_le τ) 1 (T τ))
    (fun T ↦ ∏ τ, evalVector (O.minusShape τ) (hminus_le τ)
      (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) (T τ)),
    prodGramPoly_prod, prodGramPoly_prod]
  simp only [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [gramPoly_evalVector (hplus_le τ) (hplus_le τ), transpose_one, mvPolynomialMulLeft_one,
    AlgHom.id_apply, gramPoly_evalVector (hminus_le τ) (hminus_le τ),
    bideterminant_eq_prod_range ℂ (O.plusShape τ) _ _ le_rfl,
    bideterminant_eq_prod_range ℂ (O.minusShape τ) _ _ le_rfl, staircaseProd_def, Fintype.card_fin]
  simp only [map_prod, map_mul, map_pow]
  congr 1
  · rw [Finset.prod_congr rfl fun j _ ↦ h.fockLetters_one_rename_columnMinor τ (hplus_le τ)
      (((O.plusShape τ).colLen_anti 0 j (Nat.zero_le _)).trans <| by
        rw [plusShape_def]
        exact YoungDiagram.colLen_zero_ofColCounts_le fun i hi ↦
          h.colsPlus_eq_zero τ i (Finset.mem_Ioo.mp hi).1)]
    simpa [plusShape_def, hIoo fun _ ↦ O.colsPlus_eq_zero_of_notMem τ] using
      YoungDiagram.prod_colLen_ofColCounts n (O.colsPlus τ) fun p ↦ rename (Prod.mk τ)
        (staircaseMinor (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ p)
  · rw [Finset.prod_congr rfl fun j _ ↦ h.fockLetters_neg_one_rename_columnMinor τ (hminus_le τ)
      (((O.minusShape τ).colLen_anti 0 j (Nat.zero_le _)).trans <| by
        rw [minusShape_def]
        exact YoungDiagram.colLen_zero_ofColCounts_le fun i hi ↦
          h.colsMinus_eq_zero τ i (Finset.mem_Ioo.mp hi).1)]
    simpa [minusShape_def, hIoo fun _ ↦ O.colsMinus_eq_zero_of_notMem τ] using
      YoungDiagram.prod_colLen_ofColCounts n (O.colsMinus τ) fun p ↦ rename (Prod.mk τ)
        (staircaseMinor (fun c ↦ !decide (O.signs c = 1)) (-O.paramV τ) (-l τ) ℂ p)

/-- **The Fock polynomial of the highest vector is a multiple of the chosen joint harmonic.**
For a fitting parameter `l`, `O.fockPoly` of the highest vector for `O.paramV` equals a nonzero
scalar times `TauCeti.jointHarmonic`. -/
theorem exists_fockPoly_highestVector_eq_smul_jointHarmonic (h : O.FitsParams l) :
    ∃ c : ℂ, c ≠ 0 ∧
      O.fockPoly (highestVector (N := fun _ ↦ n) ℂ O.colLen_zero_weightShape_le O.paramV) =
        c • jointHarmonic (fun _ ↦ (O.negCount : ℤ))
          (fun τ ↦ ((n / 2 : ℕ) : ℤ) + O.weight τ) l O.paramV O.signs 1 := by
  have hplace (τ : InfinitePlace E) :
      ∃ c : ℂ, c ≠ 0 ∧
        staircaseProd (fun c ↦ decide (O.signs c = 1)) (O.paramV τ) (l τ) ℂ
            (fun η p ↦ if η then O.colsPlus τ p else O.colsMinus τ p) =
          c • jointHarmonicAt (fun _ ↦ (O.negCount : ℤ))
            (fun τ ↦ ((n / 2 : ℕ) : ℤ) + O.weight τ) l O.paramV O.signs 1 τ := by
    have hP := h.isJointHarmonic_staircaseProd τ
    have hQ := isJointHarmonic_jointHarmonicAt (s := O.signs) (t := (1 : Fin n → ℤˣ))
      (fun _ ↦ (O.negCount : ℤ)) (fun τ ↦ ((n / 2 : ℕ) : ℤ) + O.weight τ) l O.paramV τ ⟨_, hP⟩
    obtain ⟨c, hc⟩ := (h.paramsCorrespond.symm.isMatching τ).exists_eq_smul_of_isPreJointHarmonic
      (sub_le_five_hundred_mul_add_pow_three _ _) hP.isPreJointHarmonic hQ.isPreJointHarmonic
    exact ⟨c, fun h0 ↦ hP.ne_zero (by simp [hc, h0]), hc⟩
  choose c hc_ne hc_eq using hplace
  refine ⟨∏ τ, c τ, Finset.prod_ne_zero_iff.mpr fun τ _ ↦ hc_ne τ, ?_⟩
  rw [h.fockPoly_highestVector, jointHarmonic_def, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [hc_eq τ, map_smul]

end FitsParams

end TauCeti.ThetaLift.DescentPair
