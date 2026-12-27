/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Step
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.DefiniteBlockRule
import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter

/-!
# Weights and parameters along the last path of admissible data

Let `D` be admissible data with host field `E`, `m = 2 ^ D.e` lifts, target rank `r = 3 ^ D.e'`,
block length `t = 5 * 3 ^ D.e'` and half-gap `g = (3 ^ D.e') ^ 8`. The last path of the two grids
runs through the nodes `(z, j, m)` (`j ≤ m`), whose index types are `LastPathIndex z j`. Every
node on the last path is positive definite (`gridSign_lastPath_eq_one`), and the ranks strictly
increase with `j` (`strictMono_card_lastPathIndex`).

Along each half `z` of the last path, every new block of the doubled parameter
`-D.gridParam z 0 j m` lies below all earlier entries. Consequently there are column multiplicities
`lastPathColumns z` and determinant exponents `lastPathDetExp z j` whose doubled Harish-Chandra
parameters at `j ≤ m` are `-D.gridParam z 0 j m`, with no columns of height strictly between
consecutive ranks and with each step's character weights `D.gridWeight z j` matching the
determinant exponents (`exists_lastPathWeights`). This yields the character-weight compatibility
(`hasWeightTamePart_gridChar_lastPathDetExp`) and explicit bounds on the entries of the grid
parameters, the determinant exponents, and the box counts of `lastPathColumns`
(`abs_gridParam_le`, `abs_lastPathDetExp_le`, `sum_boxesBelow_lastPathColumns_le`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.LastPathIndex`: the index type of the node `(z, j, m)` of
  the last path.
* `TauCeti.OneSidedBound.AdmissibleData.lastPathColumns`,
  `TauCeti.OneSidedBound.AdmissibleData.lastPathDetExp`: the column multiplicities and determinant
  exponents of the weights along each half of the last path.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gridSign_lastPath_eq_one`: all nodes on the last path are
  positive definite.
* `TauCeti.OneSidedBound.AdmissibleData.exists_lastPathWeights`: existence of the common column
  multiplicities and determinant exponents along each half of the last path.
* `TauCeti.OneSidedBound.AdmissibleData.isDoubledHCParameter_lastPathColumns`,
  `TauCeti.OneSidedBound.AdmissibleData.lastPathColumns_eq_zero_of_lt_of_lt`,
  `TauCeti.OneSidedBound.AdmissibleData.lastPathDetExp_eq_gridWeight_add`,
  `TauCeti.OneSidedBound.AdmissibleData.gridWeight_eq_lastPathDetExp_succ`: characteristic
  properties of `lastPathColumns` and `lastPathDetExp`.
* `TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_gridChar_lastPathDetExp`: the lower-end
  edge character has weight `lastPathDetExp z (j + 1)`.
* `TauCeti.OneSidedBound.AdmissibleData.abs_gridParam_le`,
  `TauCeti.OneSidedBound.AdmissibleData.abs_lastPathDetExp_le`,
  `TauCeti.OneSidedBound.AdmissibleData.sum_boxesBelow_lastPathColumns_le`: bounds on the doubled
  parameters, determinant exponents, and total box counts.

## Attribution

Adapted from `New.Data.LastPathIndex`, `New.Data.exists_isLiftWeight_isHCParam`,
`New.Data.lastPathColumns`, `New.Data.lastPathDetExp`, `New.Data.isLiftWeight_lastPathColumns`,
`New.Data.gridWeight_eq_lastPathDetExp`, `New.Data.isHCParam_lastPathColumns`,
`New.Data.gridChar_hasWeight_lastPathDetExp`, `New.Data.natAbs_lastPathDetExp_le` and
`New.Data.boxes_lastPathColumns_le_natB_mul` in `src/New/Determinant/AuxiliaryForms/LastPath.lean`,
and `New.Data.abs_gridParam_le` in `src/New/UpperBound/Objects/Parameters.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). Here the
parameters and weights are formulated with `TauCeti.IsDoubledHCParameter`,
`TauCeti.boxesBelow`, and the grid combinatorics of `Chain/Grid/Step.lean`.
-/

public section

noncomputable section

open Finset IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### Index types and signs along the last path -/

/-- The index type of the space at the node `(z, j, 2 ^ D.e)` of the last path (`Y^j_m` for
`z = false`, and the corresponding node of the enlarged grid for `z = true`). -/
abbrev LastPathIndex (z : Bool) (j : ℕ) : Type :=
  D.GridIndex z j (2 ^ D.e)

/-- Every node `(z, j, 2 ^ D.e)` on the last path has all signs equal to `+1`. -/
@[simp] theorem gridSign_lastPath_eq_one (z : Bool) (j : ℕ) : D.gridSign z 0 j (2 ^ D.e) = 1 := by
  rw [ThetaLift.gridSign_eq_one_iff, D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
  have := D.chainLength_le_rank
  cases z <;> simp <;> omega

/-- Moving one step along the half `z` of the last path increases the rank by `5 * 3 ^ D.e' + z`. -/
theorem card_lastPathIndex_succ (z : Bool) (j : ℕ) :
    Fintype.card (D.LastPathIndex z (j + 1)) =
      Fintype.card (D.LastPathIndex z j) + (5 * 3 ^ D.e' + z.toNat) := by
  have h0 := ThetaLift.card_gridIndex z (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') j (2 ^ D.e)
  have h1 := ThetaLift.card_gridIndex z (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') (j + 1) (2 ^ D.e)
  rw [Nat.card_eq_fintype_card] at h0 h1
  rw [h0, h1]
  ring

/-- The ranks of the nodes along each half of the last path are strictly increasing. -/
theorem strictMono_card_lastPathIndex (z : Bool) :
    StrictMono fun j ↦ Fintype.card (D.LastPathIndex z j) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [D.card_lastPathIndex_succ z j]
    have := Nat.one_le_pow D.e' 3 (by norm_num)
    omega

/-! ### Weights along the last path -/

/-- The step weight identity along a half of the last path: the lower-end weight at step `j`
equals the upper-end weight at step `j + 1` plus the fixed column multiplicity
`2 * (3 ^ D.e') ^ 8 - (5 * 3 ^ D.e' + z.toNat)`. -/
private theorem gridWeight_lastPath_eq_add_colStep (z : Bool) (j : ℕ) (τ : InfinitePlace E) :
    D.gridWeight z j (Fintype.card (D.LastPathIndex z j)) τ =
      D.gridWeight z (j + 1) (Fintype.card (D.LastPathIndex z (j + 2))) τ +
        ((2 * ((3 : ℕ) ^ D.e') ^ 8 - (5 * 3 ^ D.e' + z.toNat) : ℕ) : ℤ) := by
  have h_card : Fintype.card (D.LastPathIndex z (j + 2)) =
      Fintype.card (D.LastPathIndex z j) + 2 * (5 * 3 ^ D.e' + z.toNat) := by
    rw [D.card_lastPathIndex_succ z (j + 1), D.card_lastPathIndex_succ z j]
    ring
  have h_half := D.five_mul_rank_le_halfGap
  have h_one : 1 ≤ ((3 : ℕ) ^ D.e') ^ 8 := Nat.one_le_pow _ _ (by norm_num)
  have h_div :
      (Fintype.card (D.LastPathIndex z j) + 2 * (5 * 3 ^ D.e' + z.toNat) + (!z).toNat) / 2 =
        (Fintype.card (D.LastPathIndex z j) + (!z).toNat) / 2 + (5 * 3 ^ D.e' + z.toNat) := by
    omega
  have h_col_cast : ((2 * ((3 : ℕ) ^ D.e') ^ 8 - (5 * 3 ^ D.e' + z.toNat) : ℕ) : ℤ) =
      2 * (((3 : ℕ) ^ D.e') ^ 8 : ℕ) - ((5 * 3 ^ D.e' + z.toNat : ℕ) : ℤ) := by
    have : 5 * 3 ^ D.e' + z.toNat ≤ 2 * ((3 : ℕ) ^ D.e') ^ 8 := by
      cases z <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    exact Int.ofNat_sub this
  simp only [gridWeight_def, liftWeight_def, h_card, h_div, h_col_cast]
  push_cast
  ring

/-- **Existence of weights along a half of the last path.** Fix a half `z` of the last path,
through the nodes `(z, j, 2 ^ D.e)`. There exist column multiplicities `κ` and determinant
exponents `e j` such that:

* no column has height strictly between the ranks of `(z, j, 2 ^ D.e)` and `(z, j + 1, 2 ^ D.e)`;
* `e j` is the upper-end weight `D.gridWeight z j (card (LastPathIndex z (j + 1)))` plus the
  number of columns of height `card (LastPathIndex z j)`;
* the lower-end weight `D.gridWeight z j (card (LastPathIndex z j))` equals `e (j + 1)`;
* for every `j ≤ 2 ^ D.e` and every infinite place `τ`, `(κ τ, e j τ)` has doubled Harish-Chandra
  parameter `-D.gridParam z 0 j (2 ^ D.e) τ`. -/
theorem exists_lastPathWeights (z : Bool) :
    ∃ (κ : InfinitePlace E → ℕ → ℕ) (e : ℕ → InfinitePlace E → ℤ),
      (∀ j : ℕ, ∀ τ : InfinitePlace E, ∀ h,
        Fintype.card (D.LastPathIndex z j) < h → h < Fintype.card (D.LastPathIndex z (j + 1)) →
          κ τ h = 0) ∧
      (∀ j : ℕ, ∀ τ : InfinitePlace E,
        e j τ = D.gridWeight z j (Fintype.card (D.LastPathIndex z (j + 1))) τ +
          κ τ (Fintype.card (D.LastPathIndex z j))) ∧
      (∀ j : ℕ, D.gridWeight z j (Fintype.card (D.LastPathIndex z j)) = e (j + 1)) ∧
      (∀ j ≤ 2 ^ D.e, ∀ τ : InfinitePlace E,
        IsDoubledHCParameter (κ τ) (e j τ) (-D.gridParam z 0 j (2 ^ D.e) τ)) := by
  let ι (j : ℕ) : Type := D.LastPathIndex z j
  have h_edge (j : ℕ) (hj : j < 2 ^ D.e) :
      ParamsCorrespond (D.gridWeight z j (Fintype.card (ι j)))
        (D.gridWeight z j (Fintype.card (ι (j + 1))))
        (fun τ ↦ -D.gridParam z 0 j (2 ^ D.e) τ)
        (fun τ ↦ -D.gridParam z 0 (j + 1) (2 ^ D.e) τ) 1 1 := by
    simpa only [D.gridSign_lastPath_eq_one] using
      D.paramsCorrespond_neg_gridParam_succ_left z hj le_rfl
  have h_mono : StrictMono fun j ↦ Fintype.card (ι j) := D.strictMono_card_lastPathIndex z
  let colStep : ℕ := 2 * ((3 : ℕ) ^ D.e') ^ 8 - (5 * 3 ^ D.e' + z.toNat)
  let κ₁ : ℕ → ℕ := (Set.range fun j ↦ Fintype.card (ι j)).indicator fun _ ↦ colStep
  have h_base (τ : InfinitePlace E) :
      ∃ κτ : ℕ → ℕ, (∀ h > Fintype.card (ι 0), κτ h = κ₁ h) ∧
        IsDoubledHCParameter κτ
          (D.gridWeight z 0 (Fintype.card (ι 1)) τ + κτ (Fintype.card (ι 0)))
          (-D.gridParam z 0 0 (2 ^ D.e) τ) := by
    have h0 := h_edge 0 (Nat.two_pow_pos D.e)
    obtain ⟨hinj, hpar, -⟩ := ((paramsCorrespond_iff ..).1 h0 τ).left
    refine exists_isDoubledHCParameter_of_le hinj hpar (fun i ↦ ?_) κ₁
    have hle := h0.le_div_two_add τ i
    simp only [zero_add] at hle
    obtain ⟨k, hk⟩ := hpar i
    omega
  choose κ h_above h_param using h_base
  let e (j : ℕ) (τ : InfinitePlace E) : ℤ :=
    D.gridWeight z j (Fintype.card (ι (j + 1))) τ + κ τ (Fintype.card (ι j))
  have h_zero (j : ℕ) (τ : InfinitePlace E) (h : ℕ)
      (hlo : Fintype.card (ι j) < h) (hhi : h < Fintype.card (ι (j + 1))) : κ τ h = 0 := by
    rw [h_above τ h ((h_mono.monotone j.zero_le).trans_lt hlo)]
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨k, hk⟩
    exact h_mono.monotone.ne_of_lt_of_lt_nat j hlo hhi k hk
  have h_next (j : ℕ) : D.gridWeight z j (Fintype.card (ι j)) = e (j + 1) := by
    funext τ
    have h_col : κ τ (Fintype.card (ι (j + 1))) = colStep := by
      rw [h_above τ _ (h_mono j.succ_pos)]
      simp [κ₁]
    simp only [e, h_col, colStep]
    exact D.gridWeight_lastPath_eq_add_colStep z j τ
  refine ⟨κ, e, h_zero, fun _ _ ↦ rfl, h_next, fun j hj τ ↦ ?_⟩
  induction j with
  | zero => exact h_param τ
  | succ j ih =>
    have h_ih : IsDoubledHCParameter (κ τ)
        (D.gridWeight z j (Fintype.card (ι (j + 1))) τ + κ τ (Fintype.card (ι j)))
        (-D.gridParam z 0 j (2 ^ D.e) τ) := ih (Nat.le_of_succ_le hj)
    have h_step := (h_ih.isBlockRule_one_one_iff (h_mono j.lt_add_one) (h_zero j τ) _).1
      ((paramsCorrespond_iff ..).1 (h_edge j hj) τ)
    rwa [congrFun (h_next j) τ] at h_step

/-- The column multiplicities of the weights along the half `z` of the last path. -/
def lastPathColumns (z : Bool) : InfinitePlace E → ℕ → ℕ :=
  (D.exists_lastPathWeights z).choose

/-- The determinant exponents of the weights along the half `z` of the last path. -/
def lastPathDetExp (z : Bool) : ℕ → InfinitePlace E → ℤ :=
  (D.exists_lastPathWeights z).choose_spec.choose

/-- No column of `lastPathColumns z` has height strictly between the ranks of consecutive nodes on
the half `z` of the last path. -/
theorem lastPathColumns_eq_zero_of_lt_of_lt (z : Bool) (j : ℕ) (τ : InfinitePlace E) {h : ℕ}
    (hlo : Fintype.card (D.LastPathIndex z j) < h)
    (hhi : h < Fintype.card (D.LastPathIndex z (j + 1))) :
    D.lastPathColumns z τ h = 0 :=
  (D.exists_lastPathWeights z).choose_spec.choose_spec.1 j τ h hlo hhi

/-- The determinant exponent at node `(z, j, 2 ^ D.e)` equals the upper-end weight of the step from
`j` to `j + 1` plus the number of columns of height `card (LastPathIndex z j)`. -/
theorem lastPathDetExp_eq_gridWeight_add (z : Bool) (j : ℕ) (τ : InfinitePlace E) :
    D.lastPathDetExp z j τ =
      D.gridWeight z j (Fintype.card (D.LastPathIndex z (j + 1))) τ +
        D.lastPathColumns z τ (Fintype.card (D.LastPathIndex z j)) :=
  (D.exists_lastPathWeights z).choose_spec.choose_spec.2.1 j τ

/-- The lower-end weight of the edge from `(z, j, 2 ^ D.e)` to `(z, j + 1, 2 ^ D.e)` is the
determinant exponent at `(z, j + 1, 2 ^ D.e)`. -/
theorem gridWeight_eq_lastPathDetExp_succ (z : Bool) (j : ℕ) :
    D.gridWeight z j (Fintype.card (D.LastPathIndex z j)) = D.lastPathDetExp z (j + 1) :=
  (D.exists_lastPathWeights z).choose_spec.choose_spec.2.2.1 j

/-- For `j ≤ 2 ^ D.e`, the weight `(lastPathColumns z τ, lastPathDetExp z j τ)` has doubled
Harish-Chandra parameter `-D.gridParam z 0 j (2 ^ D.e) τ`. -/
theorem isDoubledHCParameter_lastPathColumns (z : Bool) {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (τ : InfinitePlace E) :
    IsDoubledHCParameter (D.lastPathColumns z τ) (D.lastPathDetExp z j τ)
      (-D.gridParam z 0 j (2 ^ D.e) τ) :=
  (D.exists_lastPathWeights z).choose_spec.choose_spec.2.2.2 j hj τ

/-! ### Character weights along the last path -/

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- The lower-end character of the edge from `(z, j, 2 ^ D.e)` to `(z, j + 1, 2 ^ D.e)` has weight
`D.lastPathDetExp z (j + 1)` and tame part `D.gridTamePart ξ z j S`. -/
theorem hasWeightTamePart_gridChar_lastPathDetExp [IsCMField E] {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    (z : Bool) (j : ℕ) {S : Finset (HeightOneSpectrum (𝓞 E))}
    (hauxS : D.auxiliaryPrimePlaces ⊆ S) (hξS : z = true → ξ.modulus ⊆ S) :
    (P.hostCMType (22 * D.e)).HasWeightTamePart (D.lastPathDetExp z (j + 1))
      (D.gridTamePart ξ z j S)
      (D.gridChar υ ξ z j (Fintype.card (D.LastPathIndex z j))) := by
  rw [← D.gridWeight_eq_lastPathDetExp_succ z j]
  exact D.hasWeightTamePart_gridChar ξ hυ z j _ hauxS hξS

/-! ### Bounds on parameters, determinant exponents, and box counts -/

/-- Before the parity lowering, every entry of `gridEntry` at `(i, j)` with `i, j ≤ 2 ^ D.e` is
strictly below `10 * D.liftWeight (2 * 2 ^ D.e) v` in absolute value. -/
private theorem abs_gridEntry_add_one_le (z : Bool) {i j : ℕ} (hi : i ≤ 2 ^ D.e)
    (hj : j ≤ 2 ^ D.e) (v : (ZMod (P.q₁ (22 * D.e)))ˣ) (a : D.GridIndex z i j) :
    |ThetaLift.gridEntry z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight v)
        (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') 0 i j a| + 1 ≤
      (10 * D.liftWeight (2 * 2 ^ D.e) v : ℕ) := by
  set g := ((3 : ℕ) ^ D.e') ^ 8
  have hlw : D.liftWeight (2 * 2 ^ D.e) v = D.cutoffWeight v + (4 * 2 ^ D.e + 1) * g := by
    rw [D.liftWeight_eq_cutoffWeight_add]
    ring
  have hmr := D.chainLength_le_rank
  have : (5 * 3 ^ D.e' : ℤ) ≤ g := by exact_mod_cast D.five_mul_rank_le_halfGap
  have : (1 : ℤ) ≤ g := by exact_mod_cast Nat.one_le_pow (8 : ℕ) (3 ^ D.e') (by positivity)
  have : (1 : ℤ) ≤ 2 ^ D.e := by exact_mod_cast Nat.one_le_two_pow (n := D.e)
  rcases a with n | ⟨l, b⟩ | ⟨l, b⟩
  · have hκ := D.rank_le_cutoffWeight v
    have hn : (n : ℕ) < 3 ^ D.e' + z.toNat := by
      have h3 := D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow
      have := n.isLt
      omega
    have htarget := abs_targetParameter_le (k := 3 ^ D.e' + 1 - 2 ^ D.e)
      (κ := D.cutoffWeight v) (g := g) (i := n) (j := 2 ^ D.e + 1) (by omega)
      (by cases z <;> simp at hn <;> omega)
    rw [abs_le] at htarget
    rw [ThetaLift.gridEntry_inl, ← le_sub_iff_add_le, abs_le]
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw] at htarget ⊢ <;>
      push_cast at htarget ⊢ <;> constructor <;> nlinarith
  · rw [ThetaLift.gridEntry_inr_inl, ← le_sub_iff_add_le, abs_le]
    have hl : ((l : ℕ) : ℤ) < 2 ^ D.e := by exact_mod_cast lt_of_lt_of_le l.isLt hi
    have hb : ((b : ℕ) : ℤ) < (5 * 3 ^ D.e' + z.toNat : ℕ) := by exact_mod_cast b.isLt
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw] at hb ⊢ <;>
      push_cast at hb ⊢ <;> constructor <;> nlinarith
  · rw [ThetaLift.gridEntry_inr_inr, ← le_sub_iff_add_le, abs_le]
    have hl : ((l : ℕ) : ℤ) < 2 ^ D.e := by exact_mod_cast lt_of_lt_of_le l.isLt hj
    have hb : ((b : ℕ) : ℤ) < (5 * 3 ^ D.e' - z.toNat : ℕ) := by exact_mod_cast b.isLt
    have ht1 : (1 : ℕ) ≤ 5 * 3 ^ D.e' := by
      have := Nat.one_le_pow D.e' 3 (by norm_num); omega
    cases z <;> simp only [Bool.toNat_false, Bool.toNat_true, hlw, Nat.sub_zero] at hb ⊢
    · push_cast at hb ⊢; constructor <;> nlinarith
    · rw [Nat.cast_sub ht1] at hb ⊢; push_cast at hb ⊢; constructor <;> nlinarith

/-- For `i, j ≤ 2 ^ D.e` and offset `0`, every entry of the doubled parameter at the node `(i, j)`
has absolute value at most `20 * D.b`. -/
theorem abs_gridParam_le (z : Bool) {i j : ℕ} (hi : i ≤ 2 ^ D.e) (hj : j ≤ 2 ^ D.e)
    (τ : InfinitePlace E) (a : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ a| ≤ (20 * D.b : ℕ) := by
  set v := P.hostPlaceEquiv (22 * D.e) τ
  have htop : ((10 * D.liftWeight (2 * 2 ^ D.e) v : ℕ) : ℤ) ≤ (20 * D.b : ℕ) := by
    have := D.liftWeight_le_two_mul_b le_rfl v
    exact_mod_cast show 10 * D.liftWeight (2 * 2 ^ D.e) v ≤ 20 * D.b by omega
  have hlow : |(if z = false ∧ Odd (i + j) then (1 : ℤ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have htri := abs_sub (ThetaLift.gridEntry z (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight v)
    (((3 : ℕ) ^ D.e') ^ 8) (2 ^ D.e) (5 * 3 ^ D.e') 0 i j a)
    (if z = false ∧ Odd (i + j) then (1 : ℤ) else 0)
  rw [gridParam_def, ThetaLift.gridParam_apply]
  linarith [D.abs_gridEntry_add_one_le z hi hj v a]

/-- At the node `(z, j, 2 ^ D.e)` with `j ≤ 2 ^ D.e`, the determinant exponent has absolute value
at most `20 * D.b`. -/
theorem abs_lastPathDetExp_le (z : Bool) {j : ℕ} (hj : j ≤ 2 ^ D.e) (τ : InfinitePlace E) :
    |D.lastPathDetExp z j τ| ≤ (20 * D.b : ℕ) := by
  have : Nonempty (D.LastPathIndex z j) :=
    ⟨Sum.inl ⟨0, by
      rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
      have := Nat.one_le_pow D.e' 3 (by norm_num)
      omega⟩⟩
  refine (D.isDoubledHCParameter_lastPathColumns z hj τ).abs_le fun a ↦ ?_
  simpa only [Pi.neg_apply, abs_neg] using D.abs_gridParam_le z hj le_rfl τ a

/-- At the node `(z, j, 2 ^ D.e)` with `j ≤ 2 ^ D.e`, the total number of boxes of
`D.lastPathColumns z` in columns of height below the rank is at most `D.b * (3 ^ D.e') ^ 4`. -/
theorem sum_boxesBelow_lastPathColumns_le (z : Bool) {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    ∑ τ : InfinitePlace E,
      boxesBelow (Fintype.card (D.LastPathIndex z j)) (D.lastPathColumns z τ) ≤
        D.b * (3 ^ D.e') ^ 4 := by
  have hboxes := sum_boxesBelow_le (fun τ ↦ D.isDoubledHCParameter_lastPathColumns z hj τ)
    fun τ a ↦ by simpa only [Pi.neg_apply, abs_neg] using D.abs_gridParam_le z hj le_rfl τ a
  have hplaces : Fintype.card (InfinitePlace E) ≤ x ^ 12 := by
    exact_mod_cast D.host_place_count_le
  have hm_le : 2 ^ D.e ≤ x := by
    have h2 : ((2 ^ D.e : ℕ) : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
    have hsq : ((2 ^ D.e : ℕ) : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      nlinarith [Real.sq_sqrt hx0]
    have hsq_nat : (2 ^ D.e) ^ 2 ≤ 4 * x := by exact_mod_cast hsq
    have hx8 : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    nlinarith
  have hcard : Fintype.card (D.LastPathIndex z j) ≤ 14 * x * 3 ^ D.e' := by
    have hle := ThetaLift.card_gridIndex_le_two_mul (enlarged := z)
      (r := 3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (t := 5 * 3 ^ D.e') (k := 3 ^ D.e')
      (m := 2 ^ D.e) (by
        rw [D.three_pow_add_one_sub_two_pow_sub_one_add_two_pow]
        have := D.chainLength_le_rank
        have := Nat.one_le_pow D.e' 3 (by norm_num)
        omega) hj le_rfl
    rw [Nat.card_eq_fintype_card] at hle
    have h1 := Nat.one_le_pow D.e' 3 (by norm_num)
    have hx1 : 1 ≤ x := D.x_pos
    calc Fintype.card (D.LastPathIndex z j)
        ≤ 2 * (3 ^ D.e' + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) := hle
      _ ≤ 2 * (3 ^ D.e' + x * (6 * 3 ^ D.e')) := by
        gcongr; omega
      _ ≤ 14 * x * 3 ^ D.e' := by nlinarith
  have hcoeff : 280 * x ^ 13 ≤ (3 ^ D.e') ^ 3 := by
    have hx8 : 3 ^ 8 ≤ x := D.three_pow_eight_le_cutoff
    have hr : x ^ 5 ≤ 3 ^ D.e' := D.rank_mem.1
    have h280 : 280 ≤ x ^ 2 := by nlinarith
    calc 280 * x ^ 13 ≤ x ^ 2 * x ^ 13 := Nat.mul_le_mul_right _ h280
      _ = (x ^ 5) ^ 3 := by ring
      _ ≤ (3 ^ D.e') ^ 3 := Nat.pow_le_pow_left hr 3
  calc ∑ τ : InfinitePlace E,
        boxesBelow (Fintype.card (D.LastPathIndex z j)) (D.lastPathColumns z τ)
      ≤ Fintype.card (InfinitePlace E) * Fintype.card (D.LastPathIndex z j) * (20 * D.b) := hboxes
    _ ≤ x ^ 12 * (14 * x * 3 ^ D.e') * (20 * D.b) := by gcongr
    _ = D.b * (280 * x ^ 13 * 3 ^ D.e') := by ring
    _ ≤ D.b * ((3 ^ D.e') ^ 3 * 3 ^ D.e') := by gcongr
    _ = D.b * (3 ^ D.e') ^ 4 := by ring

end TauCeti.OneSidedBound.AdmissibleData
