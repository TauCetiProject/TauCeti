/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.ColumnSum

/-!
# Index sets and characters of the three exchanges

For admissible data `D` with `m = 2 ^ D.e` lifts, `r = 3 ^ D.e'`, `k = r + 1 - m`,
`t = 5 r` and the `j`-th space `W_j = D.descentSpace j` (indices `Fin r`, signs `+1` before the
cut `r₊ = k + j - 1`), the index sets of the spaces of the three exchanges:

| space | index set |
|---|---|
| `S` of signature `(2m, m)` | `D.CarrierIndex` |
| `W♭ = I_{6m+1}` | `D.FlatIndex` |
| padding `I_j⁻ ⊕ I_{3m-j}` | `D.PadIndex j` |
| `V′′`, `W′ = W_j ⊕ padding ⊕ W♭` | `D.FirstFactorIndex j` |
| `V°` | `D.SecondFactorIndex` |
| columns of `μ⁺` at `τ` | `D.DetIndex W j τ` |

The characters are `χ′ = χ_M ^ j ξ` (`twistedChiMPow`), `ν′′ = μ_j⁰ ξ υ ^ (j + ⌊(t + k - 1) / 2⌋)`
(`firstFactorChar`) and the carrier character `ν♭ υ ^ m` (`carrierChar`), which does not depend on
the twist. The number `μ₁⁺` of determinants at `τ` satisfies
`μ₁⁺ + (j + ⌊(t + k - 1) / 2⌋) = κ_j(τ)` (`card_detIndex_add_firstFactorCharExp`).

## Provenance

Adapted from `New.Data.CarrierIndex`, `New.Data.FlatIndex`, `New.Data.PadIndex`,
`New.Data.FirstFactorIndex`, `New.Data.SecondFactorIndex`, `New.Data.padSigns`,
`New.Data.rowIndexOfNumber`, `New.Data.negIndex`, `New.Data.posRowIndex`, `New.Data.DetIndex`,
`New.Data.twistedChiMPow`, `New.Data.firstFactorCharExp`, `New.Data.firstFactorChar`,
`New.Data.carrierChar` and `New.Data.card_detIndex_add_firstFactorCharExp` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField TauCeti.GlobalNumberFields

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The index set, with `2m + m` elements in two blocks, of the space `S` of signature
`(2m, m)` that carries the carrier form. -/
abbrev CarrierIndex : Type := Fin (2 * 2 ^ D.e) ⊕ Fin (2 ^ D.e)

/-- The index set, with `6m + 1` elements, of the definite space `W♭ = I_{6m+1}`. -/
abbrev FlatIndex : Type := Fin (6 * 2 ^ D.e + 1)

/-- The index set of the padding `I_j⁻ ⊕ I_{3m-j}` of `W_j`. -/
abbrev PadIndex (j : ℕ) : Type := Fin j ⊕ Fin (2 * 2 ^ D.e + (2 ^ D.e - j))

/-- The index set of `V′′` and of `W′ = W_j ⊕ I_j⁻ ⊕ I_{3m-j} ⊕ W♭`. -/
abbrev FirstFactorIndex (j : ℕ) : Type := (Fin (3 ^ D.e') ⊕ D.PadIndex j) ⊕ D.FlatIndex

/-- The index set of `V°`: the `r` indices of `W_j` and `t - 9m - 1 - r` further ones. -/
abbrev SecondFactorIndex : Type :=
  Fin (3 ^ D.e') ⊕ Fin (5 * 3 ^ D.e' - 9 * 2 ^ D.e - 1 - 3 ^ D.e')

/-- The signs of the padded space `W_j ⊕ I_j⁻ ⊕ I_{3m-j}`: those of `W_j`, then `-1` on `j`
indices and `1` on `2m + (m - j)` indices. Exposed: the points of `U(W′)` are built with
`TauCeti.adelicUnitaryGroup.sumHom`, whose type reads these signs as a `Sum.elim`. -/
@[expose] def padSigns (j : ℕ) : Fin (3 ^ D.e') ⊕ D.PadIndex j → ℤˣ :=
  Sum.elim (fun i ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i)
    (Sum.elim (fun _ ↦ -1) fun _ ↦ 1)

/-- On `W_j` the padded signs are those of `W_j`. -/
@[simp] theorem padSigns_inl (j : ℕ) (i : Fin (3 ^ D.e')) :
    D.padSigns j (.inl i) = descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i := (rfl)

/-- The padding block `I_j⁻` has sign `-1`. -/
@[simp] theorem padSigns_inr_inl (j : ℕ) (i : Fin j) : D.padSigns j (.inr (.inl i)) = -1 := (rfl)

/-- The padding block `I_{3m-j}` has sign `1`. -/
@[simp] theorem padSigns_inr_inr (j : ℕ) (i : Fin (2 * 2 ^ D.e + (2 ^ D.e - j))) :
    D.padSigns j (.inr (.inr i)) = 1 := (rfl)

/-- The basis vector of `W_j` with index `min q (r - 1)`. The indices of `W_j` list its `r₊`
vectors of sign `1` first, then its vectors of sign `-1`. -/
def rowIndexOfNumber (q : ℕ) : Fin (3 ^ D.e') :=
  ⟨min q (3 ^ D.e' - 1), by
    have := Nat.one_le_pow D.e' 3 (by norm_num)
    omega⟩

/-- The index of `rowIndexOfNumber q` is `min q (r - 1)`. -/
@[simp] theorem val_rowIndexOfNumber (q : ℕ) :
    (D.rowIndexOfNumber q : ℕ) = min q (3 ^ D.e' - 1) := (rfl)

/-- The `m` chosen negative rows of the padded `W_j`: `i < j` goes to the `i`-th index of the
padding block of size `j`, and `i ≥ j` to the basis vector of `W_j` with index `k + i - 1`, one of
the `m - j` vectors of sign `-1`. -/
def negIndex (j : ℕ) (i : Fin (2 ^ D.e)) : Fin (3 ^ D.e') ⊕ D.PadIndex j :=
  if hi : (i : ℕ) < j then .inr (.inl ⟨i, hi⟩)
  else .inl (D.rowIndexOfNumber ((3 ^ D.e' + 1 - 2 ^ D.e) + i - 1))

/-- For `i < j`, `negIndex j i` is the `i`-th index of the padding block `I_j⁻`. -/
theorem negIndex_of_lt {j : ℕ} {i : Fin (2 ^ D.e)} (hi : (i : ℕ) < j) :
    D.negIndex j i = .inr (.inl ⟨i, hi⟩) := by
  simp [negIndex, hi]

/-- For `j ≤ i`, `negIndex j i` is the basis vector of `W_j` with index `k + i - 1`. -/
theorem negIndex_of_le {j : ℕ} {i : Fin (2 ^ D.e)} (hi : j ≤ (i : ℕ)) :
    D.negIndex j i = .inl (D.rowIndexOfNumber ((3 ^ D.e' + 1 - 2 ^ D.e) + i - 1)) :=
  by simp [negIndex, Nat.not_lt.2 hi]

/-- The `2m` constant rows for a column of height `h < r₊`: `i` goes to the basis vector of
`W_j` with index `h + i`, of sign `1`, if `h + i < r₊`, and otherwise to the index `i` of the
positive padding block. -/
def posRowIndex (j h : ℕ) (i : Fin (2 * 2 ^ D.e)) : Fin (3 ^ D.e') ⊕ D.PadIndex j :=
  if h + i < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 then .inl (D.rowIndexOfNumber (h + i))
  else .inr (.inr (i.castAdd (2 ^ D.e - j)))

/-- For `h + i < r₊`, `posRowIndex j h i` is the basis vector of `W_j` with index `h + i`. -/
theorem posRowIndex_of_lt {j h : ℕ} {i : Fin (2 * 2 ^ D.e)}
    (hi : h + i < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) :
    D.posRowIndex j h i = .inl (D.rowIndexOfNumber (h + i)) := by
  simp [posRowIndex, hi]

/-- For `r₊ ≤ h + i`, `posRowIndex j h i` is the index `i` of the padding block `I_{3m-j}`. -/
theorem posRowIndex_of_le {j h : ℕ} {i : Fin (2 * 2 ^ D.e)}
    (hi : (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ h + i) :
    D.posRowIndex j h i = .inr (.inr (i.castAdd (2 ^ D.e - j))) := by
  simp [posRowIndex, Nat.not_lt.2 hi]

/-- The chosen negative rows all have sign `-1`. -/
theorem padSigns_negIndex (j : ℕ) (i : Fin (2 ^ D.e)) :
    D.padSigns j (D.negIndex j i) = -1 := by
  have hm := D.chainLength_le_rank
  rcases lt_or_ge (i : ℕ) j with hi | hi
  · rw [negIndex_of_lt D hi, padSigns_inr_inl]
  · rw [negIndex_of_le D hi, padSigns_inl]
    exact descentCutSign_of_le (by rw [val_rowIndexOfNumber]; omega)

/-- The constant rows all have sign `1`. -/
theorem padSigns_posRowIndex (j h : ℕ) (i : Fin (2 * 2 ^ D.e)) :
    D.padSigns j (D.posRowIndex j h i) = 1 := by
  rcases lt_or_ge (h + i) ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) with hi | hi
  · rw [posRowIndex_of_lt D hi, padSigns_inl]
    exact descentCutSign_of_lt (by rw [val_rowIndexOfNumber]; omega)
  · rw [posRowIndex_of_le D hi, padSigns_inr_inr]

/-- `Δ′ = Δ / 2 - (t + 1) / 2`, with `Δ = 2 r ^ 8` the gap between consecutive lift weights: the
number of columns of `μ⁺` of the greatest height `r₊`. -/
def reducedHalfGap : ℕ := (3 ^ D.e') ^ 8 - (5 * 3 ^ D.e' + 1) / 2

/-- The defining formula of `reducedHalfGap`. -/
theorem reducedHalfGap_def : D.reducedHalfGap = (3 ^ D.e') ^ 8 - (5 * 3 ^ D.e' + 1) / 2 := (rfl)

variable [IsCMField (P.hostField (22 * D.e))]

/-- The index set of the determinants at the place `τ`, one for each column of the partition
`μ⁺` of the `j`-th descent pair at the trivial twist: for each height `h < r₊` the
`colsPlus τ h` columns of that height, and `Δ′` columns of height `r₊`. -/
abbrev DetIndex (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (τ : InfinitePlace
    (P.hostField (22 * D.e))) : Type :=
  (Σ h : Fin ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1),
      Fin ((D.descentPair (1 : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) 1)
        W j).colsPlus τ h)) ⊕ Fin D.reducedHalfGap

/-! ### Characters -/

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- The exponent `j + ⌊(t + k - 1) / 2⌋` of `υ` in `firstFactorChar`. -/
def firstFactorCharExp (j : ℕ) : ℕ := j + (5 * 3 ^ D.e' + (3 ^ D.e' + 1 - 2 ^ D.e) - 1) / 2

omit [IsCMField (P.hostField (22 * D.e))] in
/-- The defining formula of `firstFactorCharExp`. -/
theorem firstFactorCharExp_def (j : ℕ) :
    D.firstFactorCharExp j = j + (5 * 3 ^ D.e' + (3 ^ D.e' + 1 - 2 ^ D.e) - 1) / 2 := (rfl)

/-- The character `χ′ = χ_M ^ j ξ` of the norm-one ideles, for a twist `ξ`. -/
noncomputable def twistedChiMPow {k : ℕ}
    (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) k) (j : ℕ) : U →ₜ* Circle :=
  D.chiM ^ j * ξ.toTameCharacter.toContinuousMonoidHom

/-- The defining formula of `twistedChiMPow`. -/
theorem twistedChiMPow_def {k : ℕ}
    (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) k) (j : ℕ) :
    D.twistedChiMPow ξ j = D.chiM ^ j * ξ.toTameCharacter.toContinuousMonoidHom := (rfl)

/-- The character `ν′′ = μ_j⁰ ξ υ ^ (j + ⌊(t + k - 1) / 2⌋)` of the first factor. -/
noncomputable def firstFactorChar {k : ℕ}
    (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) k) (υ : U →ₜ* Circle)
    (j : ℕ) : U →ₜ* Circle :=
  D.liftChar ξ υ j * υ ^ D.firstFactorCharExp j

/-- The defining formula of `firstFactorChar`. -/
theorem firstFactorChar_def {k : ℕ}
    (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) k) (υ : U →ₜ* Circle) (j : ℕ) :
    D.firstFactorChar ξ υ j = D.liftChar ξ υ j * υ ^ D.firstFactorCharExp j := (rfl)

/-- The character `ν♭ υ ^ m = χ₀ υ ^ (m + j + ⌊(t + k - 1) / 2⌋ - j Δ)` of the carrier, with
`Δ = 2 r ^ 8`; it does not depend on the twist. -/
noncomputable def carrierChar (υ : U →ₜ* Circle) (j : ℕ) : U →ₜ* Circle :=
  D.chiZero * υ ^ ((2 ^ D.e + D.firstFactorCharExp j : ℕ) - (j * (2 * (3 ^ D.e') ^ 8) : ℕ) : ℤ)

omit [IsCMField (P.hostField (22 * D.e))] in
/-- The defining formula of `carrierChar`. -/
theorem carrierChar_def (υ : U →ₜ* Circle) (j : ℕ) :
    D.carrierChar υ j = D.chiZero *
      υ ^ ((2 ^ D.e + D.firstFactorCharExp j : ℕ) - (j * (2 * (3 ^ D.e') ^ 8) : ℕ) : ℤ) := (rfl)

/-! ### The number of determinants -/

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-- The number `μ₁⁺` of columns of the partition `μ⁺` of the `j`-th descent pair at `τ`, plus the
exponent `j + ⌊(t + k - 1) / 2⌋` of `υ` in the first factor character, is the lift weight `κ_j(τ)`,
for `1 ≤ j ≤ m`. -/
theorem card_detIndex_add_firstFactorCharExp (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 ^ D.e))
    (τ : InfinitePlace (P.hostField (22 * D.e))) :
    Fintype.card (D.DetIndex W j τ) + D.firstFactorCharExp j =
      D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) := by
  rw [Finset.mem_Icc] at hj
  -- `r = 3 ^ e'` is odd, at least `3`, and larger than the even `m = 2 ^ e`
  have hr : 3 ^ D.e' % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  have hm : 2 ^ D.e % 2 = 0 := Nat.even_iff.1 (Nat.even_pow.2 ⟨even_two, D.e_pos.ne'⟩)
  have hmr := D.chainLength_le_rank
  have hr3 : 3 ≤ 3 ^ D.e' := Nat.le_self_pow D.e'_pos.ne' 3
  have hrg : 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := Nat.le_self_pow (by norm_num) _
  have hrg' : 3 * 3 ^ D.e' ≤ (3 ^ D.e') ^ 8 := by
    have : (3 ^ D.e') ^ 8 = (3 ^ D.e') ^ 7 * 3 ^ D.e' := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (le_trans hr3 (Nat.le_self_pow (n := 7) (by norm_num) _))
  have hcol : ∀ h : Fin (3 ^ D.e' + 1 - 2 ^ D.e + j - 1),
      (D.descentPair (1 : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) 1)
        W j).colsPlus τ h = if 0 < (h : ℕ) then (targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
          (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)) ((3 ^ D.e') ^ 8) ((h : ℕ) - 1) -
          max (targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
            (D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)) ((3 ^ D.e') ^ 8) h)
            (((5 * 3 ^ D.e' - 1) / 2 : ℕ) - (D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) : ℤ))
            - 1).toNat else 0 := by
    intro h
    rcases Nat.eq_zero_or_pos (h : ℕ) with h0 | hpos
    · simp only [h0, lt_self_iff_false, ↓reduceIte]
      exact (D.descentPair _ W j).colsPlus_eq_zero_of_notMem τ (by simp)
    · rw [D.descentPair_colsPlus _ W j ⟨hpos, by omega⟩, colsPlusAt_def, targetRow_def,
        targetRow_def]
      simp [hpos]
  have hkey := sum_range_toNat_targetParameter_sub_add (k := 3 ^ D.e' + 1 - 2 ^ D.e)
    (κ := D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ)) (g := (3 ^ D.e') ^ 8) (j := j)
    (c := (5 * 3 ^ D.e' - 1) / 2) (L := D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ))
    (by omega) hj.1 (by omega) (by omega) (D.liftWeight_eq_cutoffWeight_add j _)
  simp only [← Fin.sum_univ_eq_sum_range] at hkey
  have hlw : D.liftWeight j (P.hostPlaceEquiv (22 * D.e) τ) =
      D.cutoffWeight (P.hostPlaceEquiv (22 * D.e) τ) + 2 * j * (3 ^ D.e') ^ 8 + (3 ^ D.e') ^ 8 := by
    rw [D.liftWeight_eq_cutoffWeight_add j]
    ring
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin, hcol]
  rw [firstFactorCharExp_def, reducedHalfGap_def]
  omega

end TauCeti.OneSidedBound.AdmissibleData
