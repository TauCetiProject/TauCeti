/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
public import TauCeti.Probability.Martingale.PaleyWalsh

/-!
# Binary digits of the unit interval

The binary digit `TauCeti.unitInterval.binaryDigit i x` of a point `x` of the unit interval `I` is
the parity of the index `cellIdx (2 ^ (i + 1)) x` of the dyadic cell of level `i + 1` containing
`x`: it is `true` when `x` lies in the right half of its dyadic cell of level `i`. These are the
usual binary digits of `x`, except at `x = 1`, which lies in the top cell of every level and so has
all digits `true`; this keeps the prefix cells equal, not just almost equal, to the dyadic cells.

The first `j` digits (`TauCeti.bitPrefix binaryDigit j`) determine exactly the dyadic cell of
level `j`. Each word of length `j` is the prefix of exactly the points of one cell
(`TauCeti.unitInterval.exists_bitPrefix_binaryDigit_preimage_singleton`), so the first `j`
digits are uniformly distributed on the sign cube: the digits are independent fair bits. The atom
of the dyadic filtration at step `2 ^ j` containing `x` is the set of points sharing the first `j`
digits of `x`, so conditioning on that step averages over these prefix cells.

## Main definitions

* `TauCeti.unitInterval.binaryDigit`: the binary digits of a point of the unit interval.

## Main results

* `TauCeti.unitInterval.exists_bitPrefix_binaryDigit_preimage_singleton`: the points with
  prescribed first `j` digits form a dyadic cell of level `j`.
* `TauCeti.unitInterval.volume_bitPrefix_binaryDigit_preimage_singleton` and
  `TauCeti.unitInterval.map_bitPrefix_binaryDigit`: these cells have volume `2⁻¹ ^ j`, so the first
  `j` digits are uniformly distributed on the sign cube.
* `TauCeti.unitInterval.dyadicCell_dyadicAtom_two_pow`: the atom of `dyadicFiltration (2 ^ j)`
  containing `x` is the set of points with the same first `j` digits.
* `TauCeti.unitInterval.condExp_dyadicFiltration_two_pow_ae_eq`: conditioning on
  `dyadicFiltration (2 ^ j)` averages over the points with the same first `j` digits.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

/-- The binary digit `i` of a point `x` of the unit interval: `true` when the index of the dyadic
cell of level `i + 1` containing `x` is odd, that is, when `x` lies in the right half of its dyadic
cell of level `i`. The point `1` lies in the top cell of every level, so all its digits are
`true`. -/
def binaryDigit (i : ℕ) (x : I) : Bool := decide (cellIdx (2 ^ (i + 1)) x % 2 = 1)

/-- The binary digits are measurable. -/
@[fun_prop]
theorem measurable_binaryDigit (i : ℕ) : Measurable (binaryDigit i) :=
  measurable_to_countable' fun b ↦ by
    have : binaryDigit i ⁻¹' {b} = cellIdx (2 ^ (i + 1)) ⁻¹' {n | decide (n % 2 = 1) = b} := rfl
    rw [this]
    exact measurable_cellIdx trivial

/-- **Prefix cells are dyadic cells.** The points of the unit interval whose first `j` binary
digits are the word `e` form the dyadic cell `cellIdx (2 ^ j) ⁻¹' {c}` of level `j` for some
`c < 2 ^ j`. -/
theorem exists_bitPrefix_binaryDigit_preimage_singleton (j : ℕ) (e : Fin j → Bool) :
    ∃ c < 2 ^ j, bitPrefix binaryDigit j ⁻¹' {e} = cellIdx (2 ^ j) ⁻¹' {c} := by
  induction j with
  | zero =>
    refine ⟨0, one_pos, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pow_zero]
    exact iff_of_true (Subsingleton.elim _ _) (Nat.lt_one_iff.1 (cellIdx_lt one_pos x))
  | succ j ih =>
    obtain ⟨c, hc, hce⟩ := ih (Fin.init e)
    -- The cell of level `j + 1` is the half of the cell `c` of level `j` chosen by the last digit.
    refine ⟨2 * c + if e (Fin.last j) then 1 else 0, ?_, Set.ext fun x ↦ ?_⟩
    · rw [pow_succ]
      split_ifs <;> omega
    have hdiv : cellIdx (2 ^ (j + 1)) x / 2 = cellIdx (2 ^ j) x := by
      rw [pow_succ, cellIdx_mul_div two_pos]
    have hinit : bitPrefix binaryDigit j x = Fin.init e ↔ cellIdx (2 ^ j) x = c := by
      simpa using Set.ext_iff.1 hce x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    conv_lhs => rw [bitPrefix_succ, ← Fin.snoc_init_self e, Fin.snoc_inj]
    rw [hinit, ← hdiv, binaryDigit]
    cases e (Fin.last j) <;> simp <;> omega

/-- The points with prescribed first `j` binary digits have volume `2⁻¹ ^ j`. -/
theorem volume_bitPrefix_binaryDigit_preimage_singleton (j : ℕ) (e : Fin j → Bool) :
    volume (bitPrefix binaryDigit j ⁻¹' {e}) = 2⁻¹ ^ j := by
  obtain ⟨c, hc, hce⟩ := exists_bitPrefix_binaryDigit_preimage_singleton j e
  rw [hce, volume_preimage_cellIdx hc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- The first `j` binary digits of a point of the unit interval are uniformly distributed on the
sign cube. -/
theorem map_bitPrefix_binaryDigit (j : ℕ) :
    volume.map (bitPrefix binaryDigit j) = uniformOn Set.univ :=
  map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton measurable_binaryDigit
    (volume_bitPrefix_binaryDigit_preimage_singleton j)

/-- The points sharing the first `j` binary digits of `x` are those in the dyadic cell of level `j`
containing `x`. -/
theorem bitPrefix_binaryDigit_preimage_singleton_bitPrefix (j : ℕ) (x : I) :
    bitPrefix binaryDigit j ⁻¹' {bitPrefix binaryDigit j x} =
      cellIdx (2 ^ j) ⁻¹' {cellIdx (2 ^ j) x} := by
  obtain ⟨c, -, hce⟩ :=
    exists_bitPrefix_binaryDigit_preimage_singleton j (bitPrefix binaryDigit j x)
  have hx : cellIdx (2 ^ j) x = c := by
    simpa using (Set.ext_iff.1 hce x).1 rfl
  rw [hce, hx]

/-- The atom of `dyadicFiltration (2 ^ j)` containing `x` is the set of points with the same first
`j` binary digits as `x`. -/
theorem dyadicCell_dyadicAtom_two_pow (j : ℕ) (x : I) :
    dyadicCell (dyadicAtom (2 ^ j) x) =
      bitPrefix binaryDigit j ⁻¹' {bitPrefix binaryDigit j x} := by
  have hmem : x ∈ dyadicCell (dyadicNum j x) := mem_dyadicCell_iff.2 ⟨j, rfl⟩
  have hlt := dyadicNum_lt_two_pow_succ j x
  rw [pow_succ, mul_comm] at hlt
  rw [(dyadicAtom_eq_iff ⟨two_pow_le_dyadicNum j x, hlt⟩).2 hmem]
  rw [dyadicCell_eq_preimage_cellIdx ((Nat.two_pow_pos j).trans_le (two_pow_le_dyadicNum j x)),
    log_dyadicNum] at hmem ⊢
  rw [bitPrefix_binaryDigit_preimage_singleton_bitPrefix, hmem]

/-- **Dyadic conditional expectations at full generations.** Conditioning an integrable function
on `dyadicFiltration (2 ^ j)` replaces it at `x` by its average over the points with the same
first `j` binary digits as `x`. -/
theorem condExp_dyadicFiltration_two_pow_ae_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (j : ℕ) {f : I → E} (hf : Integrable f) :
    volume[f | dyadicFiltration (2 ^ j)] =ᵐ[volume]
      fun x ↦ ⨍ y in bitPrefix binaryDigit j ⁻¹' {bitPrefix binaryDigit j x}, f y := by
  filter_upwards [condExp_dyadicFiltration_ae_eq (2 ^ j) hf] with x hx
  rw [hx, dyadicCell_dyadicAtom_two_pow]

end TauCeti.unitInterval
