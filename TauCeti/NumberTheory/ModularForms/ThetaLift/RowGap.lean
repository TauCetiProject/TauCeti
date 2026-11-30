/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
import Mathlib.Tactic.Linarith

/-!
# The signed gap of the target row of a theta-lift chain

The doubled target parameter has a consecutive stem and a widely spaced tail. Only pairs
involving the tail need a distance estimate if the stem carries a constant sign. This gives
the discrete-series gap of the target and of the spaces from which the single lifts in the
descent pairs start, even though their tails have different sign patterns.

The sign patterns and gap statements follow `New.Data.signsW`, `New.Data.hasGap_signsY_paramW`
and `New.Data.hasGap_paramW` in `New/UpperBound/Objects/{LabelsAndIndexTypes,Rows}.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

namespace TauCeti.OneSidedBound

open DiscreteSeries

/-- At odd rank, the doubled target row has gap `2g` for any signs constant on its stem,
provided `g > 0` and the join to the tail is at least `2g`. -/
theorem hasGap_two_mul_targetParameter {r k κ g : ℕ} {s : Fin r → ℤˣ}
    (hr : Odd r) (hg : 0 < g) (hκ : k ≤ k / 2 + κ + 1)
    (hs : ∀ i j : Fin r, (i : ℕ) + 1 < k → (j : ℕ) + 1 < k → s i = s j) :
    HasGap (2 * g) s (fun i ↦ 2 * targetParameter k κ g i) := by
  have hanti : StrictAnti (targetParameter k κ g) :=
    strictAnti_targetParameter_iff.2 ⟨hg, fun _ ↦ by omega⟩
  have hgap (i j : Fin r) (hij : (i : ℕ) < j) (hne : s i ≠ s j) :
      2 * ((2 * g : ℕ) : ℤ) ≤ 2 * targetParameter k κ g i - 2 * targetParameter k κ g j := by
    have hj : k ≤ (j : ℕ) + 1 := by
      by_contra! hj
      exact hne (hs i j (by omega) hj)
    have h := gap_le_targetParameter_sub (g := g) hκ hij hj
    push_cast
    linarith only [h]
  refine ⟨fun i j h ↦ Fin.ext (hanti.injective (by linarith only [h])), ?_, ?_⟩
  · intro i
    rw [Fintype.card_fin]
    obtain ⟨v, hv⟩ := hr
    exact ⟨targetParameter k κ g i + (v : ℤ), by omega⟩
  · intro i j hne
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
    · exact (hgap i j hij hne).trans (le_abs_self _)
    · exact (hne (congrArg s (Fin.ext heq))).elim
    · rw [abs_sub_comm]
      exact (hgap j i hji hne.symm).trans (le_abs_self _)

/-- The signs on the source of descent pair `j`: the first `k + j - 1` indices are positive
and all later indices are negative. -/
def descentPairSign (k j i : ℕ) : ℤˣ :=
  if i + 1 < k + j then 1 else -1

/-- The sign at a descent-pair index is determined by its position relative to the cutoff. -/
@[simp] theorem descentPairSign_apply (k j i : ℕ) :
    descentPairSign k j i = if i + 1 < k + j then 1 else -1 :=
  (rfl)

/-- At a source of a descent pair, the signs change only after the stem, so the doubled target
row has the full gap. -/
theorem hasGap_two_mul_targetParameter_descentPairSign {r k κ g : ℕ} (j : ℕ)
    (hr : Odd r) (hg : 0 < g) (hκ : k ≤ k / 2 + κ + 1) :
    HasGap (2 * g) (fun i : Fin r ↦ descentPairSign k j i)
      (fun i ↦ 2 * targetParameter k κ g i) := by
  apply hasGap_two_mul_targetParameter hr hg hκ
  intro a b ha hb
  have ha' : (a : ℕ) + 1 < k + j := by omega
  have hb' : (b : ℕ) + 1 < k + j := by omega
  simp [ha', hb']

/-- At the initial target space the signs are positive on the stem and alternate on the tail.
The doubled target row has the full gap for these signs. -/
theorem hasGap_two_mul_targetParameter_alternating {r k κ g : ℕ}
    (hr : Odd r) (hg : 0 < g) (hκ : k ≤ k / 2 + κ + 1) :
    HasGap (2 * g) (fun i : Fin r ↦ (-1 : ℤˣ) ^ ((i : ℕ) + 1 - k))
      (fun i ↦ 2 * targetParameter k κ g i) := by
  apply hasGap_two_mul_targetParameter hr hg hκ
  intro i j hi hj
  simp [Nat.sub_eq_zero_of_le hi.le, Nat.sub_eq_zero_of_le hj.le]

end TauCeti.OneSidedBound
