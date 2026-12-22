/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.PPartition
public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Order.Hom.PowersetCard
import TauCeti.Data.Fin.StrictMono

/-!
# P-partitions of a labelled chain and standardization classes

The P-partitions of the chain `Fin n` labelled by a word `u` are the weakly increasing words
`f : Fin n → σ` that increase strictly from `i` to `i + 1` at every descent `i` of `u`
(`TauCeti.isPPartition_fin_iff_monotone_descentSet`). For a finite linearly ordered alphabet `σ`
with `q` letters and a word `u` with `d` descents, there are `C(q + n - 1 - d, n)` of them
(`TauCeti.natCard_isPPartition_eq_choose`). Adding to `f r` the number of positions `j < r` that are
not descents of `u` is a bijection onto the strictly increasing words of length `n` on an alphabet
of `q + n - 1 - d` letters, which are counted by their sets of values.

The words with a given standardization are P-partitions of this kind: the standardization of
`i : Fin n → α` is the permutation `w` exactly when the word `i ∘ w⁻¹` is a P-partition of the chain
`Fin n` labelled by the word of values of `w⁻¹` (`Tuple.standardize_eq_iff_isPPartition`). Thus the
words `i : Fin n → σ` with standardization `w` are `C(q + n - 1 - d, n)` in number, where `d` is the
number of descents of `w⁻¹` (`Tuple.card_filter_standardize_eq`). In terms of riffle shuffles, this
is the number of ways a `q`-shuffle of `n` cards can produce the arrangement `w`, the count behind
the Bayer–Diaconis formula for the law of a riffle shuffle.

## Main results

* `TauCeti.natCard_isPPartition_eq_choose`: the number of P-partitions of a labelled chain with
  values in a finite linear order.
* `Tuple.standardize_eq_iff_isPPartition`: the words with standardization `w` are the P-partitions
  of the chain labelled by `w⁻¹`, read along `w⁻¹`.
* `Tuple.card_filter_standardize_eq`: the number of words with a given standardization.

## References

* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479–491, Theorem 2.1 and the display
  after it.
* D. Bayer and P. Diaconis, *Trailing the dovetail shuffle to its lair*, Annals of Applied
  Probability 2 (1992), 294–313.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15.
-/

public section

open Finset

namespace TauCeti

variable {L : Type*} [LinearOrder L]

/-! ### Counting the P-partitions of a labelled chain -/

/-- The number of positions `j < r` that are not descents of `u`. Adding it to the values of a
P-partition of the chain labelled by `u` gives a strictly increasing word. -/
private def nonDescentsBelow {n : ℕ} (u : Fin n → L) (r : ℕ) : ℕ :=
  #{j ∈ range r | j ∉ descentSet u}

/-- Passing a position `r` adds one to `nonDescentsBelow u` unless `r` is a descent of `u`. -/
private theorem nonDescentsBelow_succ {n : ℕ} (u : Fin n → L) (r : ℕ) :
    nonDescentsBelow u (r + 1) = nonDescentsBelow u r + if r ∈ descentSet u then 0 else 1 := by
  simp only [nonDescentsBelow, range_add_one, filter_insert]
  split_ifs <;> simp_all

/-- Below `r`, the positions that are not descents of `u` are at most `r`, and together with the
descents of `u` they are at least `r`. -/
private theorem nonDescentsBelow_le {n : ℕ} (u : Fin n → L) (r : ℕ) :
    nonDescentsBelow u r ≤ r ∧ r ≤ nonDescentsBelow u r + #(descentSet u) := by
  have hsplit := card_filter_add_card_filter_not (s := range r) (· ∈ descentSet u)
  have hsub : #{j ∈ range r | j ∈ descentSet u} ≤ #(descentSet u) :=
    card_le_card fun j hj => (mem_filter.mp hj).2
  rw [card_range] at hsplit
  exact ⟨by rw [nonDescentsBelow]; omega, by rw [nonDescentsBelow]; omega⟩

/-- Below `r < n`, the positions that are not descents of `u` and the descents of `u` are disjoint
subsets of the `n - 1` positions `0, …, n - 2`. -/
private theorem nonDescentsBelow_add_card_le {n : ℕ} (u : Fin n → L) {r : ℕ} (hr : r < n) :
    nonDescentsBelow u r + #(descentSet u) ≤ n - 1 := by
  have hdisj : Disjoint {j ∈ range r | j ∉ descentSet u} (descentSet u) :=
    disjoint_left.mpr fun j hj => (mem_filter.mp hj).2
  rw [nonDescentsBelow, ← card_union_of_disjoint hdisj, ← card_range (n - 1)]
  refine card_le_card fun j hj => ?_
  rcases mem_union.mp hj with hj | hj
  · exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hj).1; omega)
  · exact mem_range.mpr (by have := lt_of_mem_descentSet hj; omega)

/-- A strictly increasing word `g : Fin (k + 1) → Fin M` satisfies `r ≤ g r` and
`g r + (k - r) < M`. -/
private theorem val_le_and_add_lt {k M : ℕ} (g : Fin (k + 1) ↪o Fin M) (r : Fin (k + 1)) :
    (r : ℕ) ≤ g r ∧ (g r : ℕ) + (k - r) < M := by
  have hmono : StrictMono fun s => (g s : ℕ) := Fin.val_strictMono.comp g.strictMono
  have h₀ := hmono.add_sub_le_nat (Fin.zero_le r)
  have h₁ := hmono.add_sub_le_nat (Fin.le_last r)
  simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero] at h₀ h₁
  exact ⟨by omega, by have := (g (Fin.last k)).isLt; omega⟩

/-- The descents of a word `u` of length `k + 1` are the steps from `i.castSucc` to `i.succ` at
which `u` decreases. -/
private theorem mem_descentSet_iff_succ_lt {k : ℕ} (u : Fin (k + 1) → L) (i : Fin k) :
    (i : ℕ) ∈ descentSet u ↔ u i.succ < u i.castSucc :=
  mem_descentSet_iff_lt (i := i.castSucc) (j := i.succ) (by simp)

/-- **Shifting P-partitions to strictly increasing words**: adding to `f r` the number of positions
`j < r` that are not descents of `u` is a bijection from the P-partitions `f : Fin (k + 1) → Fin q`
of the chain labelled by `u` onto the strictly increasing words of length `k + 1` on an alphabet of
`q + k - d` letters, where `d` is the number of descents of `u`. -/
private def shiftEquiv {k : ℕ} (u : Fin (k + 1) → L) (q : ℕ) :
    {f : Fin (k + 1) → Fin q // IsPPartition u f} ≃
      (Fin (k + 1) ↪o Fin (q + (k + 1) - 1 - #(descentSet u))) where
  toFun f := OrderEmbedding.ofStrictMono (fun r => ⟨f.val r + nonDescentsBelow u r, by
      have := (f.val r).isLt
      have := nonDescentsBelow_add_card_le u r.isLt
      omega⟩) <| by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => Fin.lt_def.mpr ?_
    have hf := isPPartition_fin_iff.mp f.property i
    simp only [Fin.val_succ, Fin.val_castSucc, nonDescentsBelow_succ, Fin.le_def,
      Fin.lt_def] at hf ⊢
    split_ifs with h
    · have := hf.2 ((mem_descentSet_iff_succ_lt u i).mp h)
      omega
    · have := hf.1
      omega
  invFun g := ⟨fun r => ⟨g r - nonDescentsBelow u r, by
      have := val_le_and_add_lt g r
      have := nonDescentsBelow_le u r
      omega⟩, isPPartition_fin_iff.mpr fun i => by
    have hlt := g.strictMono (Fin.castSucc_lt_succ (i := i))
    have hb := (val_le_and_add_lt g i.castSucc).1
    have hcl := (nonDescentsBelow_le u i).1
    simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
      nonDescentsBelow_succ] at hlt hb ⊢
    split_ifs with h
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun hγ => absurd ((mem_descentSet_iff_succ_lt u i).mpr hγ) h⟩⟩
  left_inv f := Subtype.ext <| funext fun r => Fin.ext <| by simp
  right_inv g := by
    ext r
    have := val_le_and_add_lt g r
    have := nonDescentsBelow_le u r
    simp only [OrderEmbedding.coe_ofStrictMono]
    omega

/-- **The P-partitions of a labelled chain with values in `Fin q`**: their number is
`C(q + n - 1 - d, n)`, where `d` is the number of descents of the labelling. -/
private theorem natCard_isPPartition_fin_eq_choose {n : ℕ} (u : Fin n → L) (q : ℕ) :
    Nat.card {f : Fin n → Fin q // IsPPartition u f} =
      (q + n - 1 - #(descentSet u)).choose n := by
  cases n with
  | zero =>
    have : Unique {f : Fin 0 → Fin q // IsPPartition u f} :=
      { default := ⟨finZeroElim, Subsingleton.monotone _, fun s => s.elim0⟩
        uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
    rw [Nat.card_unique, Nat.choose_zero_right]
  | succ k =>
    rw [Nat.card_congr ((shiftEquiv u q).trans Set.powersetCard.ofFinEmbEquiv),
      Set.powersetCard.card, Nat.card_fin]

/-- **The number of P-partitions of a labelled chain**: for a finite linearly ordered alphabet `σ`
with `q` letters and a word `u` of length `n` with `d` descents, there are `C(q + n - 1 - d, n)`
weakly increasing words `f : Fin n → σ` that increase strictly from `i` to `i + 1` at every descent
`i` of `u`. For `n = 0` this is `1`; for `n > 0` it vanishes exactly when `q ≤ d`. -/
theorem natCard_isPPartition_eq_choose (σ : Type*) [LinearOrder σ] [Fintype σ] {n : ℕ}
    (u : Fin n → L) :
    Nat.card {f : Fin n → σ // IsPPartition u f} =
      (Fintype.card σ + n - 1 - #(descentSet u)).choose n := by
  let e : σ ≃o Fin (Fintype.card σ) := (Fintype.orderIsoFinOfCardEq σ rfl).symm
  rw [← natCard_isPPartition_fin_eq_choose u]
  exact Nat.card_congr <| (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).subtypeEquiv fun f =>
    (isPPartition_comp_iff e.toOrderEmbedding).symm

end TauCeti

namespace Tuple

open TauCeti

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- **Standardization classes as P-partitions**: the standardization of a word `i` is the
permutation `w` exactly when the word `i ∘ w⁻¹`, which lists the letters of `i` in the order of
their ranks under `w`, is a P-partition of the chain `Fin n` labelled by `w⁻¹`: it is weakly
increasing, and strictly increasing from `j` to `j + 1` at every descent `j` of `w⁻¹`. -/
theorem standardize_eq_iff_isPPartition {i : Fin n → α} {w : Equiv.Perm (Fin n)} :
    standardize i = w ↔ IsPPartition ⇑w⁻¹ (i ∘ ⇑w⁻¹) := by
  rw [standardize_eq_iff, isPPartition_iff_strictMono_toLex w⁻¹.injective]
  refine ⟨fun h r s hrs => ?_, fun h x y hxy => ?_⟩
  · simpa using h (w⁻¹ r) (w⁻¹ s) (by simpa using hrs)
  · simpa using h hxy

/-- The words whose standardization is `w` correspond, by reading them along `w⁻¹`, to the
P-partitions of the chain `Fin n` labelled by `w⁻¹`. -/
private def standardizeEqEquiv (w : Equiv.Perm (Fin n)) :
    {i : Fin n → α // standardize i = w} ≃ {f : Fin n → α // IsPPartition ⇑w⁻¹ f} :=
  (Equiv.arrowCongr w (Equiv.refl α)).subtypeEquiv fun i => by
    have hi : Equiv.arrowCongr w (Equiv.refl α) i = i ∘ ⇑w⁻¹ :=
      funext fun x => by simp [Equiv.Perm.inv_def]
    rw [standardize_eq_iff_isPPartition, hi]

/-- **The number of words with a given standardization**: for a finite linearly ordered alphabet
`σ` with `q` letters and a permutation `w` of `Fin n` such that `w⁻¹` has `d` descents, exactly
`C(q + n - 1 - d, n)` words `i : Fin n → σ` have standardization `w`. This is the number of ways a
`q`-shuffle of `n` cards can produce the arrangement `w`. -/
theorem card_filter_standardize_eq (σ : Type*) [LinearOrder σ] [Fintype σ]
    (w : Equiv.Perm (Fin n)) :
    #{i : Fin n → σ | standardize i = w} =
      (Fintype.card σ + n - 1 - #(descentSet ⇑w⁻¹)).choose n := by
  rw [← natCard_isPPartition_eq_choose σ, ← Nat.card_congr (standardizeEqEquiv w),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

end Tuple
