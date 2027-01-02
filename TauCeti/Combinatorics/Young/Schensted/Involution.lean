/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OddColumns
public import TauCeti.Combinatorics.Young.Schensted.Symmetry
import TauCeti.Data.Fintype.BigOperators

/-!
# Involutions and the Robinson--Schensted correspondence

By Schützenberger's symmetry theorem (`Equiv.Perm.rsk_inv`) inverting a permutation exchanges its
insertion and recording tableaux. So a permutation `σ` of `Fin n` is an involution, `σ * σ = 1`,
exactly when its two tableaux agree, and the Robinson--Schensted correspondence restricts to a
bijection from the involutions of `Fin n` onto the standard Young tableaux with `n` cells. Counting
both sides, the number of involutions of `n` letters is `∑_{λ ⊢ n} f^λ`, where `f^λ` is the number
of standard Young tableaux of shape `λ`.

The bijection also sees the fixed points: an involution has as many fixed points as its tableau
has columns of odd length. The proof reads the diagonal of the growth diagram `σ.rskGrowth` of
`σ`, which is symmetric since `σ⁻¹ = σ`. Fomin's local rules on the square at `(i, i)` show that
passing from the diagonal corner `(i, i)` to `(i + 1, i + 1)` adds one cell in the first row when
`σ i = i`, and otherwise adds nothing, or two cells in consecutive rows. A cell in row `r` changes
the number of columns of odd length by `(-1) ^ r` (`YoungDiagram.IsAddable.oddColumnCount_addCell`),
so only the fixed points change it, each by one.

## Main results

* `Equiv.Perm.snd_fst_rsk_apply_eq_snd_snd_iff`: a permutation is an involution exactly when its
  insertion and recording tableaux are equal.
* `TauCeti.rskInvolutionEquiv`: involutions of `Fin n` correspond to standard Young tableaux with
  `n` cells.
* `TauCeti.sum_standardCount_eq_card_involutions`: `∑_{λ ⊢ n} f^λ` is the number of involutions of
  `n` letters.
* `Equiv.Perm.card_fixedPoints_eq_oddColumnCount`: an involution has as many fixed points as its
  tableau has columns of odd length.
* `TauCeti.card_involutions_card_fixedPoints_eq`: the involutions with `k` fixed points number
  `∑ f^λ`, summed over the partitions `λ ⊢ n` with `k` columns of odd length.

## References

* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13.
-/

public section

open Finset TauCeti

namespace Equiv.Perm

variable {n : ℕ}

/-- **A permutation is an involution exactly when its insertion and recording tableaux are
equal.** -/
theorem snd_fst_rsk_apply_eq_snd_snd_iff {σ : Equiv.Perm (Fin n)} :
    (rsk n σ).2.1 = (rsk n σ).2.2 ↔ σ * σ = 1 := by
  rw [mul_eq_one_iff_eq_inv, eq_comm, ← (rsk n).apply_eq_iff_eq, rsk_inv]
  obtain ⟨μ, P, Q⟩ := rsk n σ
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
  exact ⟨fun h => ⟨h.symm, h⟩, And.right⟩

/-- The diagonal of the growth diagram of an involution grows by one cell in the first row at a
fixed point, and otherwise by no cell or by two cells in consecutive rows; so the number of its
columns of odd length grows by one at a fixed point and is unchanged otherwise. -/
private theorem oddColumnCount_rskGrowth_succ_succ {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1)
    (i : Fin n) :
    ((σ.rskGrowth (i + 1) (i + 1)).oddColumnCount : ℤ) =
      (σ.rskGrowth i i).oddColumnCount + if σ i = i then 1 else 0 := by
  have h := σ.isRSKGrowth_rskGrowth
  -- The growth diagram of an involution is symmetric.
  have hsymm (a b : ℕ) : σ.rskGrowth a b = σ.rskGrowth b a := by
    rw [← rskGrowth_inv, ← mul_eq_one_iff_eq_inv.mp hσ]
  split_ifs with hfix
  · rw [(h.eq_addCell_of_apply_eq i i hfix).2.2,
      (YoungDiagram.isAddable_zero_rowLen_zero _).oddColumnCount_addCell]
    simp
  · by_cases hν : σ.rskGrowth (i + 1) i = σ.rskGrowth i i
    · rw [h.eq_of_eq_of_eq i i hν ((hsymm _ _).trans hν) hfix, add_zero]
    · obtain ⟨c, c', hc, hμ, hc', hcc', hρ⟩ := h.exists_eq_addCell i i (hsymm _ _) hν
      rw [hρ, hc'.oddColumnCount_addCell, hμ, hc.oddColumnCount_addCell, hcc', pow_succ]
      ring

/-- **The fixed points of an involution are as many as the columns of odd length of its
tableau.** -/
theorem card_fixedPoints_eq_oddColumnCount {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    #{i | σ i = i} = (YoungDiagram.ofPartition (rsk n σ).1).oddColumnCount := by
  -- The diagonal of the growth diagram, counted up to the corner `(n, n)`.
  have key : ∀ m ≤ n, (σ.rskGrowth m m).oddColumnCount = #{i : Fin n | (i : ℕ) < m ∧ σ i = i} := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n := hm
      have hstep := oddColumnCount_rskGrowth_succ_succ hσ ⟨m, hm'⟩
      have hsplit : #{i : Fin n | (i : ℕ) < m + 1 ∧ σ i = i} =
          #(({i : Fin n | (i : ℕ) < m ∧ σ i = i} : Finset (Fin n)) ∪
            ({i : Fin n | (i : ℕ) = m ∧ σ i = i} : Finset (Fin n))) := by
        congr 1
        ext i
        by_cases hi : σ i = i
        · simpa [hi] using Nat.le_iff_lt_or_eq
        · simp [hi]
      have hlast : #{i : Fin n | (i : ℕ) = m ∧ σ i = i} =
          if σ ⟨m, hm'⟩ = ⟨m, hm'⟩ then 1 else 0 := by
        split_ifs with hfix
        · refine card_eq_one.mpr ⟨⟨m, hm'⟩, ?_⟩
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => Fin.ext h.1, fun hi => by subst hi; exact ⟨rfl, hfix⟩⟩
        · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ ⟨hi, h⟩ => hfix ?_)
          rwa [show i = ⟨m, hm'⟩ from Fin.ext hi] at h
      rw [hsplit, card_union_of_disjoint (disjoint_filter.mpr fun _ _ h₁ h₂ => by omega), hlast,
        ← ih hm'.le]
      exact_mod_cast hstep
  have hdiag : σ.rskGrowth n n = (List.ofFn σ).wordShape := by
    rw [rskGrowth_of_le_right _ _ le_rfl, List.take_of_length_le (by simp)]
  rw [ofPartition_rsk_apply, ← hdiag, key n le_rfl]
  congr 1
  ext i
  simp

end Equiv.Perm

namespace TauCeti

variable (n : ℕ)

/-- **Involutions correspond to standard Young tableaux**: the Robinson--Schensted correspondence
restricts to a bijection from the involutions of `Fin n` onto the standard Young tableaux with `n`
cells, by sending an involution to its insertion tableau, which is also its recording tableau. -/
noncomputable def rskInvolutionEquiv :
    {σ : Equiv.Perm (Fin n) // σ * σ = 1} ≃
      Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun σ := ⟨(rsk n σ).1, (rsk n σ).2.1⟩
  invFun T := ⟨(rsk n).symm ⟨T.1, T.2, T.2⟩, by
    rw [← Equiv.Perm.snd_fst_rsk_apply_eq_snd_snd_iff, Equiv.apply_symm_apply]⟩
  left_inv σ := Subtype.ext <| (rsk n).symm_apply_eq.mpr <| Sigma.ext rfl <| heq_of_eq <|
    Prod.ext rfl <| Equiv.Perm.snd_fst_rsk_apply_eq_snd_snd_iff.mpr σ.property
  right_inv T := by
    have h := (rsk n).apply_symm_apply ⟨T.1, T.2, T.2⟩
    dsimp only
    generalize (rsk n) ((rsk n).symm _) = x at h ⊢
    subst h
    rfl

/-- `TauCeti.rskInvolutionEquiv` sends an involution to the shape and the insertion tableau of its
Robinson--Schensted correspondence. -/
@[simp]
theorem rskInvolutionEquiv_apply (σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1}) :
    rskInvolutionEquiv n σ = ⟨(rsk n σ).1, (rsk n σ).2.1⟩ :=
  (rfl)

/-- The involution that `TauCeti.rskInvolutionEquiv` assigns to a standard Young tableau `T` has
`T` as both its insertion and its recording tableau. -/
@[simp]
theorem rsk_rskInvolutionEquiv_symm_apply
    (T : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    rsk n ((rskInvolutionEquiv n).symm T) = ⟨T.1, T.2, T.2⟩ :=
  (rsk n).apply_symm_apply _

/-- **Counting involutions**: the number of involutions of `n` letters is `∑_{λ ⊢ n} f^λ`, where
`f^λ` is the number of standard Young tableaux of shape `λ`. -/
theorem sum_standardCount_eq_card_involutions :
    ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) =
      Fintype.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} := by
  simp [Fintype.card_congr (rskInvolutionEquiv n), standardCount_def]

/-- **Counting involutions by fixed points**: the involutions of `n` letters with `k` fixed points
number `∑ f^λ`, summed over the partitions `λ ⊢ n` whose diagram has `k` columns of odd length. -/
theorem card_involutions_card_fixedPoints_eq (k : ℕ) :
    #{σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1} | #{i | σ.val i = i} = k} =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).oddColumnCount = k,
        standardCount (YoungDiagram.ofPartition μ) := by
  simp only [standardCount_def]
  rw [← Fintype.card_filter_equiv_sigma (rskInvolutionEquiv n).symm]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, Equiv.symm_symm, rskInvolutionEquiv_apply]
  rw [Equiv.Perm.card_fixedPoints_eq_oddColumnCount σ.property]

end TauCeti
