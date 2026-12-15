/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Order.Monotone.FiberCard
import TauCeti.Order.Prod

/-!
# The matrix of a permutation between two families of level sets

Let `f : X → ι` and `g : X → κ` be two labellings of a finite type. A permutation `w` of `X` has a
matrix of natural numbers `TauCeti.levelMatrix f g w`, whose entry at `(i, j)` is the number of
points `x` of the level set `f = i` that `w` sends into the level set `g = j`. Its row sums are the
sizes of the level sets of `f` and its column sums are the sizes of the level sets of `g`.

When `X = Fin n` and the labellings are monotone, so that their level sets are consecutive blocks,
every matrix of natural numbers with these row and column sums is the matrix of exactly one
permutation `w` that is increasing on the level sets of `f` and whose inverse is increasing on the
level sets of `g` (`TauCeti.levelMatrixEquiv`).

To recover `w` from its matrix `A`, list the pairs `(i, j)`, each `A i j` times, in lexicographic
order. The second coordinates form a word `c`, and `w` is its standardization `Tuple.standardize c`.

## Main definitions

* `TauCeti.levelMatrix f g w`: the matrix with entries `#{x | f x = i ∧ g (w x) = j}`.
* `TauCeti.levelMatrixEquiv`: the permutations increasing on the level sets of `f` with inverse
  increasing on the level sets of `g` are the matrices of natural numbers with row sums the sizes
  of the level sets of `f` and column sums the sizes of the level sets of `g`.

## Main results

* `TauCeti.sum_levelMatrix_right`, `TauCeti.sum_levelMatrix_left`: the row and column sums.
* `TauCeti.levelMatrix_inv`: the matrix of `w⁻¹` is the transpose of the matrix of `w`.
* `TauCeti.natCard_perm_lt_of_level_eq`: the number of these permutations.

## References

* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*, Annals of
  Combinatorics 5 (2001), 479–491: the standardization of a word.
-/

public section

open Finset

namespace TauCeti

section Matrix

variable {X ι κ : Type*} [Fintype X] [DecidableEq ι] [DecidableEq κ]

/-- The **matrix of a permutation** `w` between the level sets of `f` and those of `g`: the entry
at `(i, j)` is the number of points `x` with `f x = i` and `g (w x) = j`. -/
def levelMatrix (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (i : ι) (j : κ) : ℕ :=
  #{x | f x = i ∧ g (w x) = j}

theorem levelMatrix_apply (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (i : ι) (j : κ) :
    levelMatrix f g w i j = #{x | f x = i ∧ g (w x) = j} :=
  (rfl)

/-- The matrix of `w⁻¹` is the transpose of the matrix of `w`. -/
@[simp]
theorem levelMatrix_inv (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (i : ι) (j : κ) :
    levelMatrix g f w⁻¹ j i = levelMatrix f g w i j := by
  rw [levelMatrix_apply, levelMatrix_apply]
  exact card_equiv w⁻¹ fun y => by simp [and_comm]

/-- **The row sums of the matrix of a permutation** are the sizes of the level sets of `f`. -/
@[simp]
theorem sum_levelMatrix_right [Fintype κ] (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (i : ι) :
    ∑ j, levelMatrix f g w i j = #{x | f x = i} := by
  simp only [levelMatrix_apply, ← filter_filter]
  exact (card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (g (w x)))).symm

/-- **The column sums of the matrix of a permutation** are the sizes of the level sets of `g`. -/
@[simp]
theorem sum_levelMatrix_left [Fintype ι] (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (j : κ) :
    ∑ i, levelMatrix f g w i j = #{x | g x = j} := by
  simp only [← levelMatrix_inv f g w, sum_levelMatrix_right]

end Matrix

section Equiv

variable {n : ℕ} {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {f : Fin n → ι} {g : Fin n → κ}

/-- A permutation that is increasing on the level sets of a monotone `f`, and whose inverse is
increasing on the level sets of a monotone `g`, is determined by its matrix. -/
private theorem eq_of_levelMatrix_eq (hf : Monotone f) (hg : Monotone g) {w w' : Equiv.Perm (Fin n)}
    (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a < w b)
    (hwi : ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b)
    (hw' : ∀ ⦃a b⦄, a < b → f a = f b → w' a < w' b)
    (hwi' : ∀ ⦃a b⦄, a < b → g a = g b → w'⁻¹ a < w'⁻¹ b)
    (h : levelMatrix f g w = levelMatrix f g w') : w = w' := by
  have hlex : (fun x => toLex (f x, g (w x))) = fun x => toLex (f x, g (w' x)) :=
    (Prod.Lex.monotone_toLex_mk_iff.2 ⟨hf, fun _ _ hab heq => hg (hw hab heq).le⟩)
      |>.eq_of_card_filter_eq
        (Prod.Lex.monotone_toLex_mk_iff.2 ⟨hf, fun _ _ hab heq => hg (hw' hab heq).le⟩)
        fun p => by
          obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective p
          simpa [levelMatrix_apply] using congrFun₂ h i j
  have hword : g ∘ w = g ∘ w' := funext fun x => congrArg (fun p => (ofLex p).2) (congrFun hlex x)
  rw [← (Tuple.standardize_comp_eq_self_iff hg).2 hwi, hword,
    (Tuple.standardize_comp_eq_self_iff hg).2 hwi']

variable [Fintype ι] [Fintype κ]

/-- Every matrix of natural numbers whose row sums are the sizes of the level sets of a monotone `f`
and whose column sums are the sizes of the level sets of a monotone `g` is the matrix of a
permutation that is increasing on the level sets of `f` and whose inverse is increasing on the level
sets of `g`. -/
private theorem exists_levelMatrix_eq (hf : Monotone f) (hg : Monotone g) {A : ι → κ → ℕ}
    (hrow : ∀ i, ∑ j, A i j = #{x | f x = i}) (hcol : ∀ j, ∑ i, A i j = #{x | g x = j}) :
    ∃ w : Equiv.Perm (Fin n), (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
      (∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b) ∧ levelMatrix f g w = A := by
  -- `p` lists the pairs `(i, j)`, each `A i j` times, in lexicographic order.
  obtain ⟨p, ⟨hp, hcard⟩, -⟩ := existsUnique_monotone_card_fiber (ι := Fin n) (κ := ι ×ₗ κ)
    (m := fun q => A (ofLex q).1 (ofLex q).2) <| by
      rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
      simp only [ofLex_toLex, hrow]
      exact (card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (f x))).symm
  set c : Fin n → κ := fun x => (ofLex (p x)).2
  have hA (i : ι) (j : κ) : #{x | (ofLex (p x)).1 = i ∧ c x = j} = A i j := by
    simpa only [← ofLex_inj, ofLex_toLex, Prod.ext_iff] using hcard (toLex (i, j))
  -- The first coordinates of `p` are `f`, since both are monotone with the same level sizes.
  obtain rfl : (fun x => (ofLex (p x)).1) = f :=
    Monotone.eq_of_card_filter_eq (Prod.Lex.monotone_fst_ofLex.comp hp) hf fun i => by
      rw [← hrow i, card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (c x))]
      exact sum_congr rfl fun j _ => by rw [filter_filter, hA]
  -- The second coordinates, sorted by their standardization, are `g` for the same reason.
  set w := Tuple.standardize c
  have hword : c = g ∘ w := by
    have h : c ∘ ⇑w⁻¹ = g :=
      (Tuple.monotone_comp_standardize_inv c).eq_of_card_filter_eq hg fun j => by
        rw [← hcol j, ← card_equiv (s := {x | c x = j}) w (by simp [w]),
          card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (ofLex (p x)).1)]
        exact sum_congr rfl fun i _ => by simp only [filter_filter, ← hA, and_comm]
    rw [← h]
    ext x
    simp
  refine ⟨w, fun a b hab heq => ?_, ?_, ?_⟩
  · refine (Tuple.standardize_lt_standardize_iff c a b).2 (Prod.Lex.toLex_lt_toLex.2 ?_)
    have hc : c a ≤ c b := ((Prod.Lex.le_iff.1 (hp hab.le)).resolve_left heq.not_lt).2
    exact hc.lt_or_eq.imp_right fun h => ⟨h, hab⟩
  · exact (Tuple.standardize_comp_eq_self_iff hg).1 (by rw [← hword])
  · ext i j
    rw [levelMatrix_apply, ← hA]
    simp only [hword, Function.comp_apply]

/-- **Permutations increasing on blocks are matrices of natural numbers.** For monotone labellings
`f` and `g` of `Fin n`, sending `w` to its matrix `TauCeti.levelMatrix f g w` is a bijection from
the permutations that are increasing on the level sets of `f`, with inverse increasing on the level
sets of `g`, onto the matrices of natural numbers whose row sums are the sizes of the level sets of
`f` and whose column sums are the sizes of the level sets of `g`. -/
noncomputable def levelMatrixEquiv (hf : Monotone f) (hg : Monotone g) :
    {w : Equiv.Perm (Fin n) // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b} ≃
      {A : ι → κ → ℕ // (∀ i, ∑ j, A i j = #{x | f x = i}) ∧
        ∀ j, ∑ i, A i j = #{x | g x = j}} :=
  Equiv.ofBijective
    (fun w => ⟨levelMatrix f g w, sum_levelMatrix_right f g w, sum_levelMatrix_left f g w⟩)
    ⟨fun w w' h => Subtype.ext <| eq_of_levelMatrix_eq hf hg w.property.1 w.property.2
        w'.property.1 w'.property.2 (congrArg Subtype.val h),
      fun A =>
        let ⟨w, hw, hwi, hA⟩ := exists_levelMatrix_eq hf hg A.property.1 A.property.2
        ⟨⟨w, hw, hwi⟩, Subtype.ext hA⟩⟩

@[simp]
theorem coe_levelMatrixEquiv (hf : Monotone f) (hg : Monotone g)
    (w : {w : Equiv.Perm (Fin n) // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b}) :
    (levelMatrixEquiv hf hg w : ι → κ → ℕ) = levelMatrix f g w :=
  (rfl)

/-- **The number of permutations increasing on blocks**: for monotone labellings `f` and `g` of
`Fin n`, the permutations that are increasing on the level sets of `f`, with inverse increasing on
the level sets of `g`, are as many as the matrices of natural numbers whose `i`-th row sums to the
size of the level set `f = i` (a row in the antidiagonal `Finset.piAntidiag` of that size) and whose
`j`-th column sums to the size of the level set `g = j`. -/
theorem natCard_perm_lt_of_level_eq (hf : Monotone f) (hg : Monotone g) :
    Nat.card {w : Equiv.Perm (Fin n) // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b} =
      #{A ∈ Fintype.piFinset fun i => piAntidiag univ #{x | f x = i} |
        ∀ j, ∑ i, A i j = #{x | g x = j}} := by
  rw [Nat.card_congr (levelMatrixEquiv hf hg), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A => by simp)

end Equiv

end TauCeti
