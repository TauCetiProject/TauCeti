/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MarginMatrix
public import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Order.Extension.Linear
import TauCeti.Order.Monotone.FiberCard
import TauCeti.Order.Prod

/-!
# The matrix of a permutation between two families of level sets

Let `f : X → ι` and `g : X → κ` be two labellings of a finite type. A permutation `w` of `X` has a
matrix of natural numbers `TauCeti.levelMatrix f g w`, whose entry at `(i, j)` is the number of
points `x` of the level set `f = i` that `w` sends into the level set `g = j`. Its row sums are the
sizes of the level sets of `f` and its column sums are the sizes of the level sets of `g`.

When `X` is linearly ordered and the labellings are monotone, so that their level sets are
consecutive blocks, every matrix of natural numbers with these row and column sums is the matrix of
exactly one permutation `w` that is increasing on the level sets of `f` and whose inverse is
increasing on the level sets of `g` (`TauCeti.levelMatrixEquiv`).

To recover `w` from its matrix `A` when the labels are linearly ordered, list the pairs `(i, j)`,
each `A i j` times, in lexicographic order. The second coordinates form a word `c`, and `w` is its
standardization `Tuple.standardize c`, once `X` is identified with `Fin n`. For partially ordered
labels, `c` is standardized after an injective monotone map of the column labels into a linear
order, for instance a linear extension (`TauCeti.coe_levelMatrixEquiv_symm_apply`). This is the
classical passage from a matrix of natural numbers to a permutation, described in §7.11 of Stanley's
*Enumerative Combinatorics*, Volume 2.

## Main definitions

* `TauCeti.levelMatrix f g w`: the matrix with entries `#{x | f x = i ∧ g (w x) = j}`.
* `TauCeti.levelMatrixEquiv`: the permutations increasing on the level sets of `f` with inverse
  increasing on the level sets of `g` are the matrices of natural numbers with row sums the sizes
  of the level sets of `f` and column sums the sizes of the level sets of `g`.

## Main results

* `TauCeti.sum_levelMatrix_right`, `TauCeti.sum_levelMatrix_left`: the row and column sums.
* `TauCeti.levelMatrix_inv`: the transpose of `levelMatrix f g w` is `levelMatrix g f w⁻¹`, the
  matrix of `w⁻¹` with the two labellings exchanged.
* `TauCeti.levelMatrix_permCongr`: relabelling the points.
* `TauCeti.coe_levelMatrixEquiv_symm_apply`: the permutation with a given matrix is the
  standardization of the second coordinates of a monotone listing of the pairs `(i, j)` with
  multiplicities `A i j`, after an injective monotone map of the column labels into a linear order.
* `TauCeti.natCard_perm_and_inv_strictMonoOn_levels_eq_card`: the number of these permutations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.11: the permutation attached to a matrix
  of natural numbers by standardizing its two-line array.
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
def levelMatrix (f : X → ι) (g : X → κ) (w : Equiv.Perm X) : Matrix ι κ ℕ :=
  .of fun i j => #{x | f x = i ∧ g (w x) = j}

theorem levelMatrix_apply (f : X → ι) (g : X → κ) (w : Equiv.Perm X) (i : ι) (j : κ) :
    levelMatrix f g w i j = #{x | f x = i ∧ g (w x) = j} :=
  (rfl)

/-- **Inverting the permutation exchanges the two labellings and transposes the matrix**: the
transpose of `levelMatrix f g w` is `levelMatrix g f w⁻¹`. -/
@[simp]
theorem levelMatrix_inv (f : X → ι) (g : X → κ) (w : Equiv.Perm X) :
    levelMatrix g f w⁻¹ = (levelMatrix f g w).transpose := by
  ext j i
  rw [Matrix.transpose_apply, levelMatrix_apply, levelMatrix_apply]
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
  simpa only [levelMatrix_inv, Matrix.transpose_apply] using sum_levelMatrix_right g f w⁻¹ j

/-- The row sums of the matrix of a permutation are the sizes of the level sets of `f`, and its
column sums are the sizes of the level sets of `g`. -/
theorem hasMarginals_levelMatrix [Fintype ι] [Fintype κ] (f : X → ι) (g : X → κ)
    (w : Equiv.Perm X) :
    (levelMatrix f g w).HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j} :=
  (Matrix.hasMarginals_def _ _ _).2 ⟨sum_levelMatrix_right f g w, sum_levelMatrix_left f g w⟩

/-- Relabelling the points by `e : Y ≃ X` does not change the matrix of a permutation. -/
theorem levelMatrix_permCongr {Y : Type*} [Fintype Y] (e : Y ≃ X) (f : X → ι) (g : X → κ)
    (w : Equiv.Perm Y) : levelMatrix f g (e.permCongr w) = levelMatrix (f ∘ e) (g ∘ e) w := by
  ext i j
  rw [levelMatrix_apply, levelMatrix_apply]
  refine (card_equiv e fun y => ?_).symm
  rw [mem_filter, mem_filter]
  simp

end Matrix

section Equiv

variable {X ι κ : Type*} [LinearOrder X]

section Unique

variable [Fintype X] [PartialOrder ι] [DecidableEq ι] [PartialOrder κ] [DecidableEq κ]
  {f : X → ι} {g : X → κ}

/-- If `w` is increasing on the level sets of a monotone `f`, then the word of the pairs
`(f x, g (w x))`, for a monotone `g`, is the only monotone word in the lexicographic order in which
each pair `(i, j)` occurs as often as the matrix of `w` says. -/
private theorem eq_toLex_mk_of_card_eq_levelMatrix (hf : Monotone f) (hg : Monotone g)
    {w : Equiv.Perm X} (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a < w b) {p : X → ι ×ₗ κ}
    (hp : Monotone p) (hcard : ∀ i j, #{x | p x = toLex (i, j)} = levelMatrix f g w i j) :
    p = fun x => toLex (f x, g (w x)) := by
  refine hp.eq_of_card_filter_eq
    (hf.toLex_mk_comp hg fun _ _ hlt heq => (hw hlt heq).le) fun q => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective q
  simp only [hcard, levelMatrix_apply, toLex_inj, Prod.mk.injEq]

/-- A permutation that is increasing on the level sets of a monotone `f`, and whose inverse is
increasing on the level sets of a monotone `g`, is determined by its matrix. -/
private theorem eq_of_levelMatrix_eq (hf : Monotone f) (hg : Monotone g) {w w' : Equiv.Perm X}
    (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a < w b)
    (hwi : ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b)
    (hw' : ∀ ⦃a b⦄, a < b → f a = f b → w' a < w' b)
    (hwi' : ∀ ⦃a b⦄, a < b → g a = g b → w'⁻¹ a < w'⁻¹ b)
    (h : levelMatrix f g w = levelMatrix f g w') : w = w' := by
  have hlex := eq_toLex_mk_of_card_eq_levelMatrix hf hg hw'
    (hf.toLex_mk_comp hg fun _ _ hlt heq => (hw hlt heq).le) fun i j => by
      simp only [toLex_inj, Prod.mk.injEq, ← levelMatrix_apply, h]
  refine Equiv.Perm.eq_of_comp_eq_comp_of_inv_strictMonoOn_fibers hwi hwi' (funext fun x => ?_)
  simpa only [ofLex_toLex, Function.comp_apply] using
    congrArg (fun q => (ofLex q).2) (congrFun hlex x)

end Unique

/-- Transport along an order isomorphism `e : Y ≃o X` of the two conditions defining the domain of
`TauCeti.levelMatrixEquiv`: increasing on the level sets of `f`, with inverse increasing on the
level sets of `g`. -/
private theorem permCongr_lt_and_inv_lt_iff {Y : Type*} [LinearOrder Y] (e : Y ≃o X) {f : X → ι}
    {g : X → κ} {w : Equiv.Perm Y} :
    ((∀ ⦃a b⦄, a < b → f a = f b → e.toEquiv.permCongr w a < e.toEquiv.permCongr w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b →
          (e.toEquiv.permCongr w)⁻¹ a < (e.toEquiv.permCongr w)⁻¹ b) ↔
      (∀ ⦃a b⦄, a < b → (f ∘ e) a = (f ∘ e) b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → (g ∘ e) a = (g ∘ e) b → w⁻¹ a < w⁻¹ b := by
  have hinv : (e.toEquiv.permCongr w)⁻¹ = e.toEquiv.permCongr w⁻¹ := by
    rw [← Equiv.permCongrHom_coe, map_inv]
  simp [hinv, ← e.toEquiv.forall_congr_right]

/-- Every matrix of natural numbers whose row sums are the sizes of the level sets of a monotone `f`
and whose column sums are the sizes of the level sets of a monotone `g` is the matrix of a
permutation that is increasing on the level sets of `f` and whose inverse is increasing on the level
sets of `g`: the case of words of length `n` with linearly ordered letters. -/
private theorem exists_levelMatrix_eq_of_fin {n : ℕ} [Fintype ι] [LinearOrder ι] [Fintype κ]
    [LinearOrder κ] {f : Fin n → ι} {g : Fin n → κ} (hf : Monotone f) (hg : Monotone g)
    {A : Matrix ι κ ℕ} (hA : A.HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j}) :
    ∃ w : Equiv.Perm (Fin n), (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
      (∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b) ∧ levelMatrix f g w = A := by
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).1 hA
  -- `p` lists the pairs `(i, j)`, each `A i j` times, in lexicographic order.
  obtain ⟨p, ⟨hp, hcard⟩, -⟩ := existsUnique_monotone_card_fiber (ι := Fin n) (κ := ι ×ₗ κ)
    (m := fun q => A (ofLex q).1 (ofLex q).2) <| by
      rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
      simp only [ofLex_toLex, hrow]
      exact (card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ (f x))).symm
  set c : Fin n → κ := fun x => (ofLex (p x)).2
  have hcA : levelMatrix (fun x => (ofLex (p x)).1) c 1 = A := by
    ext i j
    rw [levelMatrix_apply]
    refine (congrArg card (filter_congr fun x _ => ?_)).trans (hcard (toLex (i, j)))
    rw [Equiv.Perm.one_apply, ← ofLex_inj, ofLex_toLex, Prod.ext_iff]
  -- The first coordinates of `p` are `f`, since both are monotone with the same level sizes.
  obtain rfl : (fun x => (ofLex (p x)).1) = f :=
    Monotone.eq_of_card_filter_eq (Prod.Lex.monotone_fst_ofLex.comp hp) hf fun i => by
      rw [← hrow i, ← hcA, sum_levelMatrix_right]
  -- The second coordinates, sorted by their standardization, are `g` for the same reason.
  set w := Tuple.standardize c
  have hword : c = g ∘ w := by
    have h : c ∘ ⇑w⁻¹ = g :=
      (Tuple.monotone_comp_standardize_inv c).eq_of_card_filter_eq hg fun j => by
        rw [← hcol j, ← hcA, sum_levelMatrix_left]
        exact (card_equiv w (by simp [w])).symm
    rw [← h]
    ext x
    simp
  refine ⟨w, fun a b hab heq => ?_, ?_, ?_⟩
  · refine (Tuple.standardize_lt_standardize_iff c a b).2 (Prod.Lex.toLex_lt_toLex.2 ?_)
    have hc : c a ≤ c b := ((Prod.Lex.le_iff.1 (hp hab.le)).resolve_left heq.not_lt).2
    exact hc.lt_or_eq.imp_right fun h => ⟨h, hab⟩
  · exact (Tuple.standardize_comp_eq_self_iff hg).1 (by rw [← hword])
  · rw [← hcA, hword]
    ext i j
    rw [levelMatrix_apply, levelMatrix_apply]
    exact congrArg card (filter_congr fun x _ => by rw [Equiv.Perm.one_apply, Function.comp_apply])

variable [Fintype X] [Fintype ι] [PartialOrder ι] [DecidableEq ι] [Fintype κ] [PartialOrder κ]
  [DecidableEq κ] {f : X → ι} {g : X → κ}

/-- Every matrix of natural numbers whose row sums are the sizes of the level sets of a monotone `f`
and whose column sums are the sizes of the level sets of a monotone `g` is the matrix of a
permutation that is increasing on the level sets of `f` and whose inverse is increasing on the level
sets of `g`. -/
private theorem exists_levelMatrix_eq (hf : Monotone f) (hg : Monotone g) {A : Matrix ι κ ℕ}
    (hA : A.HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j}) :
    ∃ w : Equiv.Perm X, (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
      (∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b) ∧ levelMatrix f g w = A := by
  -- Enumerate `X` increasingly, and relabel by linear extensions of the orders of `ι` and `κ`.
  let e : Fin (Fintype.card X) ≃o X := Fintype.orderIsoFinOfCardEq X rfl
  let a : ι ≃ LinearExtension ι := linearExtensionEquiv
  let b : κ ≃ LinearExtension κ := linearExtensionEquiv
  have ha : Monotone a := by
    simpa only [a, coe_linearExtensionEquiv] using toLinearExtension.monotone
  have hb : Monotone b := by
    simpa only [b, coe_linearExtensionEquiv] using toLinearExtension.monotone
  let := Fintype.ofEquiv ι a
  let := Fintype.ofEquiv κ b
  obtain ⟨w, hw, hwi, hwA⟩ := exists_levelMatrix_eq_of_fin (f := a ∘ f ∘ e) (g := b ∘ g ∘ e)
    (A := A.submatrix a.symm b.symm) (ha.comp (hf.comp e.monotone)) (hb.comp (hg.comp e.monotone))
    (by
      -- The level sets have the same sizes after relabelling.
      convert (Matrix.hasMarginals_submatrix_equiv a.symm b.symm).2 hA using 1 <;>
        exact funext fun _ => card_equiv e.toEquiv fun x => by simp [Equiv.eq_symm_apply])
  obtain ⟨hw', hwi'⟩ := (permCongr_lt_and_inv_lt_iff e).2
    ⟨fun _ _ hlt heq => hw hlt (congrArg a heq), fun _ _ hlt heq => hwi hlt (congrArg b heq)⟩
  refine ⟨e.toEquiv.permCongr w, hw', hwi', ?_⟩
  rw [levelMatrix_permCongr]
  ext i j
  simpa [levelMatrix_apply] using congrFun₂ hwA (a i) (b j)

/-- **Permutations increasing on blocks are matrices of natural numbers.** For monotone labellings
`f` and `g` of a finite linear order `X`, sending `w` to its matrix `TauCeti.levelMatrix f g w` is a
bijection from the permutations that are increasing on the level sets of `f`, with inverse
increasing on the level sets of `g`, onto the matrices of natural numbers whose row sums are the
sizes of the level sets of `f` and whose column sums are the sizes of the level sets of `g`. The
inverse standardizes the word of second coordinates of a monotone listing of the pairs of labels,
after an injective monotone map of the column labels into a linear order
(`TauCeti.coe_levelMatrixEquiv_symm_apply`). -/
noncomputable def levelMatrixEquiv (hf : Monotone f) (hg : Monotone g) :
    {w : Equiv.Perm X // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b} ≃
      {A : Matrix ι κ ℕ // A.HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j}} :=
  Equiv.ofBijective
    (fun w => ⟨levelMatrix f g w, hasMarginals_levelMatrix f g w⟩)
    ⟨fun w w' h => Subtype.ext <| eq_of_levelMatrix_eq hf hg w.property.1 w.property.2
        w'.property.1 w'.property.2 (congrArg Subtype.val h),
      fun A =>
        let ⟨w, hw, hwi, hA⟩ := exists_levelMatrix_eq hf hg A.property
        ⟨⟨w, hw, hwi⟩, Subtype.ext hA⟩⟩

@[simp]
theorem coe_levelMatrixEquiv_apply (hf : Monotone f) (hg : Monotone g)
    (w : {w : Equiv.Perm X // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b}) :
    (levelMatrixEquiv hf hg w : Matrix ι κ ℕ) = levelMatrix f g w :=
  (rfl)

/-- The permutation corresponding to a matrix `A` has matrix `A`. -/
@[simp]
theorem levelMatrix_levelMatrixEquiv_symm (hf : Monotone f) (hg : Monotone g)
    (A : {A : Matrix ι κ ℕ // A.HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j}}) :
    levelMatrix f g ((levelMatrixEquiv hf hg).symm A) = A := by
  rw [← coe_levelMatrixEquiv_apply hf hg, Equiv.apply_symm_apply]

/-- **The permutation with a given matrix is the standardization of a word.** Let `p` be a monotone
word, for the lexicographic order, in which each pair `(i, j)` occurs `A i j` times. There is
exactly one: if `w` is the permutation with matrix `A`, it is the word of the pairs
`(f x, g (w x))`. Identify `X` with `Fin n` by its increasing enumeration `e`, and let `b` be an
injective monotone map of the column labels into a linear order. The permutation with matrix `A` is
the standardization of the word of the images under `b` of the second coordinates of `p`. When the
column labels are linearly ordered, `b` can be the identity; in general, it can be
`toLinearExtension`. -/
theorem coe_levelMatrixEquiv_symm_apply (hf : Monotone f) (hg : Monotone g) {n : ℕ}
    (e : Fin n ≃o X) {L : Type*} [LinearOrder L] {b : κ → L} (hb : Monotone b)
    (hbi : Function.Injective b)
    (A : {A : Matrix ι κ ℕ // A.HasMarginals (fun i => #{x | f x = i}) fun j => #{x | g x = j}})
    {p : X → ι ×ₗ κ} (hp : Monotone p)
    (hcard : ∀ i j, #{x | p x = toLex (i, j)} = (A : Matrix ι κ ℕ) i j) :
    ((levelMatrixEquiv hf hg).symm A : Equiv.Perm X) =
      e.toEquiv.permCongr (Tuple.standardize fun k => b (ofLex (p (e k))).2) := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := (levelMatrixEquiv hf hg).surjective A
  obtain rfl := eq_toLex_mk_of_card_eq_levelMatrix hf hg hw.1 hp hcard
  obtain ⟨v, rfl⟩ := e.toEquiv.permCongr.surjective w
  have hword : (fun k => b (ofLex (toLex (f (e k), g (e.toEquiv.permCongr v (e k))))).2) =
      (b ∘ g ∘ e) ∘ v := by
    ext k
    simp
  rw [Equiv.symm_apply_apply, hword, (Tuple.standardize_comp_eq_self_iff
    (hb.comp (hg.comp e.monotone))).2 fun _ _ hlt heq =>
      ((permCongr_lt_and_inv_lt_iff e).1 hw).2 hlt (hbi heq)]

/-- **The number of permutations increasing on blocks**: for monotone labellings `f` and `g` of a
finite linear order `X`, the permutations that are increasing on the level sets of `f`, with inverse
increasing on the level sets of `g`, are as many as the matrices of natural numbers whose `i`-th row
sums to the size of the level set `f = i` and whose `j`-th column sums to the size of the level set
`g = j`. -/
theorem natCard_perm_and_inv_strictMonoOn_levels_eq_card (hf : Monotone f) (hg : Monotone g) :
    Nat.card {w : Equiv.Perm X // (∀ ⦃a b⦄, a < b → f a = f b → w a < w b) ∧
        ∀ ⦃a b⦄, a < b → g a = g b → w⁻¹ a < w⁻¹ b} =
      #(marginMatrices (fun i => #{x | f x = i}) fun j => #{x | g x = j}) := by
  rw [Nat.card_congr (levelMatrixEquiv hf hg), card_marginMatrices]

end Equiv

end TauCeti
