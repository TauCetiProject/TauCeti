/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Order.Fin.Tuple
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import TauCeti.Order.Fin.Tuple

/-!
# `Finsupp.cons`, `Finsupp.snoc` and their lexicographic comparison

`Finsupp.cons x s : Fin (n + 1) →₀ M` puts `x` in front of `s`, and `s.mapDomain Fin.succ` is
`Finsupp.cons 0 s`. Adding or componentwise comparing two `Finsupp.cons` vectors operates on heads
and tails separately. The lexicographic order compares the entries at `0` first, so two of them are
compared by their heads, and then by their tails.

Dually, `Finsupp.snoc s x : Fin (n + 1) →₀ M` appends `x` after `s`, and `Finsupp.init t` forgets
the last entry of `t`; these are the `Finsupp` versions of `Fin.snoc` and `Fin.init`. Adding or
componentwise comparing two such vectors operates on initial parts and last entries separately. Two
such vectors are compared lexicographically by their initial parts first, and then by their last
entries.

Finally, `Finsupp.ext_iff_of_fin_three` says that a finitely supported function on `Fin 3` is
determined by its values at any three distinct points, in whatever order they are listed, and
`Finsupp.uliftFinTwoAddEquiv` identifies `ULift (Fin 2) →₀ M` with `M × M` as an additive
equivalence.
-/

public section

namespace Finsupp

variable {n : ℕ} {M : Type*}

theorem cons_add_cons [AddZeroClass M] (x y : M) (s t : Fin n →₀ M) :
    cons x s + cons y t = cons (x + y) (s + t) := by
  ext i
  cases i using Fin.cases <;> simp

/-- Pushing forward along `Fin.succ` prepends `0` at coordinate `0`. Not tagged `@[simp]` because
rewriting `mapDomain Fin.succ` to `cons 0` shadows `Finsupp.degree_mapDomain`,
`Finsupp.sum_mapDomain_index_addMonoidHom`, and `MvPolynomial.coeff_rename_mapDomain`, and is
non-confluent with `Finsupp.mapDomain_single`. -/
theorem mapDomain_finSucc [AddCommMonoid M] (s : Fin n →₀ M) :
    s.mapDomain Fin.succ = cons 0 s := by
  ext k
  cases k using Fin.cases with
  | zero => exact (mapDomain_of_notMem_range s 0 (by simp)).trans (cons_zero 0 s).symm
  | succ i => rw [cons_succ, mapDomain_apply_of_injective (Fin.succ_injective n)]

/-- Componentwise comparison of `Finsupp.cons` compares heads and tails separately. -/
@[simp]
theorem cons_le_cons_iff [Zero M] [LE M] {x y : M} {s t : Fin n →₀ M} :
    cons x s ≤ cons y t ↔ x ≤ y ∧ s ≤ t := by
  simp [Finsupp.le_def, Fin.forall_fin_succ]

/-- If `α : Fin (n + 1) →₀ M` vanishes at `0`, prepending `0` to `α.tail` recovers `α`. -/
theorem cons_zero_tail [Zero M] {α : Fin (n + 1) →₀ M} (h : α 0 = 0) :
    cons 0 α.tail = α := by
  rw [← h, cons_tail]

/-- Strict lexicographic comparison of `Finsupp.cons` compares the heads first and compares
the tails when the heads are equal. -/
theorem toLex_cons_lt_toLex_cons_iff [Zero M] [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (cons x s) < toLex (cons y t) ↔ x < y ∨ x = y ∧ toLex s < toLex t := by
  simp only [Lex.lt_iff, ofLex_toLex]
  exact Fin.pi_lex_lt_cons_cons (α := fun _ ↦ M) (s := fun {_} ↦ (· < ·))

section Snoc

variable [Zero M]

/-- `Finsupp.snoc s y : Fin (n + 1) →₀ M` appends `y` after `s`. See `Fin.snoc`. -/
noncomputable def snoc (s : Fin n →₀ M) (y : M) : Fin (n + 1) →₀ M :=
  equivFunOnFinite.symm (Fin.snoc (s : Fin n → M) y)

/-- `Finsupp.init t : Fin n →₀ M` forgets the last entry of `t`. See `Fin.init`. -/
noncomputable def init (t : Fin (n + 1) →₀ M) : Fin n →₀ M :=
  equivFunOnFinite.symm (Fin.init t)

@[simp]
theorem coe_snoc (s : Fin n →₀ M) (y : M) : ⇑(snoc s y) = Fin.snoc (s : Fin n → M) y :=
  (rfl)

@[simp]
theorem coe_init (t : Fin (n + 1) →₀ M) : ⇑(init t) = Fin.init t :=
  (rfl)

theorem snoc_castSucc (s : Fin n →₀ M) (y : M) (i : Fin n) : snoc s y i.castSucc = s i := by
  simp

theorem snoc_last (s : Fin n →₀ M) (y : M) : snoc s y (Fin.last n) = y := by
  simp

theorem init_apply (t : Fin (n + 1) →₀ M) (i : Fin n) : init t i = t i.castSucc :=
  (rfl)

@[simp]
theorem init_snoc (s : Fin n →₀ M) (y : M) : init (snoc s y) = s := by
  ext i
  simp

@[simp]
theorem snoc_init_self (t : Fin (n + 1) →₀ M) : snoc (init t) (t (Fin.last n)) = t := by
  ext i
  simp

@[simp]
theorem snoc_zero_zero : snoc (0 : Fin n →₀ M) 0 = 0 := by
  ext i
  cases i using Fin.lastCases <;> simp

theorem snoc_injective2 : Function.Injective2 (snoc (n := n) (M := M)) := fun _ _ _ _ h ↦
  (Fin.snoc_injective2 (α := fun _ ↦ M)
    (by simpa only [coe_snoc] using congrArg DFunLike.coe h)).imp_left (DFunLike.coe_injective ·)

@[simp]
theorem snoc_inj {s s' : Fin n →₀ M} {y y' : M} : snoc s y = snoc s' y' ↔ s = s' ∧ y = y' :=
  snoc_injective2.eq_iff

theorem eq_snoc_iff {t : Fin (n + 1) →₀ M} {s : Fin n →₀ M} {y : M} :
    t = snoc s y ↔ init t = s ∧ t (Fin.last n) = y := by
  conv_lhs => rw [← snoc_init_self t]
  exact snoc_inj

/-- Componentwise comparison of `Finsupp.snoc` compares initial parts and last entries
separately. -/
@[simp]
theorem snoc_le_snoc_iff [LE M] {s t : Fin n →₀ M} {x y : M} :
    snoc s x ≤ snoc t y ↔ s ≤ t ∧ x ≤ y := by
  simp [Finsupp.le_def, Fin.forall_fin_succ']

/-- Strict lexicographic comparison of `Finsupp.snoc` compares the initial parts first and
compares the last entries when the initial parts are equal. -/
theorem toLex_snoc_lt_toLex_snoc_iff [LT M] {x y : M} {s t : Fin n →₀ M} :
    toLex (snoc s x) < toLex (snoc t y) ↔ toLex s < toLex t ∨ s = t ∧ x < y := by
  simp only [Lex.lt_iff, ofLex_toLex, coe_snoc, ← DFunLike.coe_injective.eq_iff]
  exact Fin.pi_lex_lt_snoc_snoc (α := fun _ ↦ M) (s := fun {_} ↦ (· < ·))

end Snoc

theorem snoc_add_snoc [AddZeroClass M] (s t : Fin n →₀ M) (x y : M) :
    snoc s x + snoc t y = snoc (s + t) (x + y) := by
  ext i
  cases i using Fin.lastCases <;> simp

/-- A finitely supported function on `Fin 3` is determined by its values at three distinct
points `a, b, c`. -/
theorem ext_iff_of_fin_three [Zero M] {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {d d' : Fin 3 →₀ M} : d = d' ↔ d a = d' a ∧ d b = d' b ∧ d c = d' c := by
  refine ⟨by rintro rfl; simp, fun ⟨h₁, h₂, h₃⟩ => Finsupp.ext fun x => ?_⟩
  rcases (by omega : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl <;> assumption

/-- Additive equivalence between finitely supported functions `ULift (Fin 2) →₀ M` and pairs
`M × M`, sending `f` to `(f ⟨0⟩, f ⟨1⟩)`. -/
noncomputable def uliftFinTwoAddEquiv (M : Type*) [AddZeroClass M] :
    (ULift (Fin 2) →₀ M) ≃+ M × M where
  toEquiv := (Finsupp.equivCongrLeft Equiv.ulift).trans (finTwoArrowEquiv' M)
  map_add' f g := by simp

/-- Forward evaluation of `uliftFinTwoAddEquiv`: sends `f` to its entries at lifted indices `⟨0⟩`
and `⟨1⟩`. -/
@[simp]
theorem uliftFinTwoAddEquiv_apply [AddZeroClass M] (f : ULift (Fin 2) →₀ M) :
    uliftFinTwoAddEquiv M f = (f ⟨0⟩, f ⟨1⟩) :=
  (rfl)

/-- The inverse of `uliftFinTwoAddEquiv` recovers the first entry of the pair at lifted index
`⟨0⟩`. -/
@[simp]
theorem uliftFinTwoAddEquiv_symm_apply_zero [AddZeroClass M] (p : M × M) :
    (uliftFinTwoAddEquiv M).symm p ⟨0⟩ = p.1 :=
  (rfl)

/-- The inverse of `uliftFinTwoAddEquiv` recovers the second entry of the pair at lifted index
`⟨1⟩`. -/
@[simp]
theorem uliftFinTwoAddEquiv_symm_apply_one [AddZeroClass M] (p : M × M) :
    (uliftFinTwoAddEquiv M).symm p ⟨1⟩ = p.2 :=
  (rfl)

end Finsupp
