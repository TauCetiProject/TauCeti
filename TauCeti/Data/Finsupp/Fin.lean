/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Tuple
import TauCeti.Data.Fin.Basic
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
determined by its values at any three distinct points, in whatever order they are listed.

`Finsupp.blockExponent` joins a pair of exponent vectors on `Fin N` and `Fin M` into one on
`Fin (N + M)`, as an additive equivalence. `Finsupp.equivMapDomain_symm_trans_sumComm_sumElim` moves
such a joined vector to `Fin M ⊕ Fin N`, where the last block comes first.

A finitely supported function on `ℕ` lives on an initial segment: when its support lies in
`Finset.range n`, it is the extension by zero along `Fin.valEmbedding` of a function on `Fin n`
(`Finsupp.exists_embDomain_finValEmbedding_eq_of_support_subset_range`), and some `n` always works
(`Finsupp.exists_embDomain_finValEmbedding_eq`).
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

/-- A finitely supported function on `ℕ` supported in `{0, …, n - 1}` is the extension by zero of
a finitely supported function on `Fin n`. -/
theorem exists_embDomain_finValEmbedding_eq_of_support_subset_range [Zero M] {s : ℕ →₀ M}
    (hs : s.support ⊆ Finset.range n) : ∃ t : Fin n →₀ M, t.embDomain Fin.valEmbedding = s :=
  ⟨_, embDomain_comapDomain fun i hi => ⟨⟨i, Finset.mem_range.mp (hs hi)⟩, rfl⟩⟩

/-- Every finitely supported function on `ℕ` is the extension by zero of a finitely supported
function on some initial segment `Fin n`. -/
theorem exists_embDomain_finValEmbedding_eq [Zero M] (s : ℕ →₀ M) :
    ∃ n, ∃ t : Fin n →₀ M, t.embDomain Fin.valEmbedding = s :=
  let ⟨n, hn⟩ := Finset.exists_nat_subset_range s.support
  ⟨n, exists_embDomain_finValEmbedding_eq_of_support_subset_range hn⟩

/-- A natural-valued finitely supported function on `Fin 2` with both values less than `2` is
zero, one of the two unit vectors, or their sum. -/
theorem mem_zero_single_single_add_single_of_fin_two_lt_two {c : Fin 2 →₀ ℕ}
    (h0 : c 0 < 2) (h1 : c 1 < 2) :
    c ∈ ({0, Finsupp.single 1 1, Finsupp.single 0 1, Finsupp.single 0 1 + Finsupp.single 1 1} :
      Set (Fin 2 →₀ ℕ)) := by
  have h0' : c 0 = 0 ∨ c 0 = 1 := by omega
  have h1' : c 1 = 0 ∨ c 1 = 1 := by omega
  rcases h0' with h0 | h0 <;> rcases h1' with h1 | h1 <;>
    simp_all [Set.mem_insert_iff, Set.mem_singleton_iff, Finsupp.ext_iff, Fin.forall_fin_two]

section BlockExponent

variable {N M : ℕ}

/-- Two vectors `a` and `b` joined along `finSumFinEquiv`, and then moved along the equivalence
`Fin (N + M) ≃ Fin M ⊕ Fin N` that puts the last block first, give `b` and `a` side by side. -/
theorem equivMapDomain_symm_trans_sumComm_sumElim {R : Type*} [Zero R] (a : Fin N →₀ R)
    (b : Fin M →₀ R) :
    ((a.sumElim b).equivMapDomain finSumFinEquiv).equivMapDomain
        (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin N) (Fin M))) = b.sumElim a := by
  ext (j | i) <;> simp [equivMapDomain_apply]

/-- The exponent of the monomial `Xᵃ Yᵇ` in the variables `X₁, …, X_N, Y₁, …, Y_M`, as an additive
equivalence in the pair `(a, b)`. -/
noncomputable def blockExponent : (Fin N →₀ ℕ) × (Fin M →₀ ℕ) ≃+ (Fin (N + M) →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm.trans (Finsupp.domCongr finSumFinEquiv)

/-- The joined exponent is the pair of exponents on `Fin N ⊕ Fin M`, moved along
`finSumFinEquiv`. -/
theorem blockExponent_apply (p : (Fin N →₀ ℕ) × (Fin M →₀ ℕ)) :
    blockExponent p = (p.1.sumElim p.2).equivMapDomain finSumFinEquiv := (rfl)

/-- The joined exponent at a variable of the first block. -/
@[simp]
theorem blockExponent_castAdd (p : (Fin N →₀ ℕ) × (Fin M →₀ ℕ)) (i : Fin N) :
    blockExponent p (Fin.castAdd M i) = p.1 i := by
  simp [blockExponent]

/-- The joined exponent at a variable of the last block. -/
@[simp]
theorem blockExponent_natAdd (p : (Fin N →₀ ℕ) × (Fin M →₀ ℕ)) (j : Fin M) :
    blockExponent p (Fin.natAdd N j) = p.2 j := by
  simp [blockExponent]

/-- The first part of an exponent in `N + M` variables. -/
@[simp]
theorem fst_blockExponent_symm (ν : Fin (N + M) →₀ ℕ) (i : Fin N) :
    (blockExponent.symm ν).1 i = ν (Fin.castAdd M i) := by
  rw [← blockExponent_castAdd, AddEquiv.apply_symm_apply]

/-- The second part of an exponent in `N + M` variables. -/
@[simp]
theorem snd_blockExponent_symm (ν : Fin (N + M) →₀ ℕ) (j : Fin M) :
    (blockExponent.symm ν).2 j = ν (Fin.natAdd N j) := by
  rw [← blockExponent_natAdd, AddEquiv.apply_symm_apply]

/-- The exponent of a monomial in the first block of variables. -/
theorem blockExponent_zero_right (a : Fin N →₀ ℕ) :
    blockExponent (a, (0 : Fin M →₀ ℕ)) = a.embDomain (Fin.castAddEmb M) := by
  ext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · rw [blockExponent_castAdd, ← Fin.castAddEmb_apply, Finsupp.embDomain_apply_self]
  · rw [blockExponent_natAdd, Finsupp.embDomain_of_notMem_range]
    · rfl
    · exact fun ⟨i, h⟩ ↦ Fin.castAdd_ne_natAdd i j h

/-- The exponent of a monomial in the last block of variables. -/
theorem blockExponent_zero_left (b : Fin M →₀ ℕ) :
    blockExponent ((0 : Fin N →₀ ℕ), b) = b.embDomain (Fin.natAddEmb N) := by
  ext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · rw [blockExponent_castAdd, Finsupp.embDomain_of_notMem_range]
    · rfl
    · exact fun ⟨j, h⟩ ↦ Fin.natAdd_ne_castAdd i j h
  · rw [blockExponent_natAdd, ← Fin.natAddEmb_apply, Finsupp.embDomain_apply_self]

end BlockExponent

end Finsupp
