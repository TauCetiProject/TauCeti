/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite sums and finite types

`Unit ⊕ Unit` and `Fin 2`, or `Unit ⊕ Unit ⊕ Unit` and `Fin 3`, are the two ways a small index
type arises: one variable per named slot, or one variable per numeral. Translating between them
is pure bookkeeping, needed wherever an object indexed by named slots must be presented against
an API indexed by `Fin n`.

More generally, an embedding of a type `α` into a finite type `β` identifies `β` with the sum of
`α` and a finite complementary type `Fin l`. This packages the standard splitting of a finite
type along the range of an embedding. Likewise, a dependent sum of blocks `Fin (m i)` over a
finite index type is equivalent to `Fin n` as soon as the block sizes add up to `n`.

Two copies of a type `ι` are the pairs `(i, 0)` and `(i, 1)` of `ι × Fin 2`. For `ι = Fin n`,
listing these pairs consecutively through `finProdFinEquiv` interleaves the two copies of `Fin n`
into `Fin (n + n)`: the first copy goes to the even positions and the second to the odd ones.

The equivalences `unitSumUnitEquivFinTwo` and `unitSumUnitSumUnitEquivFinThree` are Mathlib's own
compositions — `finOneEquiv` on each summand, then `finSumFinEquiv` — given a name and their
evaluation lemmas, so that call sites reindexing a two- or three-variable object can rewrite rather
than unfold them. Likewise `finSumUnitEquiv` applies `finOneEquiv` to the right summand only, then
`finSumFinEquiv`, so that an object on `n` indices and one extra index can be reindexed to
`Fin (n + 1)`.

## Main declarations

* `TauCeti.unitSumUnitEquivFinTwo`: the equivalence `Unit ⊕ Unit ≃ Fin 2`, sending the left
  summand to `0` and the right to `1`.
* `TauCeti.unitSumUnitSumUnitEquivFinThree`: the equivalence `Unit ⊕ Unit ⊕ Unit ≃ Fin 3`,
  sending the outer left summand to `0` and the two inner ones to `1` and `2`.
* `TauCeti.finSumUnitEquiv`: the equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)` keeping the first `n`
  indices and sending the extra one to the last, with its evaluation lemmas in both directions.
* `TauCeti.sumEquivProdFinTwo`: the equivalence `ι ⊕ ι ≃ ι × Fin 2`, sending `Sum.inl i` to
  `(i, 0)` and `Sum.inr i` to `(i, 1)`.
* `TauCeti.finSumFinEquivTwoMul`: the equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending the left
  summand to the first `n` indices and the right summand to the last `n`, with its evaluation
  lemmas in both directions.
* `TauCeti.finOneSumEquivFinSucc`: the equivalence `Fin 1 ⊕ Fin n ≃ Fin (n + 1)` sending the left
  summand to `0` and `Sum.inr i` to `i.succ`, with its evaluation lemmas in both directions.
* `Function.Embedding.exists_equiv_sum_fin`: an embedding into a finite type extends to an
  equivalence from the sum with a finite complement.
* `TauCeti.nonempty_sigmaFinEquiv`: blocks `Fin (m i)` whose sizes add up to `n` together form a
  type equivalent to `Fin n`.
* `TauCeti.interleaveIndex`: the embedding `Fin a ⊕ Fin b ↪ Fin (2 * max a b)` placing the left
  summand in the even positions and the right summand in the odd positions.
* `TauCeti.finSumFinInterleaveEquiv`: for `a = b = k` this embedding is the interleaving
  `Fin k ⊕ Fin k ≃ Fin (2 * k)`, `inl t ↦ 2 * t`, `inr t ↦ 2 * t + 1`, with its rotation formulas
  `TauCeti.finRotate_finSumFinInterleaveEquiv_inl` and
  `TauCeti.finRotate_finSumFinInterleaveEquiv_inr`: one step of `finRotate (2 * k)` moves from
  `2 * t` to `2 * t + 1`, and from `2 * t + 1` to the even position of `finRotate k t`.
* `TauCeti.finSumFinSumFinComm`: the four-block equivalence
  `Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d))` exchanging the middle two blocks, with its
  coordinate-injection evaluation lemmas and inverse `finSumFinSumFinComm_symm`. On each half it
  is read through `finSumFinEquiv` by `finSumFinEquiv_symm_finSumFinSumFinComm_castAdd` and
  `finSumFinEquiv_symm_finSumFinSumFinComm_natAdd`.
* `TauCeti.finSumFinEquiv_comp_inl`, `TauCeti.finSumFinEquiv_comp_inr` and their inverses
  `TauCeti.finSumFinEquiv_symm_comp_castAdd`, `TauCeti.finSumFinEquiv_symm_comp_natAdd`:
  `finSumFinEquiv` restricted to a summand, as an equality of functions, for rewriting the
  composites left by `Matrix.submatrix_submatrix`.

## Implementation notes

The constructions are implementation details: `Mathlib.Data.Fintype.BigOperators` and
`Mathlib.Data.Fintype.EquivFin` are imported privately rather than re-exported, as is
`TauCeti.Logic.Equiv.Fin.Rotate`, which supplies the value formula for `finRotate`. Only the
finite sum, finiteness, equivalence, rotation and embedding interfaces needed by the declaration
types are public; `Mathlib.Logic.Equiv.Fin.Basic`, which provides `finSumFinEquiv`, is
re-exported through `Mathlib.Logic.Equiv.Fin.Rotate`.
-/

public section

namespace Function.Embedding

/-- An embedding `s : α ↪ β` into a finite type extends to an equivalence from `α` together with
a finite complement to `β`. -/
theorem exists_equiv_sum_fin {α β : Type*} [Finite β] (s : α ↪ β) :
    ∃ (l : ℕ) (e : α ⊕ Fin l ≃ β), ∀ a, e (Sum.inl a) = s a := by
  classical
  obtain ⟨l, ⟨f⟩⟩ := Finite.exists_equiv_fin {b : β // b ∉ Set.range s}
  exact ⟨l, (Equiv.sumCongr (Equiv.ofInjective s s.injective) f.symm).trans
    (Equiv.sumCompl (· ∈ Set.range s)), fun a ↦ by simp⟩

end Function.Embedding

namespace TauCeti

/-- For nonpositive `n`, the finite summand is empty, leaving only the unit index. -/
theorem subsingleton_unit_sum_fin_toNat_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    Subsingleton (Unit ⊕ Fin n.toNat) := by
  simp [subsingleton_iff, Sum.forall, Fin.forall_iff]
  omega

/-- The equivalence `Unit ⊕ Unit ≃ Fin 2`, sending the left summand to `0` and the right to `1`.

An `Equiv` rather than a bare `Function.Embedding`: injectivity is what turns a coefficient under
a reindexing into an equality rather than a sum over a fibre, but surjectivity is what lets a
statement about *every* `Fin 2` index be pulled back, and both directions are wanted downstream. -/
def unitSumUnitEquivFinTwo : (Unit ⊕ Unit) ≃ Fin 2 :=
  (Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv

@[simp]
theorem unitSumUnitEquivFinTwo_inl : unitSumUnitEquivFinTwo (Sum.inl ()) = 0 := by decide

@[simp]
theorem unitSumUnitEquivFinTwo_inr : unitSumUnitEquivFinTwo (Sum.inr ()) = 1 := by decide

@[simp]
theorem unitSumUnitEquivFinTwo_symm_zero :
    unitSumUnitEquivFinTwo.symm 0 = Sum.inl () := by decide

@[simp]
theorem unitSumUnitEquivFinTwo_symm_one :
    unitSumUnitEquivFinTwo.symm 1 = Sum.inr () := by decide

/-- The equivalence `Unit ⊕ Unit ≃ Fin 2` iterated on the right, `Unit ⊕ Unit ⊕ Unit ≃ Fin 3`,
sending the outer left summand to `0` and the two inner summands to `1` and `2`.

The nesting is the one a three-variable identity meets: an outer variable together with a pair of
inner ones, matching the shape in which an associativity law names its three slots. -/
def unitSumUnitSumUnitEquivFinThree : (Unit ⊕ Unit ⊕ Unit) ≃ Fin 3 :=
  (Equiv.sumCongr finOneEquiv.symm unitSumUnitEquivFinTwo).trans finSumFinEquiv

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inl ()) = 0 := by decide

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inl :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inl ())) = 1 := by decide

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_inr_inr :
    unitSumUnitSumUnitEquivFinThree (Sum.inr (Sum.inr ())) = 2 := by decide

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_zero :
    unitSumUnitSumUnitEquivFinThree.symm 0 = Sum.inl () := by decide

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_one :
    unitSumUnitSumUnitEquivFinThree.symm 1 = Sum.inr (Sum.inl ()) := by decide

@[simp]
theorem unitSumUnitSumUnitEquivFinThree_symm_two :
    unitSumUnitSumUnitEquivFinThree.symm 2 = Sum.inr (Sum.inr ()) := by decide

/-- The equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)` keeping the first `n` indices and sending the
extra index to the last one: `finOneEquiv` on the right summand, then `finSumFinEquiv`. -/
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv.symm).trans finSumFinEquiv

/-- `finSumUnitEquiv n` keeps the first `n` indices. -/
@[simp]
theorem finSumUnitEquiv_inl (n : ℕ) (i : Fin n) : finSumUnitEquiv n (.inl i) = i.castSucc :=
  (rfl)

/-- `finSumUnitEquiv n` sends the extra index to the last one. -/
@[simp]
theorem finSumUnitEquiv_inr (n : ℕ) (u : Unit) : finSumUnitEquiv n (.inr u) = Fin.last n :=
  Fin.ext (by simp [finSumUnitEquiv])

/-- `finSumUnitEquiv n` reads the first `n` indices back. -/
@[simp]
theorem finSumUnitEquiv_symm_castSucc (n : ℕ) (i : Fin n) :
    (finSumUnitEquiv n).symm i.castSucc = .inl i :=
  (finSumUnitEquiv n).symm_apply_eq.2 rfl

/-- `finSumUnitEquiv n` reads the last index back as the extra one. -/
@[simp]
theorem finSumUnitEquiv_symm_last (n : ℕ) : (finSumUnitEquiv n).symm (Fin.last n) = .inr () :=
  (finSumUnitEquiv n).symm_apply_eq.2 (finSumUnitEquiv_inr n ()).symm

/-- The equivalence `ι ⊕ ι ≃ ι × Fin 2` identifying the left and right copies of `i` with the
pairs `(i, 0)` and `(i, 1)`. -/
def sumEquivProdFinTwo (ι : Type*) : ι ⊕ ι ≃ ι × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp

variable {ι : Type*}

@[simp]
theorem sumEquivProdFinTwo_inl (i : ι) : sumEquivProdFinTwo ι (.inl i) = (i, 0) := by
  simp [sumEquivProdFinTwo]

@[simp]
theorem sumEquivProdFinTwo_inr (i : ι) : sumEquivProdFinTwo ι (.inr i) = (i, 1) := by
  simp [sumEquivProdFinTwo]

@[simp]
theorem sumEquivProdFinTwo_symm_zero (i : ι) : (sumEquivProdFinTwo ι).symm (i, 0) = .inl i := by
  simp [sumEquivProdFinTwo]

@[simp]
theorem sumEquivProdFinTwo_symm_one (i : ι) : (sumEquivProdFinTwo ι).symm (i, 1) = .inr i := by
  simp [sumEquivProdFinTwo]

/-- A sigma type of finite sets whose cardinalities add up to `n` is equivalent to `Fin n`. -/
theorem nonempty_sigmaFinEquiv {ι : Type*} [Fintype ι] {m : ι → ℕ} {n : ℕ}
    (hn : ∑ i, m i = n) : Nonempty ((Σ i, Fin (m i)) ≃ Fin n) :=
  ⟨Fintype.equivFinOfCardEq (by simpa using hn)⟩

/-- The disjoint even/odd positions for two finite coordinate blocks. -/
def interleaveIndex (a b : ℕ) : Fin a ⊕ Fin b ↪ Fin (2 * max a b) where
  toFun := Sum.elim
    (fun i ↦ ⟨2 * i.val, by have := i.isLt; have := Nat.le_max_left a b; omega⟩)
    (fun i ↦ ⟨2 * i.val + 1, by have := i.isLt; have := Nat.le_max_right a b; omega⟩)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

@[simp] theorem interleaveIndex_inl_val (a b : ℕ) (i : Fin a) :
    (interleaveIndex a b (.inl i)).val = 2 * i.val := (rfl)

@[simp] theorem interleaveIndex_inr_val (a b : ℕ) (i : Fin b) :
    (interleaveIndex a b (.inr i)).val = 2 * i.val + 1 := (rfl)

/-- The interleaving of two copies of `Fin k` into `Fin (2 * k)`: `inl t ↦ 2 * t` and
`inr t ↦ 2 * t + 1`. It is the embedding `TauCeti.interleaveIndex k k`, which is onto. -/
def finSumFinInterleaveEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun t := Fin.cast (by rw [max_self]) (interleaveIndex k k t)
  invFun s := if s.val % 2 = 0 then .inl ⟨s / 2, by omega⟩ else .inr ⟨s / 2, by omega⟩
  left_inv := by
    rintro (t | t)
    · simp
    · simp [Fin.ext_iff]
      omega
  right_inv s := by
    by_cases h : s.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

@[simp]
theorem val_finSumFinInterleaveEquiv_inl {k : ℕ} (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inl t) : ℕ) = 2 * t :=
  (rfl)

@[simp]
theorem val_finSumFinInterleaveEquiv_inr {k : ℕ} (t : Fin k) :
    (finSumFinInterleaveEquiv k (.inr t) : ℕ) = 2 * t + 1 :=
  (rfl)

/-- The left summand occupies the even positions of the interleaving. -/
theorem finSumFinInterleaveEquiv_inl_eq {k : ℕ} (t : Fin k) :
    finSumFinInterleaveEquiv k (.inl t) = ⟨2 * t, by omega⟩ :=
  (rfl)

/-- The right summand occupies the odd positions of the interleaving. -/
theorem finSumFinInterleaveEquiv_inr_eq {k : ℕ} (t : Fin k) :
    finSumFinInterleaveEquiv k (.inr t) = ⟨2 * t + 1, by omega⟩ :=
  (rfl)

/-- The step after the even position `2 * t` is the odd position `2 * t + 1`. -/
theorem finRotate_finSumFinInterleaveEquiv_inl {k : ℕ} (t : Fin k) :
    finRotate (2 * k) (finSumFinInterleaveEquiv k (.inl t)) =
      finSumFinInterleaveEquiv k (.inr t) := by
  rw [Fin.ext_iff, Fin.coe_finRotate_eq_ite]
  simp only [val_finSumFinInterleaveEquiv_inl, val_finSumFinInterleaveEquiv_inr]
  split_ifs <;> omega

/-- The step after the odd position `2 * t + 1` is the even position of the cyclically next index
`t + 1`. -/
theorem finRotate_finSumFinInterleaveEquiv_inr {k : ℕ} (t : Fin k) :
    finRotate (2 * k) (finSumFinInterleaveEquiv k (.inr t)) =
      finSumFinInterleaveEquiv k (.inl (finRotate k t)) := by
  rw [Fin.ext_iff, Fin.coe_finRotate_eq_ite, val_finSumFinInterleaveEquiv_inl,
    Fin.coe_finRotate_eq_ite]
  simp only [val_finSumFinInterleaveEquiv_inr]
  split_ifs <;> omega

/-- The four-block equivalence `Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d))` exchanging the
middle two blocks of sizes `b` and `c`. -/
def finSumFinSumFinComm (a b c d : ℕ) :
    Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans <|
    (Equiv.sumSumSumComm (Fin a) (Fin b) (Fin c) (Fin d)).trans <|
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- Evaluating `finSumFinSumFinComm a b c d` on the first block (`Fin a`). -/
@[simp]
theorem finSumFinSumFinComm_castAdd_castAdd (a b c d : ℕ) (i : Fin a) :
    finSumFinSumFinComm a b c d (Fin.castAdd (c + d) (Fin.castAdd b i)) =
      Fin.castAdd (b + d) (Fin.castAdd c i) := by
  simp [finSumFinSumFinComm]

/-- Evaluating `finSumFinSumFinComm a b c d` on the second block (`Fin b`). -/
@[simp]
theorem finSumFinSumFinComm_castAdd_natAdd (a b c d : ℕ) (j : Fin b) :
    finSumFinSumFinComm a b c d (Fin.castAdd (c + d) (Fin.natAdd a j)) =
      Fin.natAdd (a + c) (Fin.castAdd d j) := by
  simp [finSumFinSumFinComm]

/-- Evaluating `finSumFinSumFinComm a b c d` on the third block (`Fin c`). -/
@[simp]
theorem finSumFinSumFinComm_natAdd_castAdd (a b c d : ℕ) (k : Fin c) :
    finSumFinSumFinComm a b c d (Fin.natAdd (a + b) (Fin.castAdd d k)) =
      Fin.castAdd (b + d) (Fin.natAdd a k) := by
  simp [finSumFinSumFinComm]

/-- Evaluating `finSumFinSumFinComm a b c d` on the fourth block (`Fin d`). -/
@[simp]
theorem finSumFinSumFinComm_natAdd_natAdd (a b c d : ℕ) (l : Fin d) :
    finSumFinSumFinComm a b c d (Fin.natAdd (a + b) (Fin.natAdd c l)) =
      Fin.natAdd (a + c) (Fin.natAdd b l) := by
  simp [finSumFinSumFinComm]

/-- The inverse of `finSumFinSumFinComm a b c d` is `finSumFinSumFinComm a c b d`. -/
@[simp]
theorem finSumFinSumFinComm_symm (a b c d : ℕ) :
    (finSumFinSumFinComm a b c d).symm = finSumFinSumFinComm a c b d := by
  refine Equiv.ext fun i ↦ (finSumFinSumFinComm a b c d).symm_apply_eq.mpr ?_
  refine Fin.addCases (Fin.addCases ?_ ?_) (Fin.addCases ?_ ?_) i <;> simp

/-- `finSumFinSumFinComm a b c d` on the first half `Fin (a + b)`: an index of the block `Fin a`
(resp. `Fin b`) goes to the first block of the first (resp. second) half. -/
theorem finSumFinEquiv_symm_finSumFinSumFinComm_castAdd (a b c d : ℕ) (i : Fin (a + b)) :
    finSumFinEquiv.symm (finSumFinSumFinComm a b c d (Fin.castAdd (c + d) i)) =
      Sum.map (Fin.castAdd c) (Fin.castAdd d) (finSumFinEquiv.symm i) := by
  induction i using Fin.addCases <;> simp

/-- `finSumFinSumFinComm a b c d` on the second half `Fin (c + d)`: an index of the block `Fin c`
(resp. `Fin d`) goes to the second block of the first (resp. second) half. -/
theorem finSumFinEquiv_symm_finSumFinSumFinComm_natAdd (a b c d : ℕ) (i : Fin (c + d)) :
    finSumFinEquiv.symm (finSumFinSumFinComm a b c d (Fin.natAdd (a + b) i)) =
      Sum.map (Fin.natAdd a) (Fin.natAdd b) (finSumFinEquiv.symm i) := by
  induction i using Fin.addCases <;> simp

/-- `finSumFinEquiv` on the left summand is `Fin.castAdd`. -/
theorem finSumFinEquiv_comp_inl (m n : ℕ) :
    ⇑(finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) ∘ Sum.inl = Fin.castAdd n :=
  funext finSumFinEquiv_apply_left

/-- `finSumFinEquiv` on the right summand is `Fin.natAdd`. -/
theorem finSumFinEquiv_comp_inr (m n : ℕ) :
    ⇑(finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) ∘ Sum.inr = Fin.natAdd m :=
  funext finSumFinEquiv_apply_right

/-- The inverse of `finSumFinEquiv` sends the first `m` indices to the left summand. -/
theorem finSumFinEquiv_symm_comp_castAdd (m n : ℕ) :
    ⇑(finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm ∘ Fin.castAdd n = Sum.inl :=
  funext finSumFinEquiv_symm_apply_castAdd

/-- The inverse of `finSumFinEquiv` sends the last `n` indices to the right summand. -/
theorem finSumFinEquiv_symm_comp_natAdd (m n : ℕ) :
    ⇑(finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm ∘ Fin.natAdd m = Sum.inr :=
  funext finSumFinEquiv_symm_apply_natAdd

/-- The equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`: `finSumFinEquiv` followed by the cast
`Fin (n + n) ≃ Fin (2 * n)`. The left summand goes to the first `n` indices and the right summand
to the last `n`. -/
def finSumFinEquivTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

/-- `TauCeti.finSumFinEquivTwoMul` is `finSumFinEquiv` followed by the cast to `Fin (2 * n)`. -/
theorem finSumFinEquivTwoMul_eq (n : ℕ) :
    finSumFinEquivTwoMul n = finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm) :=
  (rfl)

/-- The left summand of `Fin n ⊕ Fin n` goes to the first `n` indices of `Fin (2 * n)`. -/
@[simp]
theorem finSumFinEquivTwoMul_inl {n : ℕ} (i : Fin n) :
    finSumFinEquivTwoMul n (.inl i) = ⟨i, by omega⟩ :=
  (rfl)

/-- The right summand of `Fin n ⊕ Fin n` goes to the last `n` indices of `Fin (2 * n)`. -/
@[simp]
theorem finSumFinEquivTwoMul_inr {n : ℕ} (i : Fin n) :
    finSumFinEquivTwoMul n (.inr i) = ⟨n + i, by omega⟩ :=
  (rfl)

/-- The first `n` indices of `Fin (2 * n)` come from the left summand. -/
@[simp]
theorem finSumFinEquivTwoMul_symm_apply_of_lt {n : ℕ} (i : Fin (2 * n)) (h : (i : ℕ) < n) :
    (finSumFinEquivTwoMul n).symm i = .inl ⟨i, h⟩ := by
  rw [Equiv.symm_apply_eq, finSumFinEquivTwoMul_inl]

/-- The last `n` indices of `Fin (2 * n)` come from the right summand. -/
@[simp]
theorem finSumFinEquivTwoMul_symm_apply_of_le {n : ℕ} (i : Fin (2 * n)) (h : n ≤ (i : ℕ)) :
    (finSumFinEquivTwoMul n).symm i = .inr ⟨i - n, by omega⟩ := by
  rw [Equiv.symm_apply_eq, finSumFinEquivTwoMul_inr, Fin.ext_iff]
  exact (Nat.add_sub_cancel' h).symm

/-- The listing of `Fin 1 ⊕ Fin n` as `Fin (n + 1)` with the element of `Fin 1` first. -/
def finOneSumEquivFinSucc (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

/-- `TauCeti.finOneSumEquivFinSucc` is `finSumFinEquiv` followed by the cast to `Fin (n + 1)`. -/
theorem finOneSumEquivFinSucc_eq (n : ℕ) :
    finOneSumEquivFinSucc n = finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)) :=
  (rfl)

@[simp]
theorem finOneSumEquivFinSucc_inl {n : ℕ} (i : Fin 1) :
    finOneSumEquivFinSucc n (.inl i) = 0 := by
  ext
  simp [finOneSumEquivFinSucc]

@[simp]
theorem finOneSumEquivFinSucc_inr {n : ℕ} (i : Fin n) :
    finOneSumEquivFinSucc n (.inr i) = i.succ := by
  ext
  simp [finOneSumEquivFinSucc]

@[simp]
theorem finOneSumEquivFinSucc_symm_zero {n : ℕ} :
    (finOneSumEquivFinSucc n).symm 0 = .inl 0 := by
  rw [Equiv.symm_apply_eq, finOneSumEquivFinSucc_inl]

@[simp]
theorem finOneSumEquivFinSucc_symm_succ {n : ℕ} (i : Fin n) :
    (finOneSumEquivFinSucc n).symm i.succ = .inr i := by
  rw [Equiv.symm_apply_eq, finOneSumEquivFinSucc_inr]

/-- An upper-block and a lower-block index have distinct images under `finSumFinEquiv`. -/
theorem _root_.Fin.finSumFinEquiv_inl_ne_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    finSumFinEquiv (Sum.inl i) ≠ finSumFinEquiv (Sum.inr j) :=
  finSumFinEquiv.injective.ne Sum.inl_ne_inr

/-- A lower-block and an upper-block index have distinct images under `finSumFinEquiv`. -/
theorem _root_.Fin.finSumFinEquiv_inr_ne_inl {m n : ℕ} (i : Fin n) (j : Fin m) :
    finSumFinEquiv (Sum.inr i) ≠ finSumFinEquiv (Sum.inl j) :=
  finSumFinEquiv.injective.ne Sum.inr_ne_inl

/-- Exchanging two blocks twice returns each index to its original position. -/
@[simp] theorem finAddFlip_finAddFlip {m n : ℕ} (i : Fin (m + n)) :
    finAddFlip (finAddFlip i) = i := by
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]

/-- Exchanging two equal blocks has no fixed index. -/
@[simp] theorem finAddFlip_ne_self {m : ℕ} (i : Fin (m + m)) : finAddFlip i ≠ i := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl j =>
    rw [finSumFinEquiv_apply_left, finAddFlip_apply_castAdd]
    exact Fin.finSumFinEquiv_inr_ne_inl j j
  | inr j =>
    rw [finSumFinEquiv_apply_right, finAddFlip_apply_natAdd]
    exact Fin.finSumFinEquiv_inl_ne_inr j j

end TauCeti

namespace Fin

/-- Split a signed finite sum into the two terms at adjacent indices and the sum over their
complement, with a zero inserted at the deleted position. The first adjacent term has positive
sign and the second has negative sign. -/
theorem sum_zsmul_neg_one_pow_add_split_adjacent {M : Type*} [AddCommGroup M] {n : ℕ}
    (p : Fin (n + 2)) (f : Fin (n + 3) → M) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (p.val + i.val) • f i) =
      f p.castSucc - f p.succ +
        ∑ j : Fin (n + 2), if p = j then 0 else
          (-1 : ℤ) ^ (p.val + (p.succ.succAbove j).val) • f (p.succ.succAbove j) := by
  let d (i : Fin (n + 3)) : M := (-1 : ℤ) ^ (p.val + i.val) • f i
  have h₀ : (-1 : ℤ) ^ (p.val + p.val) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have h₁ : (-1 : ℤ) ^ (p.val + (p.val + 1)) = -1 := by
    rw [← Nat.add_assoc, pow_succ, h₀, one_mul]
  have hsum :
      (∑ j : Fin (n + 2), if p = j then 0 else d (p.succ.succAbove j)) =
        ∑ q : Fin (n + 1), d (p.succ.succAbove (p.succAbove q)) := by
    rw [Fin.sum_univ_succAbove _ p]
    refine Eq.trans ?_ (zero_add _)
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun q _ ↦ ite_eq_right (Fin.succAbove_ne p q).symm
  -- Isolate the two adjacent multiplication faces, then reinsert a zero in their complement.
  change (∑ i, d i) = f p.castSucc - f p.succ +
    ∑ j : Fin (n + 2), if p = j then 0 else d (p.succ.succAbove j)
  rw [hsum, Fin.sum_univ_succAbove d p.succ,
    Fin.sum_univ_succAbove (fun j ↦ d (p.succ.succAbove j)) p,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := p))]
  dsimp only [d]
  simp only [Fin.val_succ, Fin.val_castSucc, h₀, h₁, one_zsmul, neg_one_zsmul]
  abel

end Fin
