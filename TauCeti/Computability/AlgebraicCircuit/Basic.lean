/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Arithmetic circuits

An arithmetic circuit computes multivariate polynomials over a commutative semiring `R` from
variables and constants by additions and multiplications. Here a circuit with `s` gates has, at
each position `k < s`, a `Gate V R k`: an input reading a variable `X v` or a constant `C a`, or
the sum or product of the values at two positions below `k` (possibly the same one). Its size is
its number of gates, inputs included; there is no subtraction and no division (over a ring the
constant `-1` supplies subtraction).

`Computes f s` says that some circuit with exactly `s` gates has `f` among its values, and
`ComputesAll f s` that one circuit with `s` gates has every member of a family `f` among its
values. These are the size measures of algebraic complexity theory: Valiant's classes and the
structure theorems on homogenization and partial derivatives are stated in terms of them.

## Main declarations

* `TauCeti.Gate`, `TauCeti.Circuit`, `TauCeti.Circuit.val`: gates, circuits and the polynomial
  at each position of a circuit.
* `TauCeti.Computes`, `TauCeti.ComputesAll`: computability of a polynomial, or of a family of
  polynomials, with a given number of gates.
* `TauCeti.IsProjEntry`: a polynomial that is a variable or a constant.
* `TauCeti.IsSLPStep`: an entry of a sequence of polynomials that is a variable, a constant, or
  the sum or product of two earlier entries.
* `TauCeti.Circuit.exists_val_eq_iff`: a sequence of polynomials is the sequence of values of a
  circuit exactly when each entry is such a step of a straight-line program.
* `TauCeti.Circuit.exists_val_extend`: extending a circuit by further steps of a straight-line
  program.
* `TauCeti.Circuit.snoc`: appending one gate to a circuit, keeping its gates and values.
* `TauCeti.Circuit.exists_val_append`: concatenating two circuits.
* `TauCeti.Computes.mono`, `TauCeti.Computes.gate₂`, `TauCeti.Computes.add`,
  `TauCeti.Computes.mul`, `TauCeti.Computes.aeval`: padding, a binary gate applied to two
  computed polynomials, sums and products, and substitution of variables and constants for the
  variables.
* `TauCeti.Computes.neg`, `TauCeti.Computes.sub`: over a commutative ring, negations and
  differences, by way of the constant `-1`.
* `Finset.computes_sum`, `Finset.computes_prod`: gate counts for finite sums and
  products of computed polynomials.
* `TauCeti.exists_computes`, `TauCeti.exists_computesAll`: every polynomial, and every finite
  family of polynomials, is computed by some circuit.
* `TauCeti.Computes.totalDegree_le`: a polynomial computed with `s` gates has total degree at
  most `2 ^ (s - 1)`.

## References

* P. Bürgisser, *Completeness classes in algebraic complexity theory*, arXiv:2406.06217v1
  (2024), Def. 2.1, p. 4, and Ex. 2.1, p. 5; there the size counts only the addition and
  multiplication gates, while here the inputs count too.
* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*, version 9.0.3.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe u v w

/-- The gate at position `k` of a circuit: an input reading a variable or a constant, or an
addition or multiplication whose two arguments are positions `i, j < k` (`i = j` allowed). -/
inductive Gate (V : Type u) (R : Type v) (k : ℕ) : Type (max u v) where
  /-- The input reading the variable `v`. -/
  | var : V → Gate V R k
  /-- The input reading the constant `a`. -/
  | const : R → Gate V R k
  /-- The sum of the values at two earlier positions. -/
  | add : Fin k → Fin k → Gate V R k
  /-- The product of the values at two earlier positions. -/
  | mul : Fin k → Fin k → Gate V R k

/-- A circuit with `s` gates, inputs included: one gate at each position `k < s`. -/
abbrev Circuit (V : Type u) (R : Type v) (s : ℕ) : Type (max u v) := (k : Fin s) → Gate V R k

variable {V : Type u} {W : Type w} {R : Type v} [CommSemiring R]

/-- A projection entry: a polynomial that is a variable or a constant. -/
def IsProjEntry (p : MvPolynomial V R) : Prop :=
  (∃ v, p = X v) ∨ ∃ a, p = C a

/-- A step of a straight-line program: the entry `l k` of a sequence of polynomials is a
variable, a constant, or the sum or product of two entries before `k`. -/
def IsSLPStep (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v, X v = l k) ∨ (∃ a, C a = l k) ∨ (∃ i < k, ∃ j < k, l i + l j = l k) ∨
    ∃ i < k, ∃ j < k, l i * l j = l k

section IsSLPStep

variable {l l' : ℕ → MvPolynomial V R} {k : ℕ}

theorem isSLPStep_iff : IsSLPStep l k ↔ (∃ v, X v = l k) ∨ (∃ a, C a = l k) ∨
    (∃ i < k, ∃ j < k, l i + l j = l k) ∨ ∃ i < k, ∃ j < k, l i * l j = l k :=
  Iff.rfl

/-- A step of a straight-line program stays one when the entries up to `k` are moved, in order,
to other positions of another sequence. -/
theorem IsSLPStep.reindex (h : IsSLPStep l k) {e : ℕ → ℕ} (he : StrictMono e)
    (hl : ∀ i ≤ k, l' (e i) = l i) : IsSLPStep l' (e k) := by
  rw [IsSLPStep, hl k le_rfl]
  rcases h with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨e i, he hi, e j, he hj, by rw [hl i hi.le, hl j hj.le, h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e i, he hi, e j, he hj, by rw [hl i hi.le, hl j hj.le, h]⟩))

/-- Substituting a projection entry for every variable keeps a step of a straight-line
program. -/
theorem IsSLPStep.aeval (h : IsSLPStep l k) {σ : V → MvPolynomial W R}
    (hσ : ∀ v, IsProjEntry (σ v)) : IsSLPStep (fun i ↦ aeval σ (l i)) k := by
  rcases h with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · rcases hσ v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨w, by simp [← h, hw]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [← h, ha]⟩)
  · exact Or.inr (Or.inl ⟨a, by simp [← h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [← h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [← h]⟩))

end IsSLPStep

namespace Gate

variable {k : ℕ}

/-- The value of a gate at position `k`, given the values `l` at the positions below `k`. -/
def eval : Gate V R k → (Fin k → MvPolynomial V R) → MvPolynomial V R
  | var v, _ => X v
  | const a, _ => C a
  | add i j, l => l i + l j
  | mul i j, l => l i * l j

@[simp]
theorem eval_var (v : V) (l : Fin k → MvPolynomial V R) : (var v : Gate V R k).eval l = X v :=
  (rfl)

@[simp]
theorem eval_const (a : R) (l : Fin k → MvPolynomial V R) :
    (const a : Gate V R k).eval l = C a :=
  (rfl)

@[simp]
theorem eval_add (i j : Fin k) (l : Fin k → MvPolynomial V R) :
    (add i j : Gate V R k).eval l = l i + l j :=
  (rfl)

@[simp]
theorem eval_mul (i j : Fin k) (l : Fin k → MvPolynomial V R) :
    (mul i j : Gate V R k).eval l = l i * l j :=
  (rfl)

/-- The entry `l k` of a sequence is the value of some gate at position `k` on the entries
below `k` exactly when it is a step of a straight-line program. -/
theorem exists_eval_eq_iff {l : ℕ → MvPolynomial V R} :
    (∃ g : Gate V R k, g.eval (fun i ↦ l i) = l k) ↔ IsSLPStep l k := by
  constructor
  · rintro ⟨g | g | ⟨i, j⟩ | ⟨i, j⟩, h⟩
    exacts [Or.inl ⟨g, h⟩, Or.inr (Or.inl ⟨g, h⟩),
      Or.inr (Or.inr (Or.inl ⟨i, i.isLt, j, j.isLt, h⟩)),
      Or.inr (Or.inr (Or.inr ⟨i, i.isLt, j, j.isLt, h⟩))]
  · rintro (⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩)
    exacts [⟨var v, h⟩, ⟨const a, h⟩, ⟨add ⟨i, hi⟩ ⟨j, hj⟩, h⟩, ⟨mul ⟨i, hi⟩ ⟨j, hj⟩, h⟩]

end Gate

namespace Circuit

variable {s t : ℕ}

/-- The polynomial at position `k` of the circuit `c`: the value of the gate `c k` at the values
of `c` at the positions below `k`. -/
def val (c : Circuit V R s) (k : Fin s) : MvPolynomial V R :=
  (c k).eval fun i ↦ c.val (Fin.castLT i (i.isLt.trans k.isLt))
termination_by k.val
decreasing_by exact i.isLt

/-- The defining equation of `Circuit.val`. -/
theorem val_apply (c : Circuit V R s) (k : Fin s) :
    c.val k = (c k).eval fun i ↦ c.val (Fin.castLT i (i.isLt.trans k.isLt)) := by
  rw [val]

/-- The values of a circuit, extended by `0` to all of `ℕ`. -/
private def seq (c : Circuit V R s) (k : ℕ) : MvPolynomial V R :=
  if h : k < s then c.val ⟨k, h⟩ else 0

private theorem seq_lt (c : Circuit V R s) (k : Fin s) : c.seq k = c.val k := by
  simp [seq]

private theorem seq_of_le (c : Circuit V R s) {k : ℕ} (hk : s ≤ k) : c.seq k = 0 := by
  simp [seq, hk.not_gt]

/-- **Straight-line programs.** A sequence `l` of polynomials agrees below `s` with the values
of a circuit with `s` gates exactly when each of its entries below `s` is a variable, a constant,
or the sum or product of two earlier entries. -/
theorem exists_val_eq_iff {l : ℕ → MvPolynomial V R} :
    (∃ c : Circuit V R s, ∀ k, c.val k = l k) ↔ ∀ k < s, IsSLPStep l k := by
  constructor
  · rintro ⟨c, hc⟩ k hk
    refine Gate.exists_eval_eq_iff.mp ⟨c ⟨k, hk⟩, ?_⟩
    have h := (val_apply c ⟨k, hk⟩).symm
    simp only [hc, Fin.val_castLT] at h
    exact h
  · intro h
    choose c hc using fun k : Fin s ↦ Gate.exists_eval_eq_iff.mpr (h k k.isLt)
    refine ⟨c, fun k ↦ ?_⟩
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      rw [val_apply, ← hc]
      congr 1
      funext i
      exact ih _ i.isLt

/-- The values of a circuit satisfy the description of `exists_val_eq_iff`. -/
private theorem seq_spec (c : Circuit V R s) : ∀ k < s, IsSLPStep c.seq k :=
  exists_val_eq_iff.mp ⟨c, fun k ↦ (seq_lt c k).symm⟩

/-- Extending a circuit: a sequence `l` that agrees below `s` with the values of a circuit with
`s` gates, and whose entries from `s` to `t` are steps of a straight-line program, agrees below
`t` with the values of a circuit with `t` gates. -/
theorem exists_val_extend (c : Circuit V R s) {l : ℕ → MvPolynomial V R}
    (hl : ∀ k : Fin s, l k = c.val k) (hstep : ∀ k, s ≤ k → k < t → IsSLPStep l k) :
    ∃ c' : Circuit V R t, ∀ k, c'.val k = l k :=
  exists_val_eq_iff.mpr fun k hk ↦ by
    rcases lt_or_ge k s with hks | hks
    · exact (seq_spec c k hks).reindex strictMono_id fun i hi ↦
        (hl ⟨i, hi.trans_lt hks⟩).trans (seq_lt c ⟨i, hi.trans_lt hks⟩).symm
    · exact hstep k hks hk

/-- Padding: a circuit with `s` gates extends to one with `t ≥ s` gates with the same values at
the positions below `s`. -/
theorem exists_val_castLE (c : Circuit V R s) (h : s ≤ t) :
    ∃ c' : Circuit V R t, ∀ k, c'.val (Fin.castLE h k) = c.val k := by
  -- The new gates are the constant `0`.
  obtain ⟨c', hc'⟩ := c.exists_val_extend (t := t) (fun k ↦ seq_lt c k) fun k hk _ ↦
    Or.inr (Or.inl ⟨0, by simp [seq_of_le c hk]⟩)
  exact ⟨c', fun k ↦ by simp [hc', seq_lt]⟩

/-- Substituting a variable or a constant for every variable keeps the number of gates. -/
theorem exists_val_eq_aeval (c : Circuit V R s) {σ : V → MvPolynomial W R}
    (hσ : ∀ v, IsProjEntry (σ v)) :
    ∃ c' : Circuit W R s, ∀ k, c'.val k = aeval σ (c.val k) := by
  obtain ⟨c', hc'⟩ := exists_val_eq_iff (s := s) (l := fun k ↦ aeval σ (c.seq k)).mpr
    fun k hk ↦ (seq_spec c k hk).aeval hσ
  exact ⟨c', fun k ↦ by simp [hc', seq_lt]⟩

/-- Concatenation: circuits with `s` and `t` gates combine into one with `s + t` gates whose
values are those of the first circuit followed by those of the second. -/
theorem exists_val_append (c₁ : Circuit V R s) (c₂ : Circuit V R t) :
    ∃ c : Circuit V R (s + t), (∀ k, c.val (Fin.castAdd t k) = c₁.val k) ∧
      ∀ k, c.val (Fin.natAdd s k) = c₂.val k := by
  set l : ℕ → MvPolynomial V R := fun k ↦ if k < s then c₁.seq k else c₂.seq (k - s) with hl
  have hl₁ (k : Fin s) : l k = c₁.val k := by simp [hl, seq_lt]
  have hl₂ : ∀ k, l (s + k) = c₂.seq k := fun k ↦ by simp [hl]
  obtain ⟨c, hc⟩ := c₁.exists_val_extend (t := s + t) hl₁ fun k hks hk ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hks
    exact (seq_spec c₂ k (by omega)).reindex (e := (s + ·)) (fun _ _ h ↦ Nat.add_lt_add_left h s)
      fun i _ ↦ hl₂ i
  refine ⟨c, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hc, Fin.val_castAdd, hl₁]
  · rw [hc, Fin.val_natAdd, hl₂, seq_lt]

/-- The circuit with `s + 1` gates obtained by appending the gate `g` to a circuit with `s`
gates: its gate at `Fin.castSucc k` is `c k`, and its last gate is `g`. -/
def snoc (c : Circuit V R s) (g : Gate V R s) : Circuit V R (s + 1) :=
  Fin.snoc (α := fun k ↦ Gate V R k) c g

omit [CommSemiring R] in
@[simp]
theorem snoc_castSucc (c : Circuit V R s) (g : Gate V R s) (k : Fin s) :
    c.snoc g k.castSucc = c k :=
  Fin.snoc_castSucc (α := fun k ↦ Gate V R k) ..

omit [CommSemiring R] in
@[simp]
theorem snoc_last (c : Circuit V R s) (g : Gate V R s) : c.snoc g (Fin.last s) = g :=
  Fin.snoc_last (α := fun k ↦ Gate V R k) ..

/-- Appending a gate keeps the values at the earlier positions. -/
@[simp]
theorem val_snoc_castSucc (c : Circuit V R s) (g : Gate V R s) (k : Fin s) :
    (c.snoc g).val k.castSucc = c.val k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [val_apply, val_apply c k, snoc_castSucc]
    exact congrArg (c k).eval (funext fun i ↦ ih (Fin.castLT i (i.isLt.trans k.isLt)) i.isLt)

/-- The value at the appended position is the value of the appended gate on the values of the
circuit. -/
@[simp]
theorem val_snoc_last (c : Circuit V R s) (g : Gate V R s) :
    (c.snoc g).val (Fin.last s) = g.eval c.val := by
  rw [val_apply, snoc_last]
  exact congrArg g.eval (funext fun i ↦ c.val_snoc_castSucc g i)

/-- Appending a gate keeps every value of the circuit among the values. -/
theorem range_val_subset_range_val_snoc (c : Circuit V R s) (g : Gate V R s) :
    Set.range c.val ⊆ Set.range (c.snoc g).val := by
  rintro _ ⟨k, rfl⟩
  exact ⟨k.castSucc, c.val_snoc_castSucc g k⟩

/-- The value at position `k` of a circuit has total degree at most `2 ^ k`. -/
theorem totalDegree_val_le (c : Circuit V R s) (k : Fin s) :
    (c.val k).totalDegree ≤ 2 ^ (k : ℕ) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have ih' (i : Fin k) :
        (c.val (Fin.castLT i (i.isLt.trans k.isLt))).totalDegree ≤ 2 ^ ((k : ℕ) - 1) :=
      (ih _ i.isLt).trans (Nat.pow_le_pow_right two_pos (Nat.le_sub_one_of_lt i.isLt))
    rw [val_apply]
    rcases c k with v | a | ⟨i, j⟩ | ⟨i, j⟩
    · rw [Gate.eval_var]
      exact (totalDegree_X_le v).trans (Nat.one_le_two_pow)
    · simp only [Gate.eval_const, totalDegree_C, zero_le]
    · rw [Gate.eval_add]
      exact (totalDegree_add _ _).trans <| max_le ((ih' i).trans (Nat.pow_le_pow_right two_pos
        (Nat.sub_le _ _))) ((ih' j).trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
    · rw [Gate.eval_mul]
      refine (totalDegree_mul _ _).trans ((add_le_add (ih' i) (ih' j)).trans_eq ?_)
      have : 0 < (k : ℕ) := i.pos
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel this]

end Circuit

/-- `Computes f s`: some circuit with exactly `s` gates has `f` as the value at one of its
positions. -/
def Computes (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ c : Circuit V R s, ∃ k, c.val k = f

/-- `ComputesAll f s`: a single circuit with `s` gates has every `f i` among its values. -/
def ComputesAll {ι : Type*} (f : ι → MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ c : Circuit V R s, ∀ i, ∃ k, c.val k = f i

section IsProjEntry

theorem isProjEntry_iff {p : MvPolynomial V R} :
    IsProjEntry p ↔ (∃ v, p = X v) ∨ ∃ a, p = C a :=
  Iff.rfl

@[simp]
theorem isProjEntry_X (v : V) : IsProjEntry (X v : MvPolynomial V R) :=
  Or.inl ⟨v, rfl⟩

@[simp]
theorem isProjEntry_C (a : R) : IsProjEntry (C a : MvPolynomial V R) :=
  Or.inr ⟨a, rfl⟩

/-- A projection entry has total degree at most one. -/
theorem IsProjEntry.totalDegree_le {p : MvPolynomial V R} (hp : IsProjEntry p) :
    p.totalDegree ≤ 1 := by
  rcases hp with ⟨v, rfl⟩ | ⟨a, rfl⟩
  · exact totalDegree_X_le v
  · simp

/-- Renaming the variables keeps a projection entry. -/
theorem IsProjEntry.rename {p : MvPolynomial V R} (hp : IsProjEntry p) (e : V → W) :
    IsProjEntry (rename e p) := by
  rcases hp with ⟨v, rfl⟩ | ⟨a, rfl⟩ <;> simp

end IsProjEntry

section Computes

variable {f g : MvPolynomial V R} {s t : ℕ}

theorem computes_iff : Computes f s ↔ ∃ c : Circuit V R s, ∃ k, c.val k = f :=
  Iff.rfl

theorem computesAll_iff {ι : Type*} {f : ι → MvPolynomial V R} :
    ComputesAll f s ↔ ∃ c : Circuit V R s, ∀ i, ∃ k, c.val k = f i :=
  Iff.rfl

/-- A polynomial is computed with `s` gates exactly when it is an entry below `s` of a sequence
each of whose entries below `s` is a variable, a constant, or the sum or product of two earlier
entries. -/
theorem computes_iff_exists_seq : Computes f s ↔ ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, IsSLPStep l k) ∧ ∃ k < s, l k = f := by
  constructor
  · rintro ⟨c, k, rfl⟩
    exact ⟨Circuit.seq c, Circuit.seq_spec c, k, k.isLt, Circuit.seq_lt c k⟩
  · rintro ⟨l, hl, k, hk, rfl⟩
    obtain ⟨c, hc⟩ := Circuit.exists_val_eq_iff.mpr hl
    exact ⟨c, ⟨k, hk⟩, hc _⟩

/-- No polynomial is computed with `0` gates. -/
@[simp]
theorem not_computes_zero : ¬ Computes f 0 := by
  rintro ⟨_, k, _⟩
  exact k.elim0

/-- The polynomials computed with one gate are the variables and the constants. -/
theorem computes_one_iff : Computes f 1 ↔ IsProjEntry f := by
  constructor
  · rintro ⟨c, k, rfl⟩
    rw [Fin.fin_one_eq_zero k, Circuit.val_apply]
    rcases c 0 with v | a | ⟨i, _⟩ | ⟨i, _⟩
    · rw [Gate.eval_var]
      exact isProjEntry_X v
    · rw [Gate.eval_const]
      exact isProjEntry_C a
    all_goals exact i.elim0
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨fun _ ↦ .var v, 0, by rw [Circuit.val_apply, Gate.eval_var]⟩
    · exact ⟨fun _ ↦ .const a, 0, by rw [Circuit.val_apply, Gate.eval_const]⟩

theorem computes_X (v : V) : Computes (X v : MvPolynomial V R) 1 :=
  computes_one_iff.mpr (isProjEntry_X v)

theorem computes_C (a : R) : Computes (C a : MvPolynomial V R) 1 :=
  computes_one_iff.mpr (isProjEntry_C a)

/-- A circuit computing a family computes each of its members. -/
theorem ComputesAll.computes {ι : Type*} {f : ι → MvPolynomial V R} (hf : ComputesAll f s)
    (i : ι) : Computes (f i) s :=
  let ⟨c, hc⟩ := hf
  let ⟨k, hk⟩ := hc i
  ⟨c, k, hk⟩

/-- `Computes` is monotone in the number of gates. -/
theorem Computes.mono (hf : Computes f s) (h : s ≤ t) : Computes f t := by
  obtain ⟨c, k, rfl⟩ := hf
  obtain ⟨c', hc'⟩ := c.exists_val_castLE h
  exact ⟨c', _, hc' k⟩

/-- `ComputesAll` is monotone in the number of gates. -/
theorem ComputesAll.mono {ι : Type*} {f : ι → MvPolynomial V R} (hf : ComputesAll f s)
    (h : s ≤ t) : ComputesAll f t := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := c.exists_val_castLE h
  refine ⟨c', fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hc i
  exact ⟨_, (hc' k).trans hk⟩

/-- `ComputesAll` of a family with no members holds for every number of gates, `0` included. -/
theorem computesAll_of_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → MvPolynomial V R) (s : ℕ) :
    ComputesAll f s :=
  ⟨fun _ ↦ .const 0, isEmptyElim⟩

/-- A family of variables and constants can be computed with one input gate per index. -/
theorem computesAll_of_isProjEntry {ι : Type*} [Fintype ι] {f : ι → MvPolynomial V R}
    (hf : ∀ i, IsProjEntry (f i)) : ComputesAll f (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  have h (k : Fin (Fintype.card ι)) :
      ∃ g : Gate V R k, ∀ l, g.eval l = f (e.symm k) := by
    rcases isProjEntry_iff.mp (hf (e.symm k)) with ⟨v, hv⟩ | ⟨a, ha⟩
    · exact ⟨.var v, fun l ↦ (Gate.eval_var v l).trans hv.symm⟩
    · exact ⟨.const a, fun l ↦ (Gate.eval_const a l).trans ha.symm⟩
  choose c hc using h
  refine computesAll_iff.mpr ⟨c, fun i ↦ ⟨e i, ?_⟩⟩
  rw [Circuit.val_apply, hc, e.symm_apply_apply]

/-- A constant nonempty family is computed exactly when its value is. -/
theorem computesAll_const_iff {ι : Type*} [Nonempty ι] :
    ComputesAll (fun _ : ι ↦ f) s ↔ Computes f s := by
  constructor
  · exact fun hf ↦ hf.computes (Classical.arbitrary ι)
  · rintro ⟨c, k, hk⟩
    exact ⟨c, fun _ ↦ ⟨k, hk⟩⟩

/-- If `f` is computed with `s` gates and `g` with `t` gates, and the binary gate `op i j`
evaluates to `F (l i) (l j)`, then `F f g` is computed with `s + t + 1` gates: concatenate the
two circuits and append `op`. -/
theorem Computes.gate₂ (hf : Computes f s) (hg : Computes g t)
    (op : Fin (s + t) → Fin (s + t) → Gate V R (s + t))
    (F : MvPolynomial V R → MvPolynomial V R → MvPolynomial V R)
    (hop : ∀ i j l, (op i j).eval l = F (l i) (l j)) : Computes (F f g) (s + t + 1) := by
  obtain ⟨c₁, k₁, rfl⟩ := hf
  obtain ⟨c₂, k₂, rfl⟩ := hg
  obtain ⟨c, hc₁, hc₂⟩ := c₁.exists_val_append c₂
  exact ⟨c.snoc (op (Fin.castAdd t k₁) (Fin.natAdd s k₂)), Fin.last _,
    by rw [Circuit.val_snoc_last, hop, hc₁, hc₂]⟩

/-- If `f` is computed with `s` gates and `g` with `t` gates, then `f + g` is computed with
`s + t + 1` gates. -/
theorem Computes.add (hf : Computes f s) (hg : Computes g t) :
    Computes (f + g) (s + t + 1) :=
  hf.gate₂ hg .add (· + ·) Gate.eval_add

/-- If `f` is computed with `s` gates and `g` with `t` gates, then `f * g` is computed with
`s + t + 1` gates. -/
theorem Computes.mul (hf : Computes f s) (hg : Computes g t) :
    Computes (f * g) (s + t + 1) :=
  hf.gate₂ hg .mul (· * ·) Gate.eval_mul

/-- If each `f i`, `i ∈ s`, is computed with `t i` gates, then `∑ i ∈ s, f i` is computed with
`∑ i ∈ s, (t i + 1) + 1` gates: the constant `0`, then one addition per member. -/
theorem _root_.Finset.computes_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial V R}
    {t : ι → ℕ} (h : ∀ i ∈ s, Computes (f i) (t i)) :
    Computes (∑ i ∈ s, f i) (∑ i ∈ s, (t i + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using computes_C (V := V) (0 : R)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h a (s.mem_insert_self a)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).mono
      (by omega)

/-- If each `f i`, `i ∈ s`, is computed with `t i` gates, then `∏ i ∈ s, f i` is computed with
`∑ i ∈ s, (t i + 1) + 1` gates: the constant `1`, then one multiplication per member. -/
theorem _root_.Finset.computes_prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial V R}
    {t : ι → ℕ} (h : ∀ i ∈ s, Computes (f i) (t i)) :
    Computes (∏ i ∈ s, f i) (∑ i ∈ s, (t i + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using computes_C (V := V) (1 : R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((h a (s.mem_insert_self a)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).mono
      (by omega)

/-- Every polynomial is computed by some circuit. -/
theorem exists_computes (f : MvPolynomial V R) : ∃ s, Computes f s := by
  -- Build it from constants by adding and by multiplying by variables.
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, computes_C a⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨_, hs.add ht⟩
  | mul_X p v hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨_, hs.mul (computes_X v)⟩

/-- Every finite family of polynomials is computed by one circuit. -/
theorem exists_computesAll {ι : Type*} [Finite ι] (f : ι → MvPolynomial V R) :
    ∃ s, ComputesAll f s := by
  -- Concatenate circuits for the members of the family.
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ s, ∃ c : Circuit V R s, ∀ i ∈ S, ∃ k, c.val k = f i by
    obtain ⟨s, c, hc⟩ := this Finset.univ
    exact ⟨s, c, fun i ↦ hc i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun k ↦ k.elim0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨s, c, hc⟩ := ih
    obtain ⟨t, d, k₀, hk₀⟩ := exists_computes (f a)
    obtain ⟨e, he₁, he₂⟩ := c.exists_val_append d
    refine ⟨s + t, e, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨Fin.natAdd s k₀, by rw [he₂, hk₀]⟩
    · obtain ⟨k, hk⟩ := hc i hi
      exact ⟨Fin.castAdd t k, by rw [he₁, hk]⟩

/-- Substituting a projection entry for every variable keeps the number of gates. -/
theorem Computes.aeval (hf : Computes f s) {σ : V → MvPolynomial W R}
    (hσ : ∀ v, IsProjEntry (σ v)) : Computes (aeval σ f) s := by
  obtain ⟨c, k, rfl⟩ := hf
  obtain ⟨c', hc'⟩ := c.exists_val_eq_aeval hσ
  exact ⟨c', k, hc' k⟩

/-- Substituting projection entries for the variables keeps the number of gates of a circuit
computing a family. -/
theorem ComputesAll.aeval {ι : Type*} {f : ι → MvPolynomial V R} (hf : ComputesAll f s)
    {σ : V → MvPolynomial W R} (hσ : ∀ v, IsProjEntry (σ v)) :
    ComputesAll (fun i ↦ aeval σ (f i)) s := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := c.exists_val_eq_aeval hσ
  refine ⟨c', fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hc i
  exact ⟨k, by rw [hc', hk]⟩

/-- A polynomial computed with `s` gates has total degree at most `2 ^ (s - 1)`. -/
theorem Computes.totalDegree_le (hf : Computes f s) : f.totalDegree ≤ 2 ^ (s - 1) := by
  obtain ⟨c, k, rfl⟩ := hf
  exact (c.totalDegree_val_le k).trans (Nat.pow_le_pow_right two_pos (by omega))

end Computes

section CommRing

variable {V : Type u} {R : Type v} [CommRing R] {f g : MvPolynomial V R} {s t : ℕ}

/-- If `f` is computed with `s` gates, then `-f` is computed with `s + 2` gates: multiply by the
constant `-1`. -/
theorem Computes.neg (hf : Computes f s) : Computes (-f) (s + 2) := by
  have h := (computes_C (V := V) (-1 : R)).mul hf
  rwa [map_neg, map_one, neg_one_mul, add_comm 1 s] at h

/-- If `f` is computed with `s` gates and `g` with `t` gates, then `f - g` is computed with
`s + t + 3` gates: add `f` to the product of `g` by the constant `-1`. -/
theorem Computes.sub (hf : Computes f s) (hg : Computes g t) : Computes (f - g) (s + t + 3) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end CommRing

end TauCeti
