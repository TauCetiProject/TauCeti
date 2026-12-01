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
* `TauCeti.Circuit.exists_val_eq_iff`: a sequence of polynomials is the sequence of values of a
  circuit exactly when each entry is a variable, a constant, or the sum or product of two earlier
  entries.
* `TauCeti.Computes.mono`, `TauCeti.Computes.add`, `TauCeti.Computes.mul`,
  `TauCeti.Computes.aeval`: padding, sums and products of circuits, and substitution of
  variables and constants for the variables.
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

/-- A polynomial is the value of some gate at position `k` exactly when it is a variable, a
constant, or the sum or product of two of the values below `k`. -/
theorem exists_eval_eq_iff {p : MvPolynomial V R} {l : Fin k → MvPolynomial V R} :
    (∃ g : Gate V R k, g.eval l = p) ↔ (∃ v, X v = p) ∨ (∃ a, C a = p) ∨
      (∃ i j, l i + l j = p) ∨ ∃ i j, l i * l j = p := by
  constructor
  · rintro ⟨g | g | ⟨i, j⟩ | ⟨i, j⟩, rfl⟩ <;> simp
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [⟨var v, rfl⟩, ⟨const a, rfl⟩, ⟨add i j, rfl⟩, ⟨mul i j, rfl⟩]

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
    (∃ c : Circuit V R s, ∀ k, c.val k = l k) ↔ ∀ k < s, (∃ v, X v = l k) ∨ (∃ a, C a = l k) ∨
      (∃ i < k, ∃ j < k, l i + l j = l k) ∨ ∃ i < k, ∃ j < k, l i * l j = l k := by
  constructor
  · rintro ⟨c, hc⟩ k hk
    have h := Gate.exists_eval_eq_iff.mp ⟨c ⟨k, hk⟩, (val_apply c ⟨k, hk⟩).symm⟩
    simp only [hc, Fin.val_castLT] at h
    rcases h with h | h | ⟨i, j, h⟩ | ⟨i, j, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl ⟨i, i.isLt, j, j.isLt, h⟩)),
      Or.inr (Or.inr (Or.inr ⟨i, i.isLt, j, j.isLt, h⟩))]
  · intro h
    have hg : ∀ k : Fin s, ∃ g : Gate V R k, g.eval (fun i ↦ l i) = l k := fun k ↦ by
      refine Gate.exists_eval_eq_iff.mpr ?_
      rcases h k k.isLt with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩)),
        Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩))]
    choose c hc using hg
    refine ⟨c, fun k ↦ ?_⟩
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      rw [val_apply, ← hc]
      congr 1
      funext i
      exact ih _ i.isLt

/-- The values of a circuit satisfy the description of `exists_val_eq_iff`. -/
private theorem seq_spec (c : Circuit V R s) :
    ∀ k < s, (∃ v, X v = c.seq k) ∨ (∃ a, C a = c.seq k) ∨
      (∃ i < k, ∃ j < k, c.seq i + c.seq j = c.seq k) ∨
        ∃ i < k, ∃ j < k, c.seq i * c.seq j = c.seq k :=
  exists_val_eq_iff.mp ⟨c, fun k ↦ (seq_lt c k).symm⟩

/-- Padding: a circuit with `s` gates extends to one with `t ≥ s` gates with the same values at
the positions below `s` (the new gates are the constant `0`). -/
theorem exists_val_castLE (c : Circuit V R s) (h : s ≤ t) :
    ∃ c' : Circuit V R t, ∀ k, c'.val (Fin.castLE h k) = c.val k := by
  obtain ⟨c', hc'⟩ := exists_val_eq_iff (s := t) (l := c.seq).mpr fun k _ ↦ by
    rcases lt_or_ge k s with hk | hk
    · exact seq_spec c k hk
    · exact Or.inr (Or.inl ⟨0, by simp [seq_of_le c hk]⟩)
  exact ⟨c', fun k ↦ by simp [hc', seq_lt]⟩

/-- Substituting a variable or a constant for every variable keeps the number of gates. -/
theorem exists_val_eq_aeval (c : Circuit V R s) {σ : V → MvPolynomial W R}
    (hσ : ∀ v, IsProjEntry (σ v)) :
    ∃ c' : Circuit W R s, ∀ k, c'.val k = aeval σ (c.val k) := by
  obtain ⟨c', hc'⟩ := exists_val_eq_iff (s := s) (l := fun k ↦ aeval σ (c.seq k)).mpr
    fun k hk ↦ by
      rcases seq_spec c k hk with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · rcases hσ v with ⟨w, hw⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨w, by simp [← h, hw]⟩
        · exact Or.inr (Or.inl ⟨a, by simp [← h, ha]⟩)
      · exact Or.inr (Or.inl ⟨a, by simp [← h]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [← h]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [← h]⟩))
  exact ⟨c', fun k ↦ by simp [hc', seq_lt]⟩

/-- The value at position `k` of a circuit has total degree at most `2 ^ k`. -/
theorem totalDegree_val_le (c : Circuit V R s) (k : Fin s) :
    (c.val k).totalDegree ≤ 2 ^ (k : ℕ) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have ih' (i : Fin k) :
        (c.val (Fin.castLT i (i.isLt.trans k.isLt))).totalDegree ≤ 2 ^ ((k : ℕ) - 1) :=
      (ih _ i.isLt).trans (Nat.pow_le_pow_right two_pos (by simp; omega))
    rw [val_apply]
    rcases c k with v | a | ⟨i, j⟩ | ⟨i, j⟩
    · exact (totalDegree_X_le v).trans (Nat.one_le_two_pow)
    · simp
    · exact (totalDegree_add _ _).trans <| max_le ((ih' i).trans (Nat.pow_le_pow_right two_pos
        (Nat.sub_le _ _))) ((ih' j).trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
    · refine (totalDegree_mul _ _).trans ((add_le_add (ih' i) (ih' j)).trans_eq ?_)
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
    (∀ k < s, (∃ v, X v = l k) ∨ (∃ a, C a = l k) ∨
      (∃ i < k, ∃ j < k, l i + l j = l k) ∨ ∃ i < k, ∃ j < k, l i * l j = l k) ∧
    ∃ k < s, l k = f := by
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
    · exact isProjEntry_X v
    · exact isProjEntry_C a
    all_goals exact i.elim0
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨fun _ ↦ .var v, 0, by rw [Circuit.val_apply]; rfl⟩
    · exact ⟨fun _ ↦ .const a, 0, by rw [Circuit.val_apply]; rfl⟩

theorem computes_X (v : V) : Computes (X v : MvPolynomial V R) 1 :=
  computes_one_iff.mpr (isProjEntry_X v)

theorem computes_C (a : R) : Computes (C a : MvPolynomial V R) 1 :=
  computes_one_iff.mpr (isProjEntry_C a)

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

/-- A constant nonempty family is computed exactly when its value is. -/
theorem computesAll_const_iff {ι : Type*} [Nonempty ι] :
    ComputesAll (fun _ : ι ↦ f) s ↔ Computes f s := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := hc (Classical.arbitrary ι)
    exact ⟨c, k, hk⟩
  · rintro ⟨c, k, hk⟩
    exact ⟨c, fun _ ↦ ⟨k, hk⟩⟩

/-- Combining a circuit for `f` with `s` gates, a circuit for `g` with `t` gates placed after
it, and one more gate `op`: the result has `s + t + 1` gates. -/
private theorem Computes.op (hf : Computes f s) (hg : Computes g t)
    (op : MvPolynomial V R → MvPolynomial V R → MvPolynomial V R)
    (hop : op = (· + ·) ∨ op = (· * ·)) :
    Computes (op f g) (s + t + 1) := by
  obtain ⟨l₁, hl₁, k₁, hk₁, rfl⟩ := computes_iff_exists_seq.mp hf
  obtain ⟨l₂, hl₂, k₂, hk₂, rfl⟩ := computes_iff_exists_seq.mp hg
  set l : ℕ → MvPolynomial V R := fun k ↦
    if k < s then l₁ k else if k < s + t then l₂ (k - s) else op (l₁ k₁) (l₂ k₂) with hl
  have hl₁' : ∀ k < s, l k = l₁ k := fun k hk ↦ by simp [hl, hk]
  have hl₂' : ∀ k < t, l (s + k) = l₂ k := fun k hk ↦ by simp [hl, hk]
  refine computes_iff_exists_seq.mpr ⟨l, fun k hk ↦ ?_, s + t, by omega, by simp [hl]⟩
  rcases lt_or_ge k s with hks | hks
  · rw [hl₁' k hks]
    rcases hl₁ k hks with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        rw [hl₁' i (hi.trans hks), hl₁' j (hj.trans hks), h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        rw [hl₁' i (hi.trans hks), hl₁' j (hj.trans hks), h]⟩))
  rcases lt_or_ge k (s + t) with hkt | hkt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hks
    have hk : k < t := by omega
    rw [hl₂' k hk]
    rcases hl₂ k hk with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨s + i, by omega, s + j, by omega, by
        rw [hl₂' i (hi.trans hk), hl₂' j (hj.trans hk), h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨s + i, by omega, s + j, by omega, by
        rw [hl₂' i (hi.trans hk), hl₂' j (hj.trans hk), h]⟩))
  have hk : k = s + t := by omega
  have h₁ : l k₁ = l₁ k₁ := hl₁' k₁ hk₁
  have h₂ : l (s + k₂) = l₂ k₂ := hl₂' k₂ hk₂
  have hlk : l k = op (l₁ k₁) (l₂ k₂) := by simp [hl, hk]
  rcases hop with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl ⟨k₁, by omega, s + k₂, by omega, by rw [hlk, h₁, h₂]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k₁, by omega, s + k₂, by omega, by rw [hlk, h₁, h₂]⟩))

/-- If `f` is computed with `s` gates and `g` with `t` gates, then `f + g` is computed with
`s + t + 1` gates. -/
theorem Computes.add (hf : Computes f s) (hg : Computes g t) : Computes (f + g) (s + t + 1) :=
  hf.op hg (· + ·) (Or.inl rfl)

/-- If `f` is computed with `s` gates and `g` with `t` gates, then `f * g` is computed with
`s + t + 1` gates. -/
theorem Computes.mul (hf : Computes f s) (hg : Computes g t) : Computes (f * g) (s + t + 1) :=
  hf.op hg (· * ·) (Or.inr rfl)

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

end TauCeti
