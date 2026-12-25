/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases

/-!
# Counting Gelfand-Tsetlin patterns, from the branching side

Deleting the top row of a Gelfand-Tsetlin pattern with `n + 1` rows and top row `l` leaves a
pattern with `n` rows whose own top row interlaces `l`
(`TauCeti.GTPattern.truncateEquiv`).  Sorting those by the row they expose turns that bijection
into a **count**: the patterns over `l` are as many as the patterns over each interlacing `m`,
summed over `m`.  That recursion,

`#{P : GTPattern (n + 1) | top row l} = ∑_{m ≺ l} #{Q : GTPattern n | top row m}`,

is `TauCeti.GTPattern.card_topRow_succ`, and it is the combinatorial shadow of the
multiplicity-free branching `GL (n + 1) ↓ GL n`: a basis vector of `V_l` is a constituent of the
restriction together with a basis vector of it.  Iterating it down the chain
`GL 1 ⊂ ⋯ ⊂ GL n` is how the Gelfand-Tsetlin dimension formula is meant to be proved — from the
branching, by induction on `n`, and independently of the Weyl dimension formula.

The sum is indexed by `TauCeti.interlacingFinset`, the sequences interlacing `l` collected into a
`Finset`.  Interlacing is a two-sided bound at each index, so this is nothing but the interval
`Finset.Icc` of the pointwise order on `Fin n → ℤ`, and no new finiteness argument is needed.

Two further readings of the recursion are recorded. Which top rows occur at all is settled by
`TauCeti.GTPattern.nonempty_topRow_eq_iff`: a sequence is the top row of some pattern exactly when
it is weakly decreasing, that is, exactly when it is a dominant weight. Both directions are one-line
consequences of the machinery — reading a top row produces a weakly decreasing sequence, and
prepending a dominant `l` on top of the pattern built inductively over `l ∘ Fin.castSucc` produces a
pattern over `l`. And unwinding the recursion twice gives the `GL 3` count
`TauCeti.GTPattern.card_topRow_three` as an explicit double sum over the two free entries of the
middle and bottom rows, which settles two worked examples: the polynomial top row `(2, 1, 0)` and
its determinant twist `(1, 0, -1)` both carry exactly `8` patterns.

## Main definitions

* `TauCeti.interlacingFinset`: the sequences interlacing a given one, as a `Finset`.
* `TauCeti.interlacingWeights`: the dominant weights interlacing a given one, as a `Finset`.

## Main results

* `TauCeti.card_interlacingFinset`: how many sequences interlace a given one.
* `TauCeti.GTPattern.truncateSigmaEquiv`: the patterns over `l` sorted by the row below the top.
* `TauCeti.GTPattern.card_topRow_succ`: **the branching recursion for the pattern count**.
* `TauCeti.GTPattern.truncateTopWeightSigmaEquiv`: the patterns with top weight `l` sorted by the
  dominant weight of the row below the top.
* `TauCeti.GTPattern.nonempty_topRow_eq_iff` and `TauCeti.GTPattern.card_topRow_pos_iff`: a
  sequence is the top row of a pattern exactly when it is weakly decreasing.
* `TauCeti.GTPattern.card_topWeight_eq_card_topRow`: counting by top weight is counting by top row.
* `TauCeti.GTPattern.card_topRow_three`: the `GL 3` count as a double sum, and
  `TauCeti.GTPattern.card_topRow_three_two_one_zero`,
  `TauCeti.GTPattern.card_topRow_three_one_zero_neg_one`: two worked `GL 3` examples.
* `TauCeti.mem_interlacingWeights_of_rowLen_split`: splitting the columns of a Young diagram `μ`
  into `γ` (losing a box) and `κ'` (keeping a box) produces an interlacing shifted highest weight
  in `interlacingWeights`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), §15.3.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-! ### The interlacing sequences as a finite set -/

/-- The sequences interlacing `l`, collected into a `Finset`.

`TauCeti.Interlaces m l` bounds `m i` between `l i.succ` and `l i.castSucc` and says nothing else,
so the interlacing sequences are exactly the points of an interval of the pointwise order on
`Fin n → ℤ`; `TauCeti.mem_interlacingFinset` is that identification.  For a dominant `l` this is
the index set of the constituents of `V_l` restricted along `GL n ↪ GL (n + 1)`. -/
def interlacingFinset (l : Fin (n + 1) → ℤ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun i => l i.succ) (fun i => l i.castSucc)

/-- The members of `TauCeti.interlacingFinset l` are exactly the sequences interlacing `l`: the
two bounds defining the interval are the two interlacing inequalities, read at every index at
once. -/
@[simp]
theorem mem_interlacingFinset {l : Fin (n + 1) → ℤ} {m : Fin n → ℤ} :
    m ∈ interlacingFinset l ↔ Interlaces m l := by
  simp only [interlacingFinset, Finset.mem_Icc, Pi.le_def, interlaces_succ_iff, forall_and]
  exact and_comm

/-- **How many sequences interlace `l`**: the two-sided bounds are independent from index to
index, so the count is the product of the lengths of the intervals `[lᵢ₊₁, lᵢ]`.  For a dominant
`l` this is the number of constituents of `V_l` restricted along `GL n ↪ GL (n + 1)`, each of
which is multiplicity-free. -/
theorem card_interlacingFinset (l : Fin (n + 1) → ℤ) :
    (interlacingFinset l).card = ∏ i : Fin n, (l i.castSucc + 1 - l i.succ).toNat := by
  rw [interlacingFinset, Pi.card_Icc]
  exact Finset.prod_congr rfl fun i _ => Int.card_Icc _ _

/-- Summing over `TauCeti.interlacingFinset l` for `l : Fin 3 → ℤ` is a double sum over the two
independent intervals `[l 1, l 0]` and `[l 2, l 1]`. -/
theorem sum_interlacingFinset_three {M : Type*} [AddCommMonoid M] (l : Fin 3 → ℤ)
    (f : (Fin 2 → ℤ) → M) :
    ∑ m ∈ interlacingFinset l, f m =
      ∑ a ∈ Finset.Icc (l 1) (l 0), ∑ b ∈ Finset.Icc (l 2) (l 1), f ![a, b] := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun m => (m 0, m 1)) (fun p => ![p.1, p.2]) ?_ ?_
    (fun m _ => by ext i; fin_cases i <;> rfl) (fun _ _ => rfl)
    fun m _ => congrArg f (by ext i; fin_cases i <;> rfl)
  · intro m hm; rw [mem_interlacingFinset] at hm
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm.succ_le 0, hm.le_castSucc 0⟩,
      Finset.mem_Icc.mpr ⟨hm.succ_le 1, hm.le_castSucc 1⟩⟩
  · intro p hp; obtain ⟨hp₀, hp₁⟩ := Finset.mem_product.mp hp; rw [Finset.mem_Icc] at hp₀ hp₁
    refine mem_interlacingFinset.mpr (interlaces_succ_iff.mpr fun i => ?_)
    fin_cases i; exacts [⟨hp₀.2, hp₀.1⟩, ⟨hp₁.2, hp₁.1⟩]

/-- The dominant weights interlacing a dominant weight `l`, as a `Finset`.

A sequence interlacing a weakly decreasing sequence is itself weakly decreasing
(`TauCeti.Interlaces.antitone`), so these are the members of `TauCeti.interlacingFinset l`, each
read as a dominant weight.  They index the branching rule for the rational representation `V_l` of
`GL (n + 1)` restricted along `GL n ↪ GL (n + 1)`. -/
noncomputable def interlacingWeights (l : DominantWeight (n + 1)) : Finset (DominantWeight n) :=
  (interlacingFinset l.val).preimage Subtype.val Subtype.val_injective.injOn

/-- The members of `TauCeti.interlacingWeights l` are exactly the dominant weights interlacing
`l`. -/
@[simp]
theorem mem_interlacingWeights {l : DominantWeight (n + 1)} {m : DominantWeight n} :
    m ∈ interlacingWeights l ↔ Interlaces m.val l.val := by
  rw [interlacingWeights, Finset.mem_preimage, mem_interlacingFinset]

/-- **Interlacing from column splitting.** If `μ` has row lengths `γ.rowLen i + κ'.rowLen i` for
`i < n + 1` and `μ₀` satisfies `μ₀.rowLen i + d = γ.rowLen (i + 1) + κ'.rowLen i` for `i < n`,
then the shifted dominant weight `(weightOfShape n μ₀).shift (e + d)` interlaces
`(weightOfShape (n + 1) μ).shift e`. -/
theorem mem_interlacingWeights_of_rowLen_split {μ μ₀ γ κ' : YoungDiagram} {e : ℤ} {d : ℕ}
    (hμ : ∀ i : Fin (n + 1), μ.rowLen i = γ.rowLen i + κ'.rowLen i)
    (hμ₀ : ∀ i : Fin n, μ₀.rowLen i + d = γ.rowLen (i + 1) + κ'.rowLen i) :
    (weightOfShape n μ₀).shift (e + d) ∈
      interlacingWeights ((weightOfShape (n + 1) μ).shift e) := by
  rw [mem_interlacingWeights, interlaces_iff]
  refine ⟨Nat.le_succ n, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 := hμ j
    have h0 := hμ₀ i
    have hγ : γ.rowLen (i + 1) ≤ γ.rowLen i := γ.rowLen_anti i (i + 1) (Nat.le_succ i)
    rw [hij] at h1
    simp only [DominantWeight.shift_apply, weightOfShape_apply, hij]
    omega
  · have h2 := hμ j
    have h0 := hμ₀ i
    have hj : (j : ℕ) = i + 1 := by omega
    have hκ' : κ'.rowLen (i + 1) ≤ κ'.rowLen i := κ'.rowLen_anti i (i + 1) (Nat.le_succ i)
    rw [hj] at h2
    simp only [DominantWeight.shift_apply, weightOfShape_apply, hj]
    omega

namespace GTPattern

/-! ### The branching recursion -/

/-- **The patterns over `l`, sorted by the row below the top.**  Deleting the top row of a pattern
with `n + 1` rows and top row `l` leaves a pattern with `n` rows whose top row interlaces `l`
(`TauCeti.GTPattern.truncateEquiv`); recording that row as the index of a `Sigma` type splits the
patterns over `l` into the fibres of the exposed row.  This is the bookkeeping form of the
multiplicity-free branching `GL (n + 1) ↓ GL n`. -/
def truncateSigmaEquiv (l : Fin (n + 1) → ℤ) :
    {P : GTPattern (n + 1) // P.topRow = l} ≃
      Σ m : interlacingFinset l, {Q : GTPattern n // Q.topRow = (m : Fin n → ℤ)} :=
  (truncateEquiv l).trans
    { toFun Q := ⟨⟨Q.val.topRow, mem_interlacingFinset.mpr Q.property⟩, ⟨Q.val, rfl⟩⟩
      invFun x := ⟨x.2.val, by rw [x.2.property]; exact mem_interlacingFinset.mp x.1.property⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨m, hm⟩, ⟨Q, hQ⟩⟩
        have hm' : Q.topRow = m := hQ
        subst hm'
        rfl }

@[simp] theorem truncateSigmaEquiv_apply_fst_coe (l : Fin (n + 1) → ℤ)
    (P : {P : GTPattern (n + 1) // P.topRow = l}) :
    ((truncateSigmaEquiv l P).1 : Fin n → ℤ) = P.val.truncate.topRow := by simp [truncateSigmaEquiv]

@[simp] theorem truncateSigmaEquiv_apply_snd_coe (l : Fin (n + 1) → ℤ)
    (P : {P : GTPattern (n + 1) // P.topRow = l}) :
    (truncateSigmaEquiv l P).2.val = P.val.truncate := by simp [truncateSigmaEquiv]

@[simp] theorem truncateSigmaEquiv_symm_apply_coe (l : Fin (n + 1) → ℤ)
    (x : Σ m : interlacingFinset l, {Q : GTPattern n // Q.topRow = (m : Fin n → ℤ)}) :
    ((truncateSigmaEquiv l).symm x).val =
      x.2.val.extend l (by rw [x.2.property]; exact mem_interlacingFinset.mp x.1.property) :=
  truncateEquiv_symm_apply_coe l ⟨x.2.val,
      by rw [x.2.property]; exact mem_interlacingFinset.mp x.1.property⟩

/-- **The branching recursion for the pattern count.**  The Gelfand-Tsetlin patterns with `n + 1`
rows and top row `l` are counted by the patterns with `n` rows, summed over the sequences
interlacing `l`.

For a dominant `l` this is the count of a basis of `V_l` read off the multiplicity-free restriction
`GL (n + 1) ↓ GL n`: each interlacing `m` contributes the dimension of `V_m`. For an arbitrary `l`
it is a bijection between finite sets and nothing more; both sides vanish unless `l` is weakly
decreasing (`TauCeti.GTPattern.card_topRow_pos_iff`). Iterated, this gives the Gelfand-Tsetlin
dimension formula by induction on `n` from the branching, rather than from the Weyl dimension
formula. -/
theorem card_topRow_succ (l : Fin (n + 1) → ℤ) :
    Nat.card {P : GTPattern (n + 1) // P.topRow = l}
      = ∑ m ∈ interlacingFinset l, Nat.card {Q : GTPattern n // Q.topRow = m} := by
  rw [Nat.card_congr (truncateSigmaEquiv l), Nat.card_sigma]
  exact Finset.sum_attach (interlacingFinset l) fun m => Nat.card {Q : GTPattern n // Q.topRow = m}

/-! ### The branching recursion, indexed by dominant weights -/

/-- The top weight of the truncation of a pattern interlaces the top weight of the pattern. -/
theorem topWeight_truncate_mem_interlacingWeights (P : GTPattern (n + 1)) :
    P.truncate.topWeight ∈ interlacingWeights P.topWeight := by
  rw [mem_interlacingWeights, topWeight_coe, topWeight_coe]
  exact P.interlaces_topRow_truncate

/-- Two sigma-type points built from equal patterns are equal. -/
private theorem sigma_mk_topWeight_eq {l : DominantWeight (n + 1)} {Q Q' : GTPattern n}
    (h : Q' = Q) (h' : Q'.topWeight ∈ interlacingWeights l)
    (hQ : Q.topWeight ∈ interlacingWeights l) :
    (⟨⟨Q'.topWeight, h'⟩, ⟨Q', rfl⟩⟩ :
      Σ m : interlacingWeights l, {Q : GTPattern n // Q.topWeight = m}) =
        ⟨⟨Q.topWeight, hQ⟩, ⟨Q, rfl⟩⟩ := by
  subst h
  rfl

/-- **The patterns with top weight `λ`, sorted by the dominant weight of their second row.**
Deleting the top row identifies them with the patterns with one row fewer whose top weight
interlaces `λ`. This is `TauCeti.GTPattern.truncateSigmaEquiv` indexed by the dominant weights
`TauCeti.interlacingWeights λ`, the index set of the branching `GL (n + 1) ↓ GL n`. -/
def truncateTopWeightSigmaEquiv (l : DominantWeight (n + 1)) :
    {P : GTPattern (n + 1) // P.topWeight = l} ≃
      Σ m : interlacingWeights l, {Q : GTPattern n // Q.topWeight = m} where
  toFun P := ⟨⟨P.val.truncate.topWeight, by
      have h := P.val.topWeight_truncate_mem_interlacingWeights
      rwa [P.property] at h⟩,
    ⟨P.val.truncate, rfl⟩⟩
  invFun x := ⟨x.2.val.extend l.val (by
      rw [← topWeight_coe, x.2.property]
      exact mem_interlacingWeights.mp x.1.property),
    Subtype.ext (by rw [topWeight_coe, topRow_extend])⟩
  left_inv P := by
    obtain ⟨P, rfl⟩ := P
    exact Subtype.ext (by simp only [topWeight_coe, extend_truncate])
  right_inv := by
    rintro ⟨⟨m, hm⟩, ⟨Q, hQ⟩⟩
    obtain rfl : Q.topWeight = m := hQ
    exact sigma_mk_topWeight_eq (truncate_extend _ _ _) _ _

/-- `TauCeti.GTPattern.truncateTopWeightSigmaEquiv` sends a pattern to its truncation, indexed by
the top weight of the truncation. -/
theorem truncateTopWeightSigmaEquiv_apply (l : DominantWeight (n + 1))
    (P : {P : GTPattern (n + 1) // P.topWeight = l})
    (hm : P.val.truncate.topWeight ∈ interlacingWeights l) :
    truncateTopWeightSigmaEquiv l P = ⟨⟨P.val.truncate.topWeight, hm⟩, ⟨P.val.truncate, rfl⟩⟩ :=
  (rfl)

@[simp]
theorem truncateTopWeightSigmaEquiv_apply_fst_coe (l : DominantWeight (n + 1))
    (P : {P : GTPattern (n + 1) // P.topWeight = l}) :
    ((truncateTopWeightSigmaEquiv l P).1 : DominantWeight n) = P.val.truncate.topWeight :=
  (rfl)

@[simp]
theorem truncateTopWeightSigmaEquiv_apply_snd_coe (l : DominantWeight (n + 1))
    (P : {P : GTPattern (n + 1) // P.topWeight = l}) :
    (truncateTopWeightSigmaEquiv l P).2.val = P.val.truncate :=
  (rfl)

@[simp]
theorem truncate_truncateTopWeightSigmaEquiv_symm_apply_coe (l : DominantWeight (n + 1))
    (x : Σ m : interlacingWeights l, {Q : GTPattern n // Q.topWeight = m}) :
    ((truncateTopWeightSigmaEquiv l).symm x).val.truncate = x.2.val :=
  truncate_extend _ _ _

/-! ### Which sequences are top rows -/

/-- **A sequence is the top row of a pattern exactly when it is weakly decreasing**, that is,
exactly when it is a dominant weight.  Reading a top row gives a weakly decreasing sequence
(`TauCeti.GTPattern.topRow_antitone`); conversely a weakly decreasing `l` interlaces its own
truncation `l ∘ Fin.castSucc`, so a pattern over `l` is built by prepending `l` to a pattern
supplied inductively. -/
theorem nonempty_topRow_eq_iff (l : Fin n → ℤ) :
    Nonempty {P : GTPattern n // P.topRow = l} ↔ Antitone l := by
  refine ⟨fun ⟨⟨P, hP⟩⟩ => hP ▸ P.topRow_antitone, ?_⟩
  induction n with
  | zero => exact fun _ => ⟨⟨default, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    intro hl
    obtain ⟨⟨Q, hQ⟩⟩ := ih (fun i => l i.castSucc)
      fun _ _ hij => hl (Fin.castSucc_le_castSucc_iff.mpr hij)
    have h : Interlaces Q.topRow l :=
      interlaces_succ_iff.mpr fun i => by rw [hQ]; exact ⟨le_rfl, hl i.castSucc_le_succ⟩
    exact ⟨⟨extend Q l h, topRow_extend _ _ _⟩⟩

/-- **A top row is counted at least once exactly when it is weakly decreasing.**  The `Nat.card`
form of `TauCeti.GTPattern.nonempty_topRow_eq_iff`, available because only finitely many patterns
share a top row. -/
theorem card_topRow_pos_iff (l : Fin n → ℤ) :
    0 < Nat.card {P : GTPattern n // P.topRow = l} ↔ Antitone l := by
  rw [Nat.card_pos_iff, and_iff_left (finite_topRow_eq l), nonempty_topRow_eq_iff]

/-- **Counting patterns by top weight is counting them by top row.**  A
`TauCeti.DominantWeight` is a sequence together with a proof, so fixing the top weight and fixing
the top row cut out the same patterns.  This is what lets the recursion above feed the
top-weight-indexed counts of `TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Shift`. -/
theorem card_topWeight_eq_card_topRow (l : DominantWeight n) :
    Nat.card {P : GTPattern n // P.topWeight = l}
      = Nat.card {P : GTPattern n // P.topRow = (l : Fin n → ℤ)} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => by rw [Subtype.ext_iff, topWeight_coe])

/-! ### The count for `GL 3` -/

/-- **The count for `GL 3`.**  Unwinding the branching recursion once and then the `GL 2` count
`TauCeti.GTPattern.card_topRow_two_eq_toNat_sub_add_one`, the patterns with top row
`(λ₀, λ₁, λ₂)` are counted by a double sum over the two entries `a ≥ b` of the middle row, each
contributing the `(a - b + 1)` choices of bottom entry.

As everywhere in this development the top row is an arbitrary integer sequence: for a top row that
is not weakly decreasing one of the two intervals is empty and the count is `0`. -/
theorem card_topRow_three (l : Fin 3 → ℤ) :
    Nat.card {P : GTPattern 3 // P.topRow = l}
      = ∑ a ∈ Finset.Icc (l 1) (l 0), ∑ b ∈ Finset.Icc (l 2) (l 1), (a - b + 1).toNat := by
  rw [card_topRow_succ, sum_interlacingFinset_three]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    card_topRow_two_eq_toNat_sub_add_one ![a, b]

/-- **A worked `GL 3` example.** The top row `(2, 1, 0)` carries exactly `8` Gelfand-Tsetlin
patterns, one for each choice of an interlacing middle row `(a, b)` with `2 ≥ a ≥ 1`, `1 ≥ b ≥ 0`
and a bottom entry between them: the four middle rows `(1, 0)`, `(1, 1)`, `(2, 0)`, `(2, 1)` admit
`2`, `1`, `3`, `2` bottom entries. This is the dimension of the `8`-dimensional irreducible
representation of `GL 3` of highest weight `(2, 1, 0)`, the adjoint representation of `SL 3`. -/
theorem card_topRow_three_two_one_zero :
    Nat.card {P : GTPattern 3 // P.topRow = ![2, 1, 0]} = 8 := by
  rw [card_topRow_three]
  decide

/-- **A worked rational `GL 3` example.** The top row `(1, 0, -1)` is the determinant twist of
`(2, 1, 0)` by `-1`, and it carries the same `8` patterns — now with negative entries in some rows,
which the sign-free interlacing of `TauCeti.GTPattern` admits. A nonnegativity constraint on the
row-final entries would wrongly exclude them. -/
theorem card_topRow_three_one_zero_neg_one :
    Nat.card {P : GTPattern 3 // P.topRow = ![1, 0, -1]} = 8 := by
  rw [card_topRow_three]
  decide

end GTPattern

end TauCeti
