/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Ideal
public import TauCeti.Computability.SetDegree
import Mathlib.Order.PartialSups
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.BitString

/-!
# Spector's exact pair theorem

Every ascending sequence `a₀ ≤ a₁ ≤ ⋯` of set degrees has an **exact pair**: two degrees `b` and
`c` such that the degrees below both `b` and `c` are exactly the degrees below some `a n`
(`TauCeti.SetDegree.exists_isExactPair`). More generally, a sequence `a : ℕ → SetDegree` has an
exact pair if and only if it is upward directed
(`TauCeti.SetDegree.exists_isExactPair_iff_directed`),
and an order ideal `I` of `SetDegree` is the set of common lower bounds of two degrees if and only
if `I` is countable (`TauCeti.SetDegree.exists_lowerBounds_eq_iff_countable`).

The construction builds two sets `B` and `C` by growing finite binary approximations `σB n` and
`σC n`. At stage `n`, both approximations are only allowed to extend along positions whose second
pairing coordinate `j` lies below `n` by copying the chosen representative set `A j` of `a j`. This
forces column `j` of both `B` and `C` to agree with `A j` outside a finite prefix, so every `a n`
lies below both `of B` and `of C`. Stage `n` also considers the `n`-th pair `(c, d)` of oracle
programs: if there exist compatible finite extensions forcing `c` on the `B`-side and `d` on the
`C`-side to converge with different outputs at some input `x`, stage `n` chooses such a pair to
diagonalize against `c` and `d` computing the same set. Otherwise, any set `X` computed by `c` from
`B` and by `d` from `C` is computable from `A n` by searching for a compatible extension of `σB n`
on which `c` converges at `x`: every such extension must agree with `d` running on a true
extension of `σC n`, hence with `X x`.

Combined with the exact-pair obstructions in `TauCeti.Computability.SetDegree`, Spector's theorem
implies that no strictly increasing sequence (and no directed sequence without a greatest term) has
a least upper bound in `SetDegree`, and that an exact pair for the iterated jumps of `⊥` has no
greatest lower bound, so `SetDegree` is not a lattice.

## Main results

* `TauCeti.SetDegree.exists_isExactPair_iff_directed`: a sequence of set degrees has an exact pair
  if and only if it is upward directed.
* `TauCeti.SetDegree.exists_isExactPair`: **Spector's exact pair theorem**, every monotone sequence
  of set degrees has an exact pair.
* `TauCeti.SetDegree.exists_lowerBounds_eq_iff_countable`: an order ideal of set degrees is the set
  of common lower bounds of two degrees if and only if it is countable.
* `TauCeti.SetDegree.not_isLUB_range_of_directed`,
  `TauCeti.SetDegree.not_isLUB_range_of_strictMono`: no directed sequence without a greatest term,
  and in particular no strictly increasing sequence, has a least upper bound in `SetDegree`.
* `TauCeti.SetDegree.exists_not_isGLB`, `TauCeti.SetDegree.not_exists_inf`: some pair of set
  degrees has no greatest lower bound, so `SetDegree` is not a lattice.

## References

* C. Spector, *On degrees of recursive unsolvability*, Ann. of Math. 64 (1956), 581–592.
* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft of 2015, Theorems 5.2.14
  and 5.2.15, Proposition 5.2.16, and Corollary 5.2.18.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single
open scoped Computability

namespace TauCeti.SetDegree

section Construction

open Code

/-- A binary suffix `τ` extending `σ` is **compatible** with the first `n` columns of `A` when
every newly fixed coordinate `σ.length + i` whose column index `(σ.length + i).unpair.2` is below
`n` carries the membership bit of `A`. -/
private def Compatible (A : ℕ → Set ℕ) (n : ℕ) (σ τ : List Bool) : Prop :=
  ∀ (i : ℕ) (hi : i < τ.length), (σ.length + i).unpair.2 < n →
    (τ[i] = true ↔ (σ.length + i).unpair.1 ∈ A (σ.length + i).unpair.2)

private theorem compatible_nil (A : ℕ → Set ℕ) (n : ℕ) (σ : List Bool) :
    Compatible A n σ [] := fun _ hi => (Nat.not_lt_zero _ hi).elim

private theorem compatible_append {A : ℕ → Set ℕ} {n : ℕ} {σ τ₁ τ₂ : List Bool}
    (h₁ : Compatible A n σ τ₁) (h₂ : Compatible A n (σ ++ τ₁) τ₂) :
    Compatible A n σ (τ₁ ++ τ₂) := by
  intro i hi hcol
  by_cases hlt : i < τ₁.length
  · rw [List.getElem_append_left hlt]
    exact h₁ i hlt hcol
  · have hsub : i - τ₁.length < τ₂.length := by rw [List.length_append] at hi; omega
    have hidx : (σ ++ τ₁).length + (i - τ₁.length) = σ.length + i := by
      rw [List.length_append]; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    simpa only [hidx] using h₂ (i - τ₁.length) hsub (by simpa only [hidx] using hcol)

private theorem compatible_of_extendsBits {A : ℕ → Set ℕ} {B : Set ℕ} {n : ℕ} {σ τ : List Bool}
    (hB : B.ExtendsBits (σ ++ τ))
    (hcol : ∀ z, σ.length ≤ z → z.unpair.2 < n → (z ∈ B ↔ z.unpair.1 ∈ A z.unpair.2)) :
    Compatible A n σ τ := by
  intro i hi hlt
  have hlen : σ.length + i < (σ ++ τ).length := by rw [List.length_append]; omega
  have hmem := hB.mem_iff_getElem hlen
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hmem
  exact hmem.symm.trans (hcol _ (Nat.le_add_right _ _) hlt)

/-- The required bit at coordinate `z` for the first `n` columns of `A` (and `false` elsewhere). -/
private noncomputable def colBit (A : ℕ → Set ℕ) (n : ℕ) (z : ℕ) : Bool := by
  classical
  exact decide (z.unpair.2 < n ∧ z.unpair.1 ∈ A z.unpair.2)

private theorem computableIn_colBit {A : ℕ → Set ℕ} {O : ℕ →. ℕ} {n : ℕ}
    (hA : ∀ j < n, (A j).oracle ≤ᵀ O) : ComputableIn {O} (colBit A n) := by
  classical
  induction n with
  | zero =>
    exact (ComputableIn.const false).of_eq fun z => by simp [colBit]
  | succ n ih =>
    have hprev := ih fun j hj => hA j (Nat.lt_succ_of_lt hj)
    have hcur := ((A n).turingReducible_iff_computableIn_decide_mem O).1 (hA n n.lt_succ_self)
    have hguard : ComputableIn {O} fun z : ℕ => z.unpair.2 == n :=
      (Primrec.beq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const n)).computableIn
    have hval := (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn.comp <|
      hguard.pair <| (hcur.comp (Primrec.fst.comp Primrec.unpair).computableIn).pair hprev
    refine RecursiveIn.of_eq hval fun z => ?_
    simp only [Part.some_inj, colBit]
    by_cases h : z.unpair.2 = n
    · simp [h]
    · have hiff : z.unpair.2 < n + 1 ↔ z.unpair.2 < n := by omega
      simp [h, hiff]

/-- Extend `σ` by one bit that is compatible with the first `n` columns of `A`. -/
private noncomputable def extendOne (A : ℕ → Set ℕ) (n : ℕ) (σ : List Bool) : List Bool :=
  σ ++ [colBit A n σ.length]

private theorem compatible_singleton_colBit (A : ℕ → Set ℕ) (n : ℕ) (σ : List Bool) :
    Compatible A n σ [colBit A n σ.length] := by
  intro i hi hlt
  have rfl_i : i = 0 := by simp at hi; omega
  subst rfl_i
  have hlt' : (Nat.unpair σ.length).2 < n := by simpa using hlt
  simp [colBit, hlt']

private theorem compatible_extendOne_append {A : ℕ → Set ℕ} {n : ℕ} {σ τ : List Bool}
    (hτ : Compatible A n σ τ) :
    ∃ τ', extendOne A n (σ ++ τ) = σ ++ τ' ∧ Compatible A n σ τ' ∧ 0 < τ'.length := by
  refine ⟨τ ++ [colBit A n (σ ++ τ).length], by simp [extendOne, List.append_assoc],
    compatible_append hτ (compatible_singleton_colBit A n (σ ++ τ)), by simp⟩

/-- Boolean check that the first `k` entries of `τ` are defined and agree with the first `n`
columns of `A` starting at offset `σ.length`. -/
private noncomputable def checkCompatPrefix (A : ℕ → Set ℕ) (n : ℕ) (σ τ : List Bool) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    checkCompatPrefix A n σ τ i &&
      (decide (n ≤ (σ.length + i).unpair.2) ||
        decide (τ[i]? = some (colBit A n (σ.length + i))))

private theorem checkCompatPrefix_eq_true_iff {A : ℕ → Set ℕ} {n : ℕ} {σ τ : List Bool} {k : ℕ} :
    checkCompatPrefix A n σ τ k = true ↔
      ∀ i < k, (σ.length + i).unpair.2 < n → τ[i]? = some (colBit A n (σ.length + i)) := by
  induction k with
  | zero => simp [checkCompatPrefix]
  | succ k ih =>
    simp only [checkCompatPrefix, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hprev, hcur⟩ i hi hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · exact hprev i hi' hlt
      · exact hcur.resolve_left (not_le_of_gt hlt)
    · intro h
      refine ⟨fun i hi hlt => h i (Nat.lt_succ_of_lt hi) hlt, ?_⟩
      by_cases hlt : (σ.length + k).unpair.2 < n
      · exact Or.inr (h k k.lt_succ_self hlt)
      · exact Or.inl (not_lt.1 hlt)

private theorem checkCompatPrefix_length_eq_true_iff {A : ℕ → Set ℕ} {n : ℕ} {σ τ : List Bool} :
    checkCompatPrefix A n σ τ τ.length = true ↔ Compatible A n σ τ := by
  rw [checkCompatPrefix_eq_true_iff, Compatible]
  refine forall₂_congr fun i hi => forall_congr' fun hlt => ?_
  rw [List.getElem?_eq_getElem hi, Option.some.injEq]
  by_cases hmem : (σ.length + i).unpair.1 ∈ A (σ.length + i).unpair.2 <;>
    cases τ[i] <;> simp [colBit, hlt, hmem]

private theorem computableIn_checkCompat {A : ℕ → Set ℕ} {O : ℕ →. ℕ} {n : ℕ} (σ : List Bool)
    (hA : ∀ j < n, (A j).oracle ≤ᵀ O) :
    ComputableIn {O} fun τ : List Bool => checkCompatPrefix A n σ τ τ.length := by
  have hidx : ComputableIn {O} fun p : List Bool × (ℕ × Bool) => σ.length + p.2.1 :=
    (Primrec.nat_add.comp (Primrec.const σ.length)
      (Primrec.fst.comp Primrec.snd)).computableIn
  have hge : ComputableIn {O} fun p : List Bool × (ℕ × Bool) =>
      decide (n ≤ (σ.length + p.2.1).unpair.2) :=
    (Primrec.nat_le.comp (Primrec.const n)
      (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.nat_add.comp (Primrec.const σ.length)
          (Primrec.fst.comp Primrec.snd))))).decide.computableIn
  have hget : ComputableIn {O} fun p : List Bool × (ℕ × Bool) => p.1[p.2.1]? :=
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).computableIn
  have hcol : ComputableIn {O} fun p : List Bool × (ℕ × Bool) =>
      some (colBit A n (σ.length + p.2.1)) :=
    Primrec.option_some.computableIn.comp ((computableIn_colBit hA).comp hidx)
  have hbeq : ComputableIn {O} fun p : List Bool × (ℕ × Bool) =>
      decide (p.1[p.2.1]? = some (colBit A n (σ.length + p.2.1))) :=
    (Primrec.beq (α := Option Bool)).computableIn.comp (hget.pair hcol) |>.of_eq fun p => by
      simp [beq_eq_decide]
  have hstep : ComputableIn₂ {O} fun (τ : List Bool) (p : ℕ × Bool) =>
      p.2 && (decide (n ≤ (σ.length + p.1).unpair.2) ||
        decide (τ[p.1]? = some (colBit A n (σ.length + p.1)))) :=
    Primrec.and.computableIn.comp <|
      (ComputableIn.snd.comp ComputableIn.snd).pair (Primrec.or.computableIn.comp (hge.pair hbeq))
  refine (ComputableIn.nat_rec Primrec.list_length.computableIn (ComputableIn.const true)
    hstep).of_eq fun τ => congrArg Part.some ?_
  dsimp only
  generalize τ.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [checkCompatPrefix]
    rw [ih]

/-- There exist extensions of `σB` and `σC` compatible with the first `n` columns of `A` on which
the programs `c` and `d` converge at some input `x` with different outputs. -/
private def Splits (A : ℕ → Set ℕ) (n : ℕ) (c d : Code) (σB σC : List Bool) : Prop :=
  ∃ (x : ℕ) (τB τC : List Bool) (k₁ k₂ : ℕ) (r₁ r₂ : Halt),
    Compatible A n σB τB ∧ Compatible A n σC τC ∧
      evaln (bitAnswers (σB ++ τB)) k₁ c x = some r₁ ∧
      evaln (bitAnswers (σC ++ τC)) k₂ d x = some r₂ ∧
      r₁.output ≠ r₂.output

/-- One stage of the exact-pair construction: split the `n`-th pair of programs if possible,
keeping compatibility with the first `n` columns of `A`, and append one compatible bit on each
side so that both approximations strictly grow. -/
private noncomputable def step (A : ℕ → Set ℕ) (n : ℕ) (p : List Bool × List Bool) :
    List Bool × List Bool := by
  classical
  let cd := ofNat (Code × Code) n
  exact if h : Splits A n cd.1 cd.2 p.1 p.2 then
    let τB := h.choose_spec.choose
    let τC := h.choose_spec.choose_spec.choose
    (extendOne A n (p.1 ++ τB), extendOne A n (p.2 ++ τC))
  else
    (extendOne A n p.1, extendOne A n p.2)

/-- The sequence of pairs of binary approximations built by `step`. -/
private noncomputable def stages (A : ℕ → Set ℕ) : ℕ → List Bool × List Bool
  | 0 => ([], [])
  | n + 1 => step A n (stages A n)

private theorem step_spec (A : ℕ → Set ℕ) (n : ℕ) (p : List Bool × List Bool) :
    (∃ τB, (step A n p).1 = p.1 ++ τB ∧ Compatible A n p.1 τB ∧ 0 < τB.length) ∧
    (∃ τC, (step A n p).2 = p.2 ++ τC ∧ Compatible A n p.2 τC ∧ 0 < τC.length) := by
  classical
  unfold step
  dsimp only
  split_ifs with h
  · have hspec :=
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨compatible_extendOne_append hspec.1, compatible_extendOne_append hspec.2.1⟩
  · exact ⟨by simpa using compatible_extendOne_append (compatible_nil A n p.1),
      by simpa using compatible_extendOne_append (compatible_nil A n p.2)⟩

private theorem step_split_spec (A : ℕ → Set ℕ) (n : ℕ) (p : List Bool × List Bool)
    (h : Splits A n (ofNat (Code × Code) n).1 (ofNat (Code × Code) n).2 p.1 p.2) :
    ∃ x τB τC k₁ k₂ r₁ r₂,
      p.1 ++ τB <+: (step A n p).1 ∧ p.2 ++ τC <+: (step A n p).2 ∧
        evaln (bitAnswers (p.1 ++ τB)) k₁ (ofNat (Code × Code) n).1 x = some r₁ ∧
        evaln (bitAnswers (p.2 ++ τC)) k₂ (ofNat (Code × Code) n).2 x = some r₂ ∧
        r₁.output ≠ r₂.output := by
  classical
  have hspec :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨_, _, _, _, _, _, _, ?_, ?_, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  · unfold step
    dsimp only
    rw [dite_eq_left h]
    exact List.prefix_append _ _
  · unfold step
    dsimp only
    rw [dite_eq_left h]
    exact List.prefix_append _ _

/-- Along any chain whose stage-`n` extension is compatible with the first `n` columns of `A` and
has positive length, every coordinate at or above `(σ n).length` in a column `j < n` matches
`A j` in `bitLimit σ`. -/
private theorem mem_bitLimit_iff_of_column {A : ℕ → Set ℕ} {σ : ℕ → List Bool}
    (hσ : ∀ n, ∃ τ, σ (n + 1) = σ n ++ τ ∧ Compatible A n (σ n) τ ∧ 0 < τ.length)
    {n z : ℕ} (hz : (σ n).length ≤ z) (hcol : z.unpair.2 < n) :
    z ∈ bitLimit σ ↔ z.unpair.1 ∈ A z.unpair.2 := by
  classical
  have hpref : ∀ m, σ m <+: σ (m + 1) := fun m => by
    obtain ⟨τ, hτ, -, -⟩ := hσ m
    exact hτ ▸ List.prefix_append _ _
  have hstrict : StrictMono fun m => (σ m).length := strictMono_nat_of_lt_succ fun m => by
    obtain ⟨τ, hτ, -, hpos⟩ := hσ m
    rw [hτ, List.length_append]
    omega
  have hex : ∃ k, z < (σ k).length := ⟨z + 1, (Nat.lt_succ_self z).trans_le (hstrict.id_le _)⟩
  let k := Nat.find hex
  have hk_gt : z < (σ k).length := Nat.find_spec hex
  have hnk : n < k := by
    by_contra hle
    exact (not_lt_of_ge hz) (hk_gt.trans_le (hstrict.monotone (not_lt.1 hle)))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnm : n ≤ m := by omega
  have hm_le : (σ m).length ≤ z := not_lt.1 (Nat.find_min hex (by omega : m < k))
  obtain ⟨τ, hτ, hcompat, -⟩ := hσ m
  have hlen : z < (σ (m + 1)).length := by
    change z < (σ m.succ).length
    rw [← hm]
    exact Nat.find_spec hex
  rw [hτ] at hlen
  have hi : z - (σ m).length < τ.length := by rw [List.length_append] at hlen; omega
  rw [mem_bitLimit_iff_getElem?_of_lt hpref (by rwa [hτ]), hτ,
    List.getElem?_append_right hm_le, List.getElem?_eq_getElem hi, Option.some.injEq]
  have hidx : (σ m).length + (z - (σ m).length) = z := Nat.add_sub_of_le hm_le
  simpa only [hidx] using hcompat (z - (σ m).length) hi (by rw [hidx]; exact hcol.trans_le hnm)

/-- Every set `A j` is Turing reducible to the limit set of a compatible growing chain, because its
characteristic function differs from the `j`-th column of the limit set on only finitely many
inputs. -/
private theorem oracle_turingReducible_bitLimit {A : ℕ → Set ℕ} {σ : ℕ → List Bool}
    (hσ : ∀ n, ∃ τ, σ (n + 1) = σ n ++ τ ∧ Compatible A n (σ n) τ ∧ 0 < τ.length) (j : ℕ) :
    (A j).oracle ≤ᵀ (bitLimit σ).oracle := by
  let S : Set ℕ := (Nat.pair · j) ⁻¹' bitLimit σ
  have hagree : ∀ x, (σ (j + 1)).length ≤ x → (x ∈ S ↔ x ∈ A j) := by
    intro x hx
    have hpair : (σ (j + 1)).length ≤ Nat.pair x j := hx.trans (Nat.left_le_pair x j)
    have hmem := mem_bitLimit_iff_of_column hσ hpair (by simp : (Nat.pair x j).unpair.2 < j + 1)
    simpa [S] using hmem
  have hD₁ : (S \ A j).Finite :=
    (Set.finite_Iio (σ (j + 1)).length).subset fun x hx =>
      lt_of_not_ge fun hge => hx.2 ((hagree x hge).1 hx.1)
  have hD₂ : (A j \ S).Finite :=
    (Set.finite_Iio (σ (j + 1)).length).subset fun x hx =>
      lt_of_not_ge fun hge => hx.2 ((hagree x hge).2 hx.1)
  have heq : A j = (S ∩ (S \ A j)ᶜ) ∪ (A j \ S) := by
    ext x
    by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A j <;> simp [hxS, hxA]
  have hS : S.oracle ≤ᵀ (bitLimit σ).oracle :=
    (bitLimit σ).oracle_preimage_turingReducible
      (Primrec₂.natPair.comp Primrec.id (Primrec.const j)).to_comp
  rw [heq]
  exact Set.union_turingReducible
    (hS.inter_oracle (hD₁.primrecPred.computablePred.not.oracle_turingReducible _))
    (hD₂.primrecPred.computablePred.oracle_turingReducible _)

/-- Given an oracle-computable predicate on binary suffixes, searching over decoded `(τ, k)` pairs
for a suffix satisfying the predicate on which `c` halts against `σB ++ τ` is binary computable in
the same oracle. -/
private theorem computableIn₂_probe {O : ℕ →. ℕ} {f : List Bool → Bool}
    (hf : ComputableIn {O} f) (σB : List Bool) (c : Code) :
    ComputableIn₂ {O} fun (x m : ℕ) =>
      (decode (α := List Bool × ℕ) m).bind fun p =>
        cond (f p.1) ((evaln (bitAnswers (σB ++ p.1)) p.2 c x).map Halt.output) none := by
  have hdec : ComputableIn {O} fun q : ℕ × ℕ => decode (α := List Bool × ℕ) q.2 :=
    (Primrec.decode.comp Primrec.snd).computableIn
  have hchk : ComputableIn {O} fun r : (ℕ × ℕ) × (List Bool × ℕ) => f r.2.1 :=
    hf.comp (Primrec.fst.comp Primrec.snd).computableIn
  have hev_prim : Primrec fun r : (ℕ × ℕ) × (List Bool × ℕ) =>
      (evaln (bitAnswers (σB ++ r.2.1)) r.2.2 c r.1.1).map Halt.output :=
    Primrec.option_map
      (primrec_evaln_bitAnswers.comp <|
        (Primrec.list_append.comp (Primrec.const σB) (Primrec.fst.comp Primrec.snd)).pair <|
          (Primrec.snd.comp Primrec.snd).pair <|
            (Primrec.const c).pair (Primrec.fst.comp Primrec.fst))
      (Halt.primrec_output.comp Primrec.snd).to₂
  have hcond_prim : Primrec fun p : Bool × Option ℕ => cond p.1 p.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  have hcond_body : ComputableIn {O} fun r : (ℕ × ℕ) × (List Bool × ℕ) =>
      cond (f r.2.1)
        ((evaln (bitAnswers (σB ++ r.2.1)) r.2.2 c r.1.1).map Halt.output) none :=
    hcond_prim.computableIn.comp (hchk.pair hev_prim.computableIn)
  exact hdec.option_bind hcond_body

/-- If no compatible extensions of `σB` and `σC` make `c` and `d` disagree, then any set `X`
computed by `c` from `B` and by `d` from `C` is computable from `A n` (assuming `A n` computes all
earlier columns `A j`, `j < n`). -/
private theorem turingReducible_of_not_splits {A : ℕ → Set ℕ} {B C X : Set ℕ}
    {n : ℕ} {c d : Code} {σB σC : List Bool}
    (hA : ∀ j < n, (A j).oracle ≤ᵀ (A n).oracle)
    (hB_ext : B.ExtendsBits σB) (hC_ext : C.ExtendsBits σC)
    (hB_col : ∀ z, σB.length ≤ z → z.unpair.2 < n → (z ∈ B ↔ z.unpair.1 ∈ A z.unpair.2))
    (hC_col : ∀ z, σC.length ≤ z → z.unpair.2 < n → (z ∈ C ↔ z.unpair.1 ∈ A z.unpair.2))
    (hns : ¬Splits A n c d σB σC)
    (hc : eval B.oracle c = X.oracle) (hd : eval C.oracle d = X.oracle) :
    X.oracle ≤ᵀ (A n).oracle := by
  classical
  let probe (x m : ℕ) : Option ℕ :=
    (decode (α := List Bool × ℕ) m).bind fun p =>
      cond (checkCompatPrefix A n σB p.1 p.1.length)
        ((evaln (bitAnswers (σB ++ p.1)) p.2 c x).map Halt.output) none
  let search (x : ℕ) : Part ℕ := Nat.rfindOpt (probe x)
  have hprobe_comp : ComputableIn₂ {(A n).oracle} probe :=
    computableIn₂_probe (computableIn_checkCompat σB hA) σB c
  have hsearch_rec : RecursiveIn {(A n).oracle} search := RecursiveIn.rfindOpt hprobe_comp
  refine hsearch_rec.of_eq fun x => ?_
  have hXval : X.indicator 1 x ∈ eval B.oracle c x := by simp [hc]
  have hXvalC : X.indicator 1 x ∈ eval C.oracle d x := by simp [hd]
  rw [X.oracle_apply, Part.eq_some_iff]
  obtain ⟨τB₀, k₁₀, r₁₀, hB₀, hk₁₀, hout₁₀⟩ :=
    exists_append_evaln_bitAnswers_of_mem_eval_oracle hB_ext hXval
  have hdom : (search x).Dom := by
    refine Nat.rfindOpt_dom.2 ⟨encode (τB₀, k₁₀), X.indicator 1 x, ?_⟩
    have hc₀ : checkCompatPrefix A n σB τB₀ τB₀.length = true :=
      checkCompatPrefix_length_eq_true_iff.2 (compatible_of_extendsBits hB₀ hB_col)
    simp [probe, hc₀, hk₁₀, hout₁₀]
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec hy
  simp only [Option.mem_def, probe, Option.bind_eq_some_iff] at hm
  obtain ⟨⟨τB, k₁⟩, -, hbody⟩ := hm
  cases hck : checkCompatPrefix A n σB τB τB.length with
  | false => simp [hck] at hbody
  | true =>
    simp only [hck, Bool.cond_true, Option.map_eq_some_iff] at hbody
    obtain ⟨r₁, hr₁, rfl⟩ := hbody
    have hcompB : Compatible A n σB τB := checkCompatPrefix_length_eq_true_iff.1 hck
    obtain ⟨τC, k₂, r₂, hCτ, hr₂, hout₂⟩ :=
      exists_append_evaln_bitAnswers_of_mem_eval_oracle hC_ext hXvalC
    have hcompC : Compatible A n σC τC := compatible_of_extendsBits hCτ hC_col
    have heq : r₁.output = X.indicator 1 x := by
      by_contra hne
      exact hns ⟨x, τB, τC, k₁, k₂, r₁, r₂, hcompB, hcompC, hr₁, hr₂, hout₂ ▸ hne⟩
    exact heq ▸ hy

/-- Every monotone sequence of set degrees has an exact pair. -/
private theorem exists_isExactPair_of_monotone {a : ℕ → SetDegree} (ha : Monotone a) :
    ∃ b c : SetDegree, IsExactPair a b c := by
  classical
  let A (n : ℕ) : Set ℕ := (of_surjective (a n)).choose
  have hA_eq (n : ℕ) : of (A n) = a n := (of_surjective (a n)).choose_spec
  let σB (n : ℕ) : List Bool := (stages A n).1
  let σC (n : ℕ) : List Bool := (stages A n).2
  have hσB : ∀ n, ∃ τ, σB (n + 1) = σB n ++ τ ∧ Compatible A n (σB n) τ ∧ 0 < τ.length :=
    fun n => (step_spec A n (stages A n)).1
  have hσC : ∀ n, ∃ τ, σC (n + 1) = σC n ++ τ ∧ Compatible A n (σC n) τ ∧ 0 < τ.length :=
    fun n => (step_spec A n (stages A n)).2
  have hprefB : ∀ n, σB n <+: σB (n + 1) := fun n =>
    let ⟨_, hτ, _, _⟩ := hσB n; hτ ▸ List.prefix_append _ _
  have hprefC : ∀ n, σC n <+: σC (n + 1) := fun n =>
    let ⟨_, hτ, _, _⟩ := hσC n; hτ ▸ List.prefix_append _ _
  refine ⟨of (bitLimit σB), of (bitLimit σC), ?_⟩
  rw [show a = fun n => of (A n) from funext fun n => (hA_eq n).symm, isExactPair_of_iff]
  intro X
  refine ⟨fun ⟨hXB, hXC⟩ => ?_, fun ⟨n, hn⟩ =>
    ⟨hn.trans (oracle_turingReducible_bitLimit hσB n),
      hn.trans (oracle_turingReducible_bitLimit hσC n)⟩⟩
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hXB
  obtain ⟨d, hd⟩ := Code.turingReducible_iff_exists_code.1 hXC
  let n := encode (c, d)
  have hcd : ofNat (Code × Code) n = (c, d) := ofNat_encode (c, d)
  refine ⟨n, ?_⟩
  by_cases hsp : Splits A n c d (σB n) (σC n)
  · obtain ⟨x, τB, τC, k₁, k₂, r₁, r₂, hprefB', hprefC', hr₁, hr₂, hne⟩ :=
      step_split_spec A n (stages A n) (by rwa [hcd])
    rw [hcd] at hr₁ hr₂
    have h₁ := mem_eval_oracle_of_evaln_bitAnswers
      ((extendsBits_bitLimit hprefB (n + 1)).of_prefix hprefB') hr₁
    have h₂ := mem_eval_oracle_of_evaln_bitAnswers
      ((extendsBits_bitLimit hprefC (n + 1)).of_prefix hprefC') hr₂
    exact (hne (Part.mem_unique (hc ▸ h₁) (hd ▸ h₂))).elim
  · exact turingReducible_of_not_splits
      (fun j hj => of_le_of.1 (by rw [hA_eq j, hA_eq n]; exact ha hj.le))
      (extendsBits_bitLimit hprefB n) (extendsBits_bitLimit hprefC n)
      (fun _ hz hcol => mem_bitLimit_iff_of_column hσB hz hcol)
      (fun _ hz hcol => mem_bitLimit_iff_of_column hσC hz hcol)
      hsp hc hd

end Construction

/-- A sequence of set degrees has an exact pair if and only if it is upward directed. -/
theorem exists_isExactPair_iff_directed {a : ℕ → SetDegree} :
    (∃ b c : SetDegree, IsExactPair a b c) ↔ Directed (· ≤ ·) a := by
  constructor
  · rintro ⟨b, c, hbc⟩ i j
    obtain ⟨k, hk⟩ := hbc.exists_le (sup_le (hbc.le_left i) (hbc.le_left j))
      (sup_le (hbc.le_right i) (hbc.le_right j))
    exact ⟨k, le_sup_left.trans hk, le_sup_right.trans hk⟩
  · intro ha
    let idx : ℕ → ℕ := Nat.rec 0 fun n m => (ha m (n + 1)).choose
    have hidx_mono : Monotone fun n => a (idx n) :=
      monotone_nat_of_le_succ fun n => (ha (idx n) (n + 1)).choose_spec.1
    have hle_idx : ∀ n, a n ≤ a (idx n) := fun n => by
      cases n with
      | zero => exact le_rfl
      | succ n => exact (ha (idx n) (n + 1)).choose_spec.2
    obtain ⟨b, c, hbc⟩ := exists_isExactPair_of_monotone hidx_mono
    refine ⟨b, c, isExactPair_iff.2 fun x => ⟨fun hx => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
    · obtain ⟨n, hn⟩ := hbc.exists_le hx.1 hx.2
      exact ⟨idx n, hn⟩
    · exact ⟨(hn.trans (hle_idx n)).trans (hbc.le_left n),
        (hn.trans (hle_idx n)).trans (hbc.le_right n)⟩

/-- **Spector's exact pair theorem.** Every monotone sequence of set degrees has an exact pair:
two set degrees whose common lower bounds are exactly the degrees lying below some term of the
sequence. -/
theorem exists_isExactPair {a : ℕ → SetDegree} (ha : Monotone a) :
    ∃ b c : SetDegree, IsExactPair a b c :=
  exists_isExactPair_iff_directed.2 fun i j =>
    ⟨max i j, ha (le_max_left _ _), ha (le_max_right _ _)⟩

/-- An order ideal of set degrees is the set of common lower bounds of two set degrees if and only
if it is countable. -/
theorem exists_lowerBounds_eq_iff_countable {I : Order.Ideal SetDegree} :
    (∃ b c : SetDegree, lowerBounds {b, c} = (I : Set SetDegree)) ↔
      (I : Set SetDegree).Countable := by
  constructor
  · rintro ⟨b, c, hbc⟩
    refine (countable_Iic b).mono fun x hx => ?_
    rw [← hbc] at hx
    exact hx (Set.mem_insert b {c})
  · intro hI
    obtain ⟨f, hf⟩ := hI.exists_eq_range I.nonempty
    obtain ⟨b, c, hbc⟩ := exists_isExactPair (partialSups f).monotone
    have hfmem : ∀ k, f k ∈ I := fun k => by
      rw [← SetLike.mem_coe, hf]
      exact Set.mem_range_self k
    have hmem : ∀ n, partialSups f n ∈ I := by
      intro n
      induction n with
      | zero =>
        rw [partialSups_zero]
        exact hfmem 0
      | succ n ih =>
        rw [show n + 1 = Order.succ n from rfl, partialSups_succ]
        exact Order.Ideal.sup_mem ih (hfmem (n + 1))
    refine ⟨b, c, ?_⟩
    rw [isExactPair_iff_lowerBounds.1 hbc]
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, SetLike.mem_coe]
    constructor
    · rintro ⟨n, hn⟩
      exact I.lower hn (hmem n)
    · intro hx
      obtain ⟨n, rfl⟩ := Set.mem_range.1 (by rw [← hf]; exact hx)
      exact ⟨n, le_partialSups f n⟩

/-- No upward directed sequence of set degrees without a greatest term has a least upper bound. -/
theorem not_isLUB_range_of_directed {a : ℕ → SetDegree} (ha : Directed (· ≤ ·) a)
    (hng : ∀ d, ¬IsGreatest (Set.range a) d) (u : SetDegree) :
    ¬IsLUB (Set.range a) u := by
  obtain ⟨b, c, hbc⟩ := exists_isExactPair_iff_directed.2 ha
  exact hbc.not_isLUB hng u

/-- No strictly increasing sequence of set degrees has a least upper bound. -/
theorem not_isLUB_range_of_strictMono {a : ℕ → SetDegree} (ha : StrictMono a) (u : SetDegree) :
    ¬IsLUB (Set.range a) u := by
  refine not_isLUB_range_of_directed
    (fun i j => ⟨max i j, ha.monotone (le_max_left _ _), ha.monotone (le_max_right _ _)⟩) ?_ u
  rintro _ ⟨⟨n, rfl⟩, hmax⟩
  exact (ha n.lt_succ_self).not_ge (hmax ⟨n + 1, rfl⟩)

/-- Some pair of set degrees (an exact pair for the iterated jumps of `⊥`) has no greatest lower
bound in `SetDegree`. -/
theorem exists_not_isGLB : ∃ b c : SetDegree, ∀ g : SetDegree, ¬IsGLB {b, c} g := by
  have hsm := strictMono_iterate_jump ⊥
  obtain ⟨b, c, hbc⟩ := exists_isExactPair hsm.monotone
  refine ⟨b, c, hbc.not_isGLB ?_⟩
  rintro _ ⟨⟨n, rfl⟩, hmax⟩
  exact (hsm n.lt_succ_self).not_ge (hmax ⟨n + 1, rfl⟩)

/-- **The set degrees are not a lattice**: no binary operation gives greatest lower bounds. -/
theorem not_exists_inf :
    ¬∃ inf : SetDegree → SetDegree → SetDegree, ∀ b c, IsGLB {b, c} (inf b c) := by
  rintro ⟨inf, hinf⟩
  obtain ⟨b, c, h⟩ := exists_not_isGLB
  exact h _ (hinf b c)

end TauCeti.SetDegree
