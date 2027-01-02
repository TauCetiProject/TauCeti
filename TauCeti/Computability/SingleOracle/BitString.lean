/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Comparable
public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Agreement
public import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.List.Infix

/-!
# Finite binary oracle strings, forcing alternatives, and growing bit chains

In finite-extension constructions of sets `A ⊆ ℕ`, a stage specifies a finite binary initial
segment `σ : List Bool` of a characteristic function rather than a finite set: coordinates below
`σ.length` have committed membership bits, while coordinates at or above `σ.length` are still
uncommitted and supply `none` (no answer) to bounded oracle evaluations. Returning `none` beyond
`σ.length`, rather than `some 0`, ensures that a computation succeeding against `σ` genuinely reads
only committed coordinates and therefore persists on *every* total set extending `σ`.

This file develops the three components of that finite-extension machinery:

1. **Set extensions, bounded evaluation against binary strings, and parity-join answers.**
   `Set.ExtendsBits A σ` asserts that `A` agrees with `σ` below `σ.length`, and
   `TauCeti.Oracle.Single.Code.bitAnswers σ` turns `σ` into partial oracle answers
   `(σ[z]?).map Bool.toNat`. A successful run against `bitAnswers σ` has use at most `σ.length`,
   persists under prefix extension of `σ`, and computes a value of `eval A.oracle` for every set
   `A` extending `σ`; conversely, every value of `eval A.oracle` is already witnessed by some
   finite binary extension of `σ` consistent with `A`. For relativized constructions against a
   total oracle `X`, `TauCeti.Oracle.Single.Code.prefixJoinAnswers X σ` places `bitAnswers σ` on
   even addresses and `setAnswers X` on odd addresses, agreeing with `setAnswers (A.join X)` below
   `2 * σ.length` whenever `A` extends `σ` and remaining uniformly `X`-computable.
2. **The extension-or-permanent-divergence alternative and effective search.** For a program `c`,
   input `x`, and string `β`, `HasConvergentExt c x β` asserts that some finite binary extension
   `β ++ δ` makes `evaln` halt on `x`. Either such an extension exists—forcing a single output on
   every set extending `β ++ δ`—or `eval Y.oracle c x = Part.none` for *every* set `Y` extending
   `β` (`exists_prefix_mem_eval_or_forall_eval_eq_none`). Unbounded search `findConvergentExt` via
   `Nat.rfindOpt` makes witness extraction partial recursive (`partrec_findConvergentExt`) and
   shows that `HasConvergentExt` is c.e. (`rePred_hasConvergentExt`).
3. **Coherent growing chains of binary strings.** Given a prefix-monotone sequence
   `σs : ℕ → List Bool` covering every coordinate, the partial union `bitChainOracle σs` is total
   (`Dom = Set.univ`) and equals `(bitLimit σs).oracle`, `bitLimit σs` is the unique set in
   `Set ℕ` extending every stage `σs s`, and `O`-computability of `σs` gives `O`-computability of
   `bitLimit σs`.

## Main definitions

* `TauCeti.joinBitsList`: primitive recursive interleaving of a finite oracle-bit list and a binary
  string, parameterized by which side occupies even indices.
* `Set.ExtendsBits`: a set `A ⊆ ℕ` agrees with a finite binary string `σ : List Bool` below
  `σ.length`.
* `Set.joinBits`: the finite binary string interleaving a word `w : List Bool` at even indices with
  the characteristic bits of an oracle `X : Set ℕ` at odd indices.
* `Set.oracleJoinBits`: the parity-reversed counterpart of `Set.joinBits`, interleaving the
  characteristic bits of an oracle `C : Set ℕ` at even indices with a word `w : List Bool` at odd
  indices (matching `C.join G` when `G` extends `w`).
* `TauCeti.Oracle.Single.Code.bitAnswers`: partial `0`/`1` oracle answers of a `List Bool`,
  answering `none` beyond `σ.length`.
* `TauCeti.Oracle.Single.Code.prefixJoinAnswers`: partial oracle answers for the parity join of
  a finite binary prefix `σ` (even addresses) with a set oracle `X` (odd addresses).
* `TauCeti.Oracle.Single.Code.HasConvergentExt`: existence of a finite binary extension of `β` on
  which `c` halts at `x`.
* `TauCeti.Oracle.Single.Code.findConvergentExt`: partial recursive search returning a convergent
  extension `δ` together with its `Halt` record.
* `List.evenBits`: even-index projection of complete pairs from a bit string.
* `TauCeti.bitLimit`: the limit set `{x | ∃ s, (σs s)[x]? = some true}` of a chain of bit strings.
* `TauCeti.bitChainOracle`: the partial oracle `fun x => Nat.rfindOpt fun s => bitAnswers (σs s) x`
  formed by taking the first stage defining coordinate `x`.

## Main results

* `Set.ExtendsBits.prefix_of_length_le`, `Set.ExtendsBits.not_incompRel_prefix`,
  `TauCeti.getElem_joinBitsList`, `TauCeti.primrec₂_joinBitsList`, `Set.joinBits`,
  `Set.length_joinBits`, `Set.getElem_joinBits`, `Set.getElem_joinBits_two_mul`,
  `Set.getElem_joinBits_two_mul_add_one_eq_true_iff`, `Set.joinBits_prefix_joinBits`,
  `Set.computableIn_joinBits_of_indicator`, `Set.joinBitsList_false_range_map_indicator`,
  `Set.ExtendsBits.join_joinBits`, `Set.computableIn_joinBits`, `Set.oracleJoinBits`,
  `Set.length_oracleJoinBits`, `Set.getElem_oracleJoinBits`,
  `Set.getElem_oracleJoinBits_two_mul_eq_true_iff`,
  `Set.getElem_oracleJoinBits_two_mul_add_one`, `Set.ExtendsBits.join_oracleJoinBits`,
  `Set.oracleJoinBits_prefix_oracleJoinBits`, `Set.computableIn_oracleJoinBits_of_indicator`,
  `Set.computableIn_oracleJoinBits`: prefix compatibility of binary extensions and both parity
  orientations of finite interleaved join strings with their length, indexing, prefix, extension,
  and relative computability laws.
* `TauCeti.Oracle.Single.Code.evaln_bitAnswers_use_le_length`,
  `TauCeti.Oracle.Single.Code.evaln_bitAnswers_of_prefix`,
  `TauCeti.Oracle.Single.Code.agreesAt_bitAnswers_of_prefix_of_le`,
  `TauCeti.Oracle.Single.Code.mem_eval_oracle_of_evaln_bitAnswers`,
  `TauCeti.Oracle.Single.Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle`,
  `Set.ExtendsBits.notMem_eval_indicator_of_agreesAt_compl`,
  `TauCeti.Oracle.Single.Code.exists_forall_agreesAt_bitAnswers_of_mem_eval`,
  `TauCeti.Oracle.Single.Code.exists_le_forall_agreesAt_joinBits_of_mem_eval`,
  `TauCeti.Oracle.Single.Code.computableIn_evaln_bitAnswers_oracleJoinBits`: use bound,
  persistence of evaluation and agreement, soundness, completeness, join-prefix indicator
  disagreement/extraction, and oracle-relative computability of bounded evaluation on binary
  oracle strings.
* `TauCeti.Oracle.Single.Code.prefixJoinAnswers_two_mul`,
  `TauCeti.Oracle.Single.Code.prefixJoinAnswers_two_mul_add_one`,
  `TauCeti.Oracle.Single.Code.prefixJoinAnswers_of_prefix`,
  `TauCeti.Oracle.Single.Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits`,
  `TauCeti.Oracle.Single.Code.computableIn₂_prefixJoinAnswers`: even/odd evaluation, prefix
  persistence, agreement with a total parity join, and `X`-computability of partial parity-join
  answers.
* `TauCeti.Oracle.Single.Code.exists_prefix_mem_eval_or_forall_eval_eq_none`: the
  **extension-or-permanent-divergence alternative**.
* `TauCeti.Oracle.Single.Code.partrec_findConvergentExt`,
  `TauCeti.Oracle.Single.Code.rePred_hasConvergentExt`,
  `TauCeti.Oracle.Single.Code.rePred_exists_isSome_evaln_bitAnswers`,
  `ComputableIn.cond_evaln_bitAnswers_output`: effectivity of
  convergent-extension search, halting against a fixed string, and filtered bounded evaluation of
  one encoded candidate extension.
* `TauCeti.Oracle.Single.Code.evaln_prefixJoinAnswers_of_prefix`,
  `TauCeti.Oracle.Single.Code.evaln_setAnswers_join_of_evaln_prefixJoinAnswers`,
  `TauCeti.Oracle.Single.Code.evaln_prefixJoinAnswers_of_evaln_setAnswers_join`: bounded-run
  persistence and transfer between `prefixJoinAnswers` and `setAnswers (A.join X)`.
* `List.length_evenBits`, `List.getElem_evenBits`, `List.evenBits_prefix_of_prefix`,
  `List.primrec_evenBits`, `Set.evenBits_joinBits`: laws for `List.evenBits`.
* `TauCeti.dom_bitChainOracle_iff`, `TauCeti.dom_bitChainOracle_eq_univ_iff`,
  `TauCeti.bitChainOracle_eq_oracle_bitLimit`, `TauCeti.forall_extendsBits_iff_eq_bitLimit`,
  `TauCeti.recursiveIn_bitChainOracle`, `TauCeti.turingReducible_bitLimit_of_computableIn`:
  totality, uniqueness, and Turing reducibility of the limit of a coherent covering bit chain.

## References

* S. C. Kleene and E. L. Post, *The upper semi-lattice of degrees of recursive unsolvability*,
  Ann. of Math. (2) **59** (1954), 379–407.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter VI.1.
-/

public section

open Encodable Primrec

/-! ### Finite interleaved join strings -/

namespace TauCeti

/-- Primitive recursive interleaving of a finite oracle-bit list `l` and a binary string `w` to
length `2 * w.length`. When `oracleFirst = true`, oracle bits occupy even indices and `w` occupies
odd indices; when `oracleFirst = false`, `w` occupies even indices and oracle bits occupy odd
indices. -/
def joinBitsList (oracleFirst : Bool) (l : List ℕ) (w : List Bool) : List Bool :=
  if oracleFirst then
    (l.map (· == 1)).interleaveGetD w (2 * w.length) false
  else
    w.interleaveGetD (l.map (· == 1)) (2 * w.length) false

/-- The length of `joinBitsList oracleFirst l w` is `2 * w.length`. -/
@[simp]
theorem length_joinBitsList (oracleFirst : Bool) (l : List ℕ) (w : List Bool) :
    (joinBitsList oracleFirst l w).length = 2 * w.length := by
  cases oracleFirst <;> simp [joinBitsList]

/-- Coordinatewise characterization of `joinBitsList`. -/
theorem getElem_joinBitsList (oracleFirst : Bool) (l : List ℕ) (w : List Bool) {z : ℕ}
    (hz : z < (joinBitsList oracleFirst l w).length) :
    (joinBitsList oracleFirst l w)[z] =
      if z % 2 = 0 then
        if oracleFirst then l.getD (z / 2) 0 == 1
        else w[z / 2]'(by rw [length_joinBitsList] at hz; omega)
      else
        if oracleFirst then w[z / 2]'(by rw [length_joinBitsList] at hz; omega)
        else l.getD (z / 2) 0 == 1 := by
  have hw : z / 2 < w.length := by rw [length_joinBitsList] at hz; omega
  have hmap : (l.map (· == 1)).getD (z / 2) false = (l.getD (z / 2) 0 == 1) := by
    simpa using List.getD_map (l := l) (n := z / 2) (d := 0) (f := (· == 1))
  cases oracleFirst
  · simp only [joinBitsList, Bool.false_eq_true, ↓reduceIte] at hz ⊢
    rw [List.getElem_interleaveGetD _ _ _ _ hz, hmap, List.getD_eq_getElem _ _ hw]
  · simp only [joinBitsList, ↓reduceIte] at hz ⊢
    rw [List.getElem_interleaveGetD _ _ _ _ hz, hmap, List.getD_eq_getElem _ _ hw]

/-- `joinBitsList oracleFirst` is primitive recursive in the oracle-bit prefix and word. -/
theorem primrec₂_joinBitsList (oracleFirst : Bool) : Primrec₂ (joinBitsList oracleFirst) := by
  have horacle : Primrec fun p : List ℕ × List Bool => p.1.map (· == 1) :=
    list_map fst (Primrec.beq.comp snd (const 1)).to₂
  have hlen : Primrec fun p : List ℕ × List Bool => 2 * p.2.length :=
    nat_mul.comp (const 2) (list_length.comp snd)
  cases oracleFirst
  · exact (list_interleaveGetD.comp (pair snd (pair horacle (pair hlen (const false))))).to₂.of_eq
      fun _ _ => by simp [joinBitsList]
  · exact (list_interleaveGetD.comp (pair horacle (pair snd (pair hlen (const false))))).to₂.of_eq
      fun _ _ => by simp [joinBitsList]

/-- Supplying a prefix of any length `m ≥ w.length` gives the same interleaved string
as supplying the prefix of length `w.length`. -/
theorem joinBitsList_range_map_of_le (oracleFirst : Bool) {f : ℕ → ℕ} {m : ℕ}
    {w : List Bool} (hw : w.length ≤ m) :
    joinBitsList oracleFirst ((List.range m).map f) w =
      joinBitsList oracleFirst ((List.range w.length).map f) w := by
  refine List.ext_getElem (by simp) fun z hz₁ hz₂ => ?_
  have hwz : z / 2 < w.length := by rw [length_joinBitsList] at hz₁; omega
  have hmz : z / 2 < m := hwz.trans_le hw
  rw [getElem_joinBitsList oracleFirst _ w hz₁, getElem_joinBitsList oracleFirst _ w hz₂]
  cases oracleFirst <;> split_ifs <;> simp [List.getD, hwz, hmz]

/-- Relative computability of `joinBitsList oracleFirst` applied to the indicator prefix of
length `w.length`, in any oracle computing `X.indicator 1`. -/
private theorem computableIn_joinBitsList_indicator (oracleFirst : Bool) {X : Set ℕ}
    {O : Set (ℕ →. ℕ)} (hX : ComputableIn O (X.indicator 1 : ℕ → ℕ)) :
    ComputableIn O fun w : List Bool =>
      joinBitsList oracleFirst ((List.range w.length).map (X.indicator 1)) w := by
  have hpref : ComputableIn O fun w : List Bool =>
      (List.range w.length).map (X.indicator (1 : ℕ → ℕ)) := by
    have hX' : ComputableIn₂ O fun (_ : ℕ) (z : ℕ) => X.indicator (1 : ℕ → ℕ) z :=
      hX.comp ComputableIn.snd
    have hrange : ComputableIn O fun n : ℕ => (List.range n).map (X.indicator (1 : ℕ → ℕ)) :=
      hX'.list_range_map.comp ((ComputableIn.const 0).pair ComputableIn.id)
    exact hrange.comp (Primrec.list_length (α := Bool)).computableIn
  have hres := ComputableIn.comp
    (f := fun p : List ℕ × List Bool => joinBitsList oracleFirst p.1 p.2)
    (g := fun w : List Bool => ((List.range w.length).map (X.indicator (1 : ℕ → ℕ)), w))
    (primrec₂_joinBitsList oracleFirst).computableIn (hpref.pair ComputableIn.id)
  exact hres

end TauCeti

/-! ### Sets extending finite binary strings -/

namespace Set

/-- A set `A : Set ℕ` **extends** a finite binary string `σ : List Bool` when membership in `A`
below `σ.length` agrees with the bits of `σ`: whenever `σ[z]? = some b`, `z ∈ A ↔ b = true`. -/
def ExtendsBits (A : Set ℕ) (σ : List Bool) : Prop :=
  ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, σ[z]? = some b → (z ∈ A ↔ b = true)

/-- Unfolding `Set.ExtendsBits`. -/
theorem extendsBits_def (A : Set ℕ) (σ : List Bool) :
    A.ExtendsBits σ ↔ ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, σ[z]? = some b → (z ∈ A ↔ b = true) :=
  Iff.rfl

/-- If `A` extends `σ` and `σ[z]? = some b`, then `z ∈ A ↔ b = true`. -/
theorem ExtendsBits.mem_iff {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : z ∈ A ↔ b = true :=
  hA hz

/-- If `A` extends `σ` and `z < σ.length`, then `z ∈ A ↔ σ[z] = true`. -/
theorem ExtendsBits.mem_iff_getElem {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} (hz : z < σ.length) : z ∈ A ↔ σ[z] = true :=
  hA (List.getElem?_eq_getElem hz)

/-- `A` extends `σ` exactly when membership in `A` at every index `z < σ.length` matches `σ[z]`. -/
theorem extendsBits_iff_getElem {A : Set ℕ} {σ : List Bool} :
    A.ExtendsBits σ ↔ ∀ (z : ℕ) (hz : z < σ.length), z ∈ A ↔ σ[z] = true := by
  constructor
  · intro h z hz
    exact h.mem_iff_getElem hz
  · intro h z b hz
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    exact h z hlt

/-- Every set extends the empty binary string. -/
@[simp]
theorem extendsBits_nil (A : Set ℕ) : A.ExtendsBits [] := by
  intro _ _ hz
  simp at hz

/-- If `A` extends `τ` and `σ` is a prefix of `τ`, then `A` extends `σ`. -/
theorem ExtendsBits.of_prefix {A : Set ℕ} {σ τ : List Bool} (hA : A.ExtendsBits τ)
    (hστ : σ <+: τ) : A.ExtendsBits σ := by
  intro z b hz
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  exact hA (List.prefix_iff_getElem?.1 hστ z hlt)

/-- Extending `σ ++ τ` means extending `σ` and agreeing with `τ` shifted by `σ.length`. -/
theorem extendsBits_append {A : Set ℕ} {σ τ : List Bool} :
    A.ExtendsBits (σ ++ τ) ↔
      A.ExtendsBits σ ∧ ∀ ⦃z : ℕ⦄ ⦃b : Bool⦄, τ[z]? = some b → (σ.length + z ∈ A ↔ b = true) := by
  constructor
  · intro h
    refine ⟨h.of_prefix (List.prefix_append σ τ), fun z b hz => h ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hz
  · rintro ⟨hσ, hτ⟩ z b hz
    by_cases hlt : z < σ.length
    · rw [List.getElem?_append_left hlt] at hz
      exact hσ hz
    · have hle : σ.length ≤ z := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hz
      have heq : σ.length + (z - σ.length) = z := Nat.add_sub_cancel' hle
      exact heq ▸ hτ hz

/-- Extending `σ ++ [b]` means extending `σ` and matching `b` at coordinate `σ.length`. -/
@[simp]
theorem extendsBits_concat {A : Set ℕ} {σ : List Bool} {b : Bool} :
    A.ExtendsBits (σ ++ [b]) ↔ A.ExtendsBits σ ∧ (σ.length ∈ A ↔ b = true) := by
  rw [extendsBits_append]
  refine and_congr_right fun _ => ⟨fun h => by simpa using h (z := 0) rfl, fun h z b' hz => ?_⟩
  cases z with
  | zero =>
    obtain rfl : b' = b := by simpa using hz.symm
    simpa using h
  | succ z => simp at hz

/-- Extending a singleton binary string `[b]` means matching `b` at coordinate `0`. -/
@[simp]
theorem extendsBits_singleton {A : Set ℕ} {b : Bool} :
    A.ExtendsBits [b] ↔ (0 ∈ A ↔ b = true) := by
  simpa using extendsBits_concat (A := A) (σ := []) (b := b)

/-- At an address where `σ[z]? = some b`, the characteristic function `A.indicator 1` of any set
`A` extending `σ` equals `b.toNat`. -/
theorem ExtendsBits.indicator_eq_toNat {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : A.indicator (1 : ℕ → ℕ) z = b.toNat := by
  have hmem := hA hz
  by_cases h : z ∈ A <;> cases b <;> simp_all

/-- At an address where `σ[z]? = some b`, the set oracle `A.oracle` of any set `A` extending `σ`
answers `Part.some b.toNat`. -/
theorem ExtendsBits.oracle_eq_some_toNat {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {z : ℕ} {b : Bool} (hz : σ[z]? = some b) : A.oracle z = Part.some b.toNat := by
  simp [hA.indicator_eq_toNat hz]

/-- The finite set `{z | σ[z]? = some true}` extends `σ`. -/
@[simp]
theorem extendsBits_setOf_getElem?_eq_some_true {σ : List Bool} :
    {z : ℕ | σ[z]? = some true}.ExtendsBits σ := by
  intro z b hz
  simp [hz]

/-- Every set `A` extends its length-`m` membership prefix `(List.range m).map (decide (· ∈ A))`. -/
theorem extendsBits_map_range (A : Set ℕ) [DecidablePred (· ∈ A)] (m : ℕ) :
    A.ExtendsBits ((List.range m).map fun z => decide (z ∈ A)) := by
  rw [extendsBits_iff_getElem]
  simp

/-- If `A` extends `σ` and `σ.length ≤ m`, then `σ` is a prefix of the length-`m` membership
prefix of `A`. -/
theorem ExtendsBits.prefix_map_range {A : Set ℕ} [DecidablePred (· ∈ A)] {σ : List Bool}
    (hA : A.ExtendsBits σ) {m : ℕ} (hm : σ.length ≤ m) :
    σ <+: (List.range m).map fun z => decide (z ∈ A) := by
  rw [List.prefix_iff_getElem?]
  intro z hz
  rw [List.getElem?_map, List.getElem?_range (hz.trans_le hm), Option.map_some, Option.some.injEq]
  exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (hA (List.getElem?_eq_getElem hz)))

/-- Two finite binary strings extended by the same set are ordered by prefix according to their
lengths. -/
theorem ExtendsBits.prefix_of_length_le {A : Set ℕ} {σ τ : List Bool}
    (hσ : A.ExtendsBits σ) (hτ : A.ExtendsBits τ) (hlen : σ.length ≤ τ.length) : σ <+: τ := by
  classical
  exact List.prefix_of_prefix_length_le (hσ.prefix_map_range hlen)
    (hτ.prefix_map_range le_rfl) hlen

/-- Two strings extended by the same set are never prefix-incomparable. -/
theorem ExtendsBits.not_incompRel_prefix {A : Set ℕ} {σ τ : List Bool}
    (hσ : A.ExtendsBits σ) (hτ : A.ExtendsBits τ) :
    ¬IncompRel (· <+: ·) σ τ := fun h => by
  rcases le_total σ.length τ.length with hl | hl
  · exact h.1 (hσ.prefix_of_length_le hτ hl)
  · exact h.2 (hτ.prefix_of_length_le hσ hl)

/-- The finite binary string of length `2 * w.length` interleaving `w` at even indices with the
characteristic bits of `X` at odd indices. -/
noncomputable def joinBits (X : Set ℕ) (w : List Bool) : List Bool :=
  TauCeti.joinBitsList false ((List.range w.length).map (X.indicator 1)) w

/-- The length of `X.joinBits w` is `2 * w.length`. -/
@[simp]
theorem length_joinBits (X : Set ℕ) (w : List Bool) : (X.joinBits w).length = 2 * w.length := by
  simp [joinBits]

/-- Coordinatewise characterization of `Set.joinBits`. -/
theorem getElem_joinBits {X : Set ℕ} {w : List Bool} {z : ℕ} (hz : z < (X.joinBits w).length) :
    (X.joinBits w)[z] =
      if z % 2 = 0 then w[z / 2]'(by rw [length_joinBits] at hz; omega)
      else X.indicator 1 (z / 2) == 1 := by
  have hw : z / 2 < w.length := by rw [length_joinBits] at hz; omega
  refine (TauCeti.getElem_joinBitsList false
    ((List.range w.length).map (X.indicator 1)) w hz).trans ?_
  by_cases hp : z % 2 = 0 <;> simp [hp, List.getD, hw]

/-- Even entries of `X.joinBits w` recover the bits of `w`. -/
@[simp]
theorem getElem_joinBits_two_mul {X : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i < (X.joinBits w).length) :
    (X.joinBits w)[2 * i] = w[i]'(by rw [length_joinBits] at hi; omega) := by
  rw [getElem_joinBits hi]
  simp

/-- Odd entries of `X.joinBits w` record membership in `X`. -/
@[simp]
theorem getElem_joinBits_two_mul_add_one_eq_true_iff {X : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i + 1 < (X.joinBits w).length) :
    (X.joinBits w)[2 * i + 1] = true ↔ i ∈ X := by
  rw [getElem_joinBits hi]
  have hdiv : (2 * i + 1) / 2 = i := by omega
  by_cases hX : i ∈ X <;> simp [hdiv, hX]

/-- If `A` extends `w`, then the parity join `A.join X` extends `X.joinBits w`. -/
theorem ExtendsBits.join_joinBits {A X : Set ℕ} {w : List Bool} (hA : A.ExtendsBits w) :
    (A.join X).ExtendsBits (X.joinBits w) := by
  rw [extendsBits_iff_getElem]
  intro z hz
  rw [getElem_joinBits hz, Set.mem_join]
  split_ifs with h
  · have hhalf : z / 2 < w.length := by rw [length_joinBits] at hz; omega
    simp [h, hA.mem_iff_getElem hhalf]
  · have hodd : z % 2 = 1 := by omega
    by_cases hX : z / 2 ∈ X <;> simp [hodd, hX]

/-- `Set.joinBits` preserves prefixes. -/
theorem joinBits_prefix_joinBits {X : Set ℕ} {u v : List Bool} (huv : u <+: v) :
    X.joinBits u <+: X.joinBits v := by
  have hv : {z : ℕ | v[z]? = some true}.ExtendsBits v := extendsBits_setOf_getElem?_eq_some_true
  exact (hv.of_prefix huv).join_joinBits.prefix_of_length_le hv.join_joinBits
    (by simpa using huv.length_le)

/-- `Set.joinBits X` is computable in any oracle computing `X.indicator 1`. -/
theorem computableIn_joinBits_of_indicator {X : Set ℕ} {O : Set (ℕ →. ℕ)}
    (hX : ComputableIn O (X.indicator 1 : ℕ → ℕ)) :
    ComputableIn O X.joinBits :=
  TauCeti.computableIn_joinBitsList_indicator false hX

/-- `Set.joinBits X` is computable relative to `{X.oracle}`. -/
theorem computableIn_joinBits (X : Set ℕ) : ComputableIn {X.oracle} X.joinBits :=
  computableIn_joinBits_of_indicator X.computableIn_indicator

/-- Supplying an indicator prefix of length `m ≥ w.length` to `joinBitsList false` gives
`X.joinBits w`. -/
theorem joinBitsList_false_range_map_indicator {X : Set ℕ} {m : ℕ} {w : List Bool}
    (hw : w.length ≤ m) :
    TauCeti.joinBitsList false ((List.range m).map (X.indicator 1)) w = X.joinBits w :=
  TauCeti.joinBitsList_range_map_of_le false hw

/-- The finite binary string of length `2 * w.length` interleaving the characteristic bits of `C`
at even indices with `w` at odd indices. This is the parity-reversed counterpart of `Set.joinBits`,
matching the parity join `C.join G` when `G` extends `w`. -/
noncomputable def oracleJoinBits (C : Set ℕ) (w : List Bool) : List Bool :=
  TauCeti.joinBitsList true ((List.range w.length).map (C.indicator 1)) w

/-- The length of `C.oracleJoinBits w` is `2 * w.length`. -/
@[simp]
theorem length_oracleJoinBits (C : Set ℕ) (w : List Bool) :
    (C.oracleJoinBits w).length = 2 * w.length := by
  simp [oracleJoinBits]

/-- Coordinatewise characterization of `Set.oracleJoinBits`. -/
theorem getElem_oracleJoinBits {C : Set ℕ} {w : List Bool} {z : ℕ}
    (hz : z < (C.oracleJoinBits w).length) :
    (C.oracleJoinBits w)[z] =
      if z % 2 = 0 then C.indicator 1 (z / 2) == 1
      else w[z / 2]'(by rw [length_oracleJoinBits] at hz; omega) := by
  have hw : z / 2 < w.length := by rw [length_oracleJoinBits] at hz; omega
  refine (TauCeti.getElem_joinBitsList true
    ((List.range w.length).map (C.indicator 1)) w hz).trans ?_
  by_cases hp : z % 2 = 0 <;> simp [hp, List.getD, hw]

/-- Even entries of `C.oracleJoinBits w` record membership in `C`. -/
@[simp]
theorem getElem_oracleJoinBits_two_mul_eq_true_iff {C : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i < (C.oracleJoinBits w).length) :
    (C.oracleJoinBits w)[2 * i] = true ↔ i ∈ C := by
  rw [getElem_oracleJoinBits hi]
  by_cases hC : i ∈ C <;> simp [hC]

/-- Odd entries of `C.oracleJoinBits w` recover the bits of `w`. -/
@[simp]
theorem getElem_oracleJoinBits_two_mul_add_one {C : Set ℕ} {w : List Bool} {i : ℕ}
    (hi : 2 * i + 1 < (C.oracleJoinBits w).length) :
    (C.oracleJoinBits w)[2 * i + 1] = w[i]'(by rw [length_oracleJoinBits] at hi; omega) := by
  rw [getElem_oracleJoinBits hi]
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [hdiv]

/-- If `G` extends `w`, then the parity join `C.join G` extends `C.oracleJoinBits w`. -/
theorem ExtendsBits.join_oracleJoinBits {C G : Set ℕ} {w : List Bool} (hG : G.ExtendsBits w) :
    (C.join G).ExtendsBits (C.oracleJoinBits w) := by
  rw [extendsBits_iff_getElem]
  intro z hz
  rw [getElem_oracleJoinBits hz, Set.mem_join]
  split_ifs with h
  · by_cases hC : z / 2 ∈ C <;> simp [h, hC]
  · have hhalf : z / 2 < w.length := by rw [length_oracleJoinBits] at hz; omega
    have hodd : z % 2 = 1 := by omega
    simp [hodd, hG.mem_iff_getElem hhalf]

/-- `Set.oracleJoinBits` preserves prefixes. -/
theorem oracleJoinBits_prefix_oracleJoinBits {C : Set ℕ} {u v : List Bool} (huv : u <+: v) :
    C.oracleJoinBits u <+: C.oracleJoinBits v := by
  have hv : {z : ℕ | v[z]? = some true}.ExtendsBits v := extendsBits_setOf_getElem?_eq_some_true
  exact (hv.of_prefix huv).join_oracleJoinBits.prefix_of_length_le hv.join_oracleJoinBits
    (by simpa using huv.length_le)

/-- `Set.oracleJoinBits C` is computable in any oracle computing `C.indicator 1`. -/
theorem computableIn_oracleJoinBits_of_indicator {C : Set ℕ} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn O C.oracleJoinBits :=
  TauCeti.computableIn_joinBitsList_indicator true hC

/-- `Set.oracleJoinBits C` is computable relative to `{C.oracle}`. -/
theorem computableIn_oracleJoinBits (C : Set ℕ) : ComputableIn {C.oracle} C.oracleJoinBits :=
  computableIn_oracleJoinBits_of_indicator C.computableIn_indicator

/-- Supplying an indicator prefix of length `m ≥ w.length` to `joinBitsList true` gives
`C.oracleJoinBits w`. -/
theorem joinBitsList_true_range_map_indicator {C : Set ℕ} {m : ℕ} {w : List Bool}
    (hw : w.length ≤ m) :
    TauCeti.joinBitsList true ((List.range m).map (C.indicator 1)) w = C.oracleJoinBits w :=
  TauCeti.joinBitsList_range_map_of_le true hw

end Set

/-! ### Bounded evaluation against binary strings and the forcing alternative -/

namespace TauCeti.Oracle.Single.Code

/-- The partial oracle answers supplied by a finite binary string `σ : List Bool`: `some b.toNat`
when `σ[z]? = some b`, and `none` for addresses `z ≥ σ.length`. -/
def bitAnswers (σ : List Bool) (z : ℕ) : Option ℕ :=
  (σ[z]?).map Bool.toNat

/-- Unfolding `bitAnswers`. -/
theorem bitAnswers_def (σ : List Bool) (z : ℕ) : bitAnswers σ z = (σ[z]?).map Bool.toNat :=
  (rfl)

/-- The empty binary string supplies no oracle answers. -/
theorem bitAnswers_nil (z : ℕ) : bitAnswers [] z = none :=
  (rfl)

/-- `bitAnswers σ z = none` iff `z` is at or beyond `σ.length`. -/
@[simp]
theorem bitAnswers_eq_none_iff {σ : List Bool} {z : ℕ} :
    bitAnswers σ z = none ↔ σ.length ≤ z := by
  simp [bitAnswers]

/-- Beyond `σ.length`, `bitAnswers σ` answers `none`. -/
@[simp]
theorem bitAnswers_eq_none_of_le {σ : List Bool} {z : ℕ} (hz : σ.length ≤ z) :
    bitAnswers σ z = none :=
  bitAnswers_eq_none_iff.2 hz

/-- Below `σ.length`, `bitAnswers σ` answers `some σ[z].toNat`. -/
@[simp]
theorem bitAnswers_of_lt {σ : List Bool} {z : ℕ} (hz : z < σ.length) :
    bitAnswers σ z = some σ[z].toNat := by
  simp [bitAnswers, hz]

/-- `bitAnswers σ z` is defined iff `z < σ.length`. -/
@[simp]
theorem isSome_bitAnswers (σ : List Bool) (z : ℕ) :
    (bitAnswers σ z).isSome = decide (z < σ.length) := by
  by_cases hz : z < σ.length
  · simp [hz]
  · simp [hz, Nat.le_of_not_lt hz]

/-- `bitAnswers σ z = some y` iff `σ` defines a bit `b` at `z` with `b.toNat = y`. -/
theorem bitAnswers_eq_some_iff {σ : List Bool} {z y : ℕ} :
    bitAnswers σ z = some y ↔ ∃ b : Bool, σ[z]? = some b ∧ b.toNat = y :=
  Option.map_eq_some_iff

/-- When `σ[z]? = some b`, `bitAnswers σ z = some b.toNat`. -/
theorem bitAnswers_of_getElem? {σ : List Bool} {z : ℕ} {b : Bool} (h : σ[z]? = some b) :
    bitAnswers σ z = some b.toNat := by
  simp [bitAnswers, h]

/-- Prefix extension preserves all answers below the shorter string's length. -/
theorem bitAnswers_of_prefix {σ τ : List Bool} (hστ : σ <+: τ) {z : ℕ} (hz : z < σ.length) :
    bitAnswers τ z = bitAnswers σ z := by
  have hget : τ[z]? = some σ[z] := List.prefix_iff_getElem?.1 hστ z hz
  simp [bitAnswers, hz, hget]

/-- If `A` extends `σ`, then `setAnswers A` agrees with `bitAnswers σ` below `σ.length`. -/
theorem setAnswers_eq_bitAnswers_of_extendsBits {A : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {z : ℕ} (hz : z < σ.length) :
    setAnswers A z = bitAnswers σ z := by
  rw [setAnswers_apply, bitAnswers_of_lt hz, hA.indicator_eq_toNat (List.getElem?_eq_getElem hz)]

/-- `bitAnswers` is primitive recursive in the binary string and the address. -/
theorem primrec₂_bitAnswers : Primrec₂ bitAnswers :=
  option_map list_getElem? (bool_toNat.comp snd).to₂

/-- Bounded evaluation against `bitAnswers σ` is primitive recursive in `σ`, the fuel, the program,
and the input. -/
theorem primrec_evaln_bitAnswers :
    Primrec fun p : List Bool × ℕ × Code × ℕ => evaln (bitAnswers p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evaln primrec₂_bitAnswers

/-- Bounded evaluation against `bitAnswers (C.oracleJoinBits ρ)` is computable in any oracle
computing `C.indicator 1`, uniformly in `ρ`, fuel, program, and input. -/
theorem computableIn_evaln_bitAnswers_oracleJoinBits {C : Set ℕ} {O : Set (ℕ →. ℕ)}
    (hC : ComputableIn O (C.indicator 1 : ℕ → ℕ)) :
    ComputableIn O fun p : List Bool × ℕ × Code × ℕ =>
      evaln (bitAnswers (C.oracleJoinBits p.1)) p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_evaln_bitAnswers.computableIn.comp <|
    ((Set.computableIn_oracleJoinBits_of_indicator hC).comp ComputableIn.fst).pair ComputableIn.snd

/-- Partial oracle answers for the parity join of a finite binary prefix `σ` (even addresses) with
a set oracle `X` (odd addresses). Addresses `2 * i` with `i ≥ σ.length` supply `none`. -/
noncomputable def prefixJoinAnswers (X : Set ℕ) (σ : List Bool) (z : ℕ) : Option ℕ :=
  if z % 2 = 0 then bitAnswers σ (z / 2) else setAnswers X (z / 2)

/-- Unfolding `prefixJoinAnswers`. -/
theorem prefixJoinAnswers_def (X : Set ℕ) (σ : List Bool) (z : ℕ) :
    prefixJoinAnswers X σ z =
      if z % 2 = 0 then bitAnswers σ (z / 2) else setAnswers X (z / 2) := by
  simp [prefixJoinAnswers]

/-- At an even address `2 * i`, `prefixJoinAnswers X σ` returns `bitAnswers σ i`. -/
@[simp]
theorem prefixJoinAnswers_two_mul (X : Set ℕ) (σ : List Bool) (i : ℕ) :
    prefixJoinAnswers X σ (2 * i) = bitAnswers σ i := by
  simp [prefixJoinAnswers]

/-- At an odd address `2 * i + 1`, `prefixJoinAnswers X σ` returns `setAnswers X i`. -/
@[simp]
theorem prefixJoinAnswers_two_mul_add_one (X : Set ℕ) (σ : List Bool) (i : ℕ) :
    prefixJoinAnswers X σ (2 * i + 1) = setAnswers X i := by
  simp [prefixJoinAnswers, Nat.mul_add_div]

/-- Prefix extension preserves all `prefixJoinAnswers` below `2 * σ.length`. -/
theorem prefixJoinAnswers_of_prefix {X : Set ℕ} {σ τ : List Bool} (hστ : σ <+: τ)
    {z : ℕ} (hz : z < 2 * σ.length) :
    prefixJoinAnswers X τ z = prefixJoinAnswers X σ z := by
  unfold prefixJoinAnswers
  split_ifs with h
  · exact bitAnswers_of_prefix hστ (by omega)
  · rfl

/-- If `A` extends `σ`, then `setAnswers (A.join X)` agrees with `prefixJoinAnswers X σ` below
`2 * σ.length`. -/
theorem setAnswers_join_eq_prefixJoinAnswers_of_extendsBits {A X : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {z : ℕ} (hz : z < 2 * σ.length) :
    setAnswers (A.join X) z = prefixJoinAnswers X σ z := by
  rw [prefixJoinAnswers_def, setAnswers_apply]
  split_ifs with h
  · have hlt : z / 2 < σ.length := by omega
    rw [bitAnswers_of_lt hlt, Option.some.injEq]
    have hmem : z ∈ A.join X ↔ σ[z / 2] = true := by
      rw [Set.mem_join]
      simpa [h] using hA.mem_iff_getElem hlt
    cases hb : σ[z / 2] <;> simp [hmem, hb]
  · rw [setAnswers_apply, Option.some.injEq]
    have hodd : z % 2 = 1 := by omega
    by_cases hX : z / 2 ∈ X <;> simp [Set.mem_join, hodd, hX]

/-- `prefixJoinAnswers X` is uniformly computable in `{X.oracle}`. -/
theorem computableIn₂_prefixJoinAnswers (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (prefixJoinAnswers X) := by
  have hdiv : ComputableIn {X.oracle} fun p : List Bool × ℕ => p.2 / 2 :=
    (nat_div.comp .id (const 2)).computableIn.comp ComputableIn.snd
  have heven : ComputableIn {X.oracle} fun p : List Bool × ℕ => bitAnswers p.1 (p.2 / 2) :=
    primrec₂_bitAnswers.computableIn.comp (ComputableIn.fst.pair hdiv)
  have hodd : ComputableIn {X.oracle} fun p : List Bool × ℕ => setAnswers X (p.2 / 2) :=
    (option_some.computableIn.comp (X.computableIn_indicator.comp hdiv)).of_eq fun p => by
      simp [setAnswers_apply]
  have hguard : ComputableIn {X.oracle} fun p : List Bool × ℕ => (p.2 % 2 == 0) :=
    (Primrec.beq.comp (nat_mod.comp .id (const 2)) (const 0)).computableIn.comp ComputableIn.snd
  have hcond : ComputableIn {X.oracle} fun p : List Bool × ℕ =>
      cond (p.2 % 2 == 0) (bitAnswers p.1 (p.2 / 2)) (setAnswers X (p.2 / 2)) :=
    (cond fst (fst.comp snd) (snd.comp snd)).computableIn.comp (hguard.pair (heven.pair hodd))
  exact RecursiveIn.of_eq hcond fun p => by
    simp only [prefixJoinAnswers, Part.some_inj]
    split_ifs with h <;> simp [h]

/-- A successful bounded run against `bitAnswers σ` has use at most `σ.length`. -/
theorem evaln_bitAnswers_use_le_length {σ : List Bool} {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln (bitAnswers σ) k c n = some d) : d.use ≤ σ.length :=
  evaln_use_le_of_forall_eq_none (fun _ hz => bitAnswers_eq_none_of_le hz) h

/-- **Persistence along binary extensions.** A successful run against `bitAnswers σ` succeeds with
the same output and use against `bitAnswers τ` whenever `σ <+: τ`. -/
theorem evaln_bitAnswers_of_prefix {σ τ : List Bool} (hστ : σ <+: τ) {k : ℕ} {c : Code} {n : ℕ}
    {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    evaln (bitAnswers τ) k c n = some d :=
  evaln_eq_some_of_eqOn h fun _ hz =>
    (bitAnswers_of_prefix hστ ((Set.mem_Iio.1 hz).trans_le (evaln_bitAnswers_use_le_length h))).symm

/-- **Persistence of agreement along binary extensions.** Agreement against `bitAnswers σ` at
fuel `k₁` persists against `bitAnswers τ` at any fuel `k₂ ≥ k₁` whenever `σ <+: τ`. -/
theorem agreesAt_bitAnswers_of_prefix_of_le {σ τ : List Bool} (hστ : σ <+: τ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {c : Code} {g : ℕ → ℕ} {x : ℕ}
    (h : AgreesAt (bitAnswers σ) k₁ c g x) :
    AgreesAt (bitAnswers τ) k₂ c g x := by
  obtain ⟨d, hd, hout⟩ := agreesAt_iff.1 h
  exact agreesAt_iff.2 ⟨d, evaln_mono hk (evaln_bitAnswers_of_prefix hστ hd), hout⟩

/-- A successful run against `bitAnswers σ` succeeds with the same output and use against
`setAnswers A` for every set `A` extending `σ`. -/
theorem evaln_setAnswers_of_evaln_bitAnswers {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    evaln (setAnswers A) k c n = some d :=
  evaln_eq_some_of_eqOn h fun _ hz =>
    (setAnswers_eq_bitAnswers_of_extendsBits hA
      ((Set.mem_Iio.1 hz).trans_le (evaln_bitAnswers_use_le_length h))).symm

/-- **Persistence along binary extensions for parity joins.** A successful bounded run against
`prefixJoinAnswers X σ` succeeds with the same output and use against `prefixJoinAnswers X τ`
whenever `σ <+: τ`. -/
theorem evaln_prefixJoinAnswers_of_prefix {X : Set ℕ} {σ τ : List Bool} (hστ : σ <+: τ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln (prefixJoinAnswers X σ) k c n = some d) :
    evaln (prefixJoinAnswers X τ) k c n = some d := by
  refine evaln_eq_some_of_forall_eq_some h fun z _ y hy => ?_
  rw [prefixJoinAnswers_def] at hy ⊢
  by_cases heven : z % 2 = 0
  · rw [ite_eq_left heven] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := bitAnswers_eq_some_iff.1 hy
    exact (bitAnswers_of_prefix hστ (List.getElem?_eq_some_iff.1 hb).1).trans hy
  · rw [ite_eq_right heven] at hy ⊢
    exact hy

/-- A successful bounded run against `prefixJoinAnswers X σ` succeeds with the same output and use
against `setAnswers (A.join X)` for every set `A` extending `σ`. -/
theorem evaln_setAnswers_join_of_evaln_prefixJoinAnswers {A X : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln (prefixJoinAnswers X σ) k c n = some d) :
    evaln (setAnswers (A.join X)) k c n = some d := by
  classical
  let m := max σ.length d.use
  refine evaln_eq_some_of_eqOn
    (evaln_prefixJoinAnswers_of_prefix (hA.prefix_map_range (le_max_left σ.length d.use)) h)
    fun z hz => (setAnswers_join_eq_prefixJoinAnswers_of_extendsBits
      (A.extendsBits_map_range m) ?_).symm
  have hz' : z < d.use := Set.mem_Iio.1 hz
  have hm : d.use ≤ m := le_max_right _ _
  simp only [List.length_map, List.length_range]
  omega

/-- A successful bounded run against `setAnswers (A.join X)` with use at most `2 * σ.length`
succeeds with the same output and use against `prefixJoinAnswers X σ` whenever `A` extends `σ`. -/
theorem evaln_prefixJoinAnswers_of_evaln_setAnswers_join {A X : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {k : ℕ} {c : Code} {n : ℕ} {d : Halt}
    (h : evaln (setAnswers (A.join X)) k c n = some d) (huse : d.use ≤ 2 * σ.length) :
    evaln (prefixJoinAnswers X σ) k c n = some d :=
  evaln_eq_some_of_eqOn h fun _ hz =>
    setAnswers_join_eq_prefixJoinAnswers_of_extendsBits hA ((Set.mem_Iio.1 hz).trans_le huse)

/-- **Soundness on all set extensions.** If `evaln (bitAnswers σ) k c n = some d`, then `d.output`
belongs to `eval A.oracle c n` for every set `A` extending `σ`. -/
theorem mem_eval_oracle_of_evaln_bitAnswers {A : Set ℕ} {σ : List Bool} (hA : A.ExtendsBits σ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Halt} (h : evaln (bitAnswers σ) k c n = some d) :
    d.output ∈ eval A.oracle c n :=
  evaln_sound (evaln_setAnswers_of_evaln_bitAnswers hA h) (by simp)

/-- **Completeness by finite extension.** If `A` extends `σ` and `y ∈ eval A.oracle c n`, then `σ`
has a finite suffix `δ` such that `A` extends `σ ++ δ` and `evaln (bitAnswers (σ ++ δ))` halts on
`n` with output `y`. -/
theorem exists_append_evaln_bitAnswers_of_mem_eval_oracle {A : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {c : Code} {n y : ℕ} (hy : y ∈ eval A.oracle c n) :
    ∃ (δ : List Bool) (k : ℕ) (d : Halt),
      A.ExtendsBits (σ ++ δ) ∧ evaln (bitAnswers (σ ++ δ)) k c n = some d ∧ d.output = y := by
  classical
  obtain ⟨k, d, hd, rfl⟩ := exists_evaln_eq_some_of_mem_eval (σ := setAnswers A) (by simp) hy
  let m := max σ.length k
  let τ := (List.range m).map fun z => decide (z ∈ A)
  have hστ : σ <+: τ := hA.prefix_map_range (le_max_left _ _)
  obtain ⟨δ, hδ⟩ := hστ
  have hAτ : A.ExtendsBits (σ ++ δ) := hδ.symm ▸ Set.extendsBits_map_range A m
  refine ⟨δ, k, d, hAτ, evaln_eq_some_of_eqOn hd fun z hz => ?_, rfl⟩
  have hzlen : z < (σ ++ δ).length := by
    have huse := evaln_use_le hd
    have hlen : (σ ++ δ).length = m := by simp [hδ, τ]
    exact (Set.mem_Iio.1 hz).trans_le (huse.trans ((le_max_right _ _).trans_eq hlen.symm))
  exact setAnswers_eq_bitAnswers_of_extendsBits hAτ hzlen

/-- If `e` agrees with `1 - C.indicator 1 k` on `k` against `A.joinBits w`, then it cannot output
`C.indicator 1 k` on `k` relative to `G ⊕ A` for any `G` extending `w`. -/
theorem _root_.Set.ExtendsBits.notMem_eval_indicator_of_agreesAt_compl {A C G : Set ℕ}
    {w : List Bool} {e : Code} {k fuel : ℕ} (hbits : G.ExtendsBits w)
    (hag : AgreesAt (bitAnswers (A.joinBits w)) fuel e (fun _ => 1 - C.indicator 1 k) k) :
    C.indicator 1 k ∉ eval (G.join A).oracle e k := by
  intro hmem
  obtain ⟨dH, hdH, hout⟩ := agreesAt_iff.1 hag
  have hwrong : 1 - C.indicator 1 k ∈ eval (G.join A).oracle e k :=
    hout ▸ mem_eval_oracle_of_evaln_bitAnswers hbits.join_joinBits hdH
  have heq := Part.mem_unique hwrong hmem
  by_cases hk : k ∈ C <;> simp [hk] at heq

/-- From a convergent run of `e` on `C` outputting `v` at `x`, extract a threshold `N` such
that every finite bit prefix `w` of length at least `N` extended by `C` witnesses agreement at
every fuel `fuel ≥ N`. -/
theorem exists_forall_agreesAt_bitAnswers_of_mem_eval {C : Set ℕ} {e : Code} {x v : ℕ}
    (hmem : v ∈ eval C.oracle e x) :
    ∃ N : ℕ, ∀ {w : List Bool} {fuel : ℕ}, N ≤ w.length → N ≤ fuel → C.ExtendsBits w →
      AgreesAt (bitAnswers w) fuel e (fun _ => v) x := by
  obtain ⟨δ, k, dH, hδ, hdH, hout⟩ :=
    exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil C) hmem
  rw [List.nil_append] at hδ hdH
  refine ⟨max k δ.length, fun {w _} hw hfuel hbits => ?_⟩
  have hpre : δ <+: w :=
    hδ.prefix_of_length_le hbits ((le_max_right k δ.length).trans hw)
  exact agreesAt_bitAnswers_of_prefix_of_le hpre
    ((le_max_left k δ.length).trans hfuel)
    ((agreesAt_iff_of_evaln_eq_some (g := fun _ => v) hdH).2 hout)

/-- From a convergent run of `e` on `G ⊕ A` outputting `v` at `k`, extract a length bound `M ≥ m`
such that every length-`M` prefix `w` extended by `G` witnesses agreement against `A.joinBits w`
with fuel `M`. -/
theorem exists_le_forall_agreesAt_joinBits_of_mem_eval {A G : Set ℕ} {e : Code} {k v : ℕ}
    (hmem : v ∈ eval (G.join A).oracle e k) (m : ℕ) :
    ∃ M ≥ m, ∀ w : List Bool, w.length = M → G.ExtendsBits w →
      AgreesAt (bitAnswers (A.joinBits w)) M e (fun _ => v) k := by
  obtain ⟨N, hN⟩ := exists_forall_agreesAt_bitAnswers_of_mem_eval hmem
  exact ⟨max m N, le_max_left m N, fun w hlen hbits =>
    hN (by simp [hlen]; omega) (le_max_right m N) hbits.join_joinBits⟩

/-- `HasConvergentExt c x β` holds when some finite binary extension `β ++ δ` makes bounded
evaluation of `c` at `x` succeed at some fuel `k`. -/
def HasConvergentExt (c : Code) (x : ℕ) (β : List Bool) : Prop :=
  ∃ (δ : List Bool) (k : ℕ), (evaln (bitAnswers (β ++ δ)) k c x).isSome

/-- Unfolding `HasConvergentExt`. -/
theorem hasConvergentExt_def (c : Code) (x : ℕ) (β : List Bool) :
    HasConvergentExt c x β ↔
      ∃ (δ : List Bool) (k : ℕ), (evaln (bitAnswers (β ++ δ)) k c x).isSome :=
  Iff.rfl

/-- `HasConvergentExt c x β` holds exactly when some prefix extension `β'` of `β` forces `eval` at
`x` to converge to a single value `y` on every set extending `β'`. -/
theorem hasConvergentExt_iff_exists_prefix {c : Code} {x : ℕ} {β : List Bool} :
    HasConvergentExt c x β ↔
      ∃ β' : List Bool, β <+: β' ∧
        ∃ y : ℕ, ∀ Y : Set ℕ, Y.ExtendsBits β' → y ∈ eval Y.oracle c x := by
  constructor
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨β ++ δ, List.prefix_append β δ, d.output,
      fun _ hY => mem_eval_oracle_of_evaln_bitAnswers hY hd⟩
  · rintro ⟨β', ⟨δ, rfl⟩, y, hy⟩
    have hmem := hy {z | (β ++ δ)[z]? = some true} Set.extendsBits_setOf_getElem?_eq_some_true
    obtain ⟨δ', k, d, -, hd, -⟩ :=
      exists_append_evaln_bitAnswers_of_mem_eval_oracle
        Set.extendsBits_setOf_getElem?_eq_some_true hmem
    rw [List.append_assoc] at hd
    exact ⟨δ ++ δ', k, by simp [hd]⟩

/-- `HasConvergentExt c x β` holds exactly when `eval Y.oracle c x` halts for at least one set `Y`
extending `β`. -/
theorem hasConvergentExt_iff_exists_extendsBits_dom {c : Code} {x : ℕ} {β : List Bool} :
    HasConvergentExt c x β ↔ ∃ Y : Set ℕ, Y.ExtendsBits β ∧ (eval Y.oracle c x).Dom := by
  constructor
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    have hY : {z | (β ++ δ)[z]? = some true}.ExtendsBits (β ++ δ) :=
      Set.extendsBits_setOf_getElem?_eq_some_true
    exact ⟨_, hY.of_prefix (List.prefix_append β δ),
      Part.dom_iff_mem.2 ⟨d.output, mem_eval_oracle_of_evaln_bitAnswers hY hd⟩⟩
  · rintro ⟨Y, hY, hdom⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨δ, k, d, -, hd, -⟩ := exists_append_evaln_bitAnswers_of_mem_eval_oracle hY hy
    exact ⟨δ, k, by simp [hd]⟩

/-- Negating `HasConvergentExt`: when no finite binary extension makes `evaln` succeed, `c`
diverges (`Part.none`) at `x` relative to *every* set `Y` extending `β`. -/
theorem not_hasConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} :
    ¬HasConvergentExt c x β ↔ ∀ Y : Set ℕ, Y.ExtendsBits β → eval Y.oracle c x = Part.none := by
  rw [hasConvergentExt_iff_exists_extendsBits_dom]
  push Not
  exact forall₂_congr fun _ _ => Part.eq_none_iff'.symm

/-- **The extension-or-permanent-divergence alternative.** Given a program `c`, input `x`, and
finite binary string `β`, either some finite binary extension `β'` of `β` forces `eval Y.oracle c x`
to converge to a common output `y` for all `Y` extending `β'`, or `eval Y.oracle c x` diverges for
every `Y` extending `β`. -/
theorem exists_prefix_mem_eval_or_forall_eval_eq_none (c : Code) (x : ℕ) (β : List Bool) :
    (∃ β' : List Bool, β <+: β' ∧
        ∃ y : ℕ, ∀ Y : Set ℕ, Y.ExtendsBits β' → y ∈ eval Y.oracle c x) ∨
      (∀ Y : Set ℕ, Y.ExtendsBits β → eval Y.oracle c x = Part.none) := by
  by_cases h : HasConvergentExt c x β
  · exact Or.inl (hasConvergentExt_iff_exists_prefix.1 h)
  · exact Or.inr (not_hasConvergentExt_iff.1 h)

/-- `Code.zero` has a convergent binary extension over every `β` at every input `x` (already with
empty suffix `[]` at fuel `x + 1`). -/
theorem hasConvergentExt_zero (x : ℕ) (β : List Bool) : HasConvergentExt zero x β := by
  rw [hasConvergentExt_def]
  refine ⟨[], x + 1, ?_⟩
  rw [List.append_nil, Option.isSome_iff_exists]
  exact ⟨⟨0, 0⟩, evaln_succ_zero_eq_some.2 ⟨Nat.le_refl _, rfl⟩⟩

/-- `Code.oracle` has a convergent binary extension over every `β` at every input `x`, obtained by
padding `β` with `false` bits past coordinate `x`. -/
theorem hasConvergentExt_oracle (x : ℕ) (β : List Bool) : HasConvergentExt oracle x β := by
  let δ := List.replicate (x + 1 - β.length) false
  have hx : x < (β ++ δ).length := by simp [δ]; omega
  rw [hasConvergentExt_def]
  refine ⟨δ, x + 1, ?_⟩
  rw [Option.isSome_iff_exists]
  exact ⟨⟨(β ++ δ)[x].toNat, x + 1⟩,
    evaln_succ_oracle_eq_some.2 ⟨Nat.le_refl _, _, bitAnswers_of_lt hx, rfl⟩⟩

/-- Partial recursive search for a finite binary suffix `δ` and halting record `d` witnessing a
convergent run of `c` at `x` over `β ++ δ`. -/
def findConvergentExt (c : Code) (x : ℕ) (β : List Bool) : Part (List Bool × Halt) :=
  Nat.rfindOpt fun n =>
    (decode (α := List Bool × ℕ) n).bind fun p =>
      (evaln (bitAnswers (β ++ p.1)) p.2 c x).map fun d => (p.1, d)

/-- Unfolding `findConvergentExt`. -/
theorem findConvergentExt_def (c : Code) (x : ℕ) (β : List Bool) :
    findConvergentExt c x β =
      Nat.rfindOpt fun n =>
        (decode (α := List Bool × ℕ) n).bind fun p =>
          (evaln (bitAnswers (β ++ p.1)) p.2 c x).map fun d => (p.1, d) :=
  (rfl)

/-- `findConvergentExt` is partial recursive uniformly in `(c, x, β)`. -/
theorem partrec_findConvergentExt :
    Partrec fun q : Code × ℕ × List Bool => findConvergentExt q.1 q.2.1 q.2.2 := by
  have heval : Primrec fun r : ((Code × ℕ × List Bool) × ℕ) × (List Bool × ℕ) =>
      evaln (bitAnswers (r.1.1.2.2 ++ r.2.1)) r.2.2 r.1.1.1 r.1.1.2.1 :=
    primrec_evaln_bitAnswers.comp <|
      (list_append.comp (snd.comp (snd.comp (fst.comp fst))) (fst.comp snd)).pair <|
        (snd.comp snd).pair <|
          (fst.comp (fst.comp fst)).pair (fst.comp (snd.comp (fst.comp fst)))
  have hmk : Primrec₂ fun (r : ((Code × ℕ × List Bool) × ℕ) × (List Bool × ℕ)) (d : Halt) =>
      (r.2.1, d) := ((fst.comp snd).comp fst).pair snd
  have hbody : Primrec₂ fun (u : (Code × ℕ × List Bool) × ℕ) (p : List Bool × ℕ) =>
      (evaln (bitAnswers (u.1.2.2 ++ p.1)) p.2 u.1.1 u.1.2.1).map fun d => (p.1, d) :=
    (option_map heval hmk).to₂
  have hdec : Primrec fun u : (Code × ℕ × List Bool) × ℕ => decode (α := List Bool × ℕ) u.2 :=
    (Primrec.decode (α := List Bool × ℕ)).comp snd
  exact Partrec.rfindOpt (option_bind hdec hbody).to₂.to_comp

/-- `findConvergentExt c x β` halts if and only if `HasConvergentExt c x β` holds. -/
@[simp]
theorem dom_findConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} :
    (findConvergentExt c x β).Dom ↔ HasConvergentExt c x β := by
  rw [findConvergentExt, Nat.rfindOpt_dom, HasConvergentExt]
  constructor
  · rintro ⟨n, ⟨δ, d⟩, hmem⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hmem
    obtain ⟨⟨δ', k⟩, -, d', hd, -⟩ := hmem
    exact ⟨δ', k, by simp [hd]⟩
  · rintro ⟨δ, k, hk⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    exact ⟨encode (δ, k), (δ, d), by simp [hd]⟩

/-- Existence of a convergent binary extension is a c.e. predicate uniformly in `(c, x, β)`. -/
theorem rePred_hasConvergentExt :
    REPred fun q : Code × ℕ × List Bool => HasConvergentExt q.1 q.2.1 q.2.2 :=
  partrec_findConvergentExt.dom_re.of_eq fun _ => dom_findConvergentExt_iff

/-- Halting of `c` on `x` against the string `σ` itself, at some fuel, is a c.e. predicate uniformly
in `(c, x, σ)`. -/
theorem rePred_exists_isSome_evaln_bitAnswers :
    REPred fun q : Code × ℕ × List Bool =>
      ∃ k, (evaln (bitAnswers q.2.2) k q.1 q.2.1).isSome :=
  ComputablePred.rePred_exists (p := fun (q : Code × ℕ × List Bool) k =>
      (evaln (bitAnswers q.2.2) k q.1 q.2.1).isSome) <|
    (option_isSome.comp <| primrec_evaln_bitAnswers.comp <|
      (snd.comp (snd.comp fst)).pair <| snd.pair <|
        (fst.comp fst).pair (fst.comp (snd.comp fst))).to_comp.computablePred

/-- `w ∈ findConvergentExt c x β` iff `w` comes from the least code `n` decoding to `(w.1, k)` for
which `evaln (bitAnswers (β ++ w.1)) k c x = some w.2`. -/
theorem mem_findConvergentExt_iff {c : Code} {x : ℕ} {β : List Bool} {w : List Bool × Halt} :
    w ∈ findConvergentExt c x β ↔
      ∃ n k, decode (α := List Bool × ℕ) n = some (w.1, k) ∧
        evaln (bitAnswers (β ++ w.1)) k c x = some w.2 ∧
        ∀ m < n, ∀ δ j, decode (α := List Bool × ℕ) m = some (δ, j) →
          evaln (bitAnswers (β ++ δ)) j c x = none := by
  simp only [findConvergentExt, Nat.mem_rfindOpt_iff, Option.bind_eq_some_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, ⟨⟨δ, k⟩, hdec, d, hd, hpair⟩, hmin⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
    exact ⟨n, k, hdec, hd, fun m hm δ' j hdecm => by simpa [hdecm] using hmin m hm⟩
  · rintro ⟨n, k, hdec, hd, hmin⟩
    refine ⟨n, ⟨(w.1, k), hdec, w.2, hd, Prod.eta w⟩, fun m hm => ?_⟩
    cases hdecm : decode (α := List Bool × ℕ) m with
    | none => simp
    | some p => simp [hmin m hm p.1 p.2 hdecm]

/-- Every output `(δ, d)` of `findConvergentExt c x β` comes from a successful run of `evaln`
against `bitAnswers (β ++ δ)` at some fuel `k`. -/
theorem exists_evaln_of_mem_findConvergentExt {c : Code} {x : ℕ} {β : List Bool}
    {w : List Bool × Halt} (hw : w ∈ findConvergentExt c x β) :
    ∃ k : ℕ, evaln (bitAnswers (β ++ w.1)) k c x = some w.2 := by
  obtain ⟨_, k, -, hk, -⟩ := mem_findConvergentExt_iff.1 hw
  exact ⟨k, hk⟩

/-- If `w ∈ findConvergentExt c x β`, then `w.2.output ∈ eval Y.oracle c x` for every set `Y`
extending `β ++ w.1`. -/
theorem mem_eval_oracle_of_mem_findConvergentExt {c : Code} {x : ℕ} {β : List Bool}
    {w : List Bool × Halt} (hw : w ∈ findConvergentExt c x β) {Y : Set ℕ}
    (hY : Y.ExtendsBits (β ++ w.1)) : w.2.output ∈ eval Y.oracle c x := by
  obtain ⟨k, hk⟩ := exists_evaln_of_mem_findConvergentExt hw
  exact mem_eval_oracle_of_evaln_bitAnswers hY hk

/-- Given an oracle-computable Boolean test `f` on finite binary suffixes, decoding a single
candidate `(τ, k)` from `m`, testing `f τ`, and running bounded evaluation `evaln` of `c` at `x`
against `bitAnswers (σ ++ τ)` with fuel `k` to return its optional output is binary computable
in the same oracle set `O`. -/
theorem _root_.ComputableIn.cond_evaln_bitAnswers_output {O : Set (ℕ →. ℕ)} {f : List Bool → Bool}
    (hf : ComputableIn O f) (σ : List Bool) (c : Code) :
    ComputableIn₂ O fun (x m : ℕ) =>
      (decode (α := List Bool × ℕ) m).bind fun p =>
        _root_.cond (f p.1) ((evaln (bitAnswers (σ ++ p.1)) p.2 c x).map Halt.output) none := by
  have hdec : ComputableIn O fun q : ℕ × ℕ => decode (α := List Bool × ℕ) q.2 :=
    (Primrec.decode.comp Primrec.snd).computableIn
  have hchk : ComputableIn O fun r : (ℕ × ℕ) × (List Bool × ℕ) => f r.2.1 :=
    hf.comp (Primrec.fst.comp Primrec.snd).computableIn
  have hev_prim : Primrec fun r : (ℕ × ℕ) × (List Bool × ℕ) =>
      (evaln (bitAnswers (σ ++ r.2.1)) r.2.2 c r.1.1).map Halt.output :=
    Primrec.option_map
      (primrec_evaln_bitAnswers.comp <|
        (Primrec.list_append.comp (Primrec.const σ) (Primrec.fst.comp Primrec.snd)).pair <|
          (Primrec.snd.comp Primrec.snd).pair <|
            (Primrec.const c).pair (Primrec.fst.comp Primrec.fst))
      (Halt.primrec_output.comp Primrec.snd).to₂
  have hcond_prim : Primrec fun p : Bool × Option ℕ => _root_.cond p.1 p.2 none :=
    Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
  have hcond_body : ComputableIn O fun r : (ℕ × ℕ) × (List Bool × ℕ) =>
      _root_.cond (f r.2.1)
        ((evaln (bitAnswers (σ ++ r.2.1)) r.2.2 c r.1.1).map Halt.output) none :=
    hcond_prim.computableIn.comp (hchk.pair hev_prim.computableIn)
  exact hdec.option_bind hcond_body

end TauCeti.Oracle.Single.Code

/-! ### Even-index projection -/

namespace List

/-- Extract the even-indexed entries of complete pairs `(2 * i, 2 * i + 1)` from a binary string
`w`, retaining indices `i < w.length / 2` and dropping any trailing unpaired even bit when
`w.length` is odd. -/
def evenBits (w : List Bool) : List Bool :=
  (List.range (w.length / 2)).map fun i => w.getD (2 * i) false

/-- The length of `w.evenBits` is `w.length / 2`. -/
@[simp]
theorem length_evenBits (w : List Bool) : w.evenBits.length = w.length / 2 := by
  simp [evenBits]

/-- Indexing into `w.evenBits` reads the bit at index `2 * i` in `w`. -/
@[simp]
theorem getElem_evenBits {w : List Bool} {i : ℕ} (hi : i < w.evenBits.length) :
    w.evenBits[i] = w[2 * i]'(by rw [length_evenBits] at hi; omega) := by
  have h2i : 2 * i < w.length := by rw [length_evenBits] at hi; omega
  simp [evenBits, List.getD_eq_getElem?_getD, h2i]

/-- `List.evenBits` preserves prefixes. -/
theorem evenBits_prefix_of_prefix {u v : List Bool} (huv : u <+: v) :
    u.evenBits <+: v.evenBits := by
  refine List.prefix_iff_getElem?.2 fun i hi => ?_
  have hi' : i < u.length / 2 := by simpa [length_evenBits] using hi
  have hiv : i < v.length / 2 := hi'.trans_le (Nat.div_le_div_right huv.length_le)
  have h2i : 2 * i < u.length := by omega
  rw [List.getElem?_eq_getElem (by simpa [length_evenBits] using hiv),
    getElem_evenBits (by simpa [length_evenBits] using hiv),
    getElem_evenBits hi]
  exact congrArg some (huv.getElem h2i).symm

/-- `List.evenBits` is primitive recursive. -/
theorem primrec_evenBits : Primrec List.evenBits :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
    (((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂)

end List

namespace Set

/-- `List.evenBits` recovers `w` from `X.joinBits w`. -/
@[simp]
theorem evenBits_joinBits (X : Set ℕ) (w : List Bool) : (X.joinBits w).evenBits = w := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

end Set

/-! ### Coherent growing chains of binary strings -/

namespace TauCeti

open Oracle.Single

/-- The limit set of a sequence of binary strings `σs : ℕ → List Bool`: the coordinates assigned
`true` at some stage. -/
def bitLimit (σs : ℕ → List Bool) : Set ℕ :=
  {x | ∃ s, (σs s)[x]? = some true}

/-- `x ∈ bitLimit σs` exactly when `(σs s)[x]? = some true` at some stage `s`. -/
@[simp]
theorem mem_bitLimit {σs : ℕ → List Bool} {x : ℕ} :
    x ∈ bitLimit σs ↔ ∃ s, (σs s)[x]? = some true :=
  Iff.rfl

/-- The partial oracle formed from a stage sequence of binary strings by taking the answer at the
first stage whose length covers the queried coordinate. -/
def bitChainOracle (σs : ℕ → List Bool) : ℕ →. ℕ :=
  fun x => Nat.rfindOpt fun s => Code.bitAnswers (σs s) x

/-- Evaluating `bitChainOracle` at `x`. -/
theorem bitChainOracle_apply (σs : ℕ → List Bool) (x : ℕ) :
    bitChainOracle σs x = Nat.rfindOpt fun s => Code.bitAnswers (σs s) x :=
  (rfl)

/-- Along a prefix-monotone sequence of binary strings, `bitLimit σs` extends every stage `σs s`. -/
theorem extendsBits_bitLimit {σs : ℕ → List Bool} (hpref : ∀ s, σs s <+: σs (s + 1)) (s : ℕ) :
    (bitLimit σs).ExtendsBits (σs s) := by
  intro x b hxs
  rw [mem_bitLimit]
  exact ⟨fun ⟨t, hxt⟩ => List.eq_of_forall_prefix_succ_of_getElem?_eq_some hpref hxs hxt,
    fun hb => ⟨s, hb ▸ hxs⟩⟩

/-- Along a prefix-monotone sequence, at any stage `s` covering `x`, `x ∈ bitLimit σs` iff
`(σs s)[x]? = some true`. -/
theorem mem_bitLimit_iff_getElem?_of_lt {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) {s x : ℕ} (hx : x < (σs s).length) :
    x ∈ bitLimit σs ↔ (σs s)[x]? = some true :=
  extendsBits_bitLimit hpref s (List.getElem?_eq_getElem hx) |>.trans
    ⟨fun h => by simp [hx, h], fun h => by simpa [hx] using h⟩

/-- Along a prefix-monotone sequence, at any stage `s` covering `x`, `x ∉ bitLimit σs` iff
`(σs s)[x]? = some false`. -/
theorem notMem_bitLimit_iff_getElem?_of_lt {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) {s x : ℕ} (hx : x < (σs s).length) :
    x ∉ bitLimit σs ↔ (σs s)[x]? = some false := by
  rw [mem_bitLimit_iff_getElem?_of_lt hpref hx, List.getElem?_eq_getElem hx]
  cases (σs s)[x] <;> simp

/-- `bitChainOracle σs` is defined at `x` iff some stage `σs s` covers coordinate `x`. -/
@[simp]
theorem dom_bitChainOracle_iff {σs : ℕ → List Bool} {x : ℕ} :
    (bitChainOracle σs x).Dom ↔ ∃ s, x < (σs s).length := by
  rw [bitChainOracle_apply, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨s, y, hy⟩
    obtain ⟨b, hb, -⟩ := Code.bitAnswers_eq_some_iff.1 hy
    exact ⟨s, (List.getElem?_eq_some_iff.1 hb).1⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (σs s)[x].toNat, Code.bitAnswers_of_lt hs⟩

/-- Along a prefix-monotone chain of binary strings, `y ∈ bitChainOracle σs x` iff some stage
supplies `Code.bitAnswers (σs s) x = some y`. -/
theorem mem_bitChainOracle_iff {σs : ℕ → List Bool} (hpref : ∀ s, σs s <+: σs (s + 1))
    {x y : ℕ} :
    y ∈ bitChainOracle σs x ↔ ∃ s, Code.bitAnswers (σs s) x = some y := by
  have hle : ∀ {m n}, m ≤ n → σs m <+: σs n := by
    intro m n h
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (hpref _)
  exact Nat.rfindOpt_mono fun {a m n} hmn hm => by
    obtain ⟨b, hb, rfl⟩ := Code.bitAnswers_eq_some_iff.1 hm
    exact (Code.bitAnswers_of_prefix (hle hmn) (List.getElem?_eq_some_iff.1 hb).1).trans hm

/-- **Totality of the partial stage-union oracle.** `bitChainOracle σs` has total domain `Set.univ`
iff every coordinate is covered at some stage. -/
theorem dom_bitChainOracle_eq_univ_iff {σs : ℕ → List Bool} :
    PFun.Dom (bitChainOracle σs) = Set.univ ↔ ∀ x, ∃ s, x < (σs s).length := by
  simp only [Set.eq_univ_iff_forall, PFun.Dom, Set.mem_ofPred_eq, dom_bitChainOracle_iff]

/-- **Coherence and totality identify `bitChainOracle σs` with `(bitLimit σs).oracle`.** -/
theorem bitChainOracle_eq_oracle_bitLimit {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) :
    bitChainOracle σs = (bitLimit σs).oracle := by
  ext x y
  rw [mem_bitChainOracle_iff hpref]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨b, hb, rfl⟩ := Code.bitAnswers_eq_some_iff.1 hs
    rw [(extendsBits_bitLimit hpref s).oracle_eq_some_toNat hb]
    exact Part.mem_some _
  · intro hy
    obtain ⟨s, hs⟩ := hcovers x
    have hget := List.getElem?_eq_getElem hs
    rw [(extendsBits_bitLimit hpref s).oracle_eq_some_toNat hget, Part.mem_some_iff] at hy
    exact ⟨s, hy ▸ Code.bitAnswers_of_lt hs⟩

/-- **Uniqueness of the limit set.** Along a prefix-monotone chain covering every coordinate, a set
`A` extends `σs s` for every `s` if and only if `A = bitLimit σs`. -/
theorem forall_extendsBits_iff_eq_bitLimit {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) {A : Set ℕ} :
    (∀ s, A.ExtendsBits (σs s)) ↔ A = bitLimit σs := by
  refine ⟨fun hA => Set.ext fun x => ?_, fun h => h ▸ extendsBits_bitLimit hpref⟩
  obtain ⟨s, hs⟩ := hcovers x
  have hget := List.getElem?_eq_getElem hs
  exact (hA s hget).trans (extendsBits_bitLimit hpref s hget).symm

/-- Along a prefix-monotone chain covering every coordinate, `bitLimit σs` is the unique set in
`Set ℕ` extending every stage. -/
theorem existsUnique_extendsBits {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length) :
    ∃! A : Set ℕ, ∀ s, A.ExtendsBits (σs s) :=
  ⟨bitLimit σs, extendsBits_bitLimit hpref,
    fun _ hA => (forall_extendsBits_iff_eq_bitLimit hpref hcovers).1 hA⟩

/-- **Oracle-computability of `bitChainOracle`.** If `σs : ℕ → List Bool` is computable in `O`,
then `bitChainOracle σs` is recursive in `O`. -/
theorem recursiveIn_bitChainOracle {O : Set (ℕ →. ℕ)} {σs : ℕ → List Bool}
    (hσs : ComputableIn O σs) : RecursiveIn O (bitChainOracle σs) :=
  RecursiveIn.rfindOpt <|
    Code.primrec₂_bitAnswers.computableIn.comp
      ((hσs.comp ComputableIn.snd).pair ComputableIn.fst)

/-- **Computing the limit characteristic function from the stages.** If a prefix-monotone covering
sequence `σs : ℕ → List Bool` is computable in `O`, then the characteristic function of
`bitLimit σs` is computable in `O`: search for the first stage `s` covering `x` and read its bit. -/
theorem computableIn_indicator_bitLimit {O : Set (ℕ →. ℕ)} {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length)
    (hσs : ComputableIn O σs) :
    ComputableIn O ((bitLimit σs).indicator 1 : ℕ → ℕ) :=
  (recursiveIn_bitChainOracle hσs).of_eq fun x =>
    (congrFun (bitChainOracle_eq_oracle_bitLimit hpref hcovers) x).trans
      ((bitLimit σs).oracle_apply x)

/-- **Turing reducibility of `bitLimit σs`.** If a prefix-monotone covering sequence `σs` is
computable in `{g}`, then `(bitLimit σs).oracle` is Turing reducible to `g`. -/
theorem turingReducible_bitLimit_of_computableIn {g : ℕ →. ℕ} {σs : ℕ → List Bool}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hcovers : ∀ x, ∃ s, x < (σs s).length)
    (hσs : ComputableIn {g} σs) :
    TuringReducible (bitLimit σs).oracle g :=
  ((bitLimit σs).turingReducible_iff_computableIn_indicator g).2
    (computableIn_indicator_bitLimit hpref hcovers hσs)

end TauCeti
