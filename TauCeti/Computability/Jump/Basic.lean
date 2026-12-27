/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Computability.RecursiveIn
public import TauCeti.Computability.TuringDegree

/-!
# The Turing jump of a set

A set `Z ⊆ ℕ` is used as an oracle through its characteristic function, the total partial function
`Z.oracle`. The **jump** `Z.jump` is the relative diagonal halting set
`Z' = {e | Φ_e^Z(e)↓}`, where `Φ_e^Z` is the program numbered `e` of
`TauCeti.Oracle.Single.Code`, evaluated relative to `Z.oracle`. The **paired jump**
`Z.pairedJump` is the relative paired halting set `K₀^Z = {⟨x, e⟩ | Φ_e^Z(x)↓}`, with the input in
the first coordinate of `Nat.pair`.

The main results are that the jump is a strict upper bound in the Turing order, that every set
c.e. in `Z` reduces to it, and that the jump is monotone in the Turing order. These reductions are
one-one reductions in the sense of Mathlib's `OneOneReducible`, and descend to Turing reducibility
of the set oracles.

## Main definitions

* `Set.jump`: the jump `Z'` of a set `Z`.
* `Set.pairedJump`: the paired halting set `K₀^Z` relative to a set `Z`.

## Main results

* `Set.oneOneReducible_jump_of_recursiveIn`: every set c.e. in `Z`, that is, the domain of a
  partial function recursive in `Z.oracle`, reduces one-one to the jump;
  `Set.turingReducible_jump_of_recursiveIn`: so the jump decides it;
  `Set.oneOneReducible_jump_of_rePred`, `Set.turingReducible_jump_of_rePred`: in particular, every
  c.e. set reduces one-one and Turing to `Z'`.
* `Set.oneOneEquiv_jump_pairedJump`: the diagonal and paired halting sets relative to `Z` are
  one-one equivalent.
* `Set.exists_primrec_injective_preimage_jump`, `Set.oneOneReducible_jump`,
  `Set.turingReducible_jump`: a single injective primitive recursive function uniformly reduces
  every set to its jump.
* `Set.not_jump_turingReducible`: the jump of `Z` is not computable relative to `Z`.
* `Set.not_computablePred_mem_jump`: in particular, no jump is computable.
* `Set.rePred_mem_jump_of_computablePred`, `Set.rePred_mem_jump_empty`: the jump of a computable
  set, and in particular the halting set `(∅ : Set ℕ).jump`, is c.e.
* `Set.oneOneReducible_jump_jump`, `Set.turingReducible_jump_jump`: if `A` is Turing reducible to
  `B`, then `A'` reduces one-one, and hence Turing, to `B'`.
* `Set.oneOneEquiv_jump_jump`, `Set.turingEquivalent_jump_jump`: Turing equivalent sets have
  one-one equivalent, and hence Turing equivalent, jumps.
* `Set.degree_mem_Ioo_of_incomparable`: Turing incomparable sets below `(∅ : Set ℕ).jump` have
  degrees strictly between the computable degree and `(∅ : Set ℕ).jump`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.2.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace Set

variable (Z : Set ℕ)

/-- The **jump** `Z'` of a set `Z`: the indices `e` for which the program numbered `e` halts on
input `e` relative to the oracle of `Z`. -/
def jump : Set ℕ :=
  {e | (Code.eval Z.oracle (ofNat Code e) e).Dom}

/-- The **paired jump** `K₀^Z` of a set `Z`: the numbers `Nat.pair x e` for which the program
numbered `e` halts on input `x` relative to the oracle of `Z`. -/
def pairedJump : Set ℕ :=
  {n | (Code.eval Z.oracle (ofNat Code n.unpair.2) n.unpair.1).Dom}

variable {Z}

/-- `e ∈ Z'` when the program numbered `e` halts on input `e` relative to `Z`. -/
@[simp]
theorem mem_jump {e : ℕ} : e ∈ Z.jump ↔ (Code.eval Z.oracle (ofNat Code e) e).Dom :=
  Iff.rfl

/-- `n ∈ K₀^Z` when the program numbered by the second coordinate of `n` halts on the first
coordinate relative to `Z`. -/
@[simp]
theorem mem_pairedJump {n : ℕ} :
    n ∈ Z.pairedJump ↔ (Code.eval Z.oracle (ofNat Code n.unpair.2) n.unpair.1).Dom :=
  Iff.rfl

/-- `Nat.pair x e ∈ K₀^Z` when the program numbered `e` halts on input `x` relative to `Z`. -/
theorem pair_mem_pairedJump {x e : ℕ} :
    Nat.pair x e ∈ Z.pairedJump ↔ (Code.eval Z.oracle (ofNat Code e) x).Dom := by
  simp

variable (Z)

/-- Halting relative to `Z` reduces one-one to the jump of `Z`, uniformly in the program: the
program `c` halts on `x` exactly when the program that ignores its input and runs `c` on `x` halts
on its own number. -/
theorem oneOneReducible_dom_eval_jump :
    OneOneReducible (fun p : Code × ℕ => (Code.eval Z.oracle p.1 p.2).Dom) (· ∈ Z.jump) := by
  refine ⟨Function.uncurry Code.haltingIndex, Code.primrec₂_haltingIndex.to_comp, ?_, ?_⟩
  · intro p q hpq
    simp only [Function.uncurry, Code.haltingIndex_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  · intro p
    simp [Function.uncurry]

/-- **Every set c.e. in `Z` reduces one-one to the jump of `Z`:** the domain of every partial
function recursive in the oracle of `Z` reduces one-one to `Z'`. -/
theorem oneOneReducible_jump_of_recursiveIn {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {Z.oracle} f) :
    OneOneReducible (fun x => (f x).Dom) (· ∈ Z.jump) := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hf
  exact (OneOneReducible.mk _ ((Computable.const c).pair Computable.id)
    fun _ _ h => (Prod.ext_iff.1 h).2).trans (oneOneReducible_dom_eval_jump Z)

/-- **The jump of `Z` decides every set c.e. in `Z`:** the domain of a partial function recursive
in the oracle of `Z` has an oracle Turing reducible to that of `Z'`. -/
theorem turingReducible_jump_of_recursiveIn {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {Z.oracle} f) :
    TuringReducible {x | (f x).Dom}.oracle Z.jump.oracle :=
  (oneOneReducible_jump_of_recursiveIn Z hf).to_many_one.turingReducible_oracle

/-- Every c.e. set reduces one-one to the jump of `Z`. -/
theorem oneOneReducible_jump_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) :
    OneOneReducible (· ∈ A) (· ∈ Z.jump) := by
  have hf : Nat.RecursiveIn {Z.oracle}
      fun x => (Part.assert (x ∈ A) fun _ => Part.some ()).map fun _ => 0 :=
    (Partrec.nat_iff.1 (Partrec.map hA (Computable.const 0).to₂)).recursiveIn
  have hdom : (fun x => ((Part.assert (x ∈ A) fun _ => Part.some ()).map fun _ => 0).Dom) =
      (· ∈ A) := by ext x; simp [Part.assert]
  exact hdom ▸ oneOneReducible_jump_of_recursiveIn Z hf

/-- The jump of `Z` decides every c.e. set. -/
theorem turingReducible_jump_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) :
    TuringReducible A.oracle Z.jump.oracle :=
  (oneOneReducible_jump_of_rePred Z hA).to_many_one.turingReducible_oracle

/-- **The diagonal and paired halting sets are one-one equivalent**, relative to every set `Z`. -/
theorem oneOneEquiv_jump_pairedJump : OneOneEquiv (· ∈ Z.jump) (· ∈ Z.pairedJump) := by
  refine ⟨⟨fun e => Nat.pair e e, (Primrec₂.natPair.comp Primrec.id Primrec.id).to_comp,
    fun e e' h => (Nat.pair_eq_pair.1 h).1, fun e => by simp [mem_jump]⟩, ?_⟩
  -- read `Nat.pair x e` as the program numbered `e` and the input `x`
  refine (OneOneReducible.mk _ (f := fun n : ℕ => (ofNat Code n.unpair.2, n.unpair.1))
    ((Computable.ofNat Code).comp (Computable.snd.comp Computable.unpair) |>.pair
      (Computable.fst.comp Computable.unpair)) fun n n' h => ?_).trans
    (oneOneReducible_dom_eval_jump Z)
  simp only [Prod.mk.injEq] at h
  have h₂ := congrArg encode h.1
  simp only [encode_ofNat] at h₂
  rw [← Nat.pair_unpair n, ← Nat.pair_unpair n', h.2, h₂]

/-- The diagonal and paired halting sets relative to `Z` have Turing equivalent oracles. -/
theorem turingEquivalent_jump_pairedJump : TuringEquivalent Z.jump.oracle Z.pairedJump.oracle :=
  ⟨(oneOneEquiv_jump_pairedJump Z).1.to_many_one.turingReducible_oracle,
    (oneOneEquiv_jump_pairedJump Z).2.to_many_one.turingReducible_oracle⟩

/-- There is a single injective primitive recursive function uniformly one-one reducing every set
`Z` to its jump `Z'`: `f ⁻¹' Z.jump = Z`. -/
theorem exists_primrec_injective_preimage_jump :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ Z : Set ℕ, f ⁻¹' Z.jump = Z := by
  -- `x ∈ Z` iff the predecessor of `Z.oracle x` is defined
  obtain ⟨p, hp⟩ := Code.exists_forall_eval_eq_of_partrec Nat.Partrec.ppred
  let q : Code := .comp p .oracle
  refine ⟨q.haltingIndex, Code.primrec₂_haltingIndex.comp (Primrec.const q) Primrec.id,
    fun _ _ h => (Code.haltingIndex_inj.1 h).2, fun Z => Set.ext fun x => ?_⟩
  rw [Set.mem_preimage, mem_jump, Code.ofNat_haltingIndex, Code.eval_fixInput,
    Code.eval_comp, Code.eval_oracle, hp]
  by_cases hx : x ∈ Z <;> simp [hx, Part.bind_eq_bind, Nat.ppred]

/-- A set reduces one-one to its jump. -/
theorem oneOneReducible_jump : OneOneReducible (· ∈ Z) (· ∈ Z.jump) := by
  obtain ⟨f, hf, hinj, hpre⟩ := exists_primrec_injective_preimage_jump
  exact ⟨f, hf.to_comp, hinj, fun n => (Set.ext_iff.1 (hpre Z) n).symm⟩

/-- A set is Turing reducible to its jump. -/
theorem turingReducible_jump : TuringReducible Z.oracle Z.jump.oracle :=
  (oneOneReducible_jump Z).to_many_one.turingReducible_oracle

/-- **The jump is not computable relative to `Z`:** the oracle of `Z'` is not Turing reducible to
the oracle of `Z`. -/
theorem not_jump_turingReducible : ¬TuringReducible Z.jump.oracle Z.oracle := by
  -- diagonalize: the program halting on `e` exactly when `e ∉ Z'` would halt on its own number
  -- exactly when it does not
  intro h
  -- `1 - m` has a defined predecessor exactly when `m = 0`
  have hg : Nat.Partrec fun m => (Nat.ppred (1 - m) : Part ℕ) :=
    (Nat.Partrec.ppred.comp <| Nat.Partrec.of_primrec <| Primrec.nat_iff.1 <|
      Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).of_eq fun m => by simp
  obtain ⟨c, hc⟩ := Code.exists_code.1 <|
    hg.recursiveIn.comp (RecursiveIn.iff_nat.1 h)
  have := mem_jump (Z := Z) (e := encode c)
  rw [ofNat_encode, hc] at this
  by_cases he : encode c ∈ Z.jump <;> simp [he, Part.bind_eq_bind] at this

/-- **No jump is computable:** membership in `Z'` is not a computable predicate. -/
theorem not_computablePred_mem_jump : ¬ComputablePred (· ∈ Z.jump) := fun h =>
  Z.not_jump_turingReducible <| ((turingReducible_empty_iff _).2 h).trans (empty_turingReducible _)

/-- Diagonal evaluation of the oracle-program numbering is recursive in the oracle of `Z`. -/
theorem recursiveIn_eval_diag :
    Nat.RecursiveIn {Z.oracle} fun e => Code.eval Z.oracle (ofNat Code e) e := by
  have hZ : Z.oracle = ((Z.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext fun n => by simp
  exact ((Code.recursiveIn_eval Z.oracle Code.universal).comp_primrec
    (Primrec.nat_iff.1 (Primrec₂.natPair.comp Primrec.id Primrec.id))).of_eq fun e => by
      rw [hZ, Code.eval_universal, id_eq]

variable {A B : Set ℕ}

/-- The jump of a computable set is c.e. -/
theorem rePred_mem_jump_of_computablePred (hA : ComputablePred (· ∈ A)) :
    REPred (· ∈ A.jump) :=
  ((RecursiveIn.iff_nat.2 A.recursiveIn_eval_diag).partrec_of_oracle
    (by rintro _ rfl; exact (A.partrec_oracle_iff).2 hA)).dom_re

/-- **The halting set is c.e.:** membership in `(∅ : Set ℕ).jump` is an `REPred`. -/
theorem rePred_mem_jump_empty : REPred (· ∈ (∅ : Set ℕ).jump) :=
  rePred_mem_jump_of_computablePred ((turingReducible_empty_iff ∅).1 .rfl)

/-- **The jump is monotone:** if `A` is Turing reducible to `B`, then `A'` reduces one-one to
`B'`. -/
theorem oneOneReducible_jump_jump (h : TuringReducible A.oracle B.oracle) :
    OneOneReducible (· ∈ A.jump) (· ∈ B.jump) := by
  -- the diagonal computations relative to `A` are recursive in `A`, hence in `B`, so `A'` is c.e.
  -- in `B`
  exact oneOneReducible_jump_of_recursiveIn B <| A.recursiveIn_eval_diag.subst fun g hg =>
    (Set.mem_singleton_iff.1 hg) ▸ RecursiveIn.iff_nat.1 h

/-- **The jump is monotone:** if `A` is Turing reducible to `B`, then so is `A'` to `B'`. -/
theorem turingReducible_jump_jump (h : TuringReducible A.oracle B.oracle) :
    TuringReducible A.jump.oracle B.jump.oracle :=
  (oneOneReducible_jump_jump h).to_many_one.turingReducible_oracle

/-- Turing equivalent sets have one-one equivalent jumps. -/
theorem oneOneEquiv_jump_jump (h : TuringEquivalent A.oracle B.oracle) :
    OneOneEquiv (· ∈ A.jump) (· ∈ B.jump) :=
  ⟨oneOneReducible_jump_jump h.1, oneOneReducible_jump_jump h.2⟩

/-- Turing equivalent sets have Turing equivalent jumps. -/
theorem turingEquivalent_jump_jump (h : TuringEquivalent A.oracle B.oracle) :
    TuringEquivalent A.jump.oracle B.jump.oracle :=
  ⟨turingReducible_jump_jump h.1, turingReducible_jump_jump h.2⟩

/-- If `A` and `B` are Turing incomparable sets both Turing reducible to `(∅ : Set ℕ).jump`, then
the Turing degree of `A` lies strictly between the computable degree and `(∅ : Set ℕ).jump`. -/
theorem degree_mem_Ioo_of_incomparable
    (hA : TuringReducible A.oracle (∅ : Set ℕ).jump.oracle)
    (hB : TuringReducible B.oracle (∅ : Set ℕ).jump.oracle)
    (hAB : ¬TuringReducible A.oracle B.oracle) (hBA : ¬TuringReducible B.oracle A.oracle) :
    toAntisymmetrization TuringReducible A.oracle ∈
      Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
        (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) := by
  simp only [Set.mem_Ioo, lt_iff_le_not_ge, TauCeti.turingDegree_le_iff]
  exact ⟨⟨empty_turingReducible _, fun h => hAB (h.trans (empty_turingReducible _))⟩,
    ⟨hA, fun h => hBA (hB.trans h)⟩⟩

end Set
