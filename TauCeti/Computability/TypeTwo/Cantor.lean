/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TypeTwo.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search

/-!
# Cantor space: the uniform modulus of a computation

Cantor space `ℕ → Bool` sits inside Baire space through `toBaire x n = (x n).toNat`. A map
`F : (ℕ → Bool) → ℕ → Bool` is **computable relative to an advice stream** `p` when one oracle
program `e` computes it from the joined oracle `join p (toBaire x)`: on input `n` it halts with
output `(F x n).toNat`, for every input `x` and every `n`.

On Cantor space such a computation has a **uniform modulus** recursive in the advice: there is
`μ : ℕ → ℕ`, recursive in `p`, such that `F x n` is determined by the input below `μ n`, for every
input at once. The modulus `μ n` is the least `m` such that, for every binary word `w` of length
`m`, the run of `e` on input `n` at fuel `m` succeeds against the answers that interleave
`p 0, …, p (m - 1)` with `w`. Each such run is primitive recursive, so the search is recursive in
`p`. It terminates by compactness: every input has a fuel at which its run succeeds, and a run
reads only the input below its use, so the cylinders on which some run succeeds cover Cantor space
and a finite subcover bounds the fuel. A run at fuel `m` reads only addresses below `m`, which
gives the modulus.

Compactness is what makes the modulus uniform. On Baire space the continuous map
`x ↦ (n ↦ x (x 0))` has no prefix length serving every input, as a regression example in
`TauCeti/Examples/Computability/TypeTwo/Basic.lean` checks.

## Main definitions

* `TauCeti.TypeTwo.toBaire`: Cantor space inside Baire space.
* `TauCeti.TypeTwo.CantorComputableIn p F`: `F` is computable relative to `p` on Cantor space.

## Main results

* `TauCeti.TypeTwo.CantorComputableIn.exists_modulus`: a map on Cantor space computable relative
  to `p` has a modulus recursive in `p`, uniform over all inputs.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- **Cantor space inside Baire space**: `false ↦ 0` and `true ↦ 1`, coordinatewise. -/
def toBaire (x : ℕ → Bool) : ℕ → ℕ := fun n => (x n).toNat

/-- The embedding of Cantor space, coordinatewise. -/
@[simp]
theorem toBaire_apply (x : ℕ → Bool) (n : ℕ) : toBaire x n = (x n).toNat :=
  (rfl)

/-- `F` on Cantor space is **computable relative to the advice** `p`: one program computes
`(F x n).toNat` from the oracle `join p (toBaire x)`, for every `x` and `n`. -/
def CantorComputableIn (p : ℕ → ℕ) (F : (ℕ → Bool) → ℕ → Bool) : Prop :=
  ∃ e : Code, ∀ x n, Code.eval (join p (toBaire x) : ℕ →. ℕ) e n = Part.some (F x n).toNat

/-- Computability relative to an advice on Cantor space, unfolded. -/
theorem cantorComputableIn_iff {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool} :
    CantorComputableIn p F ↔
      ∃ e : Code, ∀ x n, Code.eval (join p (toBaire x) : ℕ →. ℕ) e n = Part.some (F x n).toNat :=
  Iff.rfl

/-- The joined stream read by parity. -/
private theorem join_apply (p x : ℕ → ℕ) (z : ℕ) :
    join p x z = if z % 2 = 0 then p (z / 2) else x (z / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · rw [ite_eq_left (Nat.mul_mod_right 2 k), Nat.mul_div_cancel_left k two_pos, join_two_mul]
  · have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [ite_eq_right hodd, hdiv, join_two_mul_add_one]

/-- All binary words of length `m`. -/
private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (words m).flatMap fun w => [w ++ [false], w ++ [true]]

private theorem mem_words : ∀ {m : ℕ} {w : List Bool}, w ∈ words m ↔ w.length = m
  | 0, w => by simp [words, List.length_eq_zero_iff]
  | m + 1, w => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [mem_words.1 hv]
    · intro h
      obtain ⟨v, b, rfl⟩ : ∃ v b, w = v ++ [b] := by
        rcases List.eq_nil_or_concat w with rfl | ⟨v, b, rfl⟩
        · simp at h
        · exact ⟨v, b, by simp⟩
      refine ⟨v, mem_words.2 (by simpa using h), ?_⟩
      cases b <;> simp

/-- The answers of the joined oracle below `m`, for the advice values `P` and the word `w`. -/
private def answers (P : List ℕ) (w : List Bool) (m : ℕ) : List ℕ :=
  (List.range m).map fun z => if z % 2 = 0 then P.getD (z / 2) 0 else (w.getD (z / 2) false).toNat

/-- The test at length `m`: on every word of length `m`, the run at fuel `m` succeeds. -/
private def test (e : Code) (n m : ℕ) (P : List ℕ) : Bool :=
  (words m).all fun w => (Code.evaln (fun z => (answers P w m)[z]?) m e n).isSome

/-- The search stage: `m` if the test at length `m` passes. -/
private def searchStage (e : Code) (q : ℕ × ℕ × List ℕ) : Option ℕ :=
  if test e q.1 q.2.1 q.2.2 then some q.2.1 else none

/-- Below `m`, the answers for the advice prefix and a word are those of the joined oracle on any
stream extending the word. -/
private theorem answers_getElem? {p : ℕ → ℕ} {w : List Bool} {x : ℕ → Bool} {m z : ℕ}
    (hz : z < m) (hx : ∀ i < m, w.getD i false = x i) :
    (answers ((List.range m).map p) w m)[z]? = some (join p (toBaire x) z) := by
  rw [answers, List.getElem?_map, List.getElem?_range hz, Option.map_some, join_apply]
  have hzm : z / 2 < m := by omega
  split_ifs
  · simp [List.getD_eq_getElem?_getD, hzm]
  · rw [hx _ hzm, toBaire_apply]

/-- **Soundness of the test.** If the test at length `m` passes, the `n`-th output is determined
by the input below `m`. -/
private theorem eq_of_test {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool} {e : Code}
    (he : ∀ x n, Code.eval (join p (toBaire x) : ℕ →. ℕ) e n = Part.some (F x n).toNat)
    {n m : ℕ} (ht : test e n m ((List.range m).map p) = true) {x y : ℕ → Bool}
    (hxy : ∀ i < m, x i = y i) : F x n = F y n := by
  set w := (List.range m).map x
  have hw : w ∈ words m := mem_words.2 (by simp [w])
  have hwx : ∀ i < m, w.getD i false = x i := fun i hi => by
    simp [w, List.getD_eq_getElem?_getD, hi]
  have hwy : ∀ i < m, w.getD i false = y i := fun i hi => (hwx i hi).trans (hxy i hi)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 ht w hw)
  -- the one successful run computes both outputs
  have hout (x : ℕ → Bool) (hx : ∀ i < m, w.getD i false = x i) : d.output = (F x n).toNat := by
    have := Code.evaln_sound (O := (join p (toBaire x) : ℕ →. ℕ)) hd fun z hz v hv => by
      have hzm : z < m := lt_of_lt_of_le hz (Code.evaln_use_le hd)
      rw [answers_getElem? hzm hx, Option.some_inj] at hv
      rw [← hv]
      exact Part.mem_some _
    rw [he] at this
    exact Part.mem_some_iff.1 this
  have h := (hout x hwx).symm.trans (hout y hwy)
  revert h
  cases F x n <;> cases F y n <;> simp

/-- **Termination of the search.** By compactness of Cantor space, some length passes the test. -/
private theorem exists_test {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool} {e : Code}
    (he : ∀ x n, Code.eval (join p (toBaire x) : ℕ →. ℕ) e n = Part.some (F x n).toNat) (n : ℕ) :
    ∃ m, test e n m ((List.range m).map p) = true := by
  -- for each input, a fuel at which the run against the full oracle succeeds
  have hrun (x : ℕ → Bool) : ∃ k d, Code.evaln (fun z => some (join p (toBaire x) z)) k e n =
      some d := by
    obtain ⟨k, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval (n := n)
      (O := (join p (toBaire x) : ℕ →. ℕ)) (fun z v hv => by
        rw [PFun.coe_val, Part.mem_some_iff] at hv
        rw [hv]) (by rw [he]; exact Part.mem_some _)
    exact ⟨k, d, hd⟩
  choose k d hd using hrun
  -- the cylinders of these fuels cover Cantor space; take a finite subcover
  have hopen (x : ℕ → Bool) : IsOpen {y : ℕ → Bool | ∀ i < k x, y i = x i} := by
    have : {y : ℕ → Bool | ∀ i < k x, y i = x i} =
        ⋂ i ∈ Finset.range (k x), (fun y : ℕ → Bool => y i) ⁻¹' {x i} := by
      ext y
      simp
    rw [this]
    exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun y _ => Set.mem_iUnion.2 ⟨y, fun _ _ => rfl⟩
  -- the largest of the finitely many fuels passes the test
  refine ⟨t.sup k, List.all_eq_true.2 fun w _ => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ fun i => w.getD i false))
  have hkK : k x ≤ t.sup k := Finset.le_sup hxt
  have hrun := Code.evaln_eq_some_of_eqOn (τ := fun z => (answers ((List.range (t.sup k)).map p)
    w (t.sup k))[z]?) (hd x) fun z hz => by
    have hzk : z < k x := lt_of_lt_of_le hz (Code.evaln_use_le (hd x))
    dsimp only
    rw [answers_getElem? (lt_of_lt_of_le hzk hkK) fun _ _ => rfl, join_apply, join_apply]
    split_ifs
    · rfl
    · have hw : w.getD (z / 2) false = x (z / 2) := hyx _ (by omega)
      rw [toBaire_apply, toBaire_apply, hw]
  exact Option.isSome_iff_exists.2 ⟨_, Code.evaln_mono hkK hrun⟩

/-! ### Primitive recursiveness of the search -/

private theorem primrec_words : Primrec words := by
  have h : Primrec₂ fun (_ : ℕ) (ws : List (List Bool)) =>
      ws.flatMap fun w => [w ++ [false], w ++ [true]] :=
    (Primrec.list_flatMap Primrec.snd
      (Primrec.list_cons.comp (Primrec.list_append.comp Primrec.snd (Primrec.const [false]))
        (Primrec.list_cons.comp (Primrec.list_append.comp Primrec.snd (Primrec.const [true]))
          (Primrec.const []))).to₂).to₂
  refine (Primrec.nat_rec₁ [[]] h).of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => rw [words, ← ih]

private theorem primrec_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl

private theorem primrec_answers :
    Primrec fun q : List ℕ × List Bool × ℕ => answers q.1 q.2.1 q.2.2 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (primrec_toNat.comp ((Primrec.list_getD false).comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to₂

private theorem primrec_test (e : Code) :
    Primrec fun q : ℕ × ℕ × List ℕ => test e q.1 q.2.1 q.2.2 :=
  Primrec.list_all (primrec_words.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp (Primrec.pair
      (primrec_answers.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.const e) (Primrec.fst.comp Primrec.fst)))))).to₂

private theorem primrec_searchStage (e : Code) : Primrec (searchStage e) :=
  (Primrec.cond (primrec_test e) (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const none)).of_eq fun q => by
    unfold searchStage
    cases test e q.1 q.2.1 q.2.2 <;> rfl

/-- **The uniform modulus on Cantor space.** A map computable relative to `p` has a modulus
recursive in `p`: each output coordinate `n` is determined by the input below `μ n`, for every
input at once. -/
theorem CantorComputableIn.exists_modulus {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool}
    (hF : CantorComputableIn p F) :
    ∃ μ : ℕ → ℕ, Nat.RecursiveIn {(p : ℕ →. ℕ)} (μ : ℕ →. ℕ) ∧
      ∀ x y n, (∀ i < μ n, x i = y i) → F x n = F y n := by
  classical
  obtain ⟨e, he⟩ := cantorComputableIn_iff.1 hF
  have hex := exists_test he
  refine ⟨fun n => Nat.find (hex n), ?_, fun x y n hxy => eq_of_test he (Nat.find_spec (hex n)) hxy⟩
  -- the search for the first passing length is one program relative to `p`
  obtain ⟨c, hc⟩ := Code.exists_code_rfindOpt_answers (primrec_searchStage e)
  have hμ : Code.eval (p : ℕ →. ℕ) c = ((fun n => Nat.find (hex n) : ℕ → ℕ) : ℕ →. ℕ) := by
    funext n
    rw [hc, PFun.coe_val, Part.eq_some_iff, Nat.rfindOpt]
    have hmem : Nat.find (hex n) ∈
        Nat.rfind fun k => ((searchStage e (n, k, (List.range k).map p)).isSome : Part Bool) :=
      Nat.mem_rfind.2 ⟨by simp [searchStage, Nat.find_spec (hex n)],
        fun hk => by simp [searchStage, Nat.find_min (hex n) hk]⟩
    exact Part.mem_bind_iff.2 ⟨_, hmem, by simp [searchStage, Nat.find_spec (hex n)]⟩
  rw [← hμ]
  exact Code.recursiveIn_eval _ c

end TauCeti.TypeTwo
