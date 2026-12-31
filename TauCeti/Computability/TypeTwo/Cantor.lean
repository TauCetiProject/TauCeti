/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.TypeTwo.Basic
public import TauCeti.Data.List.Sections
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.TypeTwo.Interpreter

/-!
# Cantor space: the uniform modulus and the characterization of continuity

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

The modulus makes every computable map continuous, and conversely a continuous map is computable
relative to some advice: extend it to Baire space by reading positive entries as `true`, and apply
the fixed interpreter to the extension, which agrees with the map on the points `toBaire x`.

## Main definitions

* `TauCeti.TypeTwo.toBaire`: Cantor space inside Baire space.
* `TauCeti.TypeTwo.CantorComputableIn p F`: `F` is computable relative to `p` on Cantor space.

## Main results

* `TauCeti.TypeTwo.exists_forall_mem_allBoolLists_isSome_evaln`: a compactness cover lemma for
  bounded oracle runs over Cantor space.
* `TauCeti.TypeTwo.CantorComputableIn.exists_modulus`: a map on Cantor space computable relative
  to `p` has a modulus recursive in `p`, uniform over all inputs.
* `TauCeti.TypeTwo.CantorComputableIn.continuous`: a map on Cantor space computable relative to
  some advice is continuous.
* `TauCeti.TypeTwo.continuous_iff_exists_cantorComputableIn`: a map on Cantor space is continuous
  exactly when it is computable relative to some advice.

## References

* C. Freer, `computable-analysis`, commit `8e75bb7`,
  <https://github.com/cameronfreer/computable-analysis/tree/8e75bb7b52>,
  `ComputableAnalysis/TypeTwo/PrefixTable.lean`: related work, the unrelativized uniform prefix
  search `uniformPrefixTableSearch`.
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

/-- The answers of the joined oracle below `m`, for the advice values `P` and the word `w`. -/
private def answers (P : List ℕ) (w : List Bool) (m : ℕ) : List ℕ :=
  (List.range m).map fun z => if z % 2 = 0 then P.getD (z / 2) 0 else (w.getD (z / 2) false).toNat

/-- The test at length `m`: on every binary word of length `m` (`List.allBoolLists m`), the run at
fuel `m` succeeds. -/
private def test (e : Code) (n m : ℕ) (P : List ℕ) : Bool :=
  (List.allBoolLists m).all fun w =>
    (Code.evaln (fun z => (answers P w m)[z]?) m e n).isSome

/-- The search stage: `m` if the test at length `m` passes. -/
private def searchStage (e : Code) (q : ℕ × ℕ × List ℕ) : Option ℕ :=
  if test e q.1 q.2.1 q.2.2 then some q.2.1 else none

/-- Below `m`, the answers for the advice prefix and a word are those of the joined oracle on any
stream extending the word. -/
private theorem answers_getElem? {p : ℕ → ℕ} {w : List Bool} {x : ℕ → Bool} {m z : ℕ}
    (hz : z < m) (hx : ∀ i < m, w.getD i false = x i) :
    (answers ((List.range m).map p) w m)[z]? = some (join p (toBaire x) z) := by
  have hzm : z / 2 < m := by omega
  simp only [answers, List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.some_inj,
    join_apply]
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
  have hw : w ∈ List.allBoolLists m :=
    List.mem_allBoolLists.2 (by simp [w])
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

/-- **Compactness cover for Cantor-space oracle runs.** If an oracle program `c` halts on input
`n` against every stream oracle `O x` (`x : ℕ → Bool`), and finite-word answer tables `σ m w`
agree with `O x` below `k` whenever `w` has length `m ≥ k` and matches `x` below `k`, then at
some level `m` every binary word of length `m` makes `c` halt on `n` at fuel `m`. -/
theorem exists_forall_mem_allBoolLists_isSome_evaln {O : (ℕ → Bool) → ℕ → ℕ}
    {σ : ℕ → List Bool → ℕ → Option ℕ} {c : Code} {n : ℕ}
    (hdom : ∀ x : ℕ → Bool, (Code.eval (O x : ℕ →. ℕ) c n).Dom)
    (hagree : ∀ {m k : ℕ} {w : List Bool} {x : ℕ → Bool},
      w.length = m → k ≤ m → (∀ i < k, w.getD i false = x i) →
      ∀ z < k, σ m w z = some (O x z)) :
    ∃ m, ∀ w ∈ List.allBoolLists m, (Code.evaln (σ m w) m c n).isSome = true := by
  have hrun (x : ℕ → Bool) : ∃ k d, Code.evaln (fun z => some (O x z)) k c n = some d := by
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (hdom x)
    obtain ⟨k, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval (n := n)
      (O := (O x : ℕ →. ℕ)) (fun z u hu => by
        rw [PFun.coe_val, Part.mem_some_iff] at hu
        rw [hu]) hv
    exact ⟨k, d, hd⟩
  choose k d hd using hrun
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => PiNat.cylinder x (k x))
    (fun x => PiNat.isOpen_cylinder (fun _ => Bool) x (k x))
    fun y _ => Set.mem_iUnion.2 ⟨y, PiNat.self_mem_cylinder y _⟩
  refine ⟨t.sup k, fun w hw => ?_⟩
  have hlen : w.length = t.sup k := List.mem_allBoolLists.1 hw
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ fun i => w.getD i false))
  have hkM : k x ≤ t.sup k := Finset.le_sup hxt
  have hrun' := Code.evaln_eq_some_of_eqOn (τ := σ (t.sup k) w) (hd x) fun z hz => by
    have hzk : z < k x := lt_of_lt_of_le hz (Code.evaln_use_le (hd x))
    exact (hagree hlen hkM (fun i hi => PiNat.mem_cylinder_iff.1 hyx i hi) z hzk).symm
  exact Option.isSome_iff_exists.2 ⟨_, Code.evaln_mono hkM hrun'⟩

/-- **Termination of the search.** By compactness of Cantor space, some length passes the test. -/
private theorem exists_test {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool} {e : Code}
    (he : ∀ x n, Code.eval (join p (toBaire x) : ℕ →. ℕ) e n = Part.some (F x n).toNat) (n : ℕ) :
    ∃ m, test e n m ((List.range m).map p) = true := by
  obtain ⟨m, hm⟩ := exists_forall_mem_allBoolLists_isSome_evaln
    (O := fun x => join p (toBaire x))
    (σ := fun m w z => (answers ((List.range m).map p) w m)[z]?)
    (c := e) (n := n)
    (fun x => by simp [he x n])
    (fun {_ k w x} _ hkm hx z hzk => by
      rw [answers_getElem? (lt_of_lt_of_le hzk hkm) (fun _ _ => rfl), Option.some_inj]
      exact PiNat.mem_cylinder_iff.1 (join_mem_cylinder (p := p) (m := k)
        (x := toBaire x) (y := toBaire fun i => w.getD i false)
        (PiNat.mem_cylinder_iff.2 fun i hi => by
          rw [toBaire_apply, toBaire_apply]
          exact congrArg Bool.toNat (hx i hi))) z (by omega))
  exact ⟨m, List.all_eq_true.2 hm⟩

/-! ### Primitive recursiveness of the search -/

private theorem primrec_answers :
    Primrec fun q : List ℕ × List Bool × ℕ => answers q.1 q.2.1 q.2.2 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.bool_toNat.comp ((Primrec.list_getD false).comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to₂

private theorem primrec_test (e : Code) :
    Primrec fun q : ℕ × ℕ × List ℕ => test e q.1 q.2.1 q.2.2 :=
  Primrec.list_all (Primrec.list_allBoolLists.comp (Primrec.fst.comp Primrec.snd))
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
  obtain ⟨c, hc⟩ := Code.exists_code_rfindOpt_answers (primrec_searchStage e).to_comp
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

/-- **Computable maps on Cantor space are continuous.** By the uniform modulus, each output
coordinate is constant on a cylinder around every input. -/
theorem CantorComputableIn.continuous {p : ℕ → ℕ} {F : (ℕ → Bool) → ℕ → Bool}
    (hF : CantorComputableIn p F) : Continuous F := by
  obtain ⟨μ, -, hμ⟩ := hF.exists_modulus
  refine continuous_pi fun n => continuous_def.2 fun S _ => isOpen_iff_mem_nhds.2 fun x hx => ?_
  -- the cylinder of length `μ n` around `x` is an open neighbourhood on which `F · n` is constant
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder (fun _ => Bool) x (μ n)).mem_nhds (PiNat.self_mem_cylinder x (μ n)))
    fun y hy => ?_
  rw [Set.mem_preimage, hμ y x n fun i hi => PiNat.mem_cylinder_iff.1 hy i hi]
  exact hx

/-- **Continuity is relative computability on Cantor space**: a map on Cantor space is continuous
exactly when it is computable relative to some advice stream. -/
theorem continuous_iff_exists_cantorComputableIn {F : (ℕ → Bool) → ℕ → Bool} :
    Continuous F ↔ ∃ p, CantorComputableIn p F := by
  refine ⟨fun hF => ?_, fun ⟨_, hp⟩ => hp.continuous⟩
  -- extend `F` to Baire space by reading positive entries as `true`
  set G : (ℕ → ℕ) → ℕ → ℕ := fun y n => (F (fun i => decide (0 < y i)) n).toNat with hG
  have hb : Continuous fun (y : ℕ → ℕ) (i : ℕ) => decide (0 < y i) := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun k : ℕ => decide (0 < k))).comp (continuous_apply i)
  have hGc : Continuous G := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := Bool.toNat)).comp ((continuous_apply n).comp (hF.comp hb))
  obtain ⟨e, he⟩ := exists_interpreter
  refine ⟨adviceTable G, cantorComputableIn_iff.2 ⟨e, fun x n => ?_⟩⟩
  -- `G` agrees with `F` on the points of Cantor space
  have hx : (fun i => decide (0 < toBaire x i)) = x := funext fun i => by cases h : x i <;> simp [h]
  rw [computesIn_iff.1 (he G hGc) (toBaire x) n, hG]
  dsimp only
  rw [hx]

end TauCeti.TypeTwo
