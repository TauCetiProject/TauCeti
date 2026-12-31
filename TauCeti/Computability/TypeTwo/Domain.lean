/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Domain
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Computability.TypeTwo.Composition
import TauCeti.Computability.TypeTwo.Join.Basic
import TauCeti.Data.PFun.Basic

/-!
# Domain and graph witnesses for Type-2 oracle computations

This file collects two reusable oracle-program constructions over Baire space:

* `TauCeti.TypeTwo.exists_code_dom_eval_join_pair`: searches across the columns
  `fun i => x (Nat.pair k i)` of a witness stream `x` inside a joined oracle `join y x`.
* `TauCeti.TypeTwo.ComputesIn.exists_code_not_dom_eval_iff_eq`: effective closed graph for
  relative Type-2 computations — given a program computing `f` relative to advice `z`, constructs
  a program whose divergence on `join (join z y) x` characterizes `f x = y`.
-/

public section

open Encodable TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- A program halting on `join y x` at input `n` iff for some `k`, `c` halts on `Nat.pair n k`
against `join y (fun i => x (Nat.pair k i))`. -/
theorem exists_code_dom_eval_join_pair (c : Code) :
    ∃ d : Code, ∀ (y x : ℕ → ℕ) (n : ℕ),
      (Code.eval (join y x : ℕ →. ℕ) d n).Dom ↔
        ∃ k, (Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k)).Dom := by
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, hJpr, hJ⟩ := exists_parityJoin_join
  let prog : ℕ → Code := fun k => c.subst (J evenQ (oddQ.curry k))
  have hprog : Primrec prog :=
    Code.primrec₂_subst.comp (Primrec.const c)
      (hJpr.comp (Primrec.const evenQ)
        (Code.primrec₂_curry.comp (Primrec.const oddQ) Primrec.id))
  let g : ℕ → ℕ := fun p => Nat.pair (encode (prog p.unpair.2)) p
  have hg : Primrec g :=
    Primrec₂.natPair.comp (Primrec.encode.comp (hprog.comp (Primrec.snd.comp Primrec.unpair))) .id
  obtain ⟨cg, hcg⟩ := Code.exists_code_of_computable hg.to_comp
  refine ⟨Code.projDom (Code.comp Code.universal cg), fun y x n => ?_⟩
  have hdom : (Code.eval (join y x : ℕ →. ℕ) (Code.projDom (Code.comp Code.universal cg)) n).Dom ↔
      ∃ k, (Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k)).Dom := by
    simpa [PFun.Dom] using
      Set.ext_iff.1 (Code.dom_eval_projDom (join y x) (Code.comp Code.universal cg)) n
  rw [hdom]
  refine exists_congr fun k => ?_
  have hcur : Code.eval (join y x : ℕ →. ℕ) (oddQ.curry k) =
      ((fun i => x (Nat.pair k i) : ℕ → ℕ) : ℕ →. ℕ) :=
    funext fun i => by rw [Code.eval_curry, hodd, PFun.coe_val, PFun.coe_val]
  have heval : Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k) =
      Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k) := by
    rw [Code.eval_comp, hcg, PFun.some_bind]
    simp only [g, Nat.unpair_pair]
    rw [Code.eval_universal, Denumerable.ofNat_encode]
    dsimp only [prog]
    rw [Code.eval_subst, hJ (heven y x) hcur]
  rw [heval]

/-- **Effective closed graph for relative Type-2 computations.** From a program computing `f`
relative to advice `z`, there is a program whose divergence on `join (join z y) x` (at any input
`n`) characterizes `f x = y`. -/
theorem ComputesIn.exists_code_not_dom_eval_iff_eq {eF : Code} {z : ℕ → ℕ}
    {f : (ℕ → ℕ) → ℕ → ℕ} (hf : ComputesIn z eF f) :
    ∃ c : Code, ∀ y x n, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c n).Dom ↔ f x = y := by
  obtain ⟨comp, -, hcomp⟩ := exists_compose
  obtain ⟨eId, hid⟩ := exists_forall_computesIn_id
  obtain ⟨eConst, hconst⟩ := exists_forall_computesIn_const
  obtain ⟨ceq, hceq⟩ := Code.exists_code_of_computable
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)).to_comp
  let fCode : Code := comp eF eId
  let yCode : Code := comp eId eConst
  let probe : Code := .comp ceq (.pair fCode yCode)
  refine ⟨(Code.rangeDom probe).fixInput 0, fun y x n => ?_⟩
  have hprobe : ∀ k, Code.eval (join (join z y) x : ℕ →. ℕ) probe k =
      Part.some (if f x k = y k then 1 else 0) := fun k => by
    have hfx : f x k ∈ Code.eval (join (join z y) x : ℕ →. ℕ) fCode k := by
      rw [computesIn_iff.1 (hcomp z y eF eId f id hf (hid y)) x k]
      exact Part.mem_some _
    have hyn : y k ∈ Code.eval (join (join z y) x : ℕ →. ℕ) yCode k := by
      rw [computesIn_iff.1 (hcomp z y eId eConst id (fun _ => y) (hid z) (hconst y)) x k]
      exact Part.mem_some _
    rw [Code.eval_comp_pair hfx hyn, hceq]
    simp
  have hdom : (Code.eval (join (join z y) x : ℕ →. ℕ) ((Code.rangeDom probe).fixInput 0) n).Dom ↔
      ∃ k, f x k ≠ y k := by
    rw [Code.eval_fixInput]
    have hmem : (Code.eval (join (join z y) x : ℕ →. ℕ) (Code.rangeDom probe) 0).Dom ↔
        0 ∈ (Code.eval (join (join z y) x : ℕ →. ℕ) probe).ran := by
      simpa [PFun.Dom] using Set.ext_iff.1 (Code.dom_eval_rangeDom (join (join z y) x) probe) 0
    rw [hmem]
    simp only [PFun.ran, Set.mem_ofPred_eq, hprobe, Part.mem_some_iff]
    exact exists_congr fun k => by by_cases h : f x k = y k <;> simp [h]
  exact (not_congr hdom).trans (by simp [funext_iff])

end TauCeti.TypeTwo
