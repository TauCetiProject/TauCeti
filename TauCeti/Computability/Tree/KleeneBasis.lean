/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PiLex
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.Tree.Basic
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Data.List.GetD
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections
import TauCeti.SetTheory.Descriptive.Tree.FiniteBranching

/-!
# Kleene's basis theorem for computable binary trees

For any oracle `X : Set ℕ` and any `X`-computable binary tree `T : Descriptive.tree Bool`, the
nodes with infinitely many extensions in `T` form a `Π⁰₁(X)` predicate
(`TauCeti.Computability.isPi_one_infinite_subAt`). Consequently, every infinite `X`-computable
binary tree has an `X.jump`-computable leftmost infinite branch
(`TauCeti.Computability.exists_leftmost_isBranch_turingReducible_jump`, **Kleene's basis theorem**).

## Main results

* `TauCeti.Computability.isPi_one_infinite_subAt`: extendible nodes of an `X`-computable binary
  tree form a `Π⁰₁(X)` predicate.
* `TauCeti.Computability.exists_leftmost_isBranch_turingReducible_jump`: Kleene's basis theorem
  relative to `X`—every infinite `X`-computable binary tree has an `X.jump`-computable leftmost
  infinite branch.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §2.8.17.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§III.1, VIII.1.
-/

public section

namespace TauCeti.Computability

open TauCeti.ArithmeticalHierarchy

/-- For an `X`-computable binary tree `T`, the nodes with infinitely many extensions in `T` form
a `Π⁰₁(X)` predicate. -/
theorem isPi_one_infinite_subAt {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    IsPi X 1 fun σ : List Bool => (Descriptive.Tree.subAt T σ : Set (List Bool)).Infinite := by
  have hmem : IsSigma X 0 (fun p : List Bool × List Bool => p.1 ++ p.2 ∈ T) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTX).preimage
      (Primrec.encode.comp (Primrec.list_append.comp Primrec.fst Primrec.snd)).computableIn).of_eq
      fun _ => encode_mem_encodeTree_iff
  let binStrings (n : ℕ) : List (List Bool) := (List.replicate n [false, true]).sections
  have hbin : Primrec binStrings :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hmem_bin : ∀ n τ, τ ∈ binStrings n ↔ τ.length = n := fun n τ => by
    simp only [binStrings, List.mem_sections_replicate, and_iff_left_iff_imp]
    intro _ b _
    cases b <;> simp
  have hmem_idx : IsSigma X 0
      (fun p : (List Bool × ℕ) × ℕ => p.1.1 ++ (binStrings p.1.2).getD p.2 [] ∈ T) :=
    hmem.preimage ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.list_getD ([] : List Bool)).comp (hbin.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).computableIn
  have hlen :
      IsSigma X 0 (fun q : List Bool × ℕ => ∃ τ : List Bool, τ.length = q.2 ∧ q.1 ++ τ ∈ T) := by
    refine (hmem_idx.exists_lt
      (Primrec.list_length.comp (hbin.comp Primrec.snd)).computableIn).of_eq fun q => ?_
    simp_rw [← hmem_bin q.2, List.exists_mem_iff_getElem]
    refine exists_congr fun i => ⟨fun ⟨hi, h⟩ => ⟨hi, ?_⟩, fun ⟨hi, h⟩ => ⟨hi, ?_⟩⟩
    · rwa [List.getD_eq_getElem _ _ hi] at h
    · rwa [List.getD_eq_getElem _ _ hi]
  exact (isPi_succ_iff.2 ⟨_, hlen, fun _ => Iff.rfl⟩).of_eq fun σ =>
    ((Descriptive.Tree.isFinitelyBranching_of_finite T).infinite_subAt_iff_forall_exists_length
      σ).symm

/-- **Kleene's basis theorem** relative to `X`: every infinite `X`-computable binary tree admits
an `X.jump`-computable leftmost infinite branch [DM, 2.8.17]. -/
theorem exists_leftmost_isBranch_turingReducible_jump {X : Set ℕ} {T : Descriptive.tree Bool}
    (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (encodeTree T).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      (∀ g : ℕ → Bool, Descriptive.Tree.IsBranch T g → toLex f ≤ toLex g) ∧
      TuringReducible (pathSet f).oracle X.jump.oracle := by
  obtain ⟨ext, hext, hext_iff⟩ := isSigma_zero_iff.1
    (isDelta_two_iff_isSigma_zero_jump.1 (isPi_one_infinite_subAt hTX).delta_succ)
  let p : ℕ → List Bool :=
    Nat.rec [] fun _ σ => cond (ext (σ ++ [false])) (σ ++ [false]) (σ ++ [true])
  let f : ℕ → Bool := fun n => !(ext (p n ++ [false]))
  let mkStep (b : Bool) : ComputableIn₂ {X.jump.oracle}
      fun (_ : ℕ) (q : ℕ × List Bool) => q.2 ++ [b] :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair (ComputableIn.const b))
  have hstep : ComputableIn₂ {X.jump.oracle}
      fun (_ : ℕ) (q : ℕ × List Bool) =>
        cond (ext (q.2 ++ [false])) (q.2 ++ [false]) (q.2 ++ [true]) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn.comp
      ((hext.comp (mkStep false)).pair ((mkStep false).pair (mkStep true)))
  have hp_comp : ComputableIn {X.jump.oracle} p :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep
  have hf_comp : ComputableIn {X.jump.oracle} f :=
    Primrec.not.computableIn.comp
      (hext.comp (Primrec.list_concat.computableIn.comp (hp_comp.pair (ComputableIn.const false))))
  have hstep_eq (n : ℕ) : p (n + 1) = p n ++ [f n] := by
    dsimp [p, f]; cases ext (p n ++ [false]) <;> rfl
  have hinf : ∀ n, (Descriptive.Tree.subAt T (p n) : Set (List Bool)).Infinite := by
    intro n
    induction n with
    | zero => simpa [p, Descriptive.Tree.subAt_nil] using hT
    | succ n ih =>
      rw [hstep_eq]
      cases h0 : ext (p n ++ [false])
      · obtain ⟨b, hb⟩ :=
          (Descriptive.Tree.isFinitelyBranching_of_finite T).exists_infinite_subAt_concat ih
        cases b
        · exact absurd hb (by rw [← hext_iff, h0]; simp)
        · simpa [f, h0] using hb
      · simpa [f, h0] using (hext_iff _).1 h0
  refine ⟨f, Descriptive.Tree.isBranch_of_step rfl hstep_eq
    fun n => Descriptive.Tree.subAt_nonempty_iff.1 (hinf n).nonempty,
    fun g hg => le_of_not_gt fun hlt => ?_,
    computableIn_iff_turingReducible_pathSet.1 hf_comp⟩
  obtain ⟨n, hagree, hn⟩ := (hlt : Pi.Lex (· < ·) (· < ·) g f)
  simp only [Pi.toLex_apply] at hagree hn
  obtain ⟨hgn, hfn⟩ := Bool.lt_iff.1 hn
  have hseg : Descriptive.Tree.initialSegment g (n + 1) = p n ++ [false] := by
    rw [Descriptive.Tree.initialSegment_succ,
      Descriptive.Tree.initialSegment_eq_initialSegment_iff.2 hagree,
      ← Descriptive.Tree.initialSegment_eq_of_step rfl hstep_eq n, hgn]
  have hext_false : ext (p n ++ [false]) = true :=
    (hext_iff _).2 (hseg ▸ hg.infinite_subAt_initialSegment (n + 1))
  simp [f, hext_false] at hfn

end TauCeti.Computability
