/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.PFun.Basic

/-!
# Extending an oracle, and degrees of partial functions

A partial value `x : Part ℕ` is *extended* by `y` when `x ≤ y` in the order of `Part`: every value
of `x` is a value of `y`. If every oracle in `O` is extended pointwise by an oracle in `O'`, then
every function recursive in `O` is extended pointwise by a function recursive in `O'`: run the
same program against the larger oracles. A computation that converges against the smaller oracle
asks only questions the smaller oracle answers, and the larger oracle gives the same answers.

For total functions this transfers reducibility: a total function computable from `f` is
computable from every extension of `f`. In particular, a total function computable from an oracle
extended by a constant function is computable (*constant simulation*).

Reducibility itself does not transfer. The function `PFun.res (fun _ => 0) X`, equal to `0` on `X`
and undefined off `X`, is extended by the constant `0`, but it is partial computable only when `X`
is c.e.

These facts show that Mathlib's `TuringDegree`, the degrees of partial functions, is the wrong
carrier for minimal degrees. If `A` is a noncomputable set, one of `A` and `Aᶜ`, say `X`, is not
c.e.; then `PFun.res (fun _ => 0) X` is computable from `A`, is not partial computable, and does
not compute `A`, because the constant `0` extends it. So its degree lies strictly between `⊥` and
the degree of `A`, and no degree of a set covers `⊥` in `TuringDegree`. Taking for `X` the
complement of the halting set gives a degree above `⊥` that bounds no nonzero degree of a set.

## Main results

* `Nat.RecursiveIn.exists_recursiveIn_ge`: **oracle extension**.
* `TuringReducible.of_le_of_forall_dom`: a total function reducible to `f` is reducible to every
  pointwise extension of `f`.
* `TuringReducible.partrec_of_le_const`: **constant simulation**.
* `PFun.res_const_turingReducible_oracle`: `PFun.res (fun _ => c) X` is computable from `X`.
* `PFun.res_turingReducible_const_iff`: the restriction of a computable function to `X` is
  computable from a constant oracle only when `X` is c.e., although the function extends it.
* `TauCeti.exists_toAntisymmetrization_mem_Ioo_oracle`,
  `TauCeti.not_bot_covBy_toAntisymmetrization_oracle`: no degree of a set covers `⊥` among the
  degrees of partial functions.
* `TauCeti.exists_bot_lt_forall_toAntisymmetrization_oracle_le`: a degree of a partial function
  above `⊥` below which the only degree of a set is `⊥`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft of 2015, Chapter 3.
-/

public section

open scoped Computability

namespace Nat.RecursiveIn

/-- **Oracle extension.** If every oracle in `O` is extended pointwise by an oracle in `O'`, every
function recursive in `O` is extended pointwise by a function recursive in `O'`: the same program,
run against the oracles of `O'`, agrees with its run against `O` wherever the latter converges. -/
theorem exists_recursiveIn_ge {O O' : Set (ℕ →. ℕ)} (hO : ∀ f ∈ O, ∃ h ∈ O', ∀ n, f n ≤ h n)
    {g : ℕ →. ℕ} (hg : Nat.RecursiveIn O g) : ∃ g', Nat.RecursiveIn O' g' ∧ ∀ n, g n ≤ g' n := by
  induction hg with
  | zero => exact ⟨_, .zero, fun _ => le_rfl⟩
  | succ => exact ⟨_, .succ, fun _ => le_rfl⟩
  | left => exact ⟨_, .left, fun _ => le_rfl⟩
  | right => exact ⟨_, .right, fun _ => le_rfl⟩
  | oracle f hf =>
    obtain ⟨h, hh, hfh⟩ := hO f hf
    exact ⟨h, .oracle h hh, hfh⟩
  | pair _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    refine ⟨_, .pair hf' hh', fun n a ha => ?_⟩
    obtain ⟨_, hk, hak⟩ := Part.mem_bind_iff.1 ha
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).1 hk
    obtain ⟨c, hc, rfl⟩ := (Part.mem_map_iff _).1 hak
    exact Part.mem_bind_iff.2 ⟨_, Part.mem_map _ (ef n b hb), Part.mem_map _ (eh n c hc)⟩
  | comp _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    refine ⟨_, .comp hf' hh', fun n a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := Part.mem_bind_iff.1 ha
    exact Part.mem_bind_iff.2 ⟨b, eh n b hb, ef b a hab⟩
  | prec _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    refine ⟨_, .prec hf' hh', fun p => ?_⟩
    dsimp only
    -- the recursion on the second component of `p` preserves extension at every step
    induction (Nat.unpair p).2 with
    | zero => exact ef _
    | succ y ih =>
      intro a ha
      obtain ⟨i, hi, hia⟩ := Part.mem_bind_iff.1 ha
      exact Part.mem_bind_iff.2 ⟨i, ih i hi, eh _ a hia⟩
  | rfind _ ihf =>
    obtain ⟨f', hf', ef⟩ := ihf
    refine ⟨_, .rfind hf', fun a => Nat.rfind_mono fun m b hb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (Part.mem_map_iff _).1 hb
    exact Part.mem_map _ (ef _ c hc)

end Nat.RecursiveIn

/-- A total function Turing reducible to `f` is Turing reducible to every pointwise extension `h`
of `f`. -/
theorem TuringReducible.of_le_of_forall_dom {f h g : ℕ →. ℕ} (hfh : ∀ n, f n ≤ h n)
    (hg : ∀ n, (g n).Dom) (hgf : g ≤ᵀ f) : g ≤ᵀ h := by
  rw [TuringReducible, RecursiveIn.iff_nat] at hgf ⊢
  obtain ⟨g', hg', hle⟩ := hgf.exists_recursiveIn_ge (O' := {h})
    (by simpa only [Set.mem_singleton_iff, exists_eq_left, forall_eq] using hfh)
  -- an extension of a total function is the function itself
  exact hg'.of_eq fun n => (Part.eq_some_iff.2 (hle n _ (Part.get_mem (hg n)))).trans
    (Part.some_get (hg n))

/-- **Constant simulation.** A total function Turing reducible to an oracle that is extended by a
constant function is partial computable. -/
theorem TuringReducible.partrec_of_le_const {f g : ℕ →. ℕ} {s : Part ℕ} (hfs : ∀ n, f n ≤ s)
    (hg : ∀ n, (g n).Dom) (hgf : g ≤ᵀ f) : Partrec g :=
  (hgf.of_le_of_forall_dom (h := fun _ => s) hfs hg).partrec_of_const

namespace PFun

/-- The restriction of the constant `c` to a set `X` is computable from `X`: search for a
confirmation that the input lies in `X`, then return `c`. -/
theorem res_const_turingReducible_oracle (X : Set ℕ) (c : ℕ) :
    res (fun _ => c) X ≤ᵀ X.oracle := by
  classical
  have hc : ComputableIn {X.oracle} fun q : ℕ × ℕ => (X.indicator 1 q.1 == (1 : ℕ)) :=
    ComputableIn.comp
      ((Primrec.beq.comp Primrec.id (Primrec.const (1 : ℕ))).to_comp.computableIn)
      (ComputableIn.comp (Set.computableIn_indicator X) ComputableIn.fst)
  have hr := RecursiveIn.rfind (p := fun n (_ : ℕ) => Part.some (X.indicator 1 n == 1)) hc
  refine RecursiveIn.iff_nat.2 (Nat.RecursiveIn.of_eq
    ((RecursiveIn.iff_nat.1 hr).map_primrec (Nat.Primrec.const c)) fun n => Part.ext fun a => ?_)
  by_cases hn : n ∈ X
  · have h0 : Nat.rfind (fun _ => Part.some true) = Part.some 0 :=
      Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨Part.mem_some _, fun h => (Nat.not_lt_zero _ h).elim⟩)
    simp [hn, h0, mem_res, eq_comm]
  · have h0 : Nat.rfind (fun _ => Part.some false) = Part.none :=
      Part.eq_none_iff.2 fun _ hk => by simpa using Nat.rfind_spec hk
    simp [hn, h0, mem_res]

/-- **Oracle extension does not give reducibility.** The restriction `PFun.res f X` of a
computable function is extended by `f` (`PFun.res_le_some`), but it is computable from a constant
oracle only when `X` is c.e. -/
theorem res_turingReducible_const_iff {f : ℕ → ℕ} (hf : Computable f) (X : Set ℕ) (s : Part ℕ) :
    res f X ≤ᵀ (fun _ => s) ↔ REPred (· ∈ X) :=
  ⟨fun h => (Computable.partrec_res_iff hf).1 h.partrec_of_const,
    fun h => ((Computable.partrec_res_iff hf).2 h).turingReducible⟩

end PFun

namespace TauCeti

/-- Every set computable from `PFun.res (fun _ => c) X` is computable. -/
theorem computablePred_of_oracle_turingReducible_res_const {X B : Set ℕ} {c : ℕ}
    (h : B.oracle ≤ᵀ PFun.res (fun _ => c) X) : ComputablePred (· ∈ B) :=
  (Set.partrec_oracle_iff B).1 <|
    h.partrec_of_le_const (PFun.res_le_some _ X) fun _ => by simp

/-- Below the degree of a noncomputable set `A` lies the degree of a partial function, strictly
above `⊥`: the function `PFun.res (fun _ => 0) X` for some `X ∈ {A, Aᶜ}` that is not c.e. -/
theorem exists_toAntisymmetrization_mem_Ioo_oracle {A : Set ℕ}
    (hA : ¬ComputablePred (· ∈ A)) :
    ∃ f : ℕ →. ℕ, toAntisymmetrization TuringReducible f ∈
      Set.Ioo ⊥ (toAntisymmetrization TuringReducible A.oracle) := by
  classical
  -- a set whose complement is also c.e. is computable
  obtain ⟨X, hXA, hXre⟩ : ∃ X : Set ℕ, X.oracle ≤ᵀ A.oracle ∧ ¬REPred (· ∈ X) := by
    by_contra! h
    exact hA (ComputablePred.computable_iff_re_compl_re.2
      ⟨h A .rfl, h Aᶜ (Set.oracle_compl_turingReducible A)⟩)
  refine ⟨PFun.res (fun _ => 0) X, bot_lt_iff_ne_bot.2 fun h => hXre ?_, lt_of_le_of_ne
    (turingDegree_le_iff.2 ((PFun.res_const_turingReducible_oracle X 0).trans hXA))
    fun h => hA (computablePred_of_oracle_turingReducible_res_const (X := X) (c := 0) ?_)⟩
  · exact (Computable.partrec_res_iff (Computable.const 0)).1
      (toAntisymmetrization_eq_bot_iff.1 h)
  · exact turingDegree_le_iff.1 h.ge

/-- **No degree of a set covers `⊥`** among the degrees of partial functions. -/
theorem not_bot_covBy_toAntisymmetrization_oracle (A : Set ℕ) :
    ¬⊥ ⋖ toAntisymmetrization TuringReducible A.oracle := fun h => by
  have hA : ¬ComputablePred (· ∈ A) := fun hc =>
    h.1.ne' (toAntisymmetrization_eq_bot_iff.2 ((Set.partrec_oracle_iff A).2 hc))
  obtain ⟨f, h₁, h₂⟩ := exists_toAntisymmetrization_mem_Ioo_oracle hA
  exact h.2 h₁ h₂

/-- **A degree of a partial function above `⊥` bounds no nonzero degree of a set.** The function
`PFun.res (fun _ => 0) Kᶜ`, for `K` the halting set, is not partial computable, but every set
computable from it is computable. -/
theorem exists_bot_lt_forall_toAntisymmetrization_oracle_le :
    ∃ f : ℕ →. ℕ, ⊥ < toAntisymmetrization TuringReducible f ∧
      ∀ B : Set ℕ, toAntisymmetrization TuringReducible B.oracle ≤
        toAntisymmetrization TuringReducible f →
          toAntisymmetrization TuringReducible B.oracle = ⊥ := by
  classical
  refine ⟨PFun.res (fun _ => 0) (∅ : Set ℕ).jumpᶜ, bot_lt_iff_ne_bot.2 fun h => ?_,
    fun B hB => toAntisymmetrization_eq_bot_iff.2 ((Set.partrec_oracle_iff B).2
      (computablePred_of_oracle_turingReducible_res_const (turingDegree_le_iff.1 hB)))⟩
  -- otherwise the complement of the halting set would be c.e.
  exact Set.not_computablePred_mem_jump ∅ (ComputablePred.computable_iff_re_compl_re.2
    ⟨Set.rePred_mem_jump_empty, (Computable.partrec_res_iff (Computable.const 0)).1
      (toAntisymmetrization_eq_bot_iff.1 h)⟩)

end TauCeti
