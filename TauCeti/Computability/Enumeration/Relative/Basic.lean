/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Enumeration.Relative.Code
public import TauCeti.Computability.Enumeration.Serialization
public import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Closure

/-!
# Relative stage characterizations of Σ⁰₁ sets

This file combines the normalized domain stages `TauCeti.Oracle.Single.Code.domStage` from
`TauCeti.Computability.Enumeration.Relative.Code` with serialization
(`TauCeti.Computability.Enumeration.Serialization`) and the first level of the arithmetical
hierarchy (`TauCeti.Computability.Hierarchy.One`) to characterize `IsSigma Z 1` predicates on `ℕ`
as limits of `Z`-computable monotone finite stages, with or without single-entry serialization.

## Main results

* `TauCeti.Enumeration.computableIn_serializedStage_domStage_setAnswers`: relative serialization
  produces uniformly `Z`-computable domain stages.
* `TauCeti.Enumeration.isSigma_one_mem_stageLimit`,
  `TauCeti.Enumeration.isSigma_one_mem_stageLimit_of_equivBitIndices`: limits of finite stages
  with `Z`-computable membership (in particular, `Z`-computable binary codes) are Σ⁰₁ relative
  to `Z`.
* `TauCeti.Enumeration.isSigma_one_iff_exists_stages`,
  `TauCeti.Enumeration.isSigma_one_iff_exists_serialized_stages`: relative stage characterizations
  of Σ⁰₁ predicates on `ℕ`.
* `TauCeti.Enumeration.exists_computableIn_stabilizes`: a `J`-computable finite-prefix
  stabilization modulus for monotone enumerations of `J` with `J`-computable stage codes.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapters II.1–2 and III.1.
-/

public section

open TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace TauCeti.Enumeration

/-- The canonical `Z`-relative c.e. domain enumerations have uniformly `Z`-computable serialized
stages. -/
theorem computableIn_serializedStage_domStage_setAnswers (Z : Set ℕ) :
    ComputableIn {Z.oracle} fun p : Code × ℕ =>
      Finset.equivBitIndices.symm (serializedStage (p.1.domStage (Code.setAnswers Z)) p.2) :=
  computableIn_serializedStage (A := fun c : Code => c.domStage (Code.setAnswers Z))
    (Code.computableIn_domStage_setAnswers Z)

/-- The limit of finite stages whose membership relation is `Z`-computable is Σ⁰₁ relative to
`Z`. -/
theorem isSigma_one_mem_stageLimit {Z : Set ℕ} {A : ℕ → Finset ℕ}
    (hA : ComputableIn {Z.oracle} fun p : ℕ × ℕ => decide (p.2 ∈ A p.1)) :
    IsSigma Z 1 fun x => x ∈ stageLimit A :=
  isSigma_one_iff.2 ⟨fun p => decide (p.1 ∈ A p.2),
    hA.comp (ComputableIn.snd.pair ComputableIn.fst), fun x => by simp⟩

/-- The limit of finite stages whose binary codes are `Z`-computable is Σ⁰₁ relative to `Z`. -/
theorem isSigma_one_mem_stageLimit_of_equivBitIndices {Z : Set ℕ} {A : ℕ → Finset ℕ}
    (hA : ComputableIn {Z.oracle} fun s => Finset.equivBitIndices.symm (A s)) :
    IsSigma Z 1 fun x => x ∈ stageLimit A :=
  isSigma_one_mem_stageLimit (computableIn_mem_of_computableIn_equivBitIndices hA)

/-- A predicate on `ℕ` is Σ⁰₁ relative to `Z` if and only if it is the limit of increasing finite
stages, starting empty, whose binary finite-set codes are `Z`-computable. -/
theorem isSigma_one_iff_exists_stages {Z : Set ℕ} {p : ℕ → Prop} :
    IsSigma Z 1 p ↔ ∃ A : ℕ → Finset ℕ, Monotone A ∧ A 0 = ∅ ∧
      ComputableIn {Z.oracle} (fun s => Finset.equivBitIndices.symm (A s)) ∧
      stageLimit A = {x | p x} := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hp
    refine ⟨c.domStage (Code.setAnswers Z), c.monotone_domStage _, c.domStage_zero _,
      (Code.computableIn_domStage_setAnswers Z).comp
        ((ComputableIn.const c).pair ComputableIn.id), ?_⟩
    rw [Code.stageLimit_domStage_setAnswers]
    ext x
    exact (hc x).symm
  · rintro ⟨A, -, -, hA, hlim⟩
    exact (isSigma_one_mem_stageLimit_of_equivBitIndices hA).of_eq fun x => by
      rw [hlim, Set.mem_ofPred_eq]

/-- A predicate on `ℕ` is Σ⁰₁ relative to `Z` if and only if it is the limit of increasing
`Z`-computable finite stages starting empty with at most one new entry per stage. -/
theorem isSigma_one_iff_exists_serialized_stages {Z : Set ℕ} {p : ℕ → Prop} :
    IsSigma Z 1 p ↔ ∃ A : ℕ → Finset ℕ, Monotone A ∧ A 0 = ∅ ∧
      (∀ s, (fresh A s).card ≤ 1) ∧
      ComputableIn {Z.oracle} (fun s => Finset.equivBitIndices.symm (A s)) ∧
      stageLimit A = {x | p x} := by
  constructor
  · intro hp
    obtain ⟨A, -, -, hA, hlim⟩ := isSigma_one_iff_exists_stages.1 hp
    exact exists_serialized_stages_of_stages ⟨A, hA, hlim⟩
  · rintro ⟨A, hmono, hzero, -, hA, hlim⟩
    exact isSigma_one_iff_exists_stages.2 ⟨A, hmono, hzero, hA, hlim⟩

/-- **Effective finite-prefix stabilization.** For a monotone enumeration `A` with limit `J`
whose binary stage codes are computable from `J`, there is a `J`-computable modulus `f` such
that from stage `f n` onward, `A s` agrees with `J` below `n`. -/
theorem exists_computableIn_stabilizes {J : Set ℕ} {A : ℕ → Finset ℕ}
    (hmono : Monotone A)
    (hA : ComputableIn {J.oracle} fun s => Finset.equivBitIndices.symm (A s))
    (hlim : stageLimit A = J) :
    ∃ f : ℕ → ℕ, ComputableIn {J.oracle} f ∧
      ∀ n s, f n ≤ s → ∀ x < n, x ∈ A s ↔ x ∈ J := by
  classical
  have hmemJ : IsSigma J 0 fun q : (ℕ × ℕ) × ℕ => q.2 ∈ J :=
    (isSigma_zero_mem_iff_turingReducible.2 .rfl).preimage ComputableIn.snd
  have hmemA : IsSigma J 0 fun q : (ℕ × ℕ) × ℕ => q.2 ∈ A q.1.2 :=
    isSigma_zero_iff.2 ⟨_,
      (TauCeti.computableIn_mem_of_computableIn_equivBitIndices hA).comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd),
      fun q => decide_eq_true_iff⟩
  have hstab : IsSigma J 0 fun p : ℕ × ℕ => ∀ x < p.1, x ∈ J → x ∈ A p.2 :=
    (IsSigma.imp (isPi_zero_iff.2 hmemJ) hmemA).forall_lt ComputableIn.fst
  obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 hstab
  have hex : ∀ n, ∃ s, b (n, s) = true := fun n => by
    obtain ⟨s₀, hs₀⟩ := finite_prefix_stabilizes hmono n
    exact ⟨s₀, (hbeq (n, s₀)).2 fun x hx hxJ => (hs₀ s₀ le_rfl x hx).2 (hlim.symm ▸ hxJ)⟩
  refine ⟨fun n => Nat.find (hex n), ComputableIn.find (hb.of_eq fun _ => by simp) hex,
    fun n s hs x hx => ⟨fun hxA => hlim ▸ subset_stageLimit A s hxA, fun hxJ => ?_⟩⟩
  exact hmono hs ((hbeq (n, Nat.find (hex n))).1 (Nat.find_spec (hex n)) x hx hxJ)

end TauCeti.Enumeration
