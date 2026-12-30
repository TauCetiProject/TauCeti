/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Arithmetical.Basic
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Data.PFun.Basic

/-!
# Closure properties of lightface arithmetical pointsets

This file proves the standard closure properties of the lightface arithmetical pointclasses
`TauCeti.ArithmeticalPointset.IsSigma`, `IsPi`, and `IsDelta` on `α × (ℕ → ℕ)`:

* Post complementation (`isDelta_one_iff_isSigma_zero`): `Δ⁰₁` coincides with `Σ⁰₀`.
* Closure under conjunction, disjunction, implication, and finite unions and intersections.
* Quantifier contraction for unbounded number quantifiers and quantifiers over any `Primcodable`
  type at positive levels.
* Monotonicity across levels (`IsSigma.succ`, `IsPi.succ`, `IsSigma.of_le`, `IsPi.of_le`,
  `IsDelta.of_le`, and the `Δ⁰_{n+1}` inclusions).
* Closure under bounded number quantifiers (`∃ y < b p`, `∀ y < b p`, `∃ y ≤ b p`, `∀ y ≤ b p`)
  for any uniformly computable bound `b`.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalPointset

variable {n m : ℕ} {α : Type*} [Primcodable α] {P Q : α × (ℕ → ℕ) → Prop}

/-! ### Post complementation -/

private theorem eval_postSearch {b₁ b₂ : (α × ℕ) × (ℕ → ℕ) → Bool} {c₁ c₂ : Code}
    (hc₁ : ∀ (p : α × ℕ) (x : ℕ → ℕ),
      Code.eval (x : ℕ →. ℕ) c₁ (encode p) = Part.some (encode (b₁ (p, x))))
    (hc₂ : ∀ (p : α × ℕ) (x : ℕ → ℕ),
      Code.eval (x : ℕ →. ℕ) c₂ (encode p) = Part.some (encode (b₂ (p, x))))
    (a : α) (x : ℕ → ℕ) (hex : ∃ y, b₁ ((a, y), x) = true ∨ b₂ ((a, y), x) = true) :
    let cOr := Code.boolOr c₁ c₂
    let cSearch := Code.comp (Code.rfind' (Code.boolNot cOr))
      (Code.pair (Code.pair Code.left Code.right) Code.zero)
    Code.eval (x : ℕ →. ℕ) (Code.comp c₁ (Code.pair (Code.pair Code.left Code.right) cSearch))
      (encode a) = Part.some (encode (b₁ ((a, Nat.find hex), x))) := by
  classical
  have hsum : ∀ y : ℕ, Code.eval (x : ℕ →. ℕ) (Code.boolOr c₁ c₂) (Nat.pair (encode a) y) =
      Part.some (encode (b₁ ((a, y), x) || b₂ ((a, y), x))) := fun y =>
    Code.eval_boolOr (x : ℕ →. ℕ) c₁ c₂ (Nat.pair (encode a) y)
      (b₁ ((a, y), x)) (b₂ ((a, y), x))
      (by rw [show Nat.pair (encode a) y = encode (a, y) by rw [encode_prod_val]; rfl,
            hc₁ (a, y) x]; exact Part.mem_some _)
      (by rw [show Nat.pair (encode a) y = encode (a, y) by rw [encode_prod_val]; rfl,
            hc₂ (a, y) x]; exact Part.mem_some _)
  have hneg : ∀ y : ℕ, Code.eval (x : ℕ →. ℕ) (Code.boolNot (Code.boolOr c₁ c₂))
      (Nat.pair (encode a) y) = Part.some (encode (!(b₁ ((a, y), x) || b₂ ((a, y), x)))) :=
    fun y => Code.eval_boolNot (x : ℕ →. ℕ) (Code.boolOr c₁ c₂) (Nat.pair (encode a) y) _
      (by rw [hsum y]; exact Part.mem_some _)
  have hfind : Code.eval (x : ℕ →. ℕ) (Code.comp (Code.rfind' (Code.boolNot (Code.boolOr c₁ c₂)))
      (Code.pair (Code.pair Code.left Code.right) Code.zero)) (encode a) =
      Part.some (Nat.find hex) := by
    rw [Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind, Code.eval_rfind',
      Part.eq_some_iff, Part.mem_map_iff]
    refine ⟨Nat.find hex, Nat.mem_rfind.2 ⟨?_, fun {i} hi => ?_⟩, by simp⟩
    · simp only [Nat.add_zero, hneg]
      rcases Nat.find_spec hex with hs | hs <;> simp [hs]
    · simp only [Nat.add_zero, hneg]
      have hm := Nat.find_min hex hi
      push Not at hm
      simp [hm.1, hm.2]
  dsimp only
  rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_pair_left_right _), hfind,
    Part.map_some, PFun.some_bind,
    show Nat.pair (encode a) (Nat.find hex) = encode (a, Nat.find hex) by
      rw [encode_prod_val]; rfl,
    hc₁ (a, Nat.find hex) x]

/-- **Post complementation.** A lightface `Δ⁰₁` pointset is `Σ⁰₀`. -/
theorem isDelta_one_iff_isSigma_zero : IsDelta 1 P ↔ IsSigma 0 P := by
  classical
  refine ⟨fun h => ?_, fun h => isDelta_iff.2
    ⟨h.one_of_zero, isSigma_not_iff.1 (isSigma_not_iff.2 (isPi_zero_iff.2 h)).one_of_zero⟩⟩
  obtain ⟨hP, hNP⟩ := isDelta_iff.1 h
  obtain ⟨b₁, hb₁, h₁⟩ := isSigma_one_iff.1 hP
  obtain ⟨b₂, hb₂, h₂⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hNP)
  obtain ⟨c₁, hc₁⟩ := uniformComputable_iff.1 hb₁
  obtain ⟨c₂, hc₂⟩ := uniformComputable_iff.1 hb₂
  have hex : ∀ p : α × (ℕ → ℕ), ∃ y, b₁ ((p.1, y), p.2) = true ∨ b₂ ((p.1, y), p.2) = true :=
    fun p => if hp : P p then let ⟨y, hy⟩ := (h₁ p).1 hp; ⟨y, Or.inl hy⟩
      else let ⟨y, hy⟩ := (h₂ p).1 hp; ⟨y, Or.inr hy⟩
  let cOr := Code.boolOr c₁ c₂
  let cSearch := Code.comp (Code.rfind' (Code.boolNot cOr))
    (Code.pair (Code.pair Code.left Code.right) Code.zero)
  refine isSigma_zero_iff.2 ⟨fun p => b₁ ((p.1, Nat.find (hex p)), p.2),
    uniformComputable_iff.2
      ⟨Code.comp c₁ (Code.pair (Code.pair Code.left Code.right) cSearch),
        fun a x => eval_postSearch hc₁ hc₂ a x (hex (a, x))⟩,
    fun p => ⟨fun hb => (h₁ p).2 ⟨_, hb⟩, fun hp => ?_⟩⟩
  rcases Nat.find_spec (hex p) with h₁' | h₂'
  · exact h₁'
  · exact False.elim (((h₂ p).2 ⟨_, h₂'⟩) hp)

/-! ### Boolean connectives and finite unions/intersections -/

private theorem uniformComputable_snd_nat :
    UniformComputable (fun q : (α × ℕ) × (ℕ → ℕ) => q.1.2) :=
  UniformComputable.of_computable Computable.snd

private theorem uniformComputable_fst_param :
    UniformComputable (fun q : (α × ℕ) × (ℕ → ℕ) => q.1.1) :=
  UniformComputable.of_computable Computable.fst

private theorem sigma_zero_and_or (hP : IsSigma 0 P) (hQ : IsSigma 0 Q) :
    IsSigma 0 (fun p => P p ∧ Q p) ∧ IsSigma 0 (fun p => P p ∨ Q p) := by
  obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 hP
  obtain ⟨c, hc, hceq⟩ := isSigma_zero_iff.1 hQ
  exact ⟨isSigma_zero_iff.2 ⟨fun p => b p && c p,
      (hb.pair hc).comp_computable Primrec.and.to_comp, fun p => by simp [hbeq, hceq]⟩,
    isSigma_zero_iff.2 ⟨fun p => b p || c p,
      (hb.pair hc).comp_computable Primrec.or.to_comp, fun p => by simp [hbeq, hceq]⟩⟩

private theorem sigma_and_or (hP : IsSigma n P) (hQ : IsSigma n Q) :
    IsSigma n (fun p => P p ∧ Q p) ∧ IsSigma n (fun p => P p ∨ Q p) := by
  classical
  induction n generalizing α with
  | zero => exact sigma_zero_and_or hP hQ
  | succ n ih =>
    obtain ⟨R, hR, hReq⟩ := isSigma_succ_iff.1 hP
    obtain ⟨S, hS, hSeq⟩ := isSigma_succ_iff.1 hQ
    have hR' := (isSigma_not_iff.2 hR).preimage_fst
      (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    have hS' := (isSigma_not_iff.2 hS).preimage_fst
      (Computable.fst.pair (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    obtain ⟨hand, hor⟩ := ih hR' hS'
    constructor
    · refine isSigma_succ_iff.2
        ⟨fun q => R ((q.1.1, q.1.2.unpair.1), q.2) ∧ S ((q.1.1, q.1.2.unpair.2), q.2),
          isSigma_not_iff.1 (hor.of_eq fun _ => not_and_or.symm), fun p => ?_⟩
      simp only [hReq, hSeq]
      exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨Nat.pair i j, by simpa using ⟨hi, hj⟩⟩,
        fun ⟨_, hi, hj⟩ => ⟨⟨_, hi⟩, ⟨_, hj⟩⟩⟩
    · refine isSigma_succ_iff.2
        ⟨fun q => R ((q.1.1, q.1.2.unpair.1), q.2) ∨ S ((q.1.1, q.1.2.unpair.2), q.2),
          isSigma_not_iff.1 (hand.of_eq (by simp)), fun p => ?_⟩
      simp only [hReq, hSeq]
      exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨Nat.pair i 0, by simpa using Or.inl hi⟩)
          (fun ⟨j, hj⟩ => ⟨Nat.pair 0 j, by simpa using Or.inr hj⟩),
        fun ⟨_, h⟩ => h.elim (fun hi => Or.inl ⟨_, hi⟩) (fun hj => Or.inr ⟨_, hj⟩)⟩

/-- `Σ⁰ₙ` is closed under conjunction. -/
theorem IsSigma.and (hP : IsSigma n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p ∧ Q p) :=
  (sigma_and_or hP hQ).1

/-- `Σ⁰ₙ` is closed under disjunction. -/
theorem IsSigma.or (hP : IsSigma n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p ∨ Q p) :=
  (sigma_and_or hP hQ).2

/-- `Π⁰ₙ` is closed under conjunction. -/
theorem IsPi.and (hP : IsPi n P) (hQ : IsPi n Q) : IsPi n (fun p => P p ∧ Q p) := by
  classical
  exact isSigma_not_iff.1
    (((isSigma_not_iff.2 hP).or (isSigma_not_iff.2 hQ)).of_eq fun _ => not_and_or.symm)

/-- `Π⁰ₙ` is closed under disjunction. -/
theorem IsPi.or (hP : IsPi n P) (hQ : IsPi n Q) : IsPi n (fun p => P p ∨ Q p) :=
  isSigma_not_iff.1 (((isSigma_not_iff.2 hP).and (isSigma_not_iff.2 hQ)).of_eq (by simp))

/-- `Δ⁰ₙ` is closed under conjunction. -/
theorem IsDelta.and (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p ∧ Q p) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.and (isDelta_iff.1 hQ).1,
    (isDelta_iff.1 hP).2.and (isDelta_iff.1 hQ).2⟩

/-- `Δ⁰ₙ` is closed under disjunction. -/
theorem IsDelta.or (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p ∨ Q p) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.or (isDelta_iff.1 hQ).1,
    (isDelta_iff.1 hP).2.or (isDelta_iff.1 hQ).2⟩

/-- Implication from a `Π⁰ₙ` antecedent to a `Σ⁰ₙ` consequent is `Σ⁰ₙ`. -/
theorem IsSigma.imp (hP : IsPi n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p → Q p) := by
  classical
  exact ((isSigma_not_iff.2 hP).or hQ).of_eq fun _ => imp_iff_not_or.symm

/-- Implication from a `Σ⁰ₙ` antecedent to a `Π⁰ₙ` consequent is `Π⁰ₙ`. -/
theorem IsPi.imp (hP : IsSigma n P) (hQ : IsPi n Q) : IsPi n (fun p => P p → Q p) := by
  classical
  exact isSigma_not_iff.1 ((hP.and (isSigma_not_iff.2 hQ)).of_eq fun _ => not_imp.symm)

/-- `Δ⁰ₙ` is closed under implication. -/
theorem IsDelta.imp (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p → Q p) :=
  isDelta_iff.2 ⟨IsSigma.imp (isDelta_iff.1 hP).2 (isDelta_iff.1 hQ).1,
    IsPi.imp (isDelta_iff.1 hP).1 (isDelta_iff.1 hQ).2⟩

/-! ### Unbounded quantification and hierarchy monotonicity -/

/-- At a positive `Σ⁰ₙ₊₁` level, an extra existential number quantifier contracts into the leading
quantifier. -/
theorem IsSigma.exists_nat {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma (n + 1) R) :
    IsSigma (n + 1) (fun p => ∃ y : ℕ, R ((p.1, y), p.2)) := by
  obtain ⟨S, hS, heq⟩ := isSigma_succ_iff.1 hR
  refine isSigma_succ_iff.2 ⟨fun q => S (((q.1.1, q.1.2.unpair.1), q.1.2.unpair.2), q.2),
    hS.preimage_fst ((Computable.fst.pair
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))).pair
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))), fun p => ?_⟩
  simp only [heq]
  exact ⟨fun ⟨i, j, hij⟩ => ⟨Nat.pair i j, by simpa using hij⟩, fun ⟨_, hk⟩ => ⟨_, _, hk⟩⟩

/-- At a positive `Π⁰ₙ₊₁` level, an extra universal number quantifier contracts into the leading
quantifier. -/
theorem IsPi.forall_nat {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi (n + 1) R) :
    IsPi (n + 1) (fun p => ∀ y : ℕ, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 ((isSigma_not_iff.2 hR).exists_nat.of_eq (by simp))

/-- A `Π⁰ₙ` pointset is `Σ⁰ₙ₊₁` by adding a dummy existential quantifier. -/
theorem IsPi.sigma_succ (hP : IsPi n P) : IsSigma (n + 1) P :=
  isSigma_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- A `Σ⁰ₙ` pointset is `Π⁰ₙ₊₁` by adding a dummy universal quantifier. -/
theorem IsSigma.pi_succ (hP : IsSigma n P) : IsPi (n + 1) P :=
  isPi_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- `Σ⁰ₙ` is included in `Σ⁰ₙ₊₁`. -/
theorem IsSigma.succ (hP : IsSigma n P) : IsSigma (n + 1) P := by
  induction n generalizing α with
  | zero => exact hP.one_of_zero
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := isSigma_succ_iff.1 hP
    exact isSigma_succ_iff.2 ⟨R, isSigma_not_iff.1 (ih (isSigma_not_iff.2 hR)), heq⟩

/-- `Π⁰ₙ` is included in `Π⁰ₙ₊₁`. -/
theorem IsPi.succ (hP : IsPi n P) : IsPi (n + 1) P :=
  isSigma_not_iff.1 (isSigma_not_iff.2 hP).succ

/-- Every `Σ⁰ₙ` pointset is `Δ⁰ₙ₊₁`. -/
theorem IsSigma.delta_succ (hP : IsSigma n P) : IsDelta (n + 1) P :=
  isDelta_iff.2 ⟨hP.succ, hP.pi_succ⟩

/-- Every `Π⁰ₙ` pointset is `Δ⁰ₙ₊₁`. -/
theorem IsPi.delta_succ (hP : IsPi n P) : IsDelta (n + 1) P :=
  isDelta_iff.2 ⟨hP.sigma_succ, hP.succ⟩

/-- `Σ⁰ₙ` is monotone in the level. -/
theorem IsSigma.of_le (hP : IsSigma n P) (hnm : n ≤ m) : IsSigma m P := by
  induction hnm with
  | refl => exact hP
  | step _ ih => exact ih.succ

/-- `Π⁰ₙ` is monotone in the level. -/
theorem IsPi.of_le (hP : IsPi n P) (hnm : n ≤ m) : IsPi m P :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 hP).of_le hnm)

/-- `Δ⁰ₙ` is monotone in the level. -/
theorem IsDelta.of_le (hP : IsDelta n P) (hnm : n ≤ m) : IsDelta m P :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.of_le hnm, (isDelta_iff.1 hP).2.of_le hnm⟩

/-- `Σ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsSigma.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsSigma n (R i)) : IsSigma n (fun p => ∀ i ∈ s, R i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have ht : IsSigma 0 (fun _ : α × (ℕ → ℕ) => True) :=
      isSigma_zero_iff.2 ⟨fun _ => true, UniformComputable.const true, fun _ => by simp⟩
    exact (ht.of_le (Nat.zero_le _)).of_eq fun _ => by simp
  | @insert i s _ ih =>
    exact ((hR i (Finset.mem_insert_self i s)).and
      (ih fun j hj => hR j (Finset.mem_insert_of_mem hj))).of_eq fun _ => by simp

/-- `Σ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsSigma.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsSigma n (R i)) : IsSigma n (fun p => ∃ i ∈ s, R i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hf : IsSigma 0 (fun _ : α × (ℕ → ℕ) => False) :=
      isSigma_zero_iff.2 ⟨fun _ => false, UniformComputable.const false, fun _ => by simp⟩
    exact (hf.of_le (Nat.zero_le _)).of_eq fun _ => by simp
  | @insert i s _ ih =>
    exact ((hR i (Finset.mem_insert_self i s)).or
      (ih fun j hj => hR j (Finset.mem_insert_of_mem hj))).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsPi.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsPi n (R i)) : IsPi n (fun p => ∀ i ∈ s, R i p) := by
  classical
  exact isSigma_not_iff.1
    ((IsSigma.exists_mem_finset fun i hi => isSigma_not_iff.2 (hR i hi)).of_eq fun _ => by simp)

/-- `Π⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsPi.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsPi n (R i)) : IsPi n (fun p => ∃ i ∈ s, R i p) :=
  isSigma_not_iff.1
    ((IsSigma.forall_mem_finset fun i hi => isSigma_not_iff.2 (hR i hi)).of_eq fun _ => by simp)

/-- `Δ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsDelta.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsDelta n (R i)) : IsDelta n (fun p => ∀ i ∈ s, R i p) :=
  isDelta_iff.2 ⟨IsSigma.forall_mem_finset fun i hi => (isDelta_iff.1 (hR i hi)).1,
    IsPi.forall_mem_finset fun i hi => (isDelta_iff.1 (hR i hi)).2⟩

/-- `Δ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsDelta.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsDelta n (R i)) : IsDelta n (fun p => ∃ i ∈ s, R i p) :=
  isDelta_iff.2 ⟨IsSigma.exists_mem_finset fun i hi => (isDelta_iff.1 (hR i hi)).1,
    IsPi.exists_mem_finset fun i hi => (isDelta_iff.1 (hR i hi)).2⟩

/-- At a positive `Σ⁰ₙ₊₁` level, an existential quantifier over any `Primcodable` type contracts
into the leading quantifier. -/
theorem IsSigma.exists {β : Type*} [Primcodable β] {R : (α × β) × (ℕ → ℕ) → Prop}
    (hR : IsSigma (n + 1) R) : IsSigma (n + 1) (fun p => ∃ y : β, R ((p.1, y), p.2)) := by
  by_cases hne : Nonempty β
  · obtain ⟨b⟩ := hne
    let d : ℕ → β := fun k => (Encodable.decode k).getD b
    have hd : Computable d := Computable.decode.option_getD (Computable.const b)
    have hpre : IsSigma (n + 1) fun q : (α × ℕ) × (ℕ → ℕ) => R ((q.1.1, d q.1.2), q.2) :=
      hR.preimage_fst (Computable.fst.pair (hd.comp Computable.snd))
    exact hpre.exists_nat.of_eq fun p =>
      ⟨fun ⟨k, hk⟩ => ⟨d k, hk⟩, fun ⟨y, hy⟩ =>
        let ⟨k, hk⟩ := Encodable.surjective_decode_getD β b y
        ⟨k, by simpa [d, hk] using hy⟩⟩
  · exact ((isSigma_zero_iff.2 ⟨fun _ => false, UniformComputable.const false,
      fun _ => by simp⟩).of_le (Nat.zero_le _)).of_eq fun _ =>
        ⟨False.elim, fun ⟨y, _⟩ => hne ⟨y⟩⟩

/-- At a positive `Π⁰ₙ₊₁` level, a universal quantifier over any `Primcodable` type contracts into
the leading quantifier. -/
theorem IsPi.forall {β : Type*} [Primcodable β] {R : (α × β) × (ℕ → ℕ) → Prop}
    (hR : IsPi (n + 1) R) : IsPi (n + 1) (fun p => ∀ y : β, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 ((isSigma_not_iff.2 hR).exists.of_eq (by simp))

/-! ### Bounded number quantification -/

private def boundedOr (c : Code) : Code :=
  Code.prec Code.zero
    (Code.boolOr (Code.comp Code.right Code.right) (Code.comp c (Code.pair Code.left
      (Code.comp Code.left Code.right))))

private theorem eval_boundedOr {c : Code} {d : (α × ℕ) × (ℕ → ℕ) → Bool}
    (hc : ∀ (p : α × ℕ) (x : ℕ → ℕ),
      Code.eval (x : ℕ →. ℕ) c (encode p) = Part.some (encode (d (p, x)))) :
    ∀ (a : α) (x : ℕ → ℕ) (k : ℕ),
      Code.eval (x : ℕ →. ℕ) (boundedOr c) (Nat.pair (encode a) k) =
        Part.some (encode (decide (∃ y < k, d ((a, y), x) = true))) := by
  intro a x k
  induction k with
  | zero => simp [boundedOr]
  | succ k ih =>
    have hstep : Code.eval (x : ℕ →. ℕ) (boundedOr c) (Nat.pair (encode a) (k + 1)) =
        Code.eval (x : ℕ →. ℕ) (boundedOr c) (Nat.pair (encode a) k) >>= fun i =>
          Code.eval (x : ℕ →. ℕ) (Code.boolOr (Code.comp Code.right Code.right)
            (Code.comp c (Code.pair Code.left (Code.comp Code.left Code.right))))
            (Nat.pair (encode a) (Nat.pair k i)) :=
      Code.eval_prec_succ _ _ _ _
    rw [hstep, ih, show Part.some (encode (decide (∃ y < k, d ((a, y), x) = true))) >>= _ = _
      from Part.bind_some _ _]
    rw [Code.eval_boolOr (x : ℕ →. ℕ) _ _ _
      (decide (∃ y < k, d ((a, y), x) = true)) (d ((a, k), x))
      (by simp) (by
        rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_left _),
          Code.eval_comp, Code.eval_right, Nat.unpair_pair, PFun.some_bind, Code.eval_left,
          Nat.unpair_pair, Part.map_some, PFun.some_bind,
          show Nat.pair (encode a) k = encode (a, k) by rw [encode_prod_val]; rfl,
          hc (a, k) x]
        exact Part.mem_some _)]
    simp only [Nat.lt_succ_iff]
    by_cases h : ∃ y < k, d ((a, y), x) = true
    · simp [h, show ∃ y ≤ k, d ((a, y), x) = true from
        let ⟨y, hy, hd⟩ := h; ⟨y, hy.le, hd⟩]
    · by_cases hk : d ((a, k), x) = true
      · simp [h, hk, show ∃ y ≤ k, d ((a, y), x) = true from ⟨k, le_rfl, hk⟩]
      · have hne : ¬∃ y ≤ k, d ((a, y), x) = true := by
          rintro ⟨y, hy, hd⟩
          rcases hy.eq_or_lt with rfl | hlt
          · exact hk hd
          · exact h ⟨y, hlt, hd⟩
        simp [h, hk, hne]

private theorem isSigma_zero_exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma 0 R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma 0 (fun p => ∃ y < b p, R ((p.1, y), p.2)) := by
  obtain ⟨d, hd, hdeq⟩ := isSigma_zero_iff.1 hR
  obtain ⟨cd, hcd⟩ := uniformComputable_iff.1 hd
  obtain ⟨cb, hcb⟩ := uniformComputable_iff.1 hb
  refine isSigma_zero_iff.2 ⟨fun p => decide (∃ y < b p, d ((p.1, y), p.2) = true),
    uniformComputable_iff.2
      ⟨Code.comp (boundedOr cd) (Code.pair (Code.pair Code.left Code.right) cb), fun a x => ?_⟩,
    fun p => by simp [← hdeq]⟩
  rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_pair_left_right _), hcb a x,
    encode_nat, Part.map_some, PFun.some_bind, eval_boundedOr hcd a x (b (a, x))]

private theorem sigma_exists_lt_and_forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma n (fun p => ∃ y < b p, R ((p.1, y), p.2)) ∧
      IsSigma n (fun p => ∀ y < b p, R ((p.1, y), p.2)) := by
  classical
  induction n generalizing α with
  | zero =>
    have hnot : IsSigma 0 (fun q => ¬ R q) := isSigma_not_iff.2 (isPi_zero_iff.2 hR)
    exact ⟨isSigma_zero_exists_lt hR hb,
      (isSigma_not_iff.2 (isPi_zero_iff.2 (isSigma_zero_exists_lt hnot hb))).of_eq fun _ => by simp⟩
  | succ n ih =>
    have hb' : UniformComputable (fun q : (α × ℕ) × (ℕ → ℕ) => b (q.1.1, q.2)) :=
      hb.comp (F := fun q => q.2) uniformComputable_fst_param
        (UniformComputable.of_type2Computable TypeTwo.type2Computable_id)
    constructor
    · have hlt : IsSigma (n + 1) (fun q : (α × ℕ) × (ℕ → ℕ) => q.1.2 < b (q.1.1, q.2)) :=
        (isSigma_zero_iff.2 ⟨fun q : (α × ℕ) × (ℕ → ℕ) => decide (q.1.2 < b (q.1.1, q.2)),
          ((uniformComputable_snd_nat (α := α)).pair hb').comp_computable
            Primrec.nat_lt.decide.to_comp,
          fun _ => decide_eq_true_iff⟩).of_le (Nat.zero_le _)
      exact (hlt.and hR).exists_nat.of_eq fun _ => by simp
    · obtain ⟨S, hS, hSeq⟩ := isSigma_succ_iff.1 hR
      have hS' : IsSigma n (fun q : (((α × ℕ) × ℕ) × ℕ) × (ℕ → ℕ) =>
          ¬ S (((q.1.1.1.1, q.1.1.2), q.1.2), q.2)) :=
        (isSigma_not_iff.2 hS).preimage_fst <|
          ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
            (Computable.snd.comp Computable.fst)).pair Computable.snd
      have h₁ : IsSigma n (fun v : ((α × ℕ) × ℕ) × (ℕ → ℕ) =>
          ∀ w < v.1.1.2, ¬ S (((v.1.1.1, v.1.2), w), v.2)) :=
        (ih hS' (UniformComputable.of_computable (Computable.snd.comp Computable.fst))).2
      have h₂ : IsPi n (fun q : (α × ℕ) × (ℕ → ℕ) =>
          ∀ y < b (q.1.1, q.2), ∃ w < q.1.2, S (((q.1.1, y), w), q.2)) :=
        isSigma_not_iff.1 ((ih h₁ hb').1.of_eq fun _ => by simp)
      refine isSigma_succ_iff.2
        ⟨fun q => ∀ y < b (q.1.1, q.2), ∃ w < q.1.2, S (((q.1.1, y), w), q.2), h₂, fun p => ?_⟩
      simp only [hSeq]
      refine ⟨fun hm => ?_, fun ⟨_, hB⟩ y hy => let ⟨w, _, hw⟩ := hB y hy; ⟨w, hw⟩⟩
      let w (y : ℕ) : ℕ := if h : y < b p then (hm y h).choose else 0
      exact ⟨(Finset.range (b p)).sup w + 1, fun y hy =>
        ⟨w y, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 hy)), by
          simp only [w, dite_eq_left hy]
          exact (hm y hy).choose_spec⟩⟩

/-- `Σ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  (sigma_exists_lt_and_forall_lt hR hb).1

/-- `Σ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsSigma.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  (sigma_exists_lt_and_forall_lt hR hb).2

/-- `Π⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsPi.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsPi n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isSigma_not_iff.1 (((isSigma_not_iff.2 hR).forall_lt hb).of_eq fun _ => by simp)

/-- `Π⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsPi.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsPi n (fun p => ∀ y < b p, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 (((isSigma_not_iff.2 hR).exists_lt hb).of_eq fun _ => by simp)

/-- `Δ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsDelta n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.exists_lt hb, (isDelta_iff.1 hR).2.exists_lt hb⟩

/-- `Δ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsDelta.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsDelta n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.forall_lt hb, (isDelta_iff.1 hR).2.forall_lt hb⟩

/-- `Σ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsSigma.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.exists_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Σ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsSigma n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.forall_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsPi.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsPi n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.exists_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsPi.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsPi n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.forall_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Δ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsDelta.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsDelta n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.exists_le hb, (isDelta_iff.1 hR).2.exists_le hb⟩

/-- `Δ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : UniformComputable b) :
    IsDelta n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.forall_le hb, (isDelta_iff.1 hR).2.forall_le hb⟩

end TauCeti.ArithmeticalPointset
