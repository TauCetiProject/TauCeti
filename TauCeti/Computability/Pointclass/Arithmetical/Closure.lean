/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Arithmetical.Basic

/-!
# Closure properties of lightface arithmetical pointsets

This file proves the standard closure properties of the lightface arithmetical pointclasses
`TauCeti.ArithmeticalPointset.IsSigma`, `IsPi`, and `IsDelta` on `α × (ℕ → ℕ)`:

* Post complementation (`isDelta_one_iff_isSigma_zero`): `Δ⁰₁` coincides with `Σ⁰₀`.
* Closure under conjunction, disjunction, and finite unions and intersections for all three classes,
  and under implication with a dual-class antecedent (`Π → Σ` is `Σ`, `Σ → Π` is `Π`, `Δ → Δ` is
  `Δ`).
* Quantifier contraction at positive levels: existential quantifiers contract in `Σ⁰ₙ₊₁` and
  universal quantifiers contract in `Π⁰ₙ₊₁`, over `ℕ` or any `Primcodable` type.
* Monotonicity across levels (`IsSigma.succ`, `IsPi.succ`, `IsSigma.of_le`, `IsPi.of_le`,
  `IsDelta.of_le`, and the `Δ⁰_{n+1}` inclusions).
* Closure under bounded number quantifiers (`∃ y < b p`, `∀ y < b p`, `∃ y ≤ b p`, `∀ y ≤ b p`)
  for any uniformly computable bound `b`.

All proofs delegate to the indexed-oracle hierarchy `TauCeti.ArithmeticalHierarchy.Uniform`,
adapting `TauCeti.Computability.Hierarchy.Closure`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

namespace TauCeti.ArithmeticalPointset

variable {n m : ℕ} {α : Type*} [Primcodable α] {P Q : α × (ℕ → ℕ) → Prop}

/-- **Post complementation.** A lightface `Δ⁰₁` pointset is `Σ⁰₀`. -/
theorem isDelta_one_iff_isSigma_zero : IsDelta 1 P ↔ IsSigma 0 P :=
  isDelta_iff_uniform.trans <|
    ArithmeticalHierarchy.Uniform.isDelta_one_iff_isSigma_zero.trans isSigma_iff_uniform.symm

/-- `Σ⁰ₙ` is closed under conjunction. -/
theorem IsSigma.and (hP : IsSigma n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p ∧ Q p) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.and (isSigma_iff_uniform.1 hP) (isSigma_iff_uniform.1 hQ)

/-- `Σ⁰ₙ` is closed under disjunction. -/
theorem IsSigma.or (hP : IsSigma n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p ∨ Q p) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.or (isSigma_iff_uniform.1 hP) (isSigma_iff_uniform.1 hQ)

/-- `Π⁰ₙ` is closed under conjunction. -/
theorem IsPi.and (hP : IsPi n P) (hQ : IsPi n Q) : IsPi n (fun p => P p ∧ Q p) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.and (isPi_iff_uniform.1 hP) (isPi_iff_uniform.1 hQ)

/-- `Π⁰ₙ` is closed under disjunction. -/
theorem IsPi.or (hP : IsPi n P) (hQ : IsPi n Q) : IsPi n (fun p => P p ∨ Q p) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.or (isPi_iff_uniform.1 hP) (isPi_iff_uniform.1 hQ)

/-- `Δ⁰ₙ` is closed under conjunction. -/
theorem IsDelta.and (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p ∧ Q p) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.and (isDelta_iff_uniform.1 hP) (isDelta_iff_uniform.1 hQ)

/-- `Δ⁰ₙ` is closed under disjunction. -/
theorem IsDelta.or (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p ∨ Q p) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.or (isDelta_iff_uniform.1 hP) (isDelta_iff_uniform.1 hQ)

/-- Implication from a `Π⁰ₙ` antecedent to a `Σ⁰ₙ` consequent is `Σ⁰ₙ`. -/
theorem IsSigma.imp (hP : IsPi n P) (hQ : IsSigma n Q) : IsSigma n (fun p => P p → Q p) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.imp (isPi_iff_uniform.1 hP) (isSigma_iff_uniform.1 hQ)

/-- Implication from a `Σ⁰ₙ` antecedent to a `Π⁰ₙ` consequent is `Π⁰ₙ`. -/
theorem IsPi.imp (hP : IsSigma n P) (hQ : IsPi n Q) : IsPi n (fun p => P p → Q p) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.imp (isSigma_iff_uniform.1 hP) (isPi_iff_uniform.1 hQ)

/-- `Δ⁰ₙ` is closed under implication. -/
theorem IsDelta.imp (hP : IsDelta n P) (hQ : IsDelta n Q) : IsDelta n (fun p => P p → Q p) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.imp (isDelta_iff_uniform.1 hP) (isDelta_iff_uniform.1 hQ)

/-- At a positive `Σ⁰ₙ₊₁` level, an extra existential number quantifier contracts into the leading
quantifier. -/
theorem IsSigma.exists_nat {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma (n + 1) R) :
    IsSigma (n + 1) (fun p => ∃ y : ℕ, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.exists_nat (isSigma_iff_uniform.1 hR)

/-- At a positive `Π⁰ₙ₊₁` level, an extra universal number quantifier contracts into the leading
quantifier. -/
theorem IsPi.forall_nat {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi (n + 1) R) :
    IsPi (n + 1) (fun p => ∀ y : ℕ, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <| ArithmeticalHierarchy.Uniform.IsPi.forall_nat (isPi_iff_uniform.1 hR)

/-- `Σ⁰ₙ` is included in `Σ⁰ₙ₊₁`. -/
theorem IsSigma.succ (hP : IsSigma n P) : IsSigma (n + 1) P :=
  isSigma_iff_uniform.2 <| ArithmeticalHierarchy.Uniform.IsSigma.succ (isSigma_iff_uniform.1 hP)

/-- `Π⁰ₙ` is included in `Π⁰ₙ₊₁`. -/
theorem IsPi.succ (hP : IsPi n P) : IsPi (n + 1) P :=
  isPi_iff_uniform.2 <| ArithmeticalHierarchy.Uniform.IsPi.succ (isPi_iff_uniform.1 hP)

/-- Every `Σ⁰ₙ` pointset is `Δ⁰ₙ₊₁`. -/
theorem IsSigma.delta_succ (hP : IsSigma n P) : IsDelta (n + 1) P :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.delta_succ (isSigma_iff_uniform.1 hP)

/-- Every `Π⁰ₙ` pointset is `Δ⁰ₙ₊₁`. -/
theorem IsPi.delta_succ (hP : IsPi n P) : IsDelta (n + 1) P :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.delta_succ (isPi_iff_uniform.1 hP)

/-- `Σ⁰ₙ` is monotone in the level. -/
theorem IsSigma.of_le (hP : IsSigma n P) (hnm : n ≤ m) : IsSigma m P :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.of_le (isSigma_iff_uniform.1 hP) hnm

/-- `Π⁰ₙ` is monotone in the level. -/
theorem IsPi.of_le (hP : IsPi n P) (hnm : n ≤ m) : IsPi m P :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.of_le (isPi_iff_uniform.1 hP) hnm

/-- `Δ⁰ₙ` is monotone in the level. -/
theorem IsDelta.of_le (hP : IsDelta n P) (hnm : n ≤ m) : IsDelta m P :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.of_le (isDelta_iff_uniform.1 hP) hnm

/-- `Σ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsSigma.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsSigma n (R i)) : IsSigma n (fun p => ∀ i ∈ s, R i p) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.forall_mem_finset fun i hi =>
      isSigma_iff_uniform.1 (hR i hi)

/-- `Σ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsSigma.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsSigma n (R i)) : IsSigma n (fun p => ∃ i ∈ s, R i p) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.exists_mem_finset fun i hi =>
      isSigma_iff_uniform.1 (hR i hi)

/-- `Π⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsPi.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsPi n (R i)) : IsPi n (fun p => ∀ i ∈ s, R i p) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.forall_mem_finset fun i hi =>
      isPi_iff_uniform.1 (hR i hi)

/-- `Π⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsPi.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsPi n (R i)) : IsPi n (fun p => ∃ i ∈ s, R i p) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.exists_mem_finset fun i hi =>
      isPi_iff_uniform.1 (hR i hi)

/-- `Δ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsDelta.forall_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsDelta n (R i)) : IsDelta n (fun p => ∀ i ∈ s, R i p) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.forall_mem_finset fun i hi =>
      isDelta_iff_uniform.1 (hR i hi)

/-- `Δ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsDelta.exists_mem_finset {ι : Type*} {s : Finset ι} {R : ι → α × (ℕ → ℕ) → Prop}
    (hR : ∀ i ∈ s, IsDelta n (R i)) : IsDelta n (fun p => ∃ i ∈ s, R i p) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.exists_mem_finset fun i hi =>
      isDelta_iff_uniform.1 (hR i hi)

/-- At a positive `Σ⁰ₙ₊₁` level, an existential quantifier over any `Primcodable` type contracts
into the leading quantifier. -/
theorem IsSigma.exists {β : Type*} [Primcodable β] {R : (α × β) × (ℕ → ℕ) → Prop}
    (hR : IsSigma (n + 1) R) : IsSigma (n + 1) (fun p => ∃ y : β, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <| ArithmeticalHierarchy.Uniform.IsSigma.exists (isSigma_iff_uniform.1 hR)

/-- At a positive `Π⁰ₙ₊₁` level, a universal quantifier over any `Primcodable` type contracts into
the leading quantifier. -/
theorem IsPi.forall {β : Type*} [Primcodable β] {R : (α × β) × (ℕ → ℕ) → Prop}
    (hR : IsPi (n + 1) R) : IsPi (n + 1) (fun p => ∀ y : β, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <| ArithmeticalHierarchy.Uniform.IsPi.forall (isPi_iff_uniform.1 hR)

/-- `Σ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsSigma n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.exists_lt (isSigma_iff_uniform.1 hR) hb

/-- `Σ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsSigma.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsSigma n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.forall_lt (isSigma_iff_uniform.1 hR) hb

/-- `Π⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsPi.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsPi n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.exists_lt (isPi_iff_uniform.1 hR) hb

/-- `Π⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsPi.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsPi n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.forall_lt (isPi_iff_uniform.1 hR) hb

/-- `Δ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.exists_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsDelta n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.exists_lt (isDelta_iff_uniform.1 hR) hb

/-- `Δ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsDelta.forall_lt {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsDelta n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.forall_lt (isDelta_iff_uniform.1 hR) hb

/-- `Σ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsSigma.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsSigma n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.exists_le (isSigma_iff_uniform.1 hR) hb

/-- `Σ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsSigma n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsSigma n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  isSigma_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsSigma.forall_le (isSigma_iff_uniform.1 hR) hb

/-- `Π⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsPi.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsPi n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.exists_le (isPi_iff_uniform.1 hR) hb

/-- `Π⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsPi.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsPi n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsPi n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  isPi_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsPi.forall_le (isPi_iff_uniform.1 hR) hb

/-- `Δ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsDelta.exists_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsDelta n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.exists_le (isDelta_iff_uniform.1 hR) hb

/-- `Δ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.forall_le {R : (α × ℕ) × (ℕ → ℕ) → Prop} (hR : IsDelta n R)
    {b : α × (ℕ → ℕ) → ℕ} (hb : TypeTwo.UniformComputable b) :
    IsDelta n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff_uniform.2 <|
    ArithmeticalHierarchy.Uniform.IsDelta.forall_le (isDelta_iff_uniform.1 hR) hb

end TauCeti.ArithmeticalPointset
