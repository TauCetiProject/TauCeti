/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TypeTwo.Basic
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Substitution.Basic

/-!
# Lightface and relativized analytical pointclasses

This file defines the lightface pointclasses `Σ¹₁`, `Π¹₁`, and `Δ¹₁` and their relativizations
to an oracle stream `z : ℕ → ℕ`, both for discrete predicates on any primitive-codable type `α`
and for pointsets on `α × (ℕ → ℕ)`.

A predicate is `Σ¹₁` in Kleene normal form when it is an existential quantifier over Baire space
`ℕ → ℕ` in front of the divergence of a single oracle program run against the witness stream:
`p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom`.
For pointsets on `α × (ℕ → ℕ)` the program runs against `join y x`, and relativizing to `z`
replaces `x` by `join z x` (for discrete predicates) or `y` by `join z y` (for pointsets).
`Π¹₁` is the complementary class and `Δ¹₁` is the intersection of the two.

## Main definitions

* `TauCeti.IsSigma11`, `TauCeti.IsPi11`, `TauCeti.IsDelta11`: lightface analytical classes on
  primitive-codable types.
* `TauCeti.IsSigma11In`, `TauCeti.IsPi11In`, `TauCeti.IsDelta11In`: relativized analytical classes
  on primitive-codable types.
* `TauCeti.AnalyticalPointset.IsSigma11`, `TauCeti.AnalyticalPointset.IsPi11`,
  `TauCeti.AnalyticalPointset.IsDelta11`: lightface analytical pointsets on `α × (ℕ → ℕ)`.
* `TauCeti.AnalyticalPointset.IsSigma11In`, `TauCeti.AnalyticalPointset.IsPi11In`,
  `TauCeti.AnalyticalPointset.IsDelta11In`: relativized analytical pointsets on `α × (ℕ → ℕ)`.

## Main results

* `TauCeti.isSigma11_nat_iff`: on `ℕ`, `IsSigma11` uses the unencoded input directly.
* `TauCeti.IsSigma11In.mono_oracle`, `TauCeti.AnalyticalPointset.IsSigma11In.mono_oracle`:
  monotonicity in the oracle under Turing reducibility.
* `TauCeti.isSigma11In_iff_isSigma11_of_computable`,
  `TauCeti.AnalyticalPointset.isSigma11In_iff_isSigma11_of_computable`: computable oracles do
  not enlarge `Σ¹₁`, `Π¹₁`, or `Δ¹₁`.
* `TauCeti.AnalyticalPointset.isSigma11In_iff_exists_isSigma11`: relativized pointsets are
  sections of lightface pointsets at `join z y`.
* `TauCeti.AnalyticalPointset.isSigma11In_iff_join_right`: equivalence between
  `join (join z y) x` and `join z (join y x)` in the relativized normal form.
* `TauCeti.AnalyticalPointset.isSigma11_const_real_iff`,
  `TauCeti.AnalyticalPointset.isSigma11In_const_real_iff`,
  `TauCeti.AnalyticalPointset.IsSigma11.section_real`: bridges between discrete predicates and
  pointsets.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapters 3E and 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-! ### Oracle-rewiring helpers -/

/-- Pull back a program along a computable reindexing of oracle addresses. -/
private theorem exists_code_subst_pullback {f : ℕ → ℕ} (hf : Computable f) (c : Code) :
    ∃ c' : Code, ∀ O : ℕ → ℕ,
      Code.eval (O : ℕ →. ℕ) c' = Code.eval ((O ∘ f : ℕ → ℕ) : ℕ →. ℕ) c := by
  obtain ⟨cf, hcf⟩ := Code.exists_code_of_computable hf
  refine ⟨c.subst (.comp .oracle cf), fun O => ?_⟩
  rw [Code.eval_subst]
  congr 1
  funext n
  rw [Code.eval_comp_oracle (hcf _ n), PFun.coe_val, PFun.coe_val, Function.comp_apply]

/-- A program computing the parity join of two streams when the first is computable. -/
private theorem exists_code_join_left_computable {z : ℕ → ℕ} (hz : Computable z) :
    ∃ Q : Code, ∀ x : ℕ → ℕ, Code.eval (x : ℕ →. ℕ) Q = (join z x : ℕ →. ℕ) := by
  obtain ⟨cz, hcz⟩ := Code.exists_code_of_computable hz
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  refine ⟨J cz .oracle, fun x => funext fun n => ?_⟩
  rw [hJ n (hcz _ (n / 2)) ((congrFun Code.eval_oracle (n / 2)).trans (PFun.coe_val x (n / 2))),
    PFun.coe_val, join_apply]

/-- Reassociate addresses from `join (join z y) x` to `join z (join y x)`. -/
private def reassocRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    if (n / 2) % 2 = 0 then 2 * (n / 4) else 2 * (2 * (n / 4)) + 1
  else 2 * (2 * (n / 2) + 1) + 1

/-- Reassociate addresses from `join z (join y x)` to `join (join z y) x`. -/
private def reassocLeftAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then 4 * (n / 2)
  else if (n / 2) % 2 = 0 then 4 * (n / 4) + 2 else 2 * (n / 4) + 1

private theorem join_comp_reassocRightAddr (z y x : ℕ → ℕ) :
    join z (join y x) ∘ reassocRightAddr = join (join z y) x := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h1 : (2 * (2 * m)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m) / 4 = m := by omega
      simp [reassocRightAddr, h1, h3]
    · have h1 : (2 * (2 * m + 1)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m + 1) / 4 = m := by omega
      simp [reassocRightAddr, h1, h3]
  · have h2 : (2 * k + 1) / 2 = k := by omega
    simp [reassocRightAddr, h2]

private theorem join_comp_reassocLeftAddr (z y x : ℕ → ℕ) :
    join (join z y) x ∘ reassocLeftAddr = join z (join y x) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * k) % 2 = 0 := by omega
    have h4 : 4 * (2 * k / 2) = 2 * (2 * k) := by omega
    rw [Function.comp_apply, reassocLeftAddr, ite_eq_left h1, h4, join_two_mul, join_two_mul,
      join_two_mul]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h2 : ((2 * (2 * m) + 1) / 2) % 2 = 0 := by omega
      have h3 : (2 * (2 * m) + 1) / 4 = m := by omega
      have h4 : 4 * m + 2 = 2 * (2 * m + 1) := by omega
      simp [reassocLeftAddr, h2, h3, h4]
    · have h2 : ((2 * (2 * m + 1) + 1) / 2) % 2 ≠ 0 := by omega
      have h3 : (2 * (2 * m + 1) + 1) / 4 = m := by omega
      simp [reassocLeftAddr, h2, h3]

private theorem computable_reassocRightAddr : Computable reassocRightAddr := by
  open Primrec in
  have h : Primrec reassocRightAddr :=
    ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
      (ite (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const 2)) (const 2)) (const 0))
        (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))
        (nat_add.comp (nat_mul.comp (const 2)
          (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))) (const 1)))
      (nat_add.comp (nat_mul.comp (const 2)
        (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 2))) (const 1))) (const 1))
  exact h.to_comp

private theorem computable_reassocLeftAddr : Computable reassocLeftAddr := by
  open Primrec in
  have h : Primrec reassocLeftAddr :=
    ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
      (nat_mul.comp (const 4) (nat_div.comp .id (const 2)))
      (ite (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const 2)) (const 2)) (const 0))
        (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 4))) (const 2))
        (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 4))) (const 1)))
  exact h.to_comp

/-- From a code `dz` reducing `z₁` to `z₂`, build a code turning `join z₂ w` into `join z₁ w`
for every stream `w`. -/
private theorem exists_code_map_join_left {z₁ z₂ : ℕ → ℕ}
    (h : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) :
    ∃ Q : Code, ∀ w : ℕ → ℕ, Code.eval (join z₂ w : ℕ →. ℕ) Q = (join z₁ w : ℕ →. ℕ) := by
  obtain ⟨dz, hdz⟩ := Code.turingReducible_iff_exists_code.1 h
  obtain ⟨ce, hce⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
  obtain ⟨co, hco⟩ := Code.exists_code_of_computable Primrec.nat_double_succ.to_comp
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  let evenQ : Code := .comp .oracle ce
  let oddQ : Code := .comp .oracle co
  refine ⟨J (dz.subst evenQ) oddQ, fun w => funext fun n => ?_⟩
  have heven : Code.eval (join z₂ w : ℕ →. ℕ) evenQ = (z₂ : ℕ →. ℕ) := funext fun k => by
    rw [Code.eval_comp_oracle (hce _ k), PFun.coe_val, PFun.coe_val, join_two_mul]
  have h1 : ∀ k, Code.eval (join z₂ w : ℕ →. ℕ) (dz.subst evenQ) k = Part.some (z₁ k) := fun k => by
    rw [Code.eval_subst, heven, hdz, PFun.coe_val]
  have h2 : ∀ k, Code.eval (join z₂ w : ℕ →. ℕ) oddQ k = Part.some (w k) := fun k => by
    rw [Code.eval_comp_oracle (hco _ k), PFun.coe_val, join_two_mul_add_one]
  rw [hJ n (h1 (n / 2)) (h2 (n / 2)), PFun.coe_val, join_apply]

/-! ### Discrete lightface and relativized analytical classes -/

/-- Lightface `Σ¹₁` predicates on a primitive-codable type, in Kleene normal form over Baire
space: one oracle program whose divergence against a witness stream `x : ℕ → ℕ` defines `p`. -/
def IsSigma11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom

/-- Lightface `Π¹₁` predicates: the complement is `Σ¹₁`. -/
def IsPi11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma11 fun a => ¬ p a

/-- Lightface `Δ¹₁` predicates: both `Σ¹₁` and `Π¹₁`. -/
def IsDelta11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma11 p ∧ IsPi11 p

/-- Relativized `Σ¹₁(z)` predicates on a primitive-codable type: the program runs against the
joined oracle `join z x`. -/
def IsSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) c (encode a)).Dom

/-- Relativized `Π¹₁(z)` predicates: the complement is `Σ¹₁(z)`. -/
def IsPi11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  IsSigma11In z fun a => ¬ p a

/-- Relativized `Δ¹₁(z)` predicates: both `Σ¹₁(z)` and `Π¹₁(z)`. -/
def IsDelta11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  IsSigma11In z p ∧ IsPi11In z p

section DiscreteAPI

variable {α : Type*} [Primcodable α] {z z₁ z₂ : ℕ → ℕ} {p q : α → Prop}

/-- Defining characterization of `TauCeti.IsSigma11`. -/
theorem isSigma11_iff : IsSigma11 p ↔
    ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.IsPi11`. -/
theorem isPi11_iff : IsPi11 p ↔ IsSigma11 fun a => ¬ p a := Iff.rfl

/-- Defining characterization of `TauCeti.IsDelta11`. -/
theorem isDelta11_iff : IsDelta11 p ↔ IsSigma11 p ∧ IsPi11 p := Iff.rfl

/-- Defining characterization of `TauCeti.IsSigma11In`. -/
theorem isSigma11In_iff : IsSigma11In z p ↔
    ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.IsPi11In`. -/
theorem isPi11In_iff : IsPi11In z p ↔ IsSigma11In z fun a => ¬ p a := Iff.rfl

/-- Defining characterization of `TauCeti.IsDelta11In`. -/
theorem isDelta11In_iff : IsDelta11In z p ↔ IsSigma11In z p ∧ IsPi11In z p := Iff.rfl

/-- On `ℕ`, `IsSigma11` uses the natural-number input directly. -/
theorem isSigma11_nat_iff {p : ℕ → Prop} :
    IsSigma11 p ↔ ∃ c : Code, ∀ n, p n ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c n).Dom := by
  simp [IsSigma11]

/-- On `ℕ`, `IsSigma11In` uses the natural-number input directly. -/
theorem isSigma11In_nat_iff {p : ℕ → Prop} :
    IsSigma11In z p ↔
      ∃ c : Code, ∀ n, p n ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) c n).Dom := by
  simp [IsSigma11In]

/-- `IsSigma11` depends only on the extension of the predicate. -/
theorem IsSigma11.of_eq (h : IsSigma11 p) (hpq : ∀ a, p a ↔ q a) : IsSigma11 q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => (hpq a).symm.trans (hc a)⟩

/-- `IsPi11` depends only on the extension of the predicate. -/
theorem IsPi11.of_eq (h : IsPi11 p) (hpq : ∀ a, p a ↔ q a) : IsPi11 q :=
  IsSigma11.of_eq h fun a => (hpq a).not

/-- `IsDelta11` depends only on the extension of the predicate. -/
theorem IsDelta11.of_eq (h : IsDelta11 p) (hpq : ∀ a, p a ↔ q a) : IsDelta11 q :=
  ⟨h.1.of_eq hpq, h.2.of_eq hpq⟩

/-- `IsSigma11In` depends only on the extension of the predicate. -/
theorem IsSigma11In.of_eq (h : IsSigma11In z p) (hpq : ∀ a, p a ↔ q a) : IsSigma11In z q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => (hpq a).symm.trans (hc a)⟩

/-- `IsPi11In` depends only on the extension of the predicate. -/
theorem IsPi11In.of_eq (h : IsPi11In z p) (hpq : ∀ a, p a ↔ q a) : IsPi11In z q :=
  IsSigma11In.of_eq h fun a => (hpq a).not

/-- `IsDelta11In` depends only on the extension of the predicate. -/
theorem IsDelta11In.of_eq (h : IsDelta11In z p) (hpq : ∀ a, p a ↔ q a) : IsDelta11In z q :=
  ⟨h.1.of_eq hpq, h.2.of_eq hpq⟩

/-- Complementation exchanges `Π¹₁` and `Σ¹₁`. -/
@[simp]
theorem isPi11_not_iff : IsPi11 (fun a => ¬ p a) ↔ IsSigma11 p := by
  simp [IsPi11]

/-- Complementation exchanges `Σ¹₁` and `Π¹₁`. -/
@[simp]
theorem isSigma11_not_iff : IsSigma11 (fun a => ¬ p a) ↔ IsPi11 p := Iff.rfl

/-- Complementation preserves `Δ¹₁`. -/
@[simp]
theorem isDelta11_not_iff : IsDelta11 (fun a => ¬ p a) ↔ IsDelta11 p := by
  simp [IsDelta11, and_comm]

/-- Complementation exchanges `Π¹₁(z)` and `Σ¹₁(z)`. -/
@[simp]
theorem isPi11In_not_iff : IsPi11In z (fun a => ¬ p a) ↔ IsSigma11In z p := by
  simp [IsPi11In]

/-- Complementation exchanges `Σ¹₁(z)` and `Π¹₁(z)`. -/
@[simp]
theorem isSigma11In_not_iff : IsSigma11In z (fun a => ¬ p a) ↔ IsPi11In z p := Iff.rfl

/-- Complementation preserves `Δ¹₁(z)`. -/
@[simp]
theorem isDelta11In_not_iff : IsDelta11In z (fun a => ¬ p a) ↔ IsDelta11In z p := by
  simp [IsDelta11In, and_comm]

/-- Every lightface `Σ¹₁` predicate is `Σ¹₁(z)` for every oracle `z`. -/
theorem IsSigma11.isSigma11In (h : IsSigma11 p) (z : ℕ → ℕ) : IsSigma11In z p := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := exists_code_subst_pullback Primrec.nat_double_succ.to_comp c
  refine ⟨c', fun a => (hc a).trans (exists_congr fun x => ?_)⟩
  have heq : join z x ∘ (fun n => 2 * n + 1) = x := funext fun n => join_two_mul_add_one z x n
  rw [hc' (join z x), heq]

/-- Every lightface `Π¹₁` predicate is `Π¹₁(z)` for every oracle `z`. -/
theorem IsPi11.isPi11In (h : IsPi11 p) (z : ℕ → ℕ) : IsPi11In z p :=
  IsSigma11.isSigma11In h z

/-- Every lightface `Δ¹₁` predicate is `Δ¹₁(z)` for every oracle `z`. -/
theorem IsDelta11.isDelta11In (h : IsDelta11 p) (z : ℕ → ℕ) : IsDelta11In z p :=
  ⟨h.1.isSigma11In z, h.2.isPi11In z⟩

/-- `Σ¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsSigma11In.mono_oracle (h : IsSigma11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsSigma11In z₂ p := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := exists_code_map_join_left hz
  exact ⟨c.subst Q, fun a => (hc a).trans (exists_congr fun x => by rw [Code.eval_subst, hQ x])⟩

/-- `Π¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsPi11In.mono_oracle (h : IsPi11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsPi11In z₂ p :=
  IsSigma11In.mono_oracle h hz

/-- `Δ¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsDelta11In.mono_oracle (h : IsDelta11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsDelta11In z₂ p :=
  ⟨h.1.mono_oracle hz, h.2.mono_oracle hz⟩

/-- Relativizing `Σ¹₁` to a computable stream yields the lightface class `Σ¹₁`. -/
theorem isSigma11In_iff_isSigma11_of_computable (hz : Computable z) :
    IsSigma11In z p ↔ IsSigma11 p := by
  refine ⟨?_, fun h => h.isSigma11In z⟩
  rintro ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := exists_code_join_left_computable hz
  exact ⟨c.subst Q, fun a => (hc a).trans (exists_congr fun x => by rw [Code.eval_subst, hQ x])⟩

/-- Relativizing `Π¹₁` to a computable stream yields the lightface class `Π¹₁`. -/
theorem isPi11In_iff_isPi11_of_computable (hz : Computable z) :
    IsPi11In z p ↔ IsPi11 p :=
  isSigma11In_iff_isSigma11_of_computable hz

/-- Relativizing `Δ¹₁` to a computable stream yields the lightface class `Δ¹₁`. -/
theorem isDelta11In_iff_isDelta11_of_computable (hz : Computable z) :
    IsDelta11In z p ↔ IsDelta11 p :=
  and_congr (isSigma11In_iff_isSigma11_of_computable hz) (isPi11In_iff_isPi11_of_computable hz)

end DiscreteAPI

/-! ### Analytical pointsets over Baire space -/

namespace AnalyticalPointset

/-- Lightface `Σ¹₁` pointsets on `α × (ℕ → ℕ)` in Kleene normal form. -/
def IsSigma11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ∃ c : Code, ∀ a y, P (a, y) ↔
    ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (encode a)).Dom

/-- Lightface `Π¹₁` pointsets on `α × (ℕ → ℕ)`: the complement is `Σ¹₁`. -/
def IsPi11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11 fun q => ¬ P q

/-- Lightface `Δ¹₁` pointsets on `α × (ℕ → ℕ)`: both `Σ¹₁` and `Π¹₁`. -/
def IsDelta11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11 P ∧ IsPi11 P

/-- Relativized `Σ¹₁(z)` pointsets on `α × (ℕ → ℕ)`. -/
def IsSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ∃ c : Code, ∀ a y, P (a, y) ↔
    ∃ x : ℕ → ℕ, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c (encode a)).Dom

/-- Relativized `Π¹₁(z)` pointsets on `α × (ℕ → ℕ)`: the complement is `Σ¹₁(z)`. -/
def IsPi11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11In z fun q => ¬ P q

/-- Relativized `Δ¹₁(z)` pointsets on `α × (ℕ → ℕ)`: both `Σ¹₁(z)` and `Π¹₁(z)`. -/
def IsDelta11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11In z P ∧ IsPi11In z P

variable {α : Type*} [Primcodable α] {z z₁ z₂ : ℕ → ℕ} {P Q : α × (ℕ → ℕ) → Prop}

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsSigma11`. -/
theorem isSigma11_iff : IsSigma11 P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsPi11`. -/
theorem isPi11_iff : IsPi11 P ↔ IsSigma11 fun q => ¬ P q := Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsDelta11`. -/
theorem isDelta11_iff : IsDelta11 P ↔ IsSigma11 P ∧ IsPi11 P := Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsSigma11In`. -/
theorem isSigma11In_iff : IsSigma11In z P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsPi11In`. -/
theorem isPi11In_iff : IsPi11In z P ↔ IsSigma11In z fun q => ¬ P q := Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsDelta11In`. -/
theorem isDelta11In_iff : IsDelta11In z P ↔ IsSigma11In z P ∧ IsPi11In z P := Iff.rfl

/-- `IsSigma11` depends only on the extension of the pointset. -/
theorem IsSigma11.of_eq (h : IsSigma11 P) (hPQ : ∀ q, P q ↔ Q q) : IsSigma11 Q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a y => (hPQ (a, y)).symm.trans (hc a y)⟩

/-- `IsPi11` depends only on the extension of the pointset. -/
theorem IsPi11.of_eq (h : IsPi11 P) (hPQ : ∀ q, P q ↔ Q q) : IsPi11 Q :=
  IsSigma11.of_eq h fun q => (hPQ q).not

/-- `IsDelta11` depends only on the extension of the pointset. -/
theorem IsDelta11.of_eq (h : IsDelta11 P) (hPQ : ∀ q, P q ↔ Q q) : IsDelta11 Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- `IsSigma11In` depends only on the extension of the pointset. -/
theorem IsSigma11In.of_eq (h : IsSigma11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsSigma11In z Q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a y => (hPQ (a, y)).symm.trans (hc a y)⟩

/-- `IsPi11In` depends only on the extension of the pointset. -/
theorem IsPi11In.of_eq (h : IsPi11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsPi11In z Q :=
  IsSigma11In.of_eq h fun q => (hPQ q).not

/-- `IsDelta11In` depends only on the extension of the pointset. -/
theorem IsDelta11In.of_eq (h : IsDelta11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsDelta11In z Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- Complementation exchanges `Π¹₁` and `Σ¹₁` for pointsets. -/
@[simp]
theorem isPi11_not_iff : IsPi11 (fun q => ¬ P q) ↔ IsSigma11 P := by
  simp [IsPi11]

/-- Complementation exchanges `Σ¹₁` and `Π¹₁` for pointsets. -/
@[simp]
theorem isSigma11_not_iff : IsSigma11 (fun q => ¬ P q) ↔ IsPi11 P := Iff.rfl

/-- Complementation preserves `Δ¹₁` for pointsets. -/
@[simp]
theorem isDelta11_not_iff : IsDelta11 (fun q => ¬ P q) ↔ IsDelta11 P := by
  simp [IsDelta11, and_comm]

/-- Complementation exchanges `Π¹₁(z)` and `Σ¹₁(z)` for pointsets. -/
@[simp]
theorem isPi11In_not_iff : IsPi11In z (fun q => ¬ P q) ↔ IsSigma11In z P := by
  simp [IsPi11In]

/-- Complementation exchanges `Σ¹₁(z)` and `Π¹₁(z)` for pointsets. -/
@[simp]
theorem isSigma11In_not_iff : IsSigma11In z (fun q => ¬ P q) ↔ IsPi11In z P := Iff.rfl

/-- Complementation preserves `Δ¹₁(z)` for pointsets. -/
@[simp]
theorem isDelta11In_not_iff : IsDelta11In z (fun q => ¬ P q) ↔ IsDelta11In z P := by
  simp [IsDelta11In, and_comm]

/-- A pointset is `Σ¹₁(z)` exactly when it is the section of a lightface `Σ¹₁` pointset along
`y ↦ join z y`. -/
theorem isSigma11In_iff_exists_isSigma11 :
    IsSigma11In z P ↔
      ∃ Q : α × (ℕ → ℕ) → Prop, IsSigma11 Q ∧ ∀ a y, P (a, y) ↔ Q (a, join z y) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun q => ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) c (encode q.1)).Dom,
      ⟨c, fun _ _ => Iff.rfl⟩, hc⟩
  · rintro ⟨Q, ⟨c, hc⟩, hPQ⟩
    exact ⟨c, fun a y => (hPQ a y).trans (hc a (join z y))⟩

/-- A pointset is `Π¹₁(z)` exactly when it is the section of a lightface `Π¹₁` pointset along
`y ↦ join z y`. -/
theorem isPi11In_iff_exists_isPi11 :
    IsPi11In z P ↔ ∃ Q : α × (ℕ → ℕ) → Prop, IsPi11 Q ∧ ∀ a y, P (a, y) ↔ Q (a, join z y) := by
  rw [isPi11In_iff, isSigma11In_iff_exists_isSigma11]
  constructor
  · rintro ⟨Q, hQ, hPQ⟩
    exact ⟨fun q => ¬ Q q, by simpa using hQ, fun a y => by simpa using (hPQ a y).not⟩
  · rintro ⟨Q, hQ, hPQ⟩
    exact ⟨fun q => ¬ Q q, hQ, fun a y => (hPQ a y).not⟩

/-- A pointset is `Σ¹₁(z)` equivalently when the oracle is grouped as `join z (join y x)`. -/
theorem isSigma11In_iff_join_right :
    IsSigma11In z P ↔
      ∃ c : Code, ∀ a y, P (a, y) ↔
        ∃ x : ℕ → ℕ, ¬ (Code.eval (join z (join y x) : ℕ →. ℕ) c (encode a)).Dom := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := exists_code_subst_pullback computable_reassocRightAddr c
    exact ⟨c', fun a y => (hc a y).trans (exists_congr fun x => by
      rw [hc' (join z (join y x)), join_comp_reassocRightAddr])⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := exists_code_subst_pullback computable_reassocLeftAddr c
    exact ⟨c', fun a y => (hc a y).trans (exists_congr fun x => by
      rw [hc' (join (join z y) x), join_comp_reassocLeftAddr])⟩

/-- Every lightface `Σ¹₁` pointset is `Σ¹₁(z)` for every oracle `z`. -/
theorem IsSigma11.isSigma11In (h : IsSigma11 P) (z : ℕ → ℕ) : IsSigma11In z P := by
  rw [isSigma11In_iff_join_right]
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := exists_code_subst_pullback Primrec.nat_double_succ.to_comp c
  refine ⟨c', fun a y => (hc a y).trans (exists_congr fun x => ?_)⟩
  have heq : join z (join y x) ∘ (fun n => 2 * n + 1) = join y x :=
    funext fun n => join_two_mul_add_one z (join y x) n
  rw [hc' (join z (join y x)), heq]

/-- Every lightface `Π¹₁` pointset is `Π¹₁(z)` for every oracle `z`. -/
theorem IsPi11.isPi11In (h : IsPi11 P) (z : ℕ → ℕ) : IsPi11In z P :=
  IsSigma11.isSigma11In h z

/-- Every lightface `Δ¹₁` pointset is `Δ¹₁(z)` for every oracle `z`. -/
theorem IsDelta11.isDelta11In (h : IsDelta11 P) (z : ℕ → ℕ) : IsDelta11In z P :=
  ⟨h.1.isSigma11In z, h.2.isPi11In z⟩

/-- `Σ¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsSigma11In.mono_oracle (h : IsSigma11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsSigma11In z₂ P := by
  rw [isSigma11In_iff_join_right] at h ⊢
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := exists_code_map_join_left hz
  exact ⟨c.subst Q, fun a y => (hc a y).trans (exists_congr fun x => by
    rw [Code.eval_subst, hQ (join y x)])⟩

/-- `Π¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsPi11In.mono_oracle (h : IsPi11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsPi11In z₂ P :=
  IsSigma11In.mono_oracle h hz

/-- `Δ¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsDelta11In.mono_oracle (h : IsDelta11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsDelta11In z₂ P :=
  ⟨h.1.mono_oracle hz, h.2.mono_oracle hz⟩

/-- Relativizing `Σ¹₁` pointsets to a computable stream yields the lightface class `Σ¹₁`. -/
theorem isSigma11In_iff_isSigma11_of_computable (hz : Computable z) :
    IsSigma11In z P ↔ IsSigma11 P := by
  refine ⟨fun h => ?_, fun h => h.isSigma11In z⟩
  rw [isSigma11In_iff_join_right] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := exists_code_join_left_computable hz
  exact ⟨c.subst Q, fun a y => (hc a y).trans (exists_congr fun x => by
    rw [Code.eval_subst, hQ (join y x)])⟩

/-- Relativizing `Π¹₁` pointsets to a computable stream yields the lightface class `Π¹₁`. -/
theorem isPi11In_iff_isPi11_of_computable (hz : Computable z) :
    IsPi11In z P ↔ IsPi11 P :=
  isSigma11In_iff_isSigma11_of_computable hz

/-- Relativizing `Δ¹₁` pointsets to a computable stream yields the lightface class `Δ¹₁`. -/
theorem isDelta11In_iff_isDelta11_of_computable (hz : Computable z) :
    IsDelta11In z P ↔ IsDelta11 P :=
  and_congr (isSigma11In_iff_isSigma11_of_computable hz) (isPi11In_iff_isPi11_of_computable hz)

/-! ### Bridges between discrete predicates and pointsets -/

/-- A pointset ignoring its Baire-space coordinate is `Σ¹₁` exactly when its discrete base is. -/
theorem isSigma11_const_real_iff {p : α → Prop} :
    IsSigma11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsSigma11 p := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨Q, hQ⟩ := exists_code_join_left_computable (z := fun _ => 0) (Computable.const 0)
    exact ⟨c.subst Q, fun a => (hc a (fun _ => 0)).trans (exists_congr fun x => by
      rw [Code.eval_subst, hQ x])⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := exists_code_subst_pullback Primrec.nat_double_succ.to_comp c
    refine ⟨c', fun a y => (hc a).trans (exists_congr fun x => ?_)⟩
    have heq : join y x ∘ (fun n => 2 * n + 1) = x := funext fun n => join_two_mul_add_one y x n
    rw [hc' (join y x), heq]

/-- A pointset ignoring its Baire-space coordinate is `Π¹₁` exactly when its discrete base is. -/
theorem isPi11_const_real_iff {p : α → Prop} :
    IsPi11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsPi11 p :=
  isSigma11_const_real_iff (p := fun a => ¬ p a)

/-- A pointset ignoring its Baire-space coordinate is `Δ¹₁` exactly when its discrete base is. -/
theorem isDelta11_const_real_iff {p : α → Prop} :
    IsDelta11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsDelta11 p :=
  and_congr isSigma11_const_real_iff isPi11_const_real_iff

/-- A pointset ignoring its Baire-space coordinate is `Σ¹₁(z)` exactly when its discrete base is. -/
theorem isSigma11In_const_real_iff {p : α → Prop} :
    IsSigma11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsSigma11In z p := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨cz, hcz⟩ := Code.exists_code_of_computable (Computable.const 0)
    obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
    obtain ⟨ce, hce⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
    obtain ⟨co, hco⟩ := Code.exists_code_of_computable Primrec.nat_double_succ.to_comp
    let evenQ : Code := .comp .oracle ce
    let oddQ : Code := .comp .oracle co
    refine ⟨c.subst (J (J evenQ cz) oddQ),
      fun a => (hc a (fun _ => 0)).trans (exists_congr fun x => ?_)⟩
    have hinner : ∀ k, Code.eval (join z x : ℕ →. ℕ) (J evenQ cz) k =
        Part.some (join z (fun _ => 0) k) := fun k => by
      have he : Code.eval (join z x : ℕ →. ℕ) evenQ (k / 2) = Part.some (z (k / 2)) := by
        rw [Code.eval_comp_oracle (hce _ (k / 2)), PFun.coe_val, join_two_mul]
      rw [hJ k he (hcz _ (k / 2)), join_apply]
    have houter : Code.eval (join z x : ℕ →. ℕ) (J (J evenQ cz) oddQ) =
        (join (join z (fun _ => 0)) x : ℕ →. ℕ) := funext fun n => by
      have ho : Code.eval (join z x : ℕ →. ℕ) oddQ (n / 2) = Part.some (x (n / 2)) := by
        rw [Code.eval_comp_oracle (hco _ (n / 2)), PFun.coe_val, join_two_mul_add_one]
      rw [hJ n (hinner (n / 2)) ho, PFun.coe_val, ← join_apply]
    rw [Code.eval_subst, houter]
  · rintro ⟨c, hc⟩
    rw [isSigma11In_iff_join_right]
    let f : ℕ → ℕ := fun n => if n % 2 = 0 then 2 * (n / 2) else 2 * (2 * (n / 2) + 1) + 1
    have hf : Computable f := by
      open Primrec in
      exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
        (nat_mul.comp (const 2) (nat_div.comp .id (const 2)))
        (nat_add.comp (nat_mul.comp (const 2)
          (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 2))) (const 1)))
          (const 1))).to_comp
    obtain ⟨c', hc'⟩ := exists_code_subst_pullback hf c
    refine ⟨c', fun a y => (hc a).trans (exists_congr fun x => ?_)⟩
    have hcomp : join z (join y x) ∘ f = join z x := funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : 2 * k / 2 = k := by omega
        simp [f, h1, h2]
      · have h2 : (2 * k + 1) / 2 = k := by omega
        simp [f, h2]
    rw [hc' (join z (join y x)), hcomp]

/-- A pointset ignoring its Baire-space coordinate is `Π¹₁(z)` exactly when its discrete base is. -/
theorem isPi11In_const_real_iff {p : α → Prop} :
    IsPi11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsPi11In z p :=
  isSigma11In_const_real_iff (p := fun a => ¬ p a)

/-- A pointset ignoring its Baire-space coordinate is `Δ¹₁(z)` exactly when its discrete base is. -/
theorem isDelta11In_const_real_iff {p : α → Prop} :
    IsDelta11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsDelta11In z p :=
  and_congr isSigma11In_const_real_iff isPi11In_const_real_iff

/-- Fixing the Baire-space coordinate of a `Σ¹₁` pointset to `z` yields a `Σ¹₁(z)` predicate. -/
theorem IsSigma11.section_real (hP : IsSigma11 P) (z : ℕ → ℕ) :
    TauCeti.IsSigma11In z fun a => P (a, z) := by
  obtain ⟨c, hc⟩ := hP
  exact ⟨c, fun a => hc a z⟩

/-- Fixing the Baire-space coordinate of a `Π¹₁` pointset to `z` yields a `Π¹₁(z)` predicate. -/
theorem IsPi11.section_real (hP : IsPi11 P) (z : ℕ → ℕ) :
    TauCeti.IsPi11In z fun a => P (a, z) :=
  IsSigma11.section_real hP z

/-- Fixing the Baire-space coordinate of a `Δ¹₁` pointset to `z` yields a `Δ¹₁(z)` predicate. -/
theorem IsDelta11.section_real (hP : IsDelta11 P) (z : ℕ → ℕ) :
    TauCeti.IsDelta11In z fun a => P (a, z) :=
  ⟨hP.1.section_real z, hP.2.section_real z⟩

/-- A discrete predicate is `Σ¹₁(z)` exactly when it is the `z`-section of a lightface `Σ¹₁`
pointset. -/
theorem isSigma11In_iff_exists_pointset {p : α → Prop} :
    TauCeti.IsSigma11In z p ↔
      ∃ P : α × (ℕ → ℕ) → Prop, IsSigma11 P ∧ ∀ a, p a ↔ P (a, z) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun q => ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) c (encode q.1)).Dom,
      ⟨c, fun _ _ => Iff.rfl⟩, hc⟩
  · rintro ⟨P, hP, hp⟩
    exact (hP.section_real z).of_eq fun a => (hp a).symm

/-- A discrete predicate is `Π¹₁(z)` exactly when it is the `z`-section of a lightface `Π¹₁`
pointset. -/
theorem isPi11In_iff_exists_pointset {p : α → Prop} :
    TauCeti.IsPi11In z p ↔
      ∃ P : α × (ℕ → ℕ) → Prop, IsPi11 P ∧ ∀ a, p a ↔ P (a, z) := by
  rw [TauCeti.isPi11In_iff, isSigma11In_iff_exists_pointset]
  constructor
  · rintro ⟨P, hP, hp⟩
    exact ⟨fun q => ¬ P q, by simpa using hP, fun a => by simpa using (hp a).not⟩
  · rintro ⟨P, hP, hp⟩
    exact ⟨fun q => ¬ P q, hP, fun a => (hp a).not⟩

end AnalyticalPointset

end TauCeti
