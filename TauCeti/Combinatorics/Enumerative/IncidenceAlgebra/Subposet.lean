/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain
import TauCeti.Order.Interval.Finset.Basic

/-!
# Möbius functions of induced subposets

Let `P` be a locally finite partial order and let `Q = {x // p x}` be a subset of `P` with the
induced order. This file computes the Möbius function `μ_Q` of `Q` from the Möbius function `μ_P`
of `P`. For `a ≠ b` in `Q`,
`μ_Q(a, b) = ∑_D (-1)^#D μ_P(d₀, d₁) μ_P(d₁, d₂) ⋯ μ_P(d_#D, d_{#D+1})`,
where `D` runs over the chains of elements of `P \ Q` strictly between `a` and `b`, and
`a = d₀ < d₁ < ⋯ < d_{#D+1} = b` lists `D ∪ {a, b}`
(`TauCeti.mu_subtype_eq_sum_strictChains`). When `Q` omits a single element `t`, the only possible
sets `D` are `∅` and `{t}`, and the formula reads
`μ_{P \ {t}}(a, b) = μ_P(a, b) - μ_P(a, t) μ_P(t, b)` (`TauCeti.mu_subtype_ne`).

Both follow from a characterization of `μ_Q(·, b)` by a recursion in `P`
(`TauCeti.mu_subtype_eq_of_add_sum`): if `G : P → 𝕜` satisfies
`G(x) + ∑_{x < r ≤ b, r ∉ Q} μ_P(x, r) G(r) = μ_P(x, b)` for every `x ≥ a`, then
`μ_Q(a, b) = G(a)`.

These formulas are used to compare the Möbius functions of complementary subposets of an Eulerian
poset. The subset `Q` is not assumed order-connected; if it is, no chain `D ≠ ∅` occurs and
`μ_Q` is the restriction of `μ_P` (`IncidenceAlgebra.mu_subtype`).

## Main results

* `TauCeti.mu_subtype_congr`: `μ_Q(a, b)` only depends on the elements of `Q` between `a` and `b`.
* `TauCeti.mu_subtype_eq_of_add_sum`: the characterization of `μ_Q(·, b)` by a recursion in `P`.
* `TauCeti.mu_subtype_eq_sum_strictChains`: `μ_Q(a, b)` as a signed sum over the strict chains
  from `a` to `b` in `P` whose interior elements lie outside `Q`.
* `TauCeti.mu_subtype_ne`: the Möbius function after the removal of one element.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Lemmas 3.16.3 and 3.16.4.
* The proofs are adapted from the files
  `EnumerativeCombinatorics/IncidenceAlgebra/SubposetMoebius.lean` (the recursion and
  Lemma 3.16.4) and `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` (Lemma 3.16.3) by
  Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. `TauCeti.mu_subtype_congr` is
  adapted from `EnumerativeCombinatorics.mu_finset_subtype_congr` in
  `EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean` of the same repository.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The value `μ(a, b)` in a subset with the induced order only depends on the elements of the
subset between `a` and `b`. -/
theorem mu_subtype_congr {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α] {p q : α → Prop}
    {_ : LocallyFiniteOrder (Subtype p)} {_ : DecidableEq (Subtype p)}
    {_ : LocallyFiniteOrder (Subtype q)} {_ : DecidableEq (Subtype q)} {a b : α}
    (hpa : p a) (hpb : p b) (hqa : q a) (hqb : q b) (h : ∀ x, a ≤ x → x ≤ b → (p x ↔ q x)) :
    mu 𝕜 (⟨a, hpa⟩ : Subtype p) ⟨b, hpb⟩ = mu 𝕜 (⟨a, hqa⟩ : Subtype q) ⟨b, hqb⟩ :=
  OrderIso.mu_eq_mu_of_Icc
    { toFun x := ⟨⟨x, (h _ x.property.1 x.property.2).1 x.val.property⟩, x.property⟩
      invFun x := ⟨⟨x, (h _ x.property.1 x.property.2).2 x.val.property⟩, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

/-- Summing the recursion of `mu_subtype_eq_of_add_sum` over `[a, b]`: the values of `G` at the
elements of `[a, b]` satisfying `p` sum to `1` if `a = b` and to `0` otherwise. -/
private theorem sum_Icc_filter_eq_of_add_sum (p : α → Prop) [DecidablePred p] {a b : α}
    (ha : p a) (G : α → 𝕜)
    (hG : ∀ x, a ≤ x → G x + ∑ r ∈ Ioc x b with ¬p r, mu 𝕜 x r * G r = mu 𝕜 x b) :
    ∑ x ∈ Icc a b with p x, G x = if a = b then 1 else 0 := by
  have hswap : ∑ x ∈ Icc a b, ∑ r ∈ Ioc x b with ¬p r, mu 𝕜 x r * G r =
      ∑ r ∈ Icc a b with ¬p r, ∑ x ∈ Ico a r, mu 𝕜 x r * G r := by
    refine sum_comm' fun x r => ?_
    simp only [mem_Icc, mem_filter, mem_Ioc, mem_Ico]
    exact ⟨fun ⟨⟨hax, _⟩, ⟨hxr, hrb⟩, hr⟩ => ⟨⟨hax, hxr⟩, ⟨hax.trans hxr.le, hrb⟩, hr⟩,
      fun ⟨⟨hax, hxr⟩, ⟨_, hrb⟩, hr⟩ => ⟨⟨hax, hxr.le.trans hrb⟩, ⟨hxr, hrb⟩, hr⟩⟩
  have hinner : ∀ r ∈ (Icc a b).filter (¬p ·), ∑ x ∈ Ico a r, mu 𝕜 x r * G r = -G r := by
    intro r hr
    obtain ⟨hr, hpr⟩ := mem_filter.1 hr
    have har : a ≠ r := fun h => hpr (h ▸ ha)
    have h := sum_Icc_mu_left (𝕜 := 𝕜) a r
    rw [ite_eq_right har, Icc_eq_cons_Ico (mem_Icc.1 hr).1, sum_cons, mu_self] at h
    rw [← sum_mul, eq_neg_of_add_eq_zero_right h, neg_one_mul]
  rw [← sum_Icc_mu_left (𝕜 := 𝕜) a b, ← sum_congr rfl fun x hx => hG x (mem_Icc.1 hx).1,
    sum_add_distrib, hswap, sum_congr rfl hinner, sum_neg_distrib,
    ← sum_filter_add_sum_filter_not (Icc a b) p G, add_neg_cancel_right]

/-- *Characterization of the Möbius function of an induced subposet*: let `Q = {x // p x}` and
`a, b ∈ Q`. If `G` satisfies `G(x) + ∑_{x < r ≤ b, r ∉ Q} μ_P(x, r) G(r) = μ_P(x, b)` for every
`x ≥ a` in `P`, then `μ_Q(a, b) = G(a)`. -/
theorem mu_subtype_eq_of_add_sum (p : α → Prop) [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] (a b : Subtype p) (G : α → 𝕜)
    (hG : ∀ x, (a : α) ≤ x →
      G x + ∑ r ∈ Ioc x (b : α) with ¬p r, mu 𝕜 x r * G r = mu 𝕜 x (b : α)) :
    mu 𝕜 a b = G a := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    have key := sum_Icc_filter_eq_of_add_sum p a.property G hG
    by_cases hab : a = b
    · subst hab
      simpa [filter_singleton, a.property] using key.symm
    by_cases hle : a ≤ b
    · have hmap : (Ioc a b).map (Function.Embedding.subtype p) = {x ∈ Ioc (a : α) b | p x} := by
        ext x
        simp only [mem_map, mem_Ioc, mem_filter, Function.Embedding.subtype_apply,
          ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨hy, y.property⟩, fun ⟨hx, hp⟩ => ⟨⟨x, hp⟩, hx, rfl⟩⟩
      rw [ite_eq_right (Subtype.coe_injective.ne hab), Icc_eq_cons_Ioc (Subtype.coe_le_coe.2 hle),
        filter_cons, ite_eq_left a.property, sum_cons, ← hmap, sum_map] at key
      rw [mu_eq_neg_sum_Ioc_of_ne hab, eq_neg_of_add_eq_zero_left key, neg_inj]
      refine sum_congr rfl fun x hx => ?_
      have hax := (mem_Ioc.1 hx).1
      exact ih _ (hn ▸ card_Icc_lt_card_Icc_left hle hax le_rfl) x
        (fun y hy => hG y ((Subtype.coe_le_coe.2 hax.le).trans hy)) rfl
    · have hle' : ¬(a : α) ≤ b := Subtype.coe_le_coe.not.2 hle
      have h := hG a le_rfl
      rw [Ioc_eq_empty (mt le_of_lt hle'), filter_empty, sum_empty, add_zero] at h
      rw [h, apply_eq_zero_of_not_le hle, apply_eq_zero_of_not_le hle']

/-- *Removal of one element* [Stanley, *Enumerative Combinatorics* 1, Lemma 3.16.3]: the Möbius
function of `P \ {t}` is `μ_{P \ {t}}(a, b) = μ_P(a, b) - μ_P(a, t) μ_P(t, b)`. -/
theorem mu_subtype_ne (t : α) [LocallyFiniteOrder {x // x ≠ t}] [DecidableEq {x // x ≠ t}]
    (a b : {x // x ≠ t}) : mu 𝕜 a b = mu 𝕜 (a : α) b - mu 𝕜 (a : α) t * mu 𝕜 t (b : α) := by
  have h := mu_subtype_eq_of_add_sum (𝕜 := 𝕜) (· ≠ t) a b
    (fun x => mu 𝕜 x b - if x = t then 0 else mu 𝕜 x t * mu 𝕜 t b) fun x _ => ?_
  · rwa [ite_eq_right a.property] at h
  · simp only [not_not, filter_eq', mem_Ioc]
    by_cases hx : x = t
    · simp [hx]
    · by_cases hxt : x ≤ t
      · by_cases htb : t ≤ b
        · simp [hx, htb, lt_of_le_of_ne hxt hx]
        · simp [htb, apply_eq_zero_of_not_le htb]
      · simp [mt le_of_lt hxt, apply_eq_zero_of_not_le hxt]

/-- The incidence function with the value `μ(x, y)` at the pairs `x < y` for which `y = b` or `y`
does not satisfy `p`, and `0` at all other pairs. Its powers sum the products of `μ` along the
strict chains that avoid `p` between their endpoints. -/
private def avoidingMu (𝕜 : Type*) [Ring 𝕜] (p : α → Prop) [DecidablePred p] [DecidableLT α]
    (b : α) : IncidenceAlgebra 𝕜 α where
  toFun x y := if x < y ∧ (p y → y = b) then mu 𝕜 x y else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right fun h' => h h'.1.le

private theorem avoidingMu_apply (p : α → Prop) [DecidablePred p] [DecidableLT α] (b x y : α) :
    avoidingMu 𝕜 p b x y = if x < y ∧ (p y → y = b) then mu 𝕜 x y else 0 := rfl

/-- The product of `avoidingMu` along a strict chain. -/
private theorem prod_zipWith_avoidingMu (p : α → Prop) [DecidablePred p] [DecidableLT α]
    {a b : α} {m : ℕ} {l : List α} (hl : l ∈ strictChains a b m) :
    (l.zipWith (avoidingMu 𝕜 p b) l.tail).prod =
      if ∀ x ∈ l.tail, p x → x = b then (l.zipWith (mu 𝕜) l.tail).prod else 0 := by
  induction m generalizing a l with
  | zero =>
    obtain ⟨rfl, rfl⟩ := mem_strictChains_zero.1 hl
    simp
  | succ m ih =>
    obtain ⟨c, hc, l', hl', rfl⟩ := mem_strictChains_succ.1 hl
    have hiff : (∀ x ∈ (a :: l').tail, p x → x = b) ↔
        (p c → c = b) ∧ ∀ x ∈ l'.tail, p x → x = b := by
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 (head?_eq_of_mem_strictChains hl')
      simp
    rw [prod_zipWith_cons_of_mem_strictChains _ a hl',
      prod_zipWith_cons_of_mem_strictChains _ a hl', ih hl', avoidingMu_apply]
    simp only [hiff, (mem_Ioc.1 hc).1, true_and, ite_and]
    split_ifs <;> simp

/-- The powers of `avoidingMu` as sums over strict chains. -/
private theorem avoidingMu_pow_apply (p : α → Prop) [DecidablePred p] [DecidableLT α]
    (m : ℕ) (a b : α) :
    (avoidingMu 𝕜 p b ^ m) a b =
      ∑ l ∈ strictChains a b m with ∀ x ∈ l.tail, p x → x = b,
        (l.zipWith (mu 𝕜) l.tail).prod := by
  rw [pow_apply_eq_sum_strictChains _ fun x => by simp [avoidingMu_apply], sum_filter]
  exact sum_congr rfl fun l hl => prod_zipWith_avoidingMu p hl

/-- Splitting off the first factor of a power of `avoidingMu` with exponent at least `2`: only the
elements `r` that do not satisfy `p` contribute to the sum over the intermediate element. -/
private theorem avoidingMu_pow_succ_succ_apply (p : α → Prop) [DecidablePred p] [DecidableLT α]
    (m : ℕ) (a b : α) :
    (avoidingMu 𝕜 p b ^ (m + 2)) a b =
      ∑ r ∈ Ioc a b with ¬p r, mu 𝕜 a r * (avoidingMu 𝕜 p b ^ (m + 1)) r b := by
  have hbb : (avoidingMu 𝕜 p b ^ (m + 1)) b b = 0 := by
    rw [pow_succ', IncidenceAlgebra.mul_apply, Icc_self, sum_singleton, avoidingMu_apply]
    simp
  rw [pow_succ', IncidenceAlgebra.mul_apply, sum_filter]
  refine (sum_subset Ioc_subset_Icc_self fun r hr hr' => ?_).symm.trans
    (sum_congr rfl fun r hr => ?_)
  · have : ¬a < r := fun h => hr' (mem_Ioc.2 ⟨h, (mem_Icc.1 hr).2⟩)
    simp [avoidingMu_apply, this]
  · by_cases hr' : r = b
    · simp [hr', hbb]
    · by_cases hpr : p r <;> simp [avoidingMu_apply, (mem_Ioc.1 hr).1, hr', hpr]

/-- The alternating sum of the powers of `avoidingMu` solves the recursion of
`mu_subtype_eq_of_add_sum` at every `x ≠ b`. -/
private theorem sum_avoidingMu_pow_add_sum (p : α → Prop) [DecidablePred p] [DecidableLT α]
    {x b : α} (hxb : x ≠ b) {N : ℕ} (hN : #(Icc x b) ≤ N) :
    ∑ m ∈ range N, (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 1)) x b +
      ∑ r ∈ Ioc x b with ¬p r,
        mu 𝕜 x r * ∑ m ∈ range N, (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 1)) r b = mu 𝕜 x b := by
  -- The second sum is the first one with the exponents shifted by one.
  have hshift : ∑ r ∈ Ioc x b with ¬p r,
      mu 𝕜 x r * ∑ m ∈ range N, (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 1)) r b =
        ∑ m ∈ range N, (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 2)) x b := by
    simp_rw [avoidingMu_pow_succ_succ_apply p, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_left _).pow_left m).eq]
  -- The two sums telescope, leaving the chain `x < b` with one step.
  have hlast : (avoidingMu 𝕜 p b ^ (N + 1)) x b = 0 := by
    rw [avoidingMu_pow_apply, strictChains_eq_empty_of_card_le (by omega), filter_empty, sum_empty]
  have hone : avoidingMu 𝕜 p b x b = mu 𝕜 x b := by
    simp only [avoidingMu_apply, implies_true, and_true, ite_eq_left_iff]
    exact fun h => (apply_eq_zero_of_not_le (fun hle => h (lt_of_le_of_ne hle hxb)) _).symm
  have htel := sum_range_succ' (fun m => (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 1)) x b) N
  simp only [sum_range_succ _ N, hlast, hone, mul_zero, add_zero, zero_add, pow_one, pow_zero,
    one_mul] at htel
  rw [hshift, htel, add_right_comm, ← sum_add_distrib]
  simp [pow_succ]

/-- *Möbius function of an induced subposet* [Stanley, *Enumerative Combinatorics* 1,
Lemma 3.16.4]: let `Q = {x // p x}` and `a ≠ b` in `Q`. Then `μ_Q(a, b)` is the sum of
`(-1)^m μ_P(d₀, d₁) μ_P(d₁, d₂) ⋯ μ_P(d_m, d_{m+1})` over the strict chains
`a = d₀ < d₁ < ⋯ < d_{m+1} = b` of `P` whose interior elements `d₁, …, d_m` lie outside `Q`.
A chain from `a` to `b` has at most `#[a, b]` elements, so the sum may be cut off at any
`N ≥ #[a, b]`. -/
theorem mu_subtype_eq_sum_strictChains (p : α → Prop) [DecidablePred p]
    [LocallyFiniteOrder (Subtype p)] [DecidableEq (Subtype p)] {a b : α} (ha : p a) (hb : p b)
    (hab : a ≠ b) {N : ℕ} (hN : #(Icc a b) ≤ N) :
    mu 𝕜 (⟨a, ha⟩ : Subtype p) ⟨b, hb⟩ = ∑ m ∈ range N,
      ∑ l ∈ strictChains a b (m + 1) with ∀ x ∈ l, p x → x = a ∨ x = b,
        (-1) ^ m * (l.zipWith (mu 𝕜) l.tail).prod := by
  classical
  have h := mu_subtype_eq_of_add_sum (𝕜 := 𝕜) p ⟨a, ha⟩ ⟨b, hb⟩
    (fun x => if x = b then 1 else
      ∑ m ∈ range N, (-1) ^ m * (avoidingMu 𝕜 p b ^ (m + 1)) x b) fun x hax => ?_
  · rw [h, ite_eq_right hab]
    refine sum_congr rfl fun m _ => ?_
    rw [avoidingMu_pow_apply, mul_sum]
    refine sum_congr (filter_congr fun l hl => ?_) fun _ _ => rfl
    -- The lower endpoint `a` does not occur in the tail of the chain.
    obtain ⟨c, hc, l', hl', rfl⟩ := mem_strictChains_succ.1 hl
    have hne : ∀ x ∈ l', x ≠ a := fun x hx =>
      ((mem_Ioc.1 hc).1.trans_le (mem_Icc.1 (mem_Icc_of_mem_strictChains hl' hx)).1).ne'
    simp +contextual [hne]
  · by_cases hx : x = b
    · simp [hx]
    · rw [ite_eq_right hx, ← sum_avoidingMu_pow_add_sum p hx
        ((card_le_card (Icc_subset_Icc_left hax)).trans hN)]
      congr 1
      refine sum_congr rfl fun r hr => ?_
      have hrb : r ≠ b := fun h => (mem_filter.1 hr).2 (h ▸ hb)
      rw [ite_eq_right hrb]

end TauCeti
