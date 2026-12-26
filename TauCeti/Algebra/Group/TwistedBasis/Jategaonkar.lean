/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.TwistedBasis.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Jategaonkar's monoid

For every well-ordered type `T` we construct, following Jategaonkar, a cancellative monoid `M`
with a twisted basis `b` indexed by `H ⊕ₗ T` for some well-ordered `H`, such that every generator
`b (inr t)` of the final segment `T` twists each smaller generator into one indexed by `H`:
`b (inr t) * b j = b (inl h) * b (inr t)`. Its cardinality is at most `max ℵ₀ #T`.

This is the first step of Jategaonkar's construction of principal left ideal domains of
arbitrary right global dimension: over a skew field `k`, the generators indexed by `H` span a
monoid ring with a skew field of fractions `K`, and the generators indexed by `T` become the
indeterminates of a generalized left twisted polynomial ring over `K`, every twisting
endomorphism of which takes values in `K`.

## Main result

* `TauCeti.exists_isTwistedBasis_sumLex`: Jategaonkar's Lemma 3.3.

## Implementation notes

Jategaonkar builds the monoid by transfinite recursion, as a union of iterated semidirect products
of weak direct products of countably many copies of the earlier stages. We describe it instead by
its generators and their twisting, and obtain it from `TauCeti.exists_isTwistedBasis`.

A generator is a pair `(μ, f)` of a *level* `μ : T` and an *address* `f : T →₀ ℕ` supported above
`μ`: it is the copy, with index `f ν` at each later stage `ν`, of the generator added at stage
`μ`. The generator `p = (ν, g)` twists `q = (μ, f)` to `(μ, f + single ν 1)` when `μ < ν` and `f`
agrees with `g` above `ν`, which says that `q` lies in the copy of the stage below `ν` that `p`
belongs to, and fixes `q` otherwise. The generators are ordered colexicographically by the
functions taking the value `⊤` at the level and the address elsewhere, a well-order for which
these twistings are strictly monotone. Moving the generators `(t, 0)` of zero address, which form
a copy of `T`, after all the others gives the order of `H ⊕ₗ T`; this reordering only swaps
commuting generators (Jategaonkar's Sublemma), so `TauCeti.IsTwistedBasis.comp_equiv` applies.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §3, Lemma 3.3 and its proof, pp. 426–429.
-/

public section

open Cardinal

namespace TauCeti

universe u

namespace JategaonkarMonoid

variable {T : Type u} [LinearOrder T]

/-- A generator of Jategaonkar's monoid: a level `μ` and an address supported above `μ`. -/
@[ext]
private structure Gen (T : Type u) [LinearOrder T] where
  /-- The stage at which the original of this generator is added. -/
  level : T
  /-- The index of the copy containing this generator, at each later stage. -/
  addr : T →₀ ℕ
  lt_of_ne_zero : ∀ κ, addr κ ≠ 0 → level < κ

private theorem Gen.addr_eq_zero_of_le (x : Gen T) {κ : T} (h : κ ≤ x.level) : x.addr κ = 0 :=
  not_not.1 fun hκ => (x.lt_of_ne_zero κ hκ).not_ge h

/-- Two generators of the same level whose addresses agree above it are equal. -/
private theorem Gen.ext_of_agree {x y : Gen T} (hl : x.level = y.level)
    (ha : ∀ κ, y.level < κ → x.addr κ = y.addr κ) : x = y := by
  refine Gen.ext hl (Finsupp.ext fun κ => ?_)
  rcases lt_or_ge y.level κ with h | h
  · exact ha κ h
  · rw [x.addr_eq_zero_of_le (hl ▸ h), y.addr_eq_zero_of_le h]

/-- The function `⊤` at the level and the address elsewhere, which orders the generators. -/
private def kf (x : Gen T) (κ : T) : ℕ∞ := if κ = x.level then ⊤ else x.addr κ

private theorem kf_level (x : Gen T) : kf x x.level = ⊤ := ite_eq_left rfl

private theorem kf_of_ne (x : Gen T) {κ : T} (h : κ ≠ x.level) : kf x κ = x.addr κ := ite_eq_right h

private theorem kf_eq_top_iff (x : Gen T) {κ : T} : kf x κ = ⊤ ↔ κ = x.level := by
  unfold kf
  split_ifs with h <;> simp [h]

/-- The colexicographic key of a generator. -/
private noncomputable def key (x : Gen T) : Colex (T →₀ ℕ∞) :=
  toColex (x.addr.mapRange (↑) Nat.cast_zero + Finsupp.single x.level ⊤)

private theorem key_apply (x : Gen T) (κ : T) : ofColex (key x) κ = kf x κ := by
  rcases eq_or_ne κ x.level with rfl | h
  · simp [key, kf]
  · simp [key, kf, h]

private theorem key_injective : Function.Injective (key (T := T)) := by
  intro x y h
  have hk (κ : T) : kf x κ = kf y κ := by rw [← key_apply, ← key_apply, h]
  have hl : x.level = y.level := (kf_eq_top_iff y).1 (hk x.level ▸ kf_level x)
  refine Gen.ext_of_agree hl fun κ hκ => ?_
  have := hk κ
  rwa [kf_of_ne x (hl ▸ hκ.ne'), kf_of_ne y hκ.ne', Nat.cast_inj] at this

private noncomputable instance : LinearOrder (Gen T) := LinearOrder.lift' key key_injective

private theorem Gen.lt_iff {x y : Gen T} :
    x < y ↔ ∃ i, (∀ j, i < j → kf x j = kf y j) ∧ kf x i < kf y i := by
  change key x < key y ↔ _
  simp only [Finsupp.Colex.lt_iff, key_apply]

private instance [WellFoundedLT T] : WellFoundedLT (Gen T) :=
  InvImage.wf key wellFounded_lt

/-! ### The twisting -/

/-- The generator `q` lies in the copy, of the stage below its level, that `p` belongs to. -/
private def Under (p q : Gen T) : Prop :=
  q.level < p.level ∧ ∀ κ, p.level < κ → q.addr κ = p.addr κ

/-- The image of a generator `q` under `p`, when `q` lies under `p`. -/
private noncomputable def bump (p q : Gen T) (h : q.level < p.level) : Gen T where
  level := q.level
  addr := q.addr + Finsupp.single p.level 1
  lt_of_ne_zero κ hκ := by
    rcases eq_or_ne κ p.level with rfl | hκp
    · exact h
    · exact q.lt_of_ne_zero κ (by simpa [Finsupp.single_apply, hκp.symm] using hκ)

@[simp] private theorem bump_level (p q : Gen T) (h : q.level < p.level) :
    (bump p q h).level = q.level := rfl

@[simp] private theorem bump_addr (p q : Gen T) (h : q.level < p.level) :
    (bump p q h).addr = q.addr + Finsupp.single p.level 1 := rfl

private theorem bump_addr_of_ne (p q : Gen T) (h : q.level < p.level) {κ : T}
    (hκ : κ ≠ p.level) : (bump p q h).addr κ = q.addr κ := by
  simp [hκ.symm]

private theorem kf_bump (p q : Gen T) (h : q.level < p.level) (κ : T) :
    kf (bump p q h) κ = kf q κ + if κ = p.level then 1 else 0 := by
  rcases eq_or_ne κ p.level with rfl | hκ
  · rw [kf_of_ne _ (by simpa using h.ne'), kf_of_ne _ h.ne']
    simp
  · rw [ite_eq_right hκ, add_zero]
    by_cases hq : κ = q.level
    · rw [hq, kf_level, ← bump_level p q h, kf_level]
    · rw [kf_of_ne _ (by simpa using hq), kf_of_ne _ hq, bump_addr_of_ne p q h hκ]

open Classical in
/-- Jategaonkar's twisting of the generator `q` by the generator `p`. -/
private noncomputable def twist (p q : Gen T) : Gen T :=
  if h : Under p q then bump p q h.1 else q

private theorem twist_of_under {p q : Gen T} (h : Under p q) : twist p q = bump p q h.1 :=
  dite_eq_left h

private theorem twist_of_not_under {p q : Gen T} (h : ¬Under p q) : twist p q = q := dite_eq_right h

/-- A generator under `p` precedes `p`. -/
private theorem Under.lt {p q : Gen T} (h : Under p q) : q < p := by
  refine Gen.lt_iff.2 ⟨p.level, fun j hj => ?_, ?_⟩
  · rw [kf_of_ne q (h.1.trans hj).ne', kf_of_ne p hj.ne', h.2 j hj]
  · rw [kf_of_ne q h.1.ne', kf_level]
    exact ENat.natCast_lt_top _

private theorem Under.bump {p q : Gen T} (h : Under p q) : Under p (bump p q h.1) :=
  ⟨h.1, fun κ hκ => by rw [bump_addr_of_ne p q h.1 hκ.ne', h.2 κ hκ]⟩

/-- A generator `q < p` of larger level does not agree with `p` above its level. -/
private theorem not_agree_of_lt {p q : Gen T} (hqp : q < p) (hl : p.level < q.level) :
    ¬∀ κ, q.level < κ → q.addr κ = p.addr κ := by
  intro ha
  obtain ⟨i, hi, hlt⟩ := Gen.lt_iff.1 hqp
  rcases lt_trichotomy i q.level with h | rfl | h
  · have := hi q.level h
    rw [kf_level, kf_of_ne p hl.ne'] at this
    exact ENat.natCast_ne_top _ this.symm
  · rw [kf_level] at hlt
    exact not_top_lt hlt
  · rw [kf_of_ne q h.ne', kf_of_ne p (hl.trans h).ne', ha i h] at hlt
    exact lt_irrefl _ hlt

/-- If `q < p` and `q` is not under `p`, then `q` and `p` disagree above both levels. -/
private theorem not_agree_of_not_under {p q : Gen T} (hqp : q < p) (hpq : ¬Under p q) :
    ¬∀ κ, max q.level p.level < κ → q.addr κ = p.addr κ := by
  intro ha
  rcases lt_trichotomy q.level p.level with h | h | h
  · exact hpq ⟨h, fun κ hκ => ha κ (by simpa [h.le] using hκ)⟩
  · exact hqp.ne (Gen.ext_of_agree h fun κ hκ => ha κ (by simpa [h] using hκ))
  · exact not_agree_of_lt hqp h fun κ hκ => ha κ (by simpa [h.le] using hκ)

/-! ### The laws of a twisting -/

private theorem twist_lt {p q : Gen T} (hqp : q < p) : twist p q < p := by
  by_cases h : Under p q
  · rw [twist_of_under h]
    exact h.bump.lt
  · rwa [twist_of_not_under h]

private theorem bump_lt_bump {p q r : Gen T} (hrq : r < q) (hr : r.level < p.level)
    (hq : q.level < p.level) : bump p r hr < bump p q hq := by
  obtain ⟨i, hi, hlt⟩ := Gen.lt_iff.1 hrq
  refine Gen.lt_iff.2 ⟨i, fun j hj => ?_, ?_⟩
  · rw [kf_bump, kf_bump, hi j hj]
  · rw [kf_bump, kf_bump]
    exact (ENat.add_lt_add_iff_right (by split_ifs <;> simp)).2 hlt

private theorem lt_bump (p q : Gen T) (h : q.level < p.level) : q < bump p q h := by
  refine Gen.lt_iff.2 ⟨p.level, fun j hj => ?_, ?_⟩
  · rw [kf_bump, ite_eq_right hj.ne', add_zero]
  · rw [kf_bump, ite_eq_left rfl, kf_of_ne q h.ne']
    exact_mod_cast Nat.lt_succ_self _

/-- A generator between a generator under `p` and `p` is itself under `p`. -/
private theorem Under.of_lt {p q r : Gen T} (hpr : Under p r) (hrq : r < q) (hqp : q < p) :
    Under p q := by
  have hr (j : T) (hj : p.level < j) : kf r j = kf p j := by
    rw [kf_of_ne r (hpr.1.trans hj).ne', kf_of_ne p hj.ne', hpr.2 j hj]
  obtain ⟨i, hi, hlt⟩ := Gen.lt_iff.1 hqp
  rcases lt_trichotomy i p.level with h | h | h
  · have hl : q.level = p.level := ((kf_eq_top_iff q).1 ((hi _ h).trans (kf_level p))).symm
    refine absurd (Gen.ext_of_agree hl fun κ hκ => ?_) hqp.ne
    have := hi κ (h.trans hκ)
    rwa [kf_of_ne q (hl ▸ hκ.ne'), kf_of_ne p hκ.ne', Nat.cast_inj] at this
  · rw [h] at hi hlt
    have hne : p.level ≠ q.level := fun h' => by
      rw [h', kf_level] at hlt
      exact not_top_lt hlt
    have hql : ¬p.level < q.level := fun h' => by
      have := hi q.level h'
      rw [kf_level, kf_of_ne p h'.ne'] at this
      exact ENat.natCast_ne_top _ this.symm
    refine ⟨lt_of_le_of_ne (not_lt.1 hql) hne.symm, fun κ hκ => ?_⟩
    have := hi κ hκ
    rw [kf_of_ne p hκ.ne'] at this
    rw [kf_of_ne q fun h' => ENat.natCast_ne_top _ (by rw [← this, h', kf_level])] at this
    exact_mod_cast this
  · refine absurd (Gen.lt_iff.2 ⟨i, fun j hj => ?_, ?_⟩) hrq.asymm
    · rw [hi j hj, hr j (h.trans hj)]
    · rwa [hr i h]

private theorem twist_strictMonoOn (p : Gen T) : StrictMonoOn (twist p) (Set.Iio p) := by
  intro r _ q hq hrq
  by_cases hpq : Under p q
  · rw [twist_of_under hpq]
    by_cases hpr : Under p r
    · rw [twist_of_under hpr]
      exact bump_lt_bump hrq hpr.1 hpq.1
    · rw [twist_of_not_under hpr]
      exact hrq.trans (lt_bump p q hpq.1)
  · by_cases hpr : Under p r
    · exact absurd (hpr.of_lt hrq hq) hpq
    · rwa [twist_of_not_under hpr, twist_of_not_under hpq]

private theorem twist_twist {p q r : Gen T} (hqp : q < p) :
    twist p (twist q r) = twist (twist p q) (twist p r) := by
  by_cases hpq : Under p q
  · rw [twist_of_under hpq]
    by_cases hqr : Under q r
    · have hpr : Under p r := ⟨hqr.1.trans hpq.1, fun κ hκ => by
        rw [hqr.2 κ (hpq.1.trans hκ), hpq.2 κ hκ]⟩
      have h₁ : Under p (bump q r hqr.1) := ⟨hpr.1, fun κ hκ => by
        rw [bump_addr_of_ne q r hqr.1 (hpq.1.trans hκ).ne', hpr.2 κ hκ]⟩
      have h₂ : Under (bump p q hpq.1) (bump p r hpr.1) := ⟨hqr.1, fun κ hκ => by
        simp [hqr.2 κ hκ]⟩
      rw [twist_of_under hqr, twist_of_under h₁, twist_of_under hpr, twist_of_under h₂]
      ext κ <;> simp [add_right_comm]
    · rw [twist_of_not_under hqr]
      by_cases hpr : Under p r
      · have h : ¬Under (bump p q hpq.1) (bump p r hpr.1) := fun h =>
          hqr ⟨h.1, fun κ hκ => by simpa using h.2 κ hκ⟩
        rw [twist_of_under hpr, twist_of_not_under h]
      · have h : ¬Under (bump p q hpq.1) r := fun h => hpr ⟨h.1.trans hpq.1, fun κ hκ => by
          rw [h.2 κ (hpq.1.trans hκ), bump_addr_of_ne p q hpq.1 hκ.ne', hpq.2 κ hκ]⟩
        rw [twist_of_not_under hpr, twist_of_not_under h]
  · rw [twist_of_not_under hpq]
    have hmax {κ : T} (hκ : max q.level p.level < κ) : q.level < κ ∧ p.level < κ := by
      simpa using hκ
    by_cases hpr : Under p r <;> by_cases hqr : Under q r
    · refine absurd (fun κ hκ => ?_) (not_agree_of_not_under hqp hpq)
      rw [← hqr.2 κ (hmax hκ).1, hpr.2 κ (hmax hκ).2]
    · have h : ¬Under q (bump p r hpr.1) := fun h => by
        refine not_agree_of_not_under hqp hpq fun κ hκ => ?_
        rw [← h.2 κ (hmax hκ).1, bump_addr_of_ne p r hpr.1 (hmax hκ).2.ne', hpr.2 κ (hmax hκ).2]
      rw [twist_of_not_under hqr, twist_of_under hpr, twist_of_not_under h]
    · have h : ¬Under p (bump q r hqr.1) := fun h => by
        refine not_agree_of_not_under hqp hpq fun κ hκ => ?_
        rw [← hqr.2 κ (hmax hκ).1, ← bump_addr_of_ne q r hqr.1 (hmax hκ).1.ne',
          h.2 κ (hmax hκ).2]
      rw [twist_of_not_under hpr, twist_of_under hqr, twist_of_not_under h]
    · rw [twist_of_not_under hqr, twist_of_not_under hpr, twist_of_not_under hqr]

/-! ### Moving the generators of zero address to the end -/

/-- The generator `(t, 0)` added at stage `t`. -/
private def tail (t : T) : Gen T := ⟨t, 0, fun _ h => absurd rfl h⟩

/-- The generators of nonzero address. -/
private abbrev Head (T : Type u) [LinearOrder T] := {x : Gen T // x.addr ≠ 0}

private theorem under_tail_tail {s t : T} (h : s < t) : Under (tail t) (tail s) :=
  ⟨h, fun _ _ => rfl⟩

private theorem tail_strictMono : StrictMono (tail (T := T)) := fun _ _ h => (under_tail_tail h).lt

/-- No generator of zero address lies under a generator of nonzero address. -/
private theorem not_under_tail (h : Head T) (t : T) : ¬Under h.val (tail t) := fun hu =>
  h.property (Finsupp.ext fun κ => by
    rcases lt_or_ge h.val.level κ with hκ | hκ
    · exact (hu.2 κ hκ).symm
    · exact h.val.addr_eq_zero_of_le hκ)

private theorem twist_eq_or_addr_ne_zero (p q : Gen T) :
    twist p q = q ∨ (twist p q).addr ≠ 0 := by
  by_cases h : Under p q
  · refine Or.inr ?_
    rw [twist_of_under h, bump_addr]
    exact fun h0 => by simpa using DFunLike.congr_fun h0 p.level
  · exact Or.inl (twist_of_not_under h)

open Classical in
/-- Generators are indexed by `Head T ⊕ₗ T`, the generators of zero address coming last. -/
private noncomputable def equiv : Head T ⊕ₗ T ≃ Gen T where
  toFun i := Sum.elim Subtype.val tail (ofLex i)
  invFun x := if h : x.addr ≠ 0 then toLex (Sum.inl ⟨x, h⟩) else toLex (Sum.inr x.level)
  left_inv i := by
    obtain ⟨i | t, rfl⟩ := toLex.surjective i
    · simp [i.property]
    · simp [tail]
  right_inv x := by
    by_cases h : x.addr ≠ 0
    · simp [h]
    · simp only [h, dite_false, ofLex_toLex, Sum.elim_inr]
      exact Gen.ext rfl (not_not.1 h).symm

@[simp] private theorem equiv_inl (h : Head T) : equiv (toLex (Sum.inl h)) = h.val := rfl

@[simp] private theorem equiv_inr (t : T) : equiv (toLex (Sum.inr t)) = tail t := rfl

private theorem equiv_symm_of_addr_ne_zero {x : Gen T} (h : x.addr ≠ 0) :
    equiv.symm x = toLex (Sum.inl ⟨x, h⟩) :=
  equiv.symm_apply_eq.2 rfl

/-- The only pairs whose order `equiv` reverses are a generator of nonzero address followed by
one of zero address. -/
private theorem exists_eq_of_equiv_lt {i j : Head T ⊕ₗ T} (hij : i < j)
    (hji : equiv j < equiv i) : ∃ (h : Head T) (t : T), i = toLex (Sum.inl h) ∧
      j = toLex (Sum.inr t) := by
  obtain ⟨i | s, rfl⟩ := toLex.surjective i <;> obtain ⟨j | t, rfl⟩ := toLex.surjective j
  · exact absurd (Sum.Lex.inl_lt_inl_iff.1 hij) (Subtype.coe_lt_coe.1 hji).asymm
  · exact ⟨i, t, rfl, rfl⟩
  · exact absurd hij Sum.Lex.not_inr_lt_inl
  · simp only [equiv_inr] at hji
    exact absurd (tail_strictMono.lt_iff_lt.1 hji) (Sum.Lex.inr_lt_inr_iff.1 hij).asymm

/-- The twisting stays below `i` in the order of `Head T ⊕ₗ T`, for pairs whose order is kept. -/
private theorem equiv_symm_twist_lt {i j : Head T ⊕ₗ T} (hji : j < i)
    (h : equiv j < equiv i) : equiv.symm (twist (equiv i) (equiv j)) < i := by
  obtain ⟨i | t, rfl⟩ := toLex.surjective i
  · obtain ⟨j | s, rfl⟩ := toLex.surjective j
    · have hne : (twist i.val j.val).addr ≠ 0 :=
        (twist_eq_or_addr_ne_zero i.val j.val).elim (fun h' => by rw [h']; exact j.property) id
      simp only [equiv_inl] at h ⊢
      rw [equiv_symm_of_addr_ne_zero hne]
      exact Sum.Lex.inl_lt_inl_iff.2 (Subtype.coe_lt_coe.1 (twist_lt h))
    · exact absurd hji Sum.Lex.not_inr_lt_inl
  · rcases twist_eq_or_addr_ne_zero (equiv (toLex (Sum.inr t))) (equiv j) with h' | h'
    · rwa [h', Equiv.symm_apply_apply]
    · rw [equiv_symm_of_addr_ne_zero h']
      exact Sum.Lex.inl_lt_inr _ _

/-- A generator `(t, 0)` twists every smaller generator into one of nonzero address. -/
private theorem exists_twist_tail_eq {t : T} {j : Head T ⊕ₗ T} (hj : j < toLex (Sum.inr t))
    (h : equiv j < tail t) : ∃ x : Head T, twist (tail t) (equiv j) = x.val := by
  obtain ⟨j | s, rfl⟩ := toLex.surjective j
  · simp only [equiv_inl] at h ⊢
    by_cases hu : Under (tail t) j.val
    · refine ⟨⟨twist (tail t) j.val, ?_⟩, rfl⟩
      exact (twist_eq_or_addr_ne_zero _ _).elim (fun h' => by rw [h']; exact j.property) id
    · exact ⟨j, twist_of_not_under hu⟩
  · have hst : s < t := Sum.Lex.inr_lt_inr_iff.1 hj
    refine ⟨⟨twist (tail t) (tail s), ?_⟩, rfl⟩
    rw [twist_of_under (under_tail_tail hst), bump_addr]
    exact fun h0 => by simpa [tail] using DFunLike.congr_fun h0 t

private theorem mk_gen_le : #(Gen T) ≤ max ℵ₀ #T := by
  have hfin : #(T →₀ ℕ) ≤ max ℵ₀ #T := by
    rcases isEmpty_or_nonempty T with hT | hT
    · exact (le_one_iff_subsingleton.2 inferInstance).trans
        (one_le_aleph0.trans (le_max_left _ _))
    · rw [mk_finsupp_nat, max_comm]
  refine (mk_le_of_injective (f := fun x : Gen T => (x.level, x.addr)) fun x y h => ?_).trans ?_
  · simp only [Prod.mk.injEq] at h
    exact Gen.ext h.1 h.2
  · rw [mk_prod, lift_id, lift_id]
    exact (mul_le_max _ _).trans (max_le (max_le (le_max_right _ _) hfin) (le_max_left _ _))

end JategaonkarMonoid

open JategaonkarMonoid

/-- **Jategaonkar's monoid** (Lemma 3.3). For every well-ordered type `T`, there are a well-ordered
type `H` and a cancellative monoid `M`, of cardinality at most `max ℵ₀ #T`, with a twisted basis
`b : H ⊕ₗ T → M` such that every generator `b (inr t)` twists each smaller generator into one
indexed by `H`. Jategaonkar indexes the generators by the nonzero ordinals below some `θ`, the
final segment `T` being the ordinals in `[η, θ)`. -/
theorem exists_isTwistedBasis_sumLex (T : Type u) [LinearOrder T] [WellFoundedLT T] :
    ∃ (H : Type u) (_ : LinearOrder H) (_ : WellFoundedLT H) (M : Type u) (_ : Monoid M)
      (_ : IsCancelMul M) (b : H ⊕ₗ T → M), IsTwistedBasis b ∧
      (∀ (t : T) (j : H ⊕ₗ T), j < toLex (Sum.inr t) →
        ∃ h : H, b (toLex (Sum.inr t)) * b j = b (toLex (Sum.inl h)) * b (toLex (Sum.inr t))) ∧
      #M ≤ max ℵ₀ #T := by
  obtain ⟨M, _, hM, b, hb, hrel, hcard⟩ := exists_isTwistedBasis (ρ := twist (T := T))
    (fun _ _ => twist_lt) twist_strictMonoOn fun _ _ _ _ hqp => twist_twist hqp
  -- The generators of a pair in opposite orders commute.
  have hcomm ⦃i j : Head T ⊕ₗ T⦄ (hij : i < j) (hji : equiv j < equiv i) :
      Commute (b (equiv i)) (b (equiv j)) := by
    obtain ⟨i, t, rfl, rfl⟩ := exists_eq_of_equiv_lt hij hji
    simp only [equiv_inl, equiv_inr] at hji ⊢
    have := hrel hji
    rwa [twist_of_not_under (not_under_tail i t)] at this
  refine ⟨Head T, inferInstance, inferInstance, M, inferInstance, hM, b ∘ equiv,
    hb.comp_equiv equiv hcomm fun i j hji => ?_, fun t j hj => ?_,
    hcard.trans (max_le (le_max_left _ _) mk_gen_le)⟩
  · -- (B2) for the new order
    rcases lt_or_gt_of_ne (equiv.injective.ne hji.ne) with h | h
    · exact ⟨_, equiv_symm_twist_lt hji h, by rw [hrel h, Equiv.apply_symm_apply]⟩
    · exact ⟨j, hji, (hcomm hji h).eq.symm⟩
  · -- the generators indexed by `T` twist everything into `H`
    simp only [Function.comp_apply, equiv_inr]
    rcases lt_or_gt_of_ne (equiv.injective.ne hj.ne) with h | h
    · rw [equiv_inr] at h
      obtain ⟨x, hx⟩ := exists_twist_tail_eq hj h
      exact ⟨x, by rw [hrel h, hx, equiv_inl]⟩
    · obtain ⟨x, t', rfl, -⟩ := exists_eq_of_equiv_lt hj h
      have := (hcomm hj h).eq.symm
      exact ⟨x, by simpa using this⟩

end TauCeti
