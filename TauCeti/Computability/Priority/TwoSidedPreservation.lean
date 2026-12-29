/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Computability.Enumeration.Stage
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-sided preservation of agreeing computations

In the Lachlan–Yates minimal pair construction, a negative requirement watches two functionals
`Φ₀^{A₀}` and `Φ₁^{A₁}` computed from the two sets under construction. At its *expansionary* stages
both sides converge and agree below the current length of agreement. Each side may be injured
between expansionary stages, but never both at once: at an expansionary stage at most one side
receives a number below the current use bound, and until the next expansionary stage nothing below
that bound enters either side. So at least one side keeps its computation, and since both sides
agree again at the next expansionary stage, the agreed value survives. This file states that
argument for abstract stage approximations.

The data are, for each side `i`, an enumeration `A i : ℕ → Finset ℕ` (the numbers entering at stage
`s` are `TauCeti.Enumeration.fresh (A i) s`), stage values `val i s x : Option α` with uses
`use i s x`, a set `T` of stages, lengths of agreement `l s` and use bounds `U s`. The hypotheses,
collected in `TauCeti.TwoSidedPreservation.Preserves`, are:

* `pres` (the use principle): a stage value persists while nothing below its use enters;
* `agree`: at stages of `T`, all sides converge and agree below `l t`;
* `use_le`: those computations have use at most `U t`;
* `one_side`: at a stage `t` of `T` some side receives nothing below `U t`;
* `restrain`: at the stages strictly between `t` and the next stage of `T`, nothing below `U t`
  enters any side;
* `l_mono`: `l` does not decrease along `T`.

Miller's construction has two sides, for which `one_side` says that at most one side receives a
number below `U t`; the statements below allow any family of sides.

From one stage of `T` to the next, and so along any two stages `t ≤ t'` of `T`, the agreed value
below `l t` survives. If `T` is infinite and the stage values converge to `B`, then every stage `t`
of `T` with `x < l t` already carries `B x`. If moreover the lengths of agreement are unbounded
along `T`, then `B x` is the value at the first stage `t` of `T` with `x < l t`, and this search
computes `B` when `T`, `l` and the stage values are computable.

Neither `one_side` nor the unboundedness of the lengths of agreement can be dropped
(`TauCeti.TwoSidedPreservation.exists_ne_of_not_one_side`,
`TauCeti.TwoSidedPreservation.exists_preserves_not_unbounded`).

## Main definitions

* `TauCeti.TwoSidedPreservation.Preserves`: the hypotheses of two-sided preservation.

## Main results

* `TauCeti.TwoSidedPreservation.Preserves.val_eq_of_consecutive`: from one stage of `T` to the
  next, the agreed value survives.
* `TauCeti.TwoSidedPreservation.Preserves.val_eq_of_le`: the agreed value survives along `T`.
* `TauCeti.TwoSidedPreservation.Preserves.val_eq_some_of_eventually`: in the limit, every stage of
  `T` with `x < l t` carries the limit value at `x`.
* `TauCeti.TwoSidedPreservation.Preserves.val_find_eq`: the limit value is the value at the first
  stage of `T` whose length of agreement exceeds the argument.
* `TauCeti.TwoSidedPreservation.Preserves.computable_of_unbounded`: that search computes the limit.

## References

* A. W. Miller, *Lecture notes in computability theory*, University of Wisconsin, §32 (p. 72 and
  Figure 5, p. 73).
* A. H. Lachlan, *Lower bounds for pairs of recursively enumerable degrees*, Proc. London Math.
  Soc. (3) 16 (1966), 537–569.
* C. E. M. Yates, *A minimal pair of recursively enumerable degrees*, J. Symbolic Logic 31 (1966),
  159–168.
-/

public section

open Filter TauCeti.Enumeration

namespace TauCeti.TwoSidedPreservation

variable {ι α : Type*} {A : ι → ℕ → Finset ℕ} {val : ι → ℕ → ℕ → Option α}
  {use : ι → ℕ → ℕ → ℕ} {T : Set ℕ} {l U : ℕ → ℕ}

/-- The hypotheses of **two-sided preservation**, for enumerations `A i` of the sides `i : ι`,
stage values `val i s x` with uses `use i s x`, a set `T` of stages, lengths of agreement `l` and
use bounds `U`. -/
structure Preserves (A : ι → ℕ → Finset ℕ) (val : ι → ℕ → ℕ → Option α)
    (use : ι → ℕ → ℕ → ℕ) (T : Set ℕ) (l U : ℕ → ℕ) : Prop where
  /-- The use principle: a stage value persists from stage `s` to stage `t` when nothing below
  its use enters its side at the stages from `s` up to `t`. -/
  pres : ∀ {i : ι} {s t x : ℕ} {v : α}, val i s x = some v → s ≤ t →
    (∀ r, s ≤ r → r < t → ∀ z, z < use i s x → z ∉ fresh (A i) r) → val i t x = some v
  /-- At a stage of `T`, all sides converge and agree below the length of agreement. -/
  agree : ∀ t ∈ T, ∀ x, x < l t → ∃ v, ∀ i, val i t x = some v
  /-- At a stage of `T`, the agreeing computations have use at most `U t`. -/
  use_le : ∀ t ∈ T, ∀ x, x < l t → ∀ i, use i t x ≤ U t
  /-- At a stage `t` of `T`, some side receives no number below `U t`. -/
  one_side : ∀ t ∈ T, ∃ j, ∀ z, z < U t → z ∉ fresh (A j) t
  /-- At the stages strictly between a stage `t` of `T` and the next stage `t'` of `T`, no number
  below `U t` enters any side. -/
  restrain : ∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ r, t < r → r < t' → r ∉ T) →
    ∀ r, t < r → r < t' → ∀ i, ∀ z, z < U t → z ∉ fresh (A i) r
  /-- The lengths of agreement do not decrease along `T`. -/
  l_mono : MonotoneOn l T

namespace Preserves

/-- **One step of two-sided preservation.** From a stage `t` of `T` to the next stage `t'` of
`T`, the value agreed on at `t` below `l t` is the value of every side at `t'`. -/
theorem val_eq_of_consecutive (h : Preserves A val use T l U) {t t' : ℕ} (ht : t ∈ T)
    (ht' : t' ∈ T) (htt' : t < t') (hnext : ∀ r, t < r → r < t' → r ∉ T) {x : ℕ}
    (hx : x < l t) (i j : ι) : val i t' x = val j t x := by
  obtain ⟨v, hv⟩ := h.agree t ht x hx
  obtain ⟨k, hk⟩ := h.one_side t ht
  -- The side `k` that receives nothing below `U t` at stage `t` keeps its computation.
  have hk' : val k t' x = some v := h.pres (hv k) htt'.le fun r htr hrt' z hz => by
    have hzU : z < U t := hz.trans_le (h.use_le t ht x hx k)
    rcases htr.eq_or_lt with rfl | htr
    · exact hk z hzU
    · exact h.restrain t ht t' ht' htt' hnext r htr hrt' k z hzU
  obtain ⟨w, hw⟩ := h.agree t' ht' x (hx.trans_le (h.l_mono ht ht' htt'.le))
  rw [hw i, hv j, ← hw k, hk']

/-- **Two-sided preservation along `T`.** For stages `t ≤ t'` of `T`, the value agreed on at `t`
below `l t` is the value of every side at `t'`. -/
theorem val_eq_of_le (h : Preserves A val use T l U) {t t' : ℕ} (ht : t ∈ T) (ht' : t' ∈ T)
    (htt' : t ≤ t') {x : ℕ} (hx : x < l t) (i j : ι) : val i t' x = val j t x := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, t' - t = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing t with
  | _ d ih =>
    rcases htt'.eq_or_lt with rfl | hlt
    · obtain ⟨v, hv⟩ := h.agree t ht x hx
      rw [hv i, hv j]
    -- Step from `t` to the next stage `n` of `T`, which lies at or below `t'`.
    have hex : ∃ r, r ∈ T ∧ t < r := ⟨t', ht', hlt⟩
    obtain ⟨hnT, htn⟩ := Nat.find_spec hex
    have hnt' : Nat.find hex ≤ t' := Nat.find_min' hex ⟨ht', hlt⟩
    have hnext : ∀ r, t < r → r < Nat.find hex → r ∉ T := fun r htr hrn hrT =>
      Nat.find_min hex hrn ⟨hrT, htr⟩
    rw [ih _ (by omega) hnT hnt' (hx.trans_le (h.l_mono ht hnT htn.le)) rfl,
      h.val_eq_of_consecutive ht hnT htn hnext hx j j]

/-- **The limit along `T`.** If `T` is infinite and the values of some side at `x` are eventually
`b`, then every side carries `b` at every stage `t` of `T` with `x < l t`. -/
theorem val_eq_some_of_eventually (h : Preserves A val use T l U) (hT : T.Infinite) {i₀ : ι}
    {x : ℕ} {b : α} (hb : ∀ᶠ s in atTop, val i₀ s x = some b) {t : ℕ} (ht : t ∈ T)
    (hx : x < l t) (i : ι) : val i t x = some b := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨m, hmT, hm⟩ := hT.exists_gt (max N t)
  rw [← h.val_eq_of_le ht hmT (by omega) hx i₀ i, hN m (by omega)]

/-- **The search for the limit.** If the lengths of agreement are unbounded along `T` and the
values of some side converge to `B`, then `B x` is the value of every side at the first stage of
`T` whose length of agreement exceeds `x`. -/
theorem val_find_eq [DecidablePred (· ∈ T)] (h : Preserves A val use T l U)
    (hl : ∀ x, ∃ t ∈ T, x < l t) {i₀ : ι} {B : ℕ → α}
    (hB : ∀ x, ∀ᶠ s in atTop, val i₀ s x = some (B x)) (i : ι) (x : ℕ) :
    val i (Nat.find (hl x)) x = some (B x) :=
  have ⟨hT, hx⟩ := Nat.find_spec (hl x)
  h.val_eq_some_of_eventually
    ((Set.infinite_of_not_bddAbove <| not_bddAbove_iff.2 fun y => by simpa using hl y).of_image l)
    (hB x) hT hx i

/-- **The limit is computable.** If the lengths of agreement are unbounded along `T`, the values
of some side converge to `B`, and `T`, `l` and the stage values of that side are computable, then
`B` is computable. -/
theorem computable_of_unbounded [Primcodable α] (h : Preserves A val use T l U)
    (hl : ∀ x, ∃ t ∈ T, x < l t) {i₀ : ι} {B : ℕ → α}
    (hB : ∀ x, ∀ᶠ s in atTop, val i₀ s x = some (B x)) (hTc : ComputablePred (· ∈ T))
    (hlc : Computable l) (hv : Computable₂ (val i₀)) : Computable B := by
  obtain ⟨_, hTc⟩ := hTc
  have hT : T.Infinite :=
    (Set.infinite_of_not_bddAbove <| not_bddAbove_iff.2 fun y => by simpa using hl y).of_image l
  -- Search for the first stage of `T` whose length of agreement exceeds the argument.
  let f : ℕ → ℕ → Option α := fun x t =>
    cond (decide (t ∈ T) && decide (x < l t)) (val i₀ t x) none
  have hf : Computable₂ f :=
    Computable.cond (Primrec.and.to_comp.comp (hTc.comp Computable.snd)
        (Primrec.nat_lt.decide.to_comp.comp Computable.fst (hlc.comp Computable.snd)))
      (hv.comp Computable.snd Computable.fst) (Computable.const none)
  -- Every value found by the search is the limit value.
  have hfB : ∀ x t a, a ∈ f x t → a = B x := fun x t a ha => by
    by_cases hc : t ∈ T ∧ x < l t
    · simp only [f, hc, decide_true, Bool.and_self, Bool.cond_true, Option.mem_def] at ha
      exact Option.some_injective _ (ha.symm.trans (h.val_eq_some_of_eventually hT (hB x) hc.1
        hc.2 i₀))
    · simp_all [f]
  refine (Partrec.rfindOpt hf).of_eq fun x => Part.eq_some_iff.2 ?_
  obtain ⟨t, ht, hx⟩ := hl x
  have hdom : (Nat.rfindOpt (f x)).Dom := Nat.rfindOpt_dom.2 ⟨t, B x, by
    simpa [f, ht, hx] using h.val_eq_some_of_eventually hT (hB x) ht hx i₀⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [← hfB x n _ hn]
  exact Part.get_mem hdom

end Preserves

/-! ### The hypotheses that cannot be dropped -/

/-- **`one_side` cannot be dropped.** With two sides, `T = {0, 2}`, `l = U = 1`, and `0` entering
both sides at stage `0`, all hypotheses of `TauCeti.TwoSidedPreservation.Preserves` but `one_side`
hold, and the value agreed on at stage `0` differs from the one at the next stage `2` of `T`. -/
theorem exists_ne_of_not_one_side : ∃ (A : Fin 2 → ℕ → Finset ℕ) (val : Fin 2 → ℕ → ℕ → Option ℕ)
    (use : Fin 2 → ℕ → ℕ → ℕ) (T : Set ℕ) (l U : ℕ → ℕ),
    (∀ {i : Fin 2} {s t x : ℕ} {v : ℕ}, val i s x = some v → s ≤ t →
      (∀ r, s ≤ r → r < t → ∀ z, z < use i s x → z ∉ fresh (A i) r) → val i t x = some v) ∧
    (∀ t ∈ T, ∀ x, x < l t → ∃ v, ∀ i, val i t x = some v) ∧
    (∀ t ∈ T, ∀ x, x < l t → ∀ i, use i t x ≤ U t) ∧
    (∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ r, t < r → r < t' → r ∉ T) →
      ∀ r, t < r → r < t' → ∀ i, ∀ z, z < U t → z ∉ fresh (A i) r) ∧
    MonotoneOn l T ∧
    ¬ (∀ t ∈ T, ∃ j, ∀ z, z < U t → z ∉ fresh (A j) t) ∧
    0 ∈ T ∧ 2 ∈ T ∧ (∀ r, 0 < r → r < 2 → r ∉ T) ∧ 0 < l 0 ∧ val 0 2 0 ≠ val 0 0 0 := by
  refine ⟨fun _ s => if s = 0 then ∅ else {0}, fun _ s _ => some (if s = 0 then 0 else 1),
    fun _ _ _ => 1, {0, 2}, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s t x v hv hst hfresh
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact hv
      · exact absurd (by simp) (hfresh 0 le_rfl ht 0 one_pos)
    · simp_all [hs.ne', (hs.trans_le hst).ne']
  · intro t _ x _
    exact ⟨_, fun _ => rfl⟩
  · intro t _ x _ _
    exact le_rfl
  · intro t _ t' _ _ _ r htr _ _ z _
    simp [show r ≠ 0 by omega]
  · intro _ _ _ _ _
    exact le_rfl
  · intro h
    obtain ⟨_, hj⟩ := h 0 (by simp)
    exact hj 0 one_pos (by simp)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by simp, by simp, fun r hr0 hr2 => by omega, one_pos, by simp⟩

/-- **Unboundedness cannot be dropped from the search.** With both sides empty at every stage,
every value `0` with use `0`, `T = ℕ` and constant length `l = 1`, all hypotheses of
`TauCeti.TwoSidedPreservation.Preserves` hold and the stage values converge, but no stage of `T`
has length of agreement exceeding `1`, so the search at `1` never ends. -/
theorem exists_preserves_not_unbounded : ∃ (A : Fin 2 → ℕ → Finset ℕ)
    (val : Fin 2 → ℕ → ℕ → Option ℕ) (use : Fin 2 → ℕ → ℕ → ℕ) (l U : ℕ → ℕ),
    Preserves A val use Set.univ l U ∧ (∀ i x, ∀ᶠ s in atTop, val i s x = some 0) ∧
    ¬ ∃ t ∈ Set.univ, 1 < l t := by
  refine ⟨fun _ _ => ∅, fun _ _ _ => some 0, fun _ _ _ => 0, fun _ => 1, fun _ => 0,
    ⟨fun hv _ _ => hv, fun _ _ _ _ => ⟨0, fun _ => rfl⟩, fun _ _ _ _ _ => le_rfl,
      fun _ _ => ⟨0, fun _ hz => absurd hz (Nat.not_lt_zero _)⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ hz => absurd hz (Nat.not_lt_zero _), fun _ _ _ _ _ => le_rfl⟩,
    fun _ _ => Eventually.of_forall fun _ => rfl, by simp⟩

end TauCeti.TwoSidedPreservation
