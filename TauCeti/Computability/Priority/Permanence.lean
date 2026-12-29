/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Computability.Enumeration.Stage
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite

/-!
# True stages and permanent commitments

Let `A : ℕ → Finset ℕ` be a monotone enumeration in finite stages: `A s` is the set at the start of
stage `s`, and the numbers that enter at stage `s` are the fresh entries
`TauCeti.Enumeration.fresh A s = A (s + 1) \ A s`. A stage `s` is **true**, with witness `a`, when
`a` enters at `s` and no number `≤ a` enters after `s` (`TauCeti.TrueStages.IsTrueStage`); these
are Dekker's nondeficiency stages. An infinite enumerated set has true stages beyond every stage,
and their witnesses strictly increase; conversely, true stages beyond every stage force the
enumerated set to be infinite.

In an infinite-injury construction a requirement protects a computation by a **commitment** made
at the end of stage `t` with use `u`: it protects the stage `A (t + 1)` below `u`. The commitment
**survives** at stage `s` while `A s` agrees with `A (t + 1)` below `u`, and is **permanent** if it
survives at every later stage, that is, if `A (t + 1)` already agrees with the enumerated set below
`u`. After the enumeration of a true stage every surviving earlier commitment is permanent, and so
is a commitment made at the true stage with use at most one more than its witness. A family of
commitments obeys the **hat convention** when every commitment made at a stage has use at most
`a + 1` for each `a` entering at that stage. Then at a true stage every current commitment of the
family is permanent (the *simultaneous window*), so the whole restraint at such a stage is bounded
by any bound on the uses of the permanent commitments. Consequently a number that enters `A` as
soon as no current commitment protects it is eventually enumerated once it lies above that bound
(the *column lemma*).

Every stage of the enumeration `Finset.range` is true, with witness the stage itself, and there a
commitment is permanent exactly when its use is at most one more than its stage: the bound of the
hat convention cannot be relaxed.

Finally, permanent commitments recording agreements of a function `Φ` with approximations `C s`
below unbounded lengths force `Φ` to be the limit of the approximations, provided finitely many
commitments are made at each stage; without that proviso the conclusion fails.

These are the permanence arguments of the Sacks jump theorem, in which the true stages of an
enumeration of `∅′` let the construction decide the jump of the set it builds. The persistence of
commitments, and of agreements with a `Δ⁰₂` approximation, follows Miller's proof of the Sacks
splitting theorem.

## Main definitions

* `TauCeti.TrueStages.IsTrueStage`: a true stage of an enumeration, with its witness.
* `TauCeti.TrueStages.Survives`, `TauCeti.TrueStages.Permanent`: survival and permanence of a
  commitment.
* `TauCeti.TrueStages.Commitment`, `TauCeti.TrueStages.Current`,
  `TauCeti.TrueStages.HatConvention`: commitments, the commitments of a family current at a stage,
  and the hat convention.

## Main results

* `TauCeti.TrueStages.exists_isTrueStage_ge`,
  `TauCeti.TrueStages.stageLimit_infinite_iff_forall_exists_isTrueStage_ge`: an enumeration has
  true stages
  beyond every stage exactly when it enumerates an infinite set.
* `TauCeti.TrueStages.IsTrueStage.lt_of_lt`: the witnesses of true stages strictly increase.
* `TauCeti.TrueStages.permanent_iff_limit_agrees`: a commitment is permanent exactly when its
  protected segment is the final one.
* `TauCeti.TrueStages.IsTrueStage.permanent_of_survives`,
  `TauCeti.TrueStages.IsTrueStage.permanent_of_le`: after a true stage, surviving commitments and
  new commitments under the hat convention are permanent.
* `TauCeti.TrueStages.IsTrueStage.permanent_of_mem_current`: the simultaneous window.
* `TauCeti.TrueStages.mem_stageLimit_of_le`: the column lemma.
* `TauCeti.TrueStages.permanent_of_correct`: a commitment whose segment is correct on the
  positions that can still injure it is permanent.
* `TauCeti.TrueStages.eq_of_unbounded_agreements`: unbounded permanent agreements determine the
  limit.
* `TauCeti.TrueStages.permanent_range_iff`, `TauCeti.TrueStages.exists_unbounded_agreements_ne`:
  the two hypotheses that cannot be dropped.

## References

* J. C. E. Dekker, *A theorem on hypersimple sets*, Proc. Amer. Math. Soc. 5 (1954), 791–796
  (nondeficiency stages).
* A. W. Miller, *Lecture notes in computability theory*, University of Wisconsin, Proposition 17.1
  (pp. 37–38; true stages) and Theorem 31.1 (pp. 62–66; Sacks splitting, persistence of
  commitments); <https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf>.
-/

public section

namespace TauCeti.TrueStages

open Enumeration

variable {A : ℕ → Finset ℕ} {s s' t u a a' : ℕ}

/-! ### True stages -/

/-- A stage `s` of the enumeration `A` is **true**, with witness `a`, when `a` enters at stage `s`
and every enumerated number at most `a` has entered by the end of stage `s`. -/
def IsTrueStage (A : ℕ → Finset ℕ) (s a : ℕ) : Prop :=
  a ∈ fresh A s ∧ ∀ b ∈ stageLimit A, b ≤ a → b ∈ A (s + 1)

theorem isTrueStage_iff :
    IsTrueStage A s a ↔ a ∈ fresh A s ∧ ∀ b ∈ stageLimit A, b ≤ a → b ∈ A (s + 1) :=
  Iff.rfl

/-- Under monotone stages, `s` is a true stage with witness `a` exactly when `a` enters at `s` and
no number at most `a` enters at a later stage. -/
theorem isTrueStage_iff_forall_notMem_fresh (hA : Monotone A) :
    IsTrueStage A s a ↔ a ∈ fresh A s ∧ ∀ t, s < t → ∀ b ≤ a, b ∉ fresh A t := by
  refine and_congr_right fun _ => ⟨fun h t hst b hba hb => ?_, fun h b hb hba => ?_⟩
  · exact (mem_fresh.1 hb).2 (hA (Nat.succ_le_of_lt hst) (h b (mem_stageLimit_of_mem_fresh hb) hba))
  · exact (mem_iff_mem_stageLimit_of_forall_notMem_fresh (fun _ hr => hA hr.le)
      (fun t ht => h t ht b hba)).2 hb

namespace IsTrueStage

/-- The witness of a true stage enters at that stage. -/
theorem mem_fresh (h : IsTrueStage A s a) : a ∈ fresh A s :=
  h.1

/-- The witness of a true stage is enumerated. -/
theorem mem_stageLimit (h : IsTrueStage A s a) : a ∈ stageLimit A :=
  mem_stageLimit_of_mem_fresh h.1

/-- At a true stage, every enumerated number at most the witness has already entered. -/
theorem mem_of_le (h : IsTrueStage A s a) {b : ℕ} (hb : b ∈ stageLimit A) (hba : b ≤ a) :
    b ∈ A (s + 1) :=
  h.2 b hb hba

/-- **The witnesses of true stages strictly increase.** -/
theorem lt_of_lt (hA : Monotone A) (h : IsTrueStage A s a) (h' : IsTrueStage A s' a')
    (hs : s < s') : a < a' := by
  by_contra! hle
  exact (Enumeration.mem_fresh.1 h'.1).2
    (hA (Nat.succ_le_of_lt hs) (h.mem_of_le h'.mem_stageLimit hle))

end IsTrueStage

/-- **An infinite enumerated set has true stages beyond every stage.** The witness is the least
enumerated number not yet in the stage `A t`. -/
theorem exists_isTrueStage_ge (hA : Monotone A) (hinf : (stageLimit A).Infinite) (t : ℕ) :
    ∃ s, t ≤ s ∧ ∃ a, IsTrueStage A s a := by
  have hne : (stageLimit A \ ↑(A t)).Nonempty := (hinf.sdiff (A t).finite_toSet).nonempty
  have hx := Nat.sInf_mem hne
  obtain ⟨s, hs⟩ := exists_mem_fresh_of_mem_stageLimit hx.1 fun h0 => hx.2 (hA (Nat.zero_le t) h0)
  have hts : t ≤ s := by
    by_contra! h
    exact hx.2 (hA (Nat.succ_le_of_lt h) (mem_fresh.1 hs).1)
  refine ⟨s, hts, _, hs, fun b hb hbx => ?_⟩
  by_cases hbt : b ∈ A t
  · exact hA (hts.trans (Nat.le_succ s)) hbt
  · rw [le_antisymm hbx (Nat.sInf_le ⟨hb, hbt⟩)]
    exact (mem_fresh.1 hs).1

/-- An enumeration has true stages beyond every stage exactly when it enumerates an infinite
set. -/
theorem stageLimit_infinite_iff_forall_exists_isTrueStage_ge (hA : Monotone A) :
    (stageLimit A).Infinite ↔ ∀ t, ∃ s, t ≤ s ∧ ∃ a, IsTrueStage A s a := by
  refine ⟨exists_isTrueStage_ge hA, fun h hfin => ?_⟩
  -- a finite enumerated set lies in one stage, after which no witness can enter
  obtain ⟨s₀, hs₀⟩ := (stageLimit_finite_iff hA.directed_le).1 hfin
  obtain ⟨s, hs, a, ha⟩ := h s₀
  exact (mem_fresh.1 ha.1).2 (hA hs (Finset.mem_coe.1 (hs₀ ▸ ha.mem_stageLimit)))

/-- An infinite enumerated set has infinitely many true stages. -/
theorem infinite_setOf_isTrueStage (hA : Monotone A) (hinf : (stageLimit A).Infinite) :
    {s | ∃ a, IsTrueStage A s a}.Infinite :=
  Set.infinite_of_forall_exists_gt fun t =>
    let ⟨s, hs, h⟩ := exists_isTrueStage_ge hA hinf (t + 1)
    ⟨s, h, hs⟩

/-! ### Commitments, survival and permanence -/

/-- A commitment made at the end of stage `t` with use `u` **survives** at stage `s` when `A s`
agrees with `A (t + 1)` below `u`. -/
def Survives (A : ℕ → Finset ℕ) (t u s : ℕ) : Prop :=
  ∀ b < u, (b ∈ A s ↔ b ∈ A (t + 1))

/-- A commitment made at the end of stage `t` with use `u` is **permanent** when it survives at
every later stage. -/
def Permanent (A : ℕ → Finset ℕ) (t u : ℕ) : Prop :=
  ∀ s, t + 1 ≤ s → Survives A t u s

theorem survives_iff : Survives A t u s ↔ ∀ b < u, (b ∈ A s ↔ b ∈ A (t + 1)) :=
  Iff.rfl

theorem permanent_iff : Permanent A t u ↔ ∀ s, t + 1 ≤ s → Survives A t u s :=
  Iff.rfl

/-- A commitment survives at the stage it protects. -/
@[simp]
theorem survives_self (A : ℕ → Finset ℕ) (t u : ℕ) : Survives A t u (t + 1) :=
  fun _ _ => Iff.rfl

/-- A commitment with a smaller use survives whenever the original one does. -/
theorem Survives.mono {u' : ℕ} (h : Survives A t u s) (hu : u' ≤ u) : Survives A t u' s :=
  fun b hb => h b (hb.trans_le hu)

/-- A commitment with a smaller use is permanent whenever the original one is. -/
theorem Permanent.mono {u' : ℕ} (h : Permanent A t u) (hu : u' ≤ u) : Permanent A t u' :=
  fun s hs => (h s hs).mono hu

/-- **A commitment is permanent exactly when its protected segment is the final one:** below its
use, the stage it protects agrees with the enumerated set. -/
theorem permanent_iff_limit_agrees (hA : Monotone A) :
    Permanent A t u ↔ ∀ b < u, (b ∈ stageLimit A ↔ b ∈ A (t + 1)) := by
  refine ⟨fun h b hb => ⟨fun hl => ?_, fun h' => subset_stageLimit A _ h'⟩,
    fun h s hs b hb => ⟨fun h' => (h b hb).1 (subset_stageLimit A s h'), fun h' => hA hs h'⟩⟩
  obtain ⟨r, hr⟩ := mem_stageLimit.1 hl
  exact (h (max r (t + 1)) (le_max_right _ _) b hb).1 (hA (le_max_left _ _) hr)

namespace IsTrueStage

/-- A commitment that survives the enumeration of a true stage, with use at most one more than
the witness, is permanent. -/
theorem permanent_of_survives_of_le (hA : Monotone A) (h : IsTrueStage A s a)
    (hsurv : Survives A t u (s + 1)) (hu : u ≤ a + 1) : Permanent A t u :=
  (permanent_iff_limit_agrees hA).2 fun b hb =>
    ⟨fun hl => (hsurv b hb).1 (h.mem_of_le hl (by omega)), fun h' => subset_stageLimit A _ h'⟩

/-- A commitment made before a true stage that survives its enumeration has use at most the
witness. -/
theorem use_le_of_survives (hA : Monotone A) (h : IsTrueStage A s a) (ht : t < s)
    (hsurv : Survives A t u (s + 1)) : u ≤ a := by
  by_contra! hlt
  exact (Enumeration.mem_fresh.1 h.1).2
    (hA (Nat.succ_le_of_lt ht) ((hsurv a hlt).1 (Enumeration.mem_fresh.1 h.1).1))

/-- **After the enumeration of a true stage, every surviving earlier commitment is permanent.** -/
theorem permanent_of_survives (hA : Monotone A) (h : IsTrueStage A s a) (ht : t < s)
    (hsurv : Survives A t u (s + 1)) : Permanent A t u :=
  h.permanent_of_survives_of_le hA hsurv
    (Nat.le_succ_of_le (h.use_le_of_survives hA ht hsurv))

/-- **A commitment made at a true stage under the hat convention is permanent**: its use is at most
one more than the witness. -/
theorem permanent_of_le (hA : Monotone A) (h : IsTrueStage A s a) (hu : u ≤ a + 1) :
    Permanent A s u :=
  h.permanent_of_survives_of_le hA (survives_self A s u) hu

end IsTrueStage

/-- **A correct commitment is permanent.** Suppose that, while the commitment survives, the numbers
below its use that enter all lie in `H`, the positions that do not respect it. If its protected
segment is already correct on `H`, the commitment is permanent. -/
theorem permanent_of_correct (hA : Monotone A) {H : Set ℕ}
    (hresp : ∀ s, t + 1 ≤ s → Survives A t u s → ∀ b < u, b ∈ fresh A s → b ∈ H)
    (hcorr : ∀ b ∈ stageLimit A, b ∈ H → b < u → b ∈ A (t + 1)) : Permanent A t u := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact survives_self A t u
  | succ s hs ih =>
    refine fun b hb => ⟨fun h' => ?_, fun h' => hA (hs.trans (Nat.le_succ s)) h'⟩
    by_cases hbs : b ∈ A s
    · exact (ih b hb).1 hbs
    · exact hcorr b (subset_stageLimit A _ h') (hresp s hs ih b hb (mem_fresh.2 ⟨h', hbs⟩)) hb

/-! ### Families of commitments -/

/-- A **commitment**, made at the end of stage `stage`: it protects the stage `A (stage + 1)` below
`use`. -/
@[ext]
structure Commitment where
  /-- The stage at whose end the commitment is made. -/
  stage : ℕ
  /-- The use of the commitment: it protects the numbers below it. -/
  use : ℕ

variable {K : Set Commitment} {c : Commitment} {U : ℕ}

/-- The commitments of the family `K` **current** at the end of stage `s`: those made by then that
still survive at stage `s + 1`. -/
def Current (A : ℕ → Finset ℕ) (K : Set Commitment) (s : ℕ) : Set Commitment :=
  {c | c ∈ K ∧ c.stage ≤ s ∧ Survives A c.stage c.use (s + 1)}

@[simp]
theorem mem_current :
    c ∈ Current A K s ↔ c ∈ K ∧ c.stage ≤ s ∧ Survives A c.stage c.use (s + 1) :=
  Iff.rfl

/-- The current commitments of a subfamily are current commitments of the family. -/
theorem current_mono {K' : Set Commitment} (h : K' ⊆ K) : Current A K' s ⊆ Current A K s :=
  fun _ hc => ⟨h hc.1, hc.2⟩

/-- The family `K` obeys the **hat convention** when every commitment made at a stage has use at
most `a + 1` for each number `a` entering at that stage. -/
def HatConvention (A : ℕ → Finset ℕ) (K : Set Commitment) : Prop :=
  ∀ c ∈ K, ∀ a ∈ fresh A c.stage, c.use ≤ a + 1

theorem hatConvention_iff : HatConvention A K ↔ ∀ c ∈ K, ∀ a ∈ fresh A c.stage, c.use ≤ a + 1 :=
  Iff.rfl

/-- A subfamily of a family obeying the hat convention obeys it. -/
theorem HatConvention.mono {K' : Set Commitment} (hK : HatConvention A K) (h : K' ⊆ K) :
    HatConvention A K' :=
  fun c hc => hK c (h hc)

namespace IsTrueStage

/-- **Simultaneous window.** At a true stage, every current commitment of a family obeying the hat
convention is permanent. -/
theorem permanent_of_mem_current (hA : Monotone A) (hK : HatConvention A K)
    (h : IsTrueStage A s a) (hc : c ∈ Current A K s) : Permanent A c.stage c.use := by
  obtain ⟨hcK, hcs, hsurv⟩ := hc
  rcases hcs.lt_or_eq with hlt | rfl
  · exact h.permanent_of_survives hA hlt hsurv
  · exact h.permanent_of_survives_of_le hA hsurv (hK c hcK a h.1)

/-- At a true stage, the use of every current commitment of a family obeying the hat convention is
bounded by any bound on the uses of the permanent commitments of the family. -/
theorem use_le_of_mem_current (hA : Monotone A) (hK : HatConvention A K)
    (hU : ∀ c ∈ K, Permanent A c.stage c.use → c.use ≤ U) (h : IsTrueStage A s a)
    (hc : c ∈ Current A K s) : c.use ≤ U :=
  hU c hc.1 (h.permanent_of_mem_current hA hK hc)

end IsTrueStage

/-- Beyond every stage there is a stage at which every current commitment of a family obeying the
hat convention is permanent: a true stage if the enumerated set is infinite, and any stage after
the enumeration has stopped otherwise. -/
theorem exists_ge_forall_mem_current_permanent (hA : Monotone A) (hK : HatConvention A K)
    (t : ℕ) : ∃ s, t ≤ s ∧ ∀ c ∈ Current A K s, Permanent A c.stage c.use := by
  by_cases hinf : (stageLimit A).Infinite
  · obtain ⟨s, hts, a, h⟩ := exists_isTrueStage_ge hA hinf t
    exact ⟨s, hts, fun c hc => h.permanent_of_mem_current hA hK hc⟩
  · -- the finite enumerated set lies in one stage, after which surviving means permanent
    have hfin := Set.not_infinite.1 hinf
    obtain ⟨s₀, hs₀⟩ := (stageLimit_finite_iff hA.directed_le).1 hfin
    refine ⟨max t s₀, le_max_left _ _, fun c hc => (permanent_iff_limit_agrees hA).2 fun b hb =>
      ⟨fun hl => (hc.2.2 b hb).1
        (hA ((le_max_right t s₀).trans (Nat.le_succ _)) (Finset.mem_coe.1 (hs₀ ▸ hl))),
        fun h' => subset_stageLimit A _ h'⟩⟩

/-- **The column lemma.** Let `B` be enumerated monotonically, and suppose that each number of
`B s` enters `A` as soon as no commitment of a family obeying the hat convention that is current at
the end of stage `s` has use above it. Then every number of the limit of `B` at or above a bound on
the uses of the permanent commitments of the family is enumerated into `A`. -/
theorem mem_stageLimit_of_le (hA : Monotone A) (hK : HatConvention A K)
    (hU : ∀ c ∈ K, Permanent A c.stage c.use → c.use ≤ U) {B : ℕ → Finset ℕ} (hB : Monotone B)
    (hcode : ∀ s z, z ∈ B s → (∀ c ∈ Current A K s, c.use ≤ z) → z ∈ stageLimit A) {z : ℕ}
    (hz : z ∈ stageLimit B) (hzU : U ≤ z) : z ∈ stageLimit A := by
  obtain ⟨s₀, hs₀⟩ := mem_stageLimit.1 hz
  obtain ⟨s, hs, hperm⟩ := exists_ge_forall_mem_current_permanent hA hK s₀
  exact hcode s z (hB hs hs₀) fun c hc => (hU c hc.1 (hperm c hc)).trans hzU

/-! ### Unbounded permanent agreements -/

/-- **Unbounded permanent agreements determine the limit.** Let commitments `i`, made at stages
`stage i`, record agreements `Φ y = C (stage i) y` below lengths `len i`, as permanent commitments
do. If finitely many commitments are made at each stage and their lengths are unbounded, then `Φ`
is the pointwise limit of the approximations `C s`. -/
theorem eq_of_unbounded_agreements {ι α : Type*} {stage len : ι → ℕ}
    (hfin : ∀ t, {i | stage i = t}.Finite) {C : ℕ → ℕ → α} {Clim : ℕ → α}
    (hC : ∀ y, ∀ᶠ s in Filter.atTop, C s y = Clim y) {Φ : ℕ → α}
    (hΦ : ∀ i, ∀ y < len i, Φ y = C (stage i) y) (hunb : ∀ n, ∃ i, n < len i) : Φ = Clim := by
  funext y
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 (hC y)
  -- infinitely many commitments have length above `y`, and only finitely many of them are made
  -- before stage `S`
  have hQ : {i | y < len i}.Infinite := fun hQf => by
    obtain ⟨M, hM⟩ := (hQf.image len).bddAbove
    obtain ⟨i, hi⟩ := hunb (max M y)
    exact (hM ⟨i, lt_of_le_of_lt (le_max_right M y) hi, rfl⟩).not_gt
      (lt_of_le_of_lt (le_max_left M y) hi)
  have hlow : {i | stage i < S}.Finite := (Set.finite_Iio S).preimage' fun t _ => hfin t
  obtain ⟨i, hyi, hiS⟩ := (hQ.sdiff hlow).nonempty
  rw [hΦ i y hyi, hS _ (not_lt.1 hiS)]

/-! ### Checks -/

/-- Every stage of the enumeration `Finset.range` is a true stage, witnessed by the stage
itself. -/
theorem isTrueStage_range (s : ℕ) : IsTrueStage Finset.range s s :=
  ⟨mem_fresh.2 ⟨Finset.self_mem_range_succ s, Finset.notMem_range_self⟩,
    fun _ _ hb => Finset.mem_range_succ_iff.2 hb⟩

/-- **The hat convention is sharp.** For the enumeration `Finset.range`, in which every stage is
true with witness the stage itself, a commitment made at stage `t` is permanent exactly when its
use is at most `t + 1`. So a commitment made at a true stage with a larger use, such as use `10`
at stage `3`, is not permanent. -/
theorem permanent_range_iff : Permanent Finset.range t u ↔ u ≤ t + 1 := by
  have hlim : ∀ b, b ∈ stageLimit Finset.range := fun b =>
    mem_stageLimit.2 ⟨b + 1, Finset.self_mem_range_succ b⟩
  simp only [permanent_iff_limit_agrees Finset.range_mono, hlim, true_iff, Finset.mem_range]
  exact ⟨fun h => by_contra fun hu => (h (t + 1) (by omega)).false, fun h b hb => by omega⟩

/-- **Finitely many commitments per stage are needed** in `eq_of_unbounded_agreements`: commitments
all made at stage `0`, against a first approximation that is wrong everywhere, have unbounded
agreement with the wrong values. -/
theorem exists_unbounded_agreements_ne :
    ∃ (stage len : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (Clim Φ : ℕ → ℕ),
      (∀ y, ∀ᶠ s in Filter.atTop, C s y = Clim y) ∧
        (∀ i, ∀ y < len i, Φ y = C (stage i) y) ∧ (∀ n, ∃ i, n < len i) ∧ Φ ≠ Clim :=
  ⟨fun _ => 0, id, fun s _ => if s = 0 then 1 else 0, fun _ => 0, fun _ => 1,
    fun _ => Filter.eventually_atTop.2 ⟨1, fun s hs => by simp; omega⟩,
    fun _ _ _ => by simp, fun n => ⟨n + 1, Nat.lt_succ_self n⟩,
    fun h => absurd (congrFun h 0) one_ne_zero⟩

end TauCeti.TrueStages
