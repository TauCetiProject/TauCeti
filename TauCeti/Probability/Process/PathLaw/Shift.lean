/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.PathLaw.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Dynamics.BirkhoffSum.Average
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.HittingTime.Shift
import TauCeti.Probability.Process.StoppedValue

/-!
# Path-space reindexing and iterates of the one-sided shift

This file records the elementary path-space API for iterating the one-sided shift
`TauCeti.Probability.shift`: the shift-invariant σ-algebra on path space is built on them, as are
comparisons of finite-dimensional path laws after discarding an initial block. Under the action
of the iterates of the shift, `n` reindexes coordinates by `k ↦ k + n`
(`iterateMulAct_shift_smul_eq_comp`). Every iterate is surjective (`shift_iterate_surjective`).

It also records how *shift-fixed sets* behave under time reindexing:
`preimage_reindex_eq_of_preimage_shift_eq_of_eventually_add` shows that a reindexing which is
eventually a translation `n ↦ n + C` leaves every set with `shift α ⁻¹' A = A` unchanged, because
beyond the altered prefix the reindexing agrees with a fixed shift iterate. That is a purely
set-theoretic statement — it assumes no measurability — and it is what lets a block argument move
an invariant event through a reindexing; the complementary fact, that a contractable law is
preserved by such a reindexing, needs strict monotonicity and lives with `ContractableLaw`.

Partial sums of a path split along the shift (`sum_range_add_eq_add_sum_shift_iterate`): the sum
over the first `j + k` coordinates is the sum over the first `j` plus the sum over the first `k`
coordinates of the path shifted `j` times. So the two partial sums of the path agree when the
shifted one vanishes, and only then in a cancellative monoid (`sum_range_add_eq_left_iff`).
Likewise, in a monoid that need not be commutative, the ordered product of the first `j + k`
coordinates is the ordered product of the first `j` times that of the first `k` coordinates of the
path shifted `j` times (`prod_ofFn_add_eq_mul_prod_shift_iterate`).

Along the shift, the Birkhoff average of an observable of the coordinate `r` is the average of
that observable over the coordinates `r, r + 1, …` (`birkhoffAverage_shift_comp_eval`).

A process whose path law the shift preserves is stationary; in particular its coordinates are
identically distributed (`identDistrib_of_measurePreserving_shift`).

Hitting times of the coordinate process commute with the shift up to a delay of one step:
entrance after time `m + 1` is entrance after time `m` by the shifted path, plus one
(`hittingAfter_coord_succ`). This is the pathwise identity behind first-step analysis of Markov
chains. Its iterate `hittingAfter_coord_add` compares entrance after time `m + n` with entrance
after time `m` by the path seen from time `n`, as strong Markov arguments need. In particular, a
path that does not enter `s` at a time in `[m, m + n)` enters it after time `m` at time `n` plus the
entrance time after time `m` of the path seen from time `n`
(`hittingAfter_eq_hittingAfter_shift_iterate_add`).

A path can be restarted at a random time `τ` over and over. When the first `k` of these times are
finite, the `k`-th restarted path is the path seen from their sum
(`iterate_stoppedValue_shift_iterate`), and for a measurable `τ` the states and the times of all the
restarts are jointly measurable (`measurable_prodMk_iterate_stoppedValue`).

The shift-specialized statements reuse the general time-reindexing path-law lemmas
(`measurable_reindex`, `map_reindex_pathLaw`, `map_reindex_prefixProj_pathLaw`) from
`TauCeti.Probability.Process.PathLaw.Basic`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- Iterating the one-sided shift by `n` drops the first `n` coordinates. -/
@[simp]
theorem shift_iterate_apply (n k : ℕ) (x : ℕ → α) :
    (shift α)^[n] x k = x (k + n) := by
  induction n generalizing k x with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simpa [shift_apply, Nat.add_assoc] using ih k (shift α x)

omit [MeasurableSpace α] in
/-- Every iterate of the one-sided shift is surjective: any path is the future, from time `n` on,
of some path. -/
theorem shift_iterate_surjective (n : ℕ) : Function.Surjective ((shift α)^[n]) :=
  fun y => ⟨fun k => y (k - n), funext fun k => by simp⟩

/-- The partial sum of `ω` over `range (j + k)` is the partial sum over `range j` plus the
partial sum over `range k` of `ω` shifted `j` times. -/
theorem sum_range_add_eq_add_sum_shift_iterate {G : Type*} [AddCommMonoid G] (ω : ℕ → G) (j k : ℕ) :
    ∑ i ∈ Finset.range (j + k), ω i =
      ∑ i ∈ Finset.range j, ω i + ∑ i ∈ Finset.range k, (shift G)^[j] ω i := by
  rw [Finset.sum_range_add]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [shift_iterate_apply, add_comm])

/-- If the partial sum over `range k` of `ω` shifted `j` times vanishes, then the partial sums of
`ω` over `range (j + k)` and over `range j` agree. -/
theorem sum_range_add_eq_left_of_sum_shift_iterate_eq_zero {G : Type*} [AddCommMonoid G]
    {ω : ℕ → G} {j k : ℕ} (h : ∑ i ∈ Finset.range k, (shift G)^[j] ω i = 0) :
    ∑ i ∈ Finset.range (j + k), ω i = ∑ i ∈ Finset.range j, ω i := by
  rw [sum_range_add_eq_add_sum_shift_iterate, h, add_zero]

/-- In a cancellative monoid, the partial sums of `ω` over `range (j + k)` and over `range j` agree
exactly when the partial sum over `range k` of `ω` shifted `j` times vanishes. -/
theorem sum_range_add_eq_left_iff {G : Type*} [AddCancelCommMonoid G] {ω : ℕ → G} {j k : ℕ} :
    ∑ i ∈ Finset.range (j + k), ω i = ∑ i ∈ Finset.range j, ω i ↔
      ∑ i ∈ Finset.range k, (shift G)^[j] ω i = 0 := by
  rw [sum_range_add_eq_add_sum_shift_iterate, add_eq_left]

/-- The ordered product of the first `j + k` coordinates of `ω` is the ordered product of the first
`j` coordinates times the ordered product of the first `k` coordinates of `ω` shifted `j` times.
The monoid need not be commutative. -/
theorem prod_ofFn_add_eq_mul_prod_shift_iterate {G : Type*} [Monoid G] (ω : ℕ → G) (j k : ℕ) :
    (List.ofFn fun i : Fin (j + k) => ω i).prod =
      (List.ofFn fun i : Fin j => ω i).prod *
        (List.ofFn fun i : Fin k => (shift G)^[j] ω i).prod := by
  simp only [List.ofFn_add, List.prod_append, shift_iterate_apply, Fin.val_castLE,
    Fin.val_natAdd, add_comm _ j]

omit [MeasurableSpace α] in
/-- The `n`th shift iterate is the coordinate reindexing `k ↦ k + n`. -/
theorem shift_iterate_eq_reindex (n : ℕ) :
    (shift α)^[n] = fun x : ℕ → α => fun k => x (k + n) := by
  funext x k
  simp

omit [MeasurableSpace α] in
/-- Under the action of the iterates of the one-sided shift, `n` reindexes coordinates by
`k ↦ k + n`. -/
theorem iterateMulAct_shift_smul_eq_comp (n : IterateMulAct (shift α)) (x : ℕ → α) :
    n • x = x ∘ fun k => k + n.val := by
  obtain ⟨n⟩ := n
  ext k
  simp only [IterateMulAct.mk_smul, shift_iterate_apply, Function.comp_apply]

/-- Every iterate of the one-sided path-space shift is measurable. -/
theorem measurable_shift_iterate (n : ℕ) : Measurable ((shift α)^[n]) :=
  measurable_shift.iterate n

/-- Every iterate of the one-sided path-space shift is a.e.-measurable with respect to any
measure on path space. -/
theorem aemeasurable_shift_iterate (n : ℕ) (μ : Measure (ℕ → α)) :
    AEMeasurable ((shift α)^[n]) μ :=
  (measurable_shift_iterate n).aemeasurable

omit [MeasurableSpace α] in
/-- Along the one-sided shift, the Birkhoff average of an observable `f` of the coordinate `r` is
the average of `f` over the coordinates `r, r + 1, …, r + n - 1`. -/
theorem birkhoffAverage_shift_comp_eval {R M : Type*} [DivisionSemiring R] [AddCommMonoid M]
    [Module R M] (f : α → M) (r n : ℕ) (x : ℕ → α) :
    birkhoffAverage R (shift α) (fun y ↦ f (y r)) n x =
      (n : R)⁻¹ • ∑ j ∈ Finset.range n, f (x (r + j)) := by
  simp only [birkhoffAverage, birkhoffSum, shift_iterate_apply]

/-- The zeroth coordinates of the shift iterates generate the product σ-algebra on path space:
the zeroth coordinate after `k` shifts is the `k`th coordinate. -/
theorem iSup_comap_shift_iterate_apply_zero :
    ⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → α ↦ (shift α)^[k] x 0) ‹MeasurableSpace α› =
      MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun k ↦
    ((measurable_pi_apply 0).comp (measurable_shift_iterate k)).comap_le) ?_
  rw [MeasurableSpace.pi]
  refine iSup_le fun k ↦ le_iSup_of_le k ?_
  rw [show (fun x : ℕ → α ↦ (shift α)^[k] x 0) = fun x ↦ x k from funext fun x ↦ by simp]

omit [MeasurableSpace α] in
/-- A finite prefix after `n` shifts is the block of coordinates `n, …, n + m - 1`. -/
@[simp]
theorem prefixProj_shift_iterate (n m : ℕ) (x : ℕ → α) :
    prefixProj α m ((shift α)^[n] x) = fun i : Fin m => x (i.val + n) := by
  funext i
  simp [prefixProj_apply]

/-- The prefix projection after an `n`-fold shift is measurable. -/
theorem measurable_prefixProj_shift_iterate (n m : ℕ) :
    Measurable (fun x : ℕ → α => prefixProj α m ((shift α)^[n] x)) :=
  (measurable_prefixProj m).comp (measurable_shift_iterate n)

/-- Shifting the path law by `n` gives the path law of the reindexed process
`k ↦ X (k + n)`. -/
theorem map_shift_iterate_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) :
    (pathLaw μ X).map ((shift α)^[n]) = pathLaw μ (fun k ω => X (k + n) ω) := by
  rw [shift_iterate_eq_reindex n]
  exact map_reindex_pathLaw μ hX (fun k => k + n)

/-- The first `m` coordinates of the path law after `n` shifts are the block law along
`i ↦ i + n`. -/
theorem map_prefixProj_shift_iterate_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (n m : ℕ) :
    ((pathLaw μ X).map ((shift α)^[n])).map (prefixProj α m) =
      blockLaw μ X (fun i : Fin m => i.val + n) := by
  rw [shift_iterate_eq_reindex n]
  exact map_reindex_prefixProj_pathLaw μ hX (fun k => k + n) m

/-- The setwise form of `map_prefixProj_shift_iterate_pathLaw`. -/
theorem map_prefixProj_shift_iterate_pathLaw_apply (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (n m : ℕ) (s : Set (Fin m → α)) :
    ((pathLaw μ X).map ((shift α)^[n])).map (prefixProj α m) s =
      blockLaw μ X (fun i : Fin m => i.val + n) s := by
  rw [map_prefixProj_shift_iterate_pathLaw μ hX n m]

/-- **The coordinates of a stationary process are identically distributed.** If the one-sided
shift preserves the path law of `X`, then every `X n` has the law of `X 0`. -/
theorem identDistrib_of_measurePreserving_shift {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hshift : MeasurePreserving (shift α) (pathLaw μ X) (pathLaw μ X)) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (X n) (X 0) μ μ where
  aemeasurable_fst := hX n
  aemeasurable_snd := hX 0
  map_eq := by
    have hcoord (i : ℕ) : μ.map (X i) = (pathLaw μ X).map fun x ↦ x i := by
      rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        (AEMeasurable.of_eval hX)]
      rfl
    -- The `n`-th coordinate is the `0`-th coordinate after `n` shifts.
    rw [hcoord, hcoord]
    conv_rhs => rw [← (hshift.iterate n).map_eq,
      Measure.map_map (measurable_pi_apply 0) (measurable_shift_iterate n)]
    simp only [Function.comp_def, shift_iterate_apply, zero_add]

omit [MeasurableSpace α] in
/-- **Shift-fixed sets are fixed by an eventually-translating reindexing.** If `φ` is eventually
`n ↦ n + C`, then reindexing by `φ` leaves unchanged every set `A` exactly fixed by the shift,
`shift α ⁻¹' A = A`. No measurability is assumed — this is a set-theoretic identity, and the
`MeasurableSpace.invariants` formulation is the corollary
`preimage_reindex_eq_of_measurableSet_invariants_of_eventually_add`.

Beyond the first `m` coordinates the reindexing agrees with `(shift α)^[C]`, so the identity
`(shift α)^[m] (reindex φ x) = (shift α)^[m + C] x` holds, and exact shift invariance of `A` under
both iterates transfers membership.

Strict monotonicity of `φ` is **not** needed for this set identity; it enters separately, when
`ContractableLaw.measurePreserving_reindex` turns the reindexing into a measure-preserving map. The
two facts are the pair of inputs the Koopman block factorization needs.

The eventual-translation hypothesis is exactly the conclusion recorded by
`StrictMono.exists_strictMono_nat_extending_fin_eventually_add`; this theorem is the consumer of
that clause. -/
theorem preimage_reindex_eq_of_preimage_shift_eq_of_eventually_add {m C : ℕ} {φ : ℕ → ℕ}
    {A : Set (ℕ → α)} (hshift : shift α ⁻¹' A = A)
    (hφ : ∀ n, m ≤ n → φ n = n + C) :
    (fun x : ℕ → α => fun k => x (φ k)) ⁻¹' A = A := by
  -- Exact shift invariance transfers through both iterates by Mathlib's
  -- `Function.IsFixedPt.preimage_iterate`.
  have hkey : ∀ x : ℕ → α,
      (shift α)^[m] (fun k => x (φ k)) = (shift α)^[m + C] x := by
    intro x
    funext n
    rw [shift_iterate_apply, shift_iterate_apply, hφ (n + m) (Nat.le_add_left m n)]
    congr 1
    omega
  ext x
  constructor
  · intro hx
    have h1 : (shift α)^[m] (fun k => x (φ k)) ∈ A := by
      rw [← Set.mem_preimage, Function.IsFixedPt.preimage_iterate hshift m]
      exact hx
    rw [hkey x, ← Set.mem_preimage,
      Function.IsFixedPt.preimage_iterate hshift (m + C)] at h1
    exact h1
  · intro hx
    have h1 : (shift α)^[m + C] x ∈ A := by
      rw [← Set.mem_preimage, Function.IsFixedPt.preimage_iterate hshift (m + C)]
      exact hx
    rw [← hkey x, ← Set.mem_preimage,
      Function.IsFixedPt.preimage_iterate hshift m] at h1
    exact h1

omit [MeasurableSpace α] in
/-- **A shift-invariant function is unchanged by such a reindexing**, pointwise.

Each level set `w ⁻¹' {c}` is shift-invariant, so
`preimage_reindex_eq_of_preimage_shift_eq_of_eventually_add` sends the reindexed point into the
same level set as the original. Taking `c = w x` gives the claim.

No measure and no measurable structure appears: this is the raw form. Its invariants-measurable
counterpart, `comp_reindex_apply_eq_of_measurable_invariants_of_eventually_add`, is in
`TauCeti.Probability.Process.Tail.ShiftInvariant`, mirroring how the set-level raw and
invariants-measurable forms are split between the two files. -/
theorem comp_reindex_apply_eq_of_comp_shift_eq_of_eventually_add {m C : ℕ} {φ : ℕ → ℕ}
    {β : Type*} {w : (ℕ → α) → β} (hw : w ∘ shift α = w)
    (hφ : ∀ n, m ≤ n → φ n = n + C) (x : ℕ → α) :
    w (fun k => x (φ k)) = w x := by
  have hshift : ∀ y : ℕ → α, w (shift α y) = w y := fun y => by
    simpa only [Function.comp_apply] using congrFun hw y
  have hinv : (shift α) ⁻¹' (w ⁻¹' {w x}) = w ⁻¹' {w x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hshift]
  have hx : x ∈ (fun y : ℕ → α => fun k => y (φ k)) ⁻¹' (w ⁻¹' {w x}) := by
    rw [preimage_reindex_eq_of_preimage_shift_eq_of_eventually_add hinv hφ]
    rfl
  simpa using hx

omit [MeasurableSpace α] in
/-- Entrance into `s` after time `m + 1` by a path is entrance after time `m` by the path shifted
by one step, delayed by one step. Both sides are `⊤` when the path never enters `s` after time
`m + 1`. -/
theorem hittingAfter_coord_succ (s : Set α) (m : ℕ) (x : ℕ → α) :
    Function.hittingAfter x s (m + 1) = Function.hittingAfter (shift α x) s m + 1 := by
  rw [funext (shift_apply x), ← WithTop.coe_one, Function.hittingAfter_add]

omit [MeasurableSpace α] in
/-- Entrance into `s` after time `m + n` by a path is entrance after time `m` by the path seen
from time `n`, delayed by `n` steps. Both sides are `⊤` when the path never enters `s` after time
`m + n`. -/
theorem hittingAfter_coord_add (s : Set α) (m n : ℕ) (x : ℕ → α) :
    Function.hittingAfter x s (m + n) = Function.hittingAfter ((shift α)^[n] x) s m + n := by
  rw [funext (shift_iterate_apply n · x), Nat.cast_withTop, Function.hittingAfter_add]

omit [MeasurableSpace α] in
/-- If a path does not enter `s` at a time in `[m, m + n)`, then its entrance time into `s` after
time `m` is that of the path seen from time `n`, plus `n`. -/
theorem hittingAfter_eq_hittingAfter_shift_iterate_add {s : Set α} {x : ℕ → α} {m n : ℕ}
    (hn : ((m + n : ℕ) : WithTop ℕ) ≤ Function.hittingAfter x s m) :
    Function.hittingAfter x s m = Function.hittingAfter ((shift α)^[n] x) s m + n := by
  rw [← hittingAfter_coord_add,
    Function.hittingAfter_eq_of_le_hittingAfter (Nat.le_add_right m n) hn]

omit [MeasurableSpace α] in
/-- **The iterated restart is one shift.** Restarting the path `ω` at the time `τ`, `k` times in a
row, gives `ω` seen from the sum of the `k` durations, provided that these are finite. -/
theorem iterate_stoppedValue_shift_iterate {τ : (ℕ → α) → WithTop ℕ} {ω : ℕ → α}
    {k : ℕ} (h : ∀ i < k, τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω) ≠ ⊤) :
    (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω =
      (shift α)^[∑ i ∈ Finset.range k,
        (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[i] ω)).untopD 0] ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (h k k.lt_succ_self)
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, add_comm, Function.iterate_add_apply,
      ← ih fun i hi => h i (hi.trans k.lt_succ_self), stoppedValue_of_eq hn.symm, ← hn,
      WithTop.untopD_coe]

/-- The states and the times of the iterated restarts of a path at a measurable time `τ` are
jointly measurable functions of the path. An infinite time is read as `0`. -/
theorem measurable_prodMk_iterate_stoppedValue {τ : (ℕ → α) → WithTop ℕ} (hτ : Measurable τ) :
    Measurable fun ω => (fun k => (stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω 0,
      fun k => (τ ((stoppedValue (fun n => (shift α)^[n]) τ)^[k] ω)).untopD 0) := by
  have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ
  exact (Measurable.of_eval fun k => (measurable_pi_apply 0).comp (hθ.iterate k)).prodMk
    (.of_eval fun k => (Measurable.of_discrete (f := fun t : WithTop ℕ => t.untopD 0)).comp
      (hτ.comp (hθ.iterate k)))

end Probability

end TauCeti
