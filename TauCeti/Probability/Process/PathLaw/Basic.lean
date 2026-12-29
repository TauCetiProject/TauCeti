/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Tactic.Measurability
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Finite-dimensional and path laws of a process

For a process `X : ℕ → Ω → α` on a measure space `(Ω, μ)`, this file defines its laws as measures
on finite tuples and on path space `ℕ → α`, together with the elementary path-space maps used to
compare them:

* `blockLaw μ X k` — the law of the finite selection `(X (k 0), …, X (k (m - 1)))`, for an
  arbitrary index type;
* `TauCeti.blockLabel X n` — the first `n` coordinates of the process as a tuple;
* `prefixLaw μ X n` — the law of that tuple (`MeasureTheory.Measure.map_blockLabel`);
* `pathLaw μ X` — the law of the whole path `ω ↦ (i ↦ X i ω)`;
* `blockLaw_congr`, `prefixLaw_congr`, `pathLaw_congr` — invariance of these laws under
  coordinatewise almost-everywhere equality;
* `prefixLaw_singleton_eq_measure`, `prefixLaw_singleton_cond_initial_mem` — the mass of a finite
  path, and its mass after conditioning on an event of the initial state;
* `prefixProj α n`, `shift α`, `permReindex π` — the prefix projection, the one-sided left shift,
  and reindexing by a permutation of time; the left shift is the one-step symbolic shift
  (`fullShift_shift_one_eq_shift`);
* `prefixSplitEquiv r` — the measurable equivalence splitting a path into its length-`r` prefix
  and its tail from index `r`;
* `consSeq` — prepending a value to a sequence, the measurable inverse of splitting off the first
  term and the left shift (`consSeq_head_shift`, `shift_consSeq`);
* `map_finSnoc_map_prefix_eval` — appending the coordinate at time `n` to the first `n`
  coordinates with `Fin.snoc` turns their joint law into the law of the first `n + 1`.

Measurability hypotheses enter when proving that process maps are measurable or when
evaluating and composing pushforwards, as in `measurable_blockLabel` and `map_prefixProj_pathLaw`.
Nothing here mentions a symmetry of the process: the exchangeability predicates built on these
laws live in `TauCeti.Probability.Exchangeability.Basic`.

The laws and path-space maps are adapted from the `cameronfreer/exchangeability` sources pinned
at `e0532e59ceff23edab44dda9ab0655debbc9cc22`, with Tau Ceti API names and hypotheses;
`prefixSplitEquiv`, `consSeq` and `TauCeti.blockLabel` are independent additions.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α β ι : Type*}

section

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The finite-dimensional law of a family along a coordinate selection `k`.

The index type is arbitrary: nothing about a finite selection needs the indices to be natural
numbers, so families over an arbitrary index type can select from it. Sequence-level users get
the `ι = ℕ` case by unification. -/
def blockLaw (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι) :
    Measure (Fin m → α) :=
  μ.map fun ω i => X (k i) ω

/-- The law of the first `n` coordinates of a process. -/
@[expose]
def prefixLaw (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) : Measure (Fin n → α) :=
  blockLaw μ X fun i : Fin n => i.val

/-- The law of the whole process as a measure on path space. -/
@[expose]
def pathLaw (μ : Measure Ω) (X : ℕ → Ω → α) : Measure (ℕ → α) :=
  μ.map fun ω i => X i ω

@[simp]
theorem blockLaw_def (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι) :
    blockLaw μ X k = μ.map (fun ω i => X (k i) ω) := by
  rfl

-- Annotated `@[grind =>]` rather than `@[simp]`: `blockLaw_def` already simp-normalizes
-- `blockLaw μ X k` to `μ.map …` (so a `@[simp]` here would be shadowed), and the preimage form
-- needs the a.e.-measurability side condition `hXk`, which `simp` cannot discharge.
/-- The block law of `X` along `k`, evaluated on any measurable set `S`, is the measure of its
coordinate-wise preimage. This is the characteristic evaluation of `blockLaw` as a pushforward;
`blockLaw_apply_rectangle` is the rectangle specialization. -/
@[grind =>]
theorem blockLaw_apply_of_measurable (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι)
    (hXk : ∀ i, AEMeasurable (X (k i)) μ) {S : Set (Fin m → α)} (hS : MeasurableSet S) :
    blockLaw μ X k S = μ ((fun ω i => X (k i) ω) ⁻¹' S) := by
  rw [blockLaw_def, Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hXk) hS]

/-- The block law of `X` along `k`, evaluated on a measurable rectangle `Set.univ.pi B`, is the
measure of the coordinate-wise preimage `{ω | ∀ i, X (k i) ω ∈ B i}` — the rectangle specialization
of `blockLaw_apply_of_measurable`. -/
@[grind =>]
theorem blockLaw_apply_rectangle (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι)
    (hXk : ∀ i, AEMeasurable (X (k i)) μ) (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    blockLaw μ X k (Set.univ.pi B) = μ {ω | ∀ i, X (k i) ω ∈ B i} := by
  rw [blockLaw_apply_of_measurable μ X k hXk (MeasurableSet.univ_pi hB)]
  exact congrArg μ (Set.ext fun ω => by simp)

@[simp]
theorem prefixLaw_def (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) :
    prefixLaw μ X n = blockLaw μ X (fun i : Fin n => i.val) :=
  rfl

/-- A block law of a family under a finite measure is finite. -/
instance isFiniteMeasure_blockLaw (μ : Measure Ω) [IsFiniteMeasure μ] (X : ι → Ω → α) {m : ℕ}
    (k : Fin m → ι) : IsFiniteMeasure (blockLaw μ X k) := by
  rw [blockLaw_def]
  infer_instance

/-- A prefix law of a process under a finite measure is finite. -/
instance isFiniteMeasure_prefixLaw (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → α)
    (n : ℕ) : IsFiniteMeasure (prefixLaw μ X n) :=
  isFiniteMeasure_blockLaw μ X _

/-- A block law of a family under a probability measure is a probability measure. -/
instance isProbabilityMeasure_blockLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → α)
    {m : ℕ} (k : Fin m → ι) : IsProbabilityMeasure (blockLaw μ X k) := by
  rw [blockLaw_def]
  infer_instance

/-- A prefix law of a process under a probability measure is a probability measure. -/
instance isProbabilityMeasure_prefixLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α)
    (n : ℕ) : IsProbabilityMeasure (prefixLaw μ X n) :=
  isProbabilityMeasure_blockLaw μ X _

/-- The mass of a finite path, as the measure of the event that the process spells it out:
`prefixLaw μ X n {w} = μ {ω | ∀ i, X i.val ω = w i}`. The singleton specialization of
`blockLaw_apply_of_measurable` along the prefix selection. -/
theorem prefixLaw_singleton_eq_measure [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) (w : Fin n → α) :
    prefixLaw μ X n {w} = μ {ω | ∀ i : Fin n, X i.val ω = w i} := by
  rw [prefixLaw_def, blockLaw_apply_of_measurable μ X (fun i : Fin n => i.val) hX
    (measurableSet_singleton w)]
  exact congrArg μ (Set.ext fun ω => by simp [funext_iff, eq_comm])

/-- The law of the first `n` states at a single finite path `w` is the measure of the event that
the process follows any sequence `w'` extending that path. -/
theorem prefixLaw_singleton_eq_measure_setOf [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) (w : Fin n → α)
    (w' : ℕ → α) (hfin : ∀ (j : ℕ) (hj : j < n), w' j = w ⟨j, hj⟩) :
    prefixLaw μ X n {w} = μ {ω | ∀ j < n, X j ω = w' j} := by
  rw [prefixLaw_singleton_eq_measure hX w]
  exact congrArg μ (Set.ext fun ω => Fin.forall_iff.trans (forall₂_congr fun j hj => by
    rw [hfin j hj]))

open Classical ProbabilityTheory in
/-- The mass of a finite path after conditioning on an initial-state event. Paths whose initial
state lies outside the conditioning set have zero mass, including when the conditioning event
itself has zero mass. -/
theorem prefixLaw_singleton_cond_initial_mem [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {S : Set α} (n : ℕ) (hX : ∀ i : Fin (n + 1), AEMeasurable (X i.val) μ)
    (w : Fin (n + 1) → α) :
    prefixLaw μ[|{ω | X 0 ω ∈ S}] X (n + 1) {w} =
      (μ {ω | X 0 ω ∈ S})⁻¹ *
        (if w 0 ∈ S then prefixLaw μ X (n + 1) {w} else 0) := by
  let s : Set Ω := {ω | X 0 ω ∈ S}
  have hXcond : ∀ i : Fin (n + 1), AEMeasurable (X i.val) μ[|s] := fun i =>
    (hX i).mono_ac cond_absolutelyContinuous
  -- `ProbabilityTheory.cond_apply` asks for a measurable conditioning event; instead the
  -- set of paths is null measurable, being a finite intersection of coordinate preimages
  have hpath : NullMeasurableSet {ω | ∀ i : Fin (n + 1), X i.val ω = w i} (μ.restrict s) := by
    rw [Set.ofPred_forall]
    exact (NullMeasurableSet.iInter fun i =>
      (hX i).nullMeasurableSet_preimage (measurableSet_singleton (w i))).mono_ac
        Measure.restrict_le_self.absolutelyContinuous
  rw [prefixLaw_singleton_eq_measure hXcond, ProbabilityTheory.cond, _root_.smul_apply,
    Measure.restrict_apply₀ hpath, smul_eq_mul, prefixLaw_singleton_eq_measure hX]
  -- a path spelling out `w` starts at `w 0`, so it lies in `s` exactly when `w 0 ∈ S`
  have h0 : ∀ ω ∈ {ω | ∀ i : Fin (n + 1), X i.val ω = w i}, X 0 ω = w 0 := fun ω hp => hp 0
  split_ifs with hw
  · rw [Set.inter_eq_left.2 fun ω hp => by simpa [s, h0 ω hp] using hw]
  · rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun ω hp (hs : ω ∈ s) =>
      hw (by simpa [s, h0 ω hp] using hs)), measure_empty]

@[simp]
theorem pathLaw_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    pathLaw μ X = μ.map (fun ω i => X i ω) :=
  rfl

/-! ## Congruence -/

/-- Coordinatewise a.e. equal families have the same finite-dimensional block laws. -/
theorem blockLaw_congr {μ : Measure Ω} {X Y : ι → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) {m : ℕ}
    (k : Fin m → ι) : blockLaw μ X k = blockLaw μ Y k := by
  rw [blockLaw_def, blockLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i : Fin m => h (k i)] with ω hω using funext hω

/-- Coordinatewise a.e. equal processes have the same prefix laws. -/
theorem prefixLaw_congr {μ : Measure Ω} {X Y : ℕ → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) (n : ℕ) :
    prefixLaw μ X n = prefixLaw μ Y n := by
  rw [prefixLaw_def, prefixLaw_def]
  exact blockLaw_congr h _

/-- Coordinatewise a.e. equal processes have the same path law. -/
theorem pathLaw_congr {μ : Measure Ω} {X Y : ℕ → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) :
    pathLaw μ X = pathLaw μ Y := by
  rw [pathLaw_def, pathLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 h] with ω hω using funext hω

/-- The path law of the coordinate process on path space is the law itself. -/
theorem pathLaw_coord (ρ : Measure (ℕ → α)) : pathLaw ρ (fun i (x : ℕ → α) => x i) = ρ := by
  rw [pathLaw_def]; exact Measure.map_id'

end

/-- Projection from path space to the first `n` coordinates. -/
@[expose]
def prefixProj (α : Type*) (n : ℕ) (x : ℕ → α) : Fin n → α :=
  fun i => x i.val

@[simp]
theorem prefixProj_apply (n : ℕ) (x : ℕ → α) (i : Fin n) :
    prefixProj α n x i = x i.val :=
  rfl

/-- The paths whose first `n` coordinates form the word `w` are the paths beginning with `w`. -/
theorem preimage_prefixProj_singleton (n : ℕ) (w : Fin n → α) :
    prefixProj α n ⁻¹' {w} = {x | ∀ i : Fin n, x i = w i} := by
  ext x
  simp [funext_iff]

/-- The left shift on one-sided path space. -/
@[expose]
def shift (α : Type*) (x : ℕ → α) : ℕ → α :=
  fun n => x (n + 1)

@[simp]
theorem shift_apply (x : ℕ → α) (n : ℕ) : shift α x n = x (n + 1) :=
  rfl

/-- The one-step symbolic shift on one-sided sequences is the shift on process paths. -/
theorem fullShift_shift_one_eq_shift :
    (SymbolicDynamics.FullShift.shift (1 : ℕ) : (ℕ → α) → ℕ → α) = shift α := by
  funext x k
  simp only [SymbolicDynamics.FullShift.shift_apply, shift_apply, Nat.add_comm 1 k]

/-- Reindex a one-sided path by a permutation of time. -/
@[expose]
def permReindex (π : Equiv.Perm ℕ) (x : ℕ → α) : ℕ → α :=
  fun n => x (π n)

@[simp]
theorem permReindex_apply (π : Equiv.Perm ℕ) (x : ℕ → α) (n : ℕ) :
    permReindex π x n = x (π n) :=
  rfl

/-- Composing `permReindex π` after `permReindex σ` reindexes by `σ * π`. -/
@[simp]
theorem permReindex_permReindex (π σ : Equiv.Perm ℕ) (x : ℕ → α) :
    permReindex π (permReindex σ x) = permReindex (σ * π) x :=
  rfl

/-- Prepend a value to a sequence: the sequence `p.1, p.2 0, p.2 1, …`. It inverts splitting a
sequence into its first term and its left shift (`consSeq_head_shift`, `shift_consSeq`); unlike
`(prefixSplitEquiv 1).symm`, the head is a value rather than a one-term tuple. -/
def consSeq (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | n + 1 => p.2 n

@[simp]
theorem consSeq_zero (p : α × (ℕ → α)) : consSeq p 0 = p.1 := (rfl)

@[simp]
theorem consSeq_succ (p : α × (ℕ → α)) (n : ℕ) : consSeq p (n + 1) = p.2 n := (rfl)

/-- Prepending the first term to the left shift of a sequence recovers the sequence. -/
@[simp]
theorem consSeq_head_shift (x : ℕ → α) : consSeq (x 0, shift α x) = x := by
  funext n
  cases n <;> rfl

/-- The left shift of a prepended sequence is the original tail. -/
@[simp]
theorem shift_consSeq (p : α × (ℕ → α)) : shift α (consSeq p) = p.2 :=
  funext fun _ ↦ rfl

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The prefix projection is measurable. -/
theorem measurable_prefixProj (n : ℕ) : Measurable (prefixProj α n) := by
  unfold prefixProj
  measurability

/-- The one-sided path-space shift is measurable. -/
theorem measurable_shift : Measurable (shift α) := by
  unfold shift
  measurability

/-- Split a sequence into its length-`r` prefix `Fin r → α` and the tail `ℕ → α` from index `r`, as
a measurable equivalence.  The forward map sends `f` to `(fun i => f i.val, fun j => f (r + j))`;
its inverse glues a prefix/tail pair back into a sequence, taking coordinates below `r` from the
prefix and the rest (reindexed by `· - r`) from the tail. -/
def prefixSplitEquiv (r : ℕ) : (ℕ → α) ≃ᵐ (Fin r → α) × (ℕ → α) :=
  (MeasurableEquiv.arrowCongr' (finSumNatEquiv r).symm (.refl α)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => α)

/-- **Applying `prefixSplitEquiv`**: it reads off the length-`r` prefix and the tail from index
`r`. -/
-- This is the one place that depends on the definitional form of `MeasurableEquiv.arrowCongr'` and
-- `sumPiEquivProdPi`, neither of which exposes an apply lemma. Everything else about the
-- equivalence is derived from here, so the fragile step is isolated rather than repeated.
@[simp]
theorem prefixSplitEquiv_apply (r : ℕ) (f : ℕ → α) :
    prefixSplitEquiv r f = (fun i : Fin r => f (i : ℕ), fun j : ℕ => f (r + j)) := by
  rfl

/-- The inverse of `prefixSplitEquiv` glues a prefix/tail pair into a sequence: coordinates below
`r` come from the prefix `p.1`, the rest (reindexed by `· - r`) from the tail `p.2`. -/
@[simp]
theorem prefixSplitEquiv_symm_apply (r : ℕ) (p : (Fin r → α) × (ℕ → α)) (n : ℕ) :
    (prefixSplitEquiv r).symm p n = if h : n < r then p.1 ⟨n, h⟩ else p.2 (n - r) := by
  suffices (prefixSplitEquiv r).symm p = fun n => if h : n < r then p.1 ⟨n, h⟩ else p.2 (n - r)
    from congrFun this n
  rw [MeasurableEquiv.symm_apply_eq, prefixSplitEquiv_apply]
  ext <;> simp

/-- Prepending a value to a sequence is measurable for the product σ-algebras. -/
@[fun_prop]
theorem measurable_consSeq : Measurable (consSeq : α × (ℕ → α) → ℕ → α) := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n <;> simp only [consSeq] <;> fun_prop

/-- The prefix law is the pushforward of the path law by `prefixProj`. -/
theorem map_prefixProj_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : AEMeasurable (fun ω => fun i => X i ω) μ) (n : ℕ) :
    (pathLaw μ X).map (prefixProj α n) = prefixLaw μ X n := by
  rw [pathLaw_def, prefixLaw_def, blockLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_prefixProj n).aemeasurable hX,
    Function.comp_def]
  rfl

/-- The prefix laws of a path law are the prefix laws of the process. -/
theorem prefixLaw_pathLaw {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ)
    (n : ℕ) : prefixLaw (pathLaw μ X) (fun n (x : ℕ → α) => x n) n = prefixLaw μ X n := by
  rw [prefixLaw_def, blockLaw_def,
    ← map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX) n]
  rfl

/-- Appending the coordinate at time `n` to the first `n` coordinates with `Fin.snoc` turns their
joint law into the law of the first `n + 1` coordinates. -/
theorem map_finSnoc_map_prefix_eval (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) :
    (μ.map fun ω ↦ ((fun i : Fin n ↦ X i ω), X n ω)).map
        (fun p ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) =
      μ.map fun ω (i : Fin (n + 1)) ↦ X i ω := by
  rw [AEMeasurable.map_map_of_aemeasurable (MeasureTheory.measurable_finSnoc n).aemeasurable
    ((AEMeasurable.of_eval fun i : Fin n ↦ hX i).prodMk (hX n))]
  congr 1
  funext ω
  exact (congrFun (MeasureTheory.prefix_succ_eq_finSnoc_comp n) fun k ↦ X k ω).symm

/-- A coordinatewise measurable map sends block laws to block laws. -/
theorem map_blockLaw (μ : Measure Ω) {X : ι → Ω → α} {m : ℕ} (k : Fin m → ι)
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (hXk : ∀ i : Fin m, AEMeasurable (X (k i)) μ) :
    (blockLaw μ X k).map (fun x : Fin m → α => fun i => f (x i)) =
      blockLaw μ (fun n ω => f (X n ω)) k := by
  rw [blockLaw_def, blockLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable]
  · rfl
  · exact (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)).aemeasurable
  · exact AEMeasurable.of_eval hXk

/-- A coordinatewise measurable map sends prefix laws to prefix laws. -/
theorem map_prefixLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (n : ℕ) (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    (prefixLaw μ X n).map (fun x : Fin n → α => fun i => f (x i)) =
      prefixLaw μ (fun n ω => f (X n ω)) n :=
  map_blockLaw μ (fun i : Fin n => i.val) hf hX

/-- A coordinatewise measurable map sends path laws to path laws. -/
theorem map_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (hX : ∀ i, AEMeasurable (X i) μ) :
    (pathLaw μ X).map (fun x : ℕ → α => fun i => f (x i)) =
      pathLaw μ (fun n ω => f (X n ω)) := by
  rw [pathLaw_def, pathLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable]
  · rfl
  · exact (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)).aemeasurable
  · exact AEMeasurable.of_eval hX

/-- Push a block law forward along a coordinate reindexing: selecting the coordinates of
`blockLaw μ X k` through `g : Fin p → Fin n` yields the block law along `k ∘ g`. -/
theorem map_blockLaw_reindex (μ : Measure Ω) {X : ι → Ω → α} {n p : ℕ}
    (k : Fin n → ι) (g : Fin p → Fin n) (hXk : ∀ j : Fin n, AEMeasurable (X (k j)) μ) :
    (blockLaw μ X k).map (fun x : Fin n → α => fun i : Fin p => x (g i)) =
      blockLaw μ X (k ∘ g) := by
  rw [blockLaw_def, blockLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      ((Measurable.of_eval fun i => measurable_pi_apply (g i)).aemeasurable)
      (AEMeasurable.of_eval hXk)]
  rfl

/-- Reindexing the coordinates of path space along `φ` is measurable. -/
theorem measurable_reindex (φ : ℕ → ℕ) :
    Measurable (fun x : ℕ → α => fun k => x (φ k)) :=
  Measurable.of_eval fun k => measurable_pi_apply (φ k)

/-- Reindexing a path law gives the path law of the reindexed process. -/
theorem map_reindex_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (φ : ℕ → ℕ) :
    (pathLaw μ X).map (fun x : ℕ → α => fun k => x (φ k)) =
      pathLaw μ (fun k ω => X (φ k) ω) := by
  rw [pathLaw_def, pathLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_reindex φ).aemeasurable
    (AEMeasurable.of_eval hX)]
  rfl

/-- Reindexing a path law by a time permutation gives the path law of the permuted process. -/
theorem _root_.MeasureTheory.Measure.map_permReindex_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (π : Equiv.Perm ℕ) :
    (pathLaw μ X).map (permReindex (α := α) π) =
      pathLaw μ (fun k ω => X (π k) ω) := by
  have hperm :
      permReindex (α := α) π = (fun x : ℕ → α => fun k => x (π k)) := by
    funext x k
    rw [permReindex_apply]
  rw [hperm]
  exact map_reindex_pathLaw μ hX π

/-- The first-`n` prefix marginal of a path-space measure reindexed by `φ : ℕ → ℕ` is its
finite coordinate marginal along `i ↦ φ i`. This only uses coordinate reindexing, so it holds
for an arbitrary function `φ`, not just a permutation. -/
theorem _root_.MeasureTheory.Measure.map_reindex_prefixProj
    (ρ : Measure (ℕ → α)) (φ : ℕ → ℕ) (n : ℕ) :
    (ρ.map (fun x : ℕ → α => fun k => x (φ k))).map (prefixProj α n) =
      ρ.map (fun x : ℕ → α => fun i : Fin n => x (φ i.val)) := by
  rw [Measure.map_map (measurable_prefixProj n) (measurable_reindex φ)]
  rfl

/-- Projecting the `φ`-reindexed path law onto its first `n` coordinates gives the law of the
block `(X (φ 0), …, X (φ (n-1)))`. -/
theorem map_reindex_prefixProj_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (φ : ℕ → ℕ) (n : ℕ) :
    ((pathLaw μ X).map (fun x : ℕ → α => fun k => x (φ k))).map (prefixProj α n) =
      blockLaw μ X (fun i : Fin n => φ i.val) := by
  rw [map_reindex_pathLaw μ hX φ,
    map_prefixProj_pathLaw μ (AEMeasurable.of_eval fun i => hX (φ i)) n]
  rw [prefixLaw_def, blockLaw_def, blockLaw_def]

/-- Projecting the prefix law on `Fin n` onto its first `m ≤ n` coordinates (via `Fin.castLE`)
gives the prefix law on `Fin m`. -/
theorem map_prefixLaw_castLE (μ : Measure Ω) {X : ℕ → Ω → α} {m n : ℕ} (hmn : m ≤ n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    (prefixLaw μ X n).map (fun x : Fin n → α => fun i : Fin m => x (Fin.castLE hmn i)) =
      prefixLaw μ X m := by
  have hidx : (fun i : Fin n => i.val) ∘ Fin.castLE hmn = fun i : Fin m => i.val := by
    funext i; simp
  rw [prefixLaw_def, map_blockLaw_reindex μ _ (Fin.castLE hmn) hX, hidx]
  exact (prefixLaw_def μ X m).symm

end Probability

variable {Ω ι : Type*}

/-- The first `n` letters of a source, in order starting at time zero. -/
def blockLabel (X : ℕ → Ω → ι) (n : ℕ) : Ω → Fin n → ι :=
  Probability.prefixProj ι n ∘ Function.swap X

/-- Coordinate `i` of a block is the letter at time `i`. -/
@[simp]
theorem blockLabel_apply (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) (i : Fin n) :
    blockLabel X n ω i = X i ω := by
  simp only [blockLabel, Function.comp_apply, Probability.prefixProj_apply, Function.swap]

/-- The block as a single tuple-valued map, for use with joint laws. -/
theorem blockLabel_def (X : ℕ → Ω → ι) (n : ℕ) :
    blockLabel X n = fun ω (i : Fin n) ↦ X i ω := by
  funext ω i
  exact blockLabel_apply X n ω i

/-- A block is measurable if its first `n` letters are measurable. -/
@[fun_prop]
theorem measurable_blockLabel [MeasurableSpace Ω] [MeasurableSpace ι] {X : ℕ → Ω → ι}
    {n : ℕ} (hX : ∀ i : Fin n, Measurable (X i)) : Measurable (blockLabel X n) := by
  rw [blockLabel_def]
  exact Measurable.of_eval hX

/-- A block is almost everywhere measurable if its first `n` letters are. -/
@[fun_prop]
theorem aemeasurable_blockLabel [MeasurableSpace Ω] [MeasurableSpace ι] {μ : Measure Ω}
    {X : ℕ → Ω → ι} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i) μ) :
    AEMeasurable (blockLabel X n) μ := by
  rw [blockLabel_def]
  exact AEMeasurable.of_eval hX

/-- The law of the block of the first `n` letters is the prefix law of the process. -/
theorem _root_.MeasureTheory.Measure.map_blockLabel [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) (X : ℕ → Ω → ι) (n : ℕ) :
    μ.map (blockLabel X n) = Probability.prefixLaw μ X n := by
  rw [blockLabel_def, Probability.prefixLaw_def, Probability.blockLaw_def]

end TauCeti
