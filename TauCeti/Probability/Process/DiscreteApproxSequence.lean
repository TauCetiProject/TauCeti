/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Topology.Order.DenseSet
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Approximation of stopping times by stopping times with finite range

Rounding a stopping time `τ` up to a finite set `D` of times gives a stopping time `D.ceil ∘ τ`
with finite range. On a second-countable linear order `ι` with the order topology and a least
element (for example `ℕ`, `ℝ≥0`, a closed interval of `ℝ` or a finite chain), rounding up to the
finite sets `TauCeti.denseFinset ι n` gives stopping times with finite range which decrease to `τ`
at every point. This replaces the dyadic rounding, which only exists on `ℝ≥0`, and lets results
proved for stopping times with countable range, such as optional sampling, pass to arbitrary
stopping times at every such index.

A `TauCeti.DiscreteApproxSequence 𝓕 τ μ` is such a sequence of stopping times with countable range,
nonincreasing and converging to `τ` from above `μ`-almost surely, and `TauCeti.Approximable 𝓕 μ`
says that every stopping time has one. Along any such sequence, the stopped values of a process
with right-continuous paths converge to its value at `τ`.

The same reduction to a countable set of times shows that the supremum over the times `t < τ` of a
process with right-continuous paths and measurable values is measurable.

## Main definitions

* `TauCeti.DiscreteApproxSequence 𝓕 τ μ`: an antitone sequence of stopping times with countable
  range, above `τ` and converging to `τ` almost surely.
* `TauCeti.Approximable 𝓕 μ`: every stopping time has a discrete approximation sequence.
* `MeasureTheory.IsStoppingTime.denseCeilApproxSequence`: the approximation
  `(denseFinset ι n).ceil ∘ τ`, which converges to `τ` everywhere.

## Main statements

* `MeasureTheory.IsStoppingTime.ceil`: the ceiling of a stopping time in a finite set is a
  stopping time.
* `TauCeti.approximable_of_secondCountableTopology`: a second-countable index with a least
  element is approximable, for every filtration and every measure.
* `TauCeti.DiscreteApproxSequence.inf`: approximations of `τ` and `σ` give an approximation of
  `τ ⊓ σ`; the approximations of a fixed `τ` form a meet-semilattice.
* `TauCeti.DiscreteApproxSequence.tendsto_stoppedValue`: for a process with almost surely
  right-continuous paths, `X_{τₙ} → X_τ` almost surely.
* `TauCeti.measurable_iSup_lt`, `TauCeti.aemeasurable_iSup_lt`: the supremum over `t < τ` of a
  process with (almost surely) right-continuous paths is (almost everywhere) measurable.

## Provenance

`MeasureTheory.IsStoppingTime.ceil`, `TauCeti.measurable_iSup_denseSet_lt`,
`TauCeti.measurable_iSup_lt` and `TauCeti.aemeasurable_iSup_lt` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne. The definitions
`DiscreteApproxSequence` and `Approximable` are those of the brownian-motion file
`BrownianMotion/StochasticIntegral/ApproxSeq.lean` by Kexing Ying; the constructions and proofs
about them here are written independently.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- The ceiling of a stopping time in a finite set is a stopping time. -/
lemma MeasureTheory.IsStoppingTime.ceil {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (D : Finset ι) :
    IsStoppingTime 𝓕 (D.ceil ∘ τ) := by
  intro t
  have h_eq : {ω | (D.ceil ∘ τ) ω ≤ t} = ⋃ u ∈ {u ∈ D | u ≤ t}, {ω | τ ω ≤ u} := by
    ext ω
    simp [Finset.ceil_le_coe_iff, and_assoc]
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun u hu ↦ 𝓕.mono (Finset.mem_filter.1 hu).2 _ (hτ u)

namespace TauCeti

/-! ### Suprema over the times before a stopping time -/

section SupBefore

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The supremum over the times `t < τ` in the countable set `denseSet ι` of a process with
measurable values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_denseSet_lt {f : ι → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  refine Measurable.biSup _ (denseSet_countable ι) fun t _ ↦ ?_
  have h_eq : (fun ω ↦ ⨆ (_ : (t : WithTop ι) < τ ω), f t ω) =
      {ω | (t : WithTop ι) < τ ω}.indicator (f t) := by
    ext ω
    by_cases h : (t : WithTop ι) < τ ω <;> simp [h]
  rw [h_eq]
  refine (hf t).indicator ?_
  have := (hτ.measurableSet_le t).compl
  simp only [compl_ofPred, not_le] at this
  exact 𝓕.le t _ this

/-- The supremum over the times `t < τ` of a process with right-continuous paths and measurable
values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_lt {f : ι → Ω → ℝ≥0∞} (hf_rc : ∀ ω, IsRightContinuous (f · ω))
    (hf : ∀ t, Measurable (f t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  simp_rw [iSup_coe_lt_eq_iSup_denseSet (hf_rc _)]
  exact measurable_iSup_denseSet_lt hf hτ

/-- The supremum over the times `t < τ` of a process with almost surely right-continuous paths and
measurable values is almost everywhere measurable, for a stopping time `τ`. -/
lemma aemeasurable_iSup_lt {P : Measure Ω} {f : ι → Ω → ℝ≥0∞}
    (hf_rc : ∀ᵐ ω ∂P, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω) P :=
  (measurable_iSup_denseSet_lt hf hτ).aemeasurable.congr <| by
    filter_upwards [hf_rc] with ω hω
    exact (iSup_coe_lt_eq_iSup_denseSet hω _).symm

end SupBefore

/-! ### Discrete approximation sequences -/

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω}

/-- A discrete approximation sequence of a random time `τ` is a sequence of stopping times with
countable range which is nonincreasing, lies above `τ`, and converges to `τ` almost surely. -/
@[ext]
structure DiscreteApproxSequence (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι)
    (μ : Measure Ω := by volume_tac) where
  /-- The sequence of stopping times approximating `τ`. -/
  seq : ℕ → Ω → WithTop ι
  /-- Each `τₙ` is a stopping time. -/
  isStoppingTime : ∀ n, IsStoppingTime 𝓕 (seq n)
  /-- Each `τₙ` has countable range. -/
  countable : ∀ n, (Set.range (seq n)).Countable
  /-- The sequence is antitone. -/
  antitone : Antitone seq
  /-- Each `τₙ` is at least `τ`. -/
  le : ∀ n, τ ≤ seq n
  /-- The sequence converges to `τ` almost surely. -/
  tendsto : ∀ᵐ ω ∂μ, Tendsto (seq · ω) atTop (𝓝 (τ ω))

/-- The filtration `𝓕` is approximable for the measure `μ` if every stopping time of `𝓕` has a
discrete approximation sequence. -/
class Approximable (𝓕 : Filtration ι mΩ) (μ : Measure Ω := by volume_tac) : Prop where
  /-- Every stopping time has a discrete approximation sequence. -/
  nonempty_discreteApproxSequence : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ →
    Nonempty (DiscreteApproxSequence 𝓕 τ μ)

variable {𝓕 : Filtration ι mΩ} {μ : Measure Ω} {τ σ : Ω → WithTop ι}

namespace DiscreteApproxSequence

/-- A discrete approximation sequence of `τ`, seen as one of a random time `σ` equal to `τ`. -/
def ofEq (τn : DiscreteApproxSequence 𝓕 τ μ) (h : τ = σ) :
    DiscreteApproxSequence 𝓕 σ μ where
  seq := τn.seq
  isStoppingTime := τn.isStoppingTime
  countable := τn.countable
  antitone := τn.antitone
  le := h ▸ τn.le
  tendsto := h ▸ τn.tendsto

@[simp]
lemma ofEq_seq (τn : DiscreteApproxSequence 𝓕 τ μ) (h : τ = σ) : (τn.ofEq h).seq = τn.seq :=
  (rfl)

variable (𝓕 μ) in
/-- The constant sequence approximates a constant random time. -/
def const (c : WithTop ι) : DiscreteApproxSequence 𝓕 (fun _ ↦ c) μ where
  seq _ _ := c
  isStoppingTime _ _ := MeasurableSet.const _
  countable _ := (countable_singleton c).mono range_const_subset
  antitone := antitone_const
  le _ := le_rfl
  tendsto := ae_of_all _ fun _ ↦ tendsto_const_nhds

@[simp]
lemma const_seq (c : WithTop ι) (n : ℕ) (ω : Ω) : (const 𝓕 μ c).seq n ω = c :=
  (rfl)

/-- The minimum of discrete approximation sequences of `τ` and `σ` is a discrete approximation
sequence of `τ ⊓ σ`. -/
def inf (τn : DiscreteApproxSequence 𝓕 τ μ) (σn : DiscreteApproxSequence 𝓕 σ μ) :
    DiscreteApproxSequence 𝓕 (τ ⊓ σ) μ where
  seq n ω := min (τn.seq n ω) (σn.seq n ω)
  isStoppingTime n := (τn.isStoppingTime n).min (σn.isStoppingTime n)
  countable n := ((τn.countable n).image2 (σn.countable n) min).mono <|
    range_subset_iff.2 fun ω ↦ mem_image2_of_mem (mem_range_self ω) (mem_range_self ω)
  antitone _ _ hmn ω := min_le_min (τn.antitone hmn ω) (σn.antitone hmn ω)
  le n ω := min_le_min (τn.le n ω) (σn.le n ω)
  tendsto := by
    filter_upwards [τn.tendsto, σn.tendsto] with ω hτ hσ using hτ.min hσ

@[simp]
lemma inf_seq (τn : DiscreteApproxSequence 𝓕 τ μ) (σn : DiscreteApproxSequence 𝓕 σ μ) (n : ℕ)
    (ω : Ω) :
    (τn.inf σn).seq n ω = min (τn.seq n ω) (σn.seq n ω) :=
  (rfl)

/-- The minimum of a discrete approximation sequence of `τ` with a constant `c` which bounds `τ`
is a discrete approximation sequence of `τ`, bounded by `c`. -/
def infConst (τn : DiscreteApproxSequence 𝓕 τ μ) {c : WithTop ι} (hτc : ∀ ω, τ ω ≤ c) :
    DiscreteApproxSequence 𝓕 τ μ :=
  ofEq (τn.inf (const 𝓕 μ c)) (inf_eq_left.2 hτc)

@[simp]
lemma infConst_seq (τn : DiscreteApproxSequence 𝓕 τ μ) {c : WithTop ι} (hτc : ∀ ω, τ ω ≤ c)
    (n : ℕ) (ω : Ω) :
    (τn.infConst hτc).seq n ω = min (τn.seq n ω) c :=
  (rfl)

lemma infConst_seq_le (τn : DiscreteApproxSequence 𝓕 τ μ) {c : WithTop ι} (hτc : ∀ ω, τ ω ≤ c)
    (n : ℕ) (ω : Ω) :
    (τn.infConst hτc).seq n ω ≤ c :=
  min_le_right _ _

/-! The discrete approximation sequences of a fixed random time `τ` form a meet-semilattice, for
the pointwise order of the sequences. -/

instance : LE (DiscreteApproxSequence 𝓕 τ μ) := ⟨fun τn τn' ↦ τn.seq ≤ τn'.seq⟩

instance : LT (DiscreteApproxSequence 𝓕 τ μ) := ⟨fun τn τn' ↦ τn.seq < τn'.seq⟩

instance : Min (DiscreteApproxSequence 𝓕 τ μ) := ⟨fun τn τn' ↦ ofEq (τn.inf τn') (inf_idem τ)⟩

lemma le_def {τn τn' : DiscreteApproxSequence 𝓕 τ μ} : τn ≤ τn' ↔ τn.seq ≤ τn'.seq := Iff.rfl

lemma lt_def {τn τn' : DiscreteApproxSequence 𝓕 τ μ} : τn < τn' ↔ τn.seq < τn'.seq := Iff.rfl

@[simp]
lemma min_seq (τn τn' : DiscreteApproxSequence 𝓕 τ μ) (n : ℕ) (ω : Ω) :
    (τn ⊓ τn').seq n ω = min (τn.seq n ω) (τn'.seq n ω) :=
  (rfl)

instance : SemilatticeInf (DiscreteApproxSequence 𝓕 τ μ) :=
  Function.Injective.semilatticeInf DiscreteApproxSequence.seq
    (fun _ _ h ↦ DiscreteApproxSequence.ext h) Iff.rfl Iff.rfl
    fun τn τn' ↦ by ext n ω; exact min_seq τn τn' n ω

/-- **Convergence of stopped values along a discrete approximation sequence.** For a process with
almost surely right-continuous paths, `X_{τₙ} → X_τ` almost surely. -/
theorem tendsto_stoppedValue [Nonempty ι] (τn : DiscreteApproxSequence 𝓕 τ μ) {E : Type*}
    [TopologicalSpace E] {X : ι → Ω → E} (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (τn.seq n) ω) atTop (𝓝 (stoppedValue X τ ω)) := by
  filter_upwards [τn.tendsto, hX] with ω hτn hXω
  by_cases hτ : τ ω = ⊤
  · -- at an infinite time, every term of the sequence is infinite
    have h_top n : τn.seq n ω = ⊤ := top_le_iff.1 (hτ ▸ τn.le n ω)
    simp only [stoppedValue, h_top, hτ]
    exact tendsto_const_nhds
  · exact tendsto_stoppedValue_of_tendsto_of_le X hτ hτn
      (.of_forall fun n ↦ τn.le n ω) (continuousWithinAt_Ioi_iff_Ici.1 (hXω _))

end DiscreteApproxSequence

/-- A discrete approximation sequence of a stopping time, chosen when the filtration is
approximable. -/
noncomputable def _root_.MeasureTheory.IsStoppingTime.discreteApproxSequence
    [Approximable 𝓕 μ] (hτ : IsStoppingTime 𝓕 τ) : DiscreteApproxSequence 𝓕 τ μ :=
  (Approximable.nonempty_discreteApproxSequence τ hτ).some

section DenseCeil

variable [OrderBot ι] [SecondCountableTopology ι]

variable (μ) in
/-- The discrete approximation sequence `(denseFinset ι n).ceil ∘ τ` of a stopping time `τ`. It
has finite range and converges to `τ` at every point. -/
noncomputable def _root_.MeasureTheory.IsStoppingTime.denseCeilApproxSequence
    (hτ : IsStoppingTime 𝓕 τ) : DiscreteApproxSequence 𝓕 τ μ where
  seq n := (denseFinset ι n).ceil ∘ τ
  isStoppingTime _ := hτ.ceil _
  countable n := ((denseFinset ι n).finite_range_ceil_comp τ).countable
  antitone _ _ hmn ω := Finset.ceil_le_ceil_of_subset (denseFinset_mono ι hmn) (τ ω)
  le _ ω := Finset.le_ceil _ (τ ω)
  tendsto := ae_of_all _ fun ω ↦ Finset.tendsto_ceil (fun _ ↦ eventually_mem_denseFinset) (τ ω)

@[simp]
lemma _root_.MeasureTheory.IsStoppingTime.denseCeilApproxSequence_seq
    (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    (hτ.denseCeilApproxSequence μ).seq n = (denseFinset ι n).ceil ∘ τ :=
  (rfl)

/-- The approximation `(denseFinset ι n).ceil ∘ τ` has finite range. -/
lemma _root_.MeasureTheory.IsStoppingTime.finite_range_denseCeilApproxSequence_seq
    (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    (Set.range ((hτ.denseCeilApproxSequence μ).seq n)).Finite :=
  (denseFinset ι n).finite_range_ceil_comp τ

/-- The approximation `(denseFinset ι n).ceil ∘ τ` converges to `τ` at every point. -/
lemma _root_.MeasureTheory.IsStoppingTime.tendsto_denseCeilApproxSequence_seq
    (hτ : IsStoppingTime 𝓕 τ) (ω : Ω) :
    Tendsto (fun n ↦ (hτ.denseCeilApproxSequence μ).seq n ω) atTop (𝓝 (τ ω)) :=
  Finset.tendsto_ceil (fun _ ↦ eventually_mem_denseFinset) (τ ω)

/-- **A second-countable index with a least element is approximable**, for every filtration and
every measure: this covers `ℕ`, `ℝ≥0`, closed intervals of `ℝ` and finite chains. -/
instance approximable_of_secondCountableTopology : Approximable 𝓕 μ :=
  ⟨fun _ hτ ↦ ⟨hτ.denseCeilApproxSequence μ⟩⟩

end DenseCeil

end TauCeti
