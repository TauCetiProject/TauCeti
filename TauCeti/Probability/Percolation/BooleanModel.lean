/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import Mathlib.Order.KonigLemma
import TauCeti.Probability.PointProcess.Finite.PointMeasure
import TauCeti.Topology.Constructions.Pi

/-!
# Percolation of the Boolean model

The Boolean model of a configuration `γ` of points in a metric space places a closed ball of
radius `r` around every point of `γ`. Here it *percolates*, `TauCeti.Percolates r γ`, if there
is an infinite sequence of distinct atoms of `γ` with consecutive distances at most `2r`: an
infinite path in the intersection graph of the balls. In `ℝ^d`, for a locally finite
configuration, this happens exactly when the union of the balls has an unbounded connected
component (König's lemma for the locally finite intersection graph). In a general metric space,
whose closed balls need not be connected, the chain form is the definition.

The percolation threshold `criticalIntensityAt d r` of the Poisson Boolean model in `ℝ^d` is the
infimum, in `ℝ≥0∞`, of the intensities `z` at which a Poisson point process with intensity
`z • volume` percolates with positive probability; it is `∞` when no intensity percolates.
`criticalIntensity d` is the threshold for radius `1/2`.

## Main definitions

* `TauCeti.Percolates r γ`: an infinite chain of distinct atoms of `γ` with steps at
  most `2r`.
* `TauCeti.criticalIntensityAt d r`, `TauCeti.criticalIntensity d`: the
  percolation thresholds.

## Main results

* `TauCeti.measurableSet_percolates`: in a proper metric space with its Borel
  σ-algebra, percolation is a measurable event. It is the union over `R₀ ∈ ℕ` of the events that
  for every `m` some chain of `m + 1` distinct atoms starts in the closed ball of radius `R₀`
  about a base point; each is read off the finite configuration of the atoms in a ball, and the
  converse uses König's lemma (`exists_seq_forall_proj_of_forall_finite`).
* `TauCeti.Percolates.mono_radius`, `TauCeti.Percolates.mono`:
  percolation is monotone in the radius and in the configuration (adding atoms).
* `TauCeti.not_percolates_of_nonpos`,
  `TauCeti.not_percolates_of_measure_univ_ne_top`,
  `TauCeti.not_percolates_of_subsingleton`: there is no percolation for `r ≤ 0`, for a
  configuration of finite total mass, or in a space with at most one point.
* `TauCeti.percolates_restrict_compl_iff`: removing the atoms in a set of finite mass, such as a
  compact set, does not change percolation.
* `TauCeti.Percolates.pos`: in a metric space only a positive radius percolates.
* `TauCeti.criticalIntensityAt_le`, `TauCeti.le_criticalIntensityAt`: the threshold as an
  infimum.
* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_eq_zero_of_lt_criticalIntensityAt`:
  below the threshold a Poisson point process almost surely does not percolate.
* `TauCeti.criticalIntensityAt_antitone`: the threshold is antitone in the radius;
  it is `∞` when nothing percolates (`criticalIntensityAt_eq_top_of_forall_not_percolates`), so
  for `r ≤ 0` (`criticalIntensityAt_eq_top_of_nonpos`) and in dimension `0`
  (`criticalIntensityAt_zero_left`, `criticalIntensity_zero`).

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  the discussion before Proposition 5.13, p. 206.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §3.3.4, p. 92.
-/

public section

noncomputable section

open MeasureTheory Set Function
open TauCeti.Probability (IsPoissonPointProcess)
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

/-! ### The percolation event -/

section Percolates

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] {r r' : ℝ} {γ η : PointMeasure S}

/-- The Boolean model of `γ` with radius `r` *percolates*: there is an infinite sequence of
distinct atoms of `γ` with consecutive distances at most `2r`. In `ℝ^d`, for a locally finite
configuration, this says that the union of the closed balls of radius `r` about the points of
`γ` has an unbounded connected component. -/
def Percolates (r : ℝ) (γ : PointMeasure S) : Prop :=
  ∃ s : ℕ → S, Injective s ∧ (∀ n, (γ : Measure S) {s n} ≠ 0) ∧
    ∀ n, dist (s n) (s (n + 1)) ≤ 2 * r

theorem percolates_iff : Percolates r γ ↔ ∃ s : ℕ → S, Injective s ∧
    (∀ n, (γ : Measure S) {s n} ≠ 0) ∧ ∀ n, dist (s n) (s (n + 1)) ≤ 2 * r :=
  Iff.rfl

/-- Percolation is monotone in the radius. -/
theorem Percolates.mono_radius (hr : r ≤ r') (h : Percolates r γ) : Percolates r' γ := by
  obtain ⟨s, hs, hat, hstep⟩ := h
  exact ⟨s, hs, hat, fun n ↦ (hstep n).trans (by linarith)⟩

/-- Percolation is monotone in the configuration: adding atoms preserves it. -/
theorem Percolates.mono (hle : (γ : Measure S) ≤ η) (h : Percolates r γ) : Percolates r η := by
  obtain ⟨s, hs, hat, hstep⟩ := h
  exact ⟨s, hs, fun n ↦ (pos_iff_ne_zero.1 ((pos_iff_ne_zero.2 (hat n)).trans_le (hle _))),
    hstep⟩

/-- A configuration that percolates still percolates after superposing another one. -/
theorem Percolates.add_right (h : Percolates r γ) (η : PointMeasure S) :
    Percolates r (γ + η) :=
  h.mono (by rw [PointMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)

/-- A configuration that percolates still percolates after superposing another one. -/
theorem Percolates.add_left (h : Percolates r γ) (η : PointMeasure S) :
    Percolates r (η + γ) :=
  add_comm γ η ▸ h.add_right η

/-- In a space with at most one point there is no percolation. -/
theorem not_percolates_of_subsingleton [Subsingleton S] : ¬ Percolates r γ := by
  rintro ⟨s, hs, -⟩
  exact Nat.succ_ne_self 0 (hs (Subsingleton.elim _ _))

/-- The empty configuration does not percolate. -/
@[simp]
theorem not_percolates_zero : ¬ Percolates r (0 : PointMeasure S) := by
  simp [percolates_iff]

/-- Removing the atoms in a set `K` of finite mass does not change percolation: they are finitely
many, and an infinite chain of distinct atoms eventually leaves `K`. -/
@[simp]
theorem percolates_restrict_compl_iff [MeasurableSingletonClass S] {K : Set S}
    (hK : (γ : Measure S) K ≠ ∞) : Percolates r (γ.restrict Kᶜ) ↔ Percolates r γ := by
  refine ⟨fun h ↦ h.mono ?_, fun h ↦ ?_⟩
  · rw [PointMeasure.toMeasure_restrict]
    exact Measure.restrict_le_self
  obtain ⟨s, hs, hat, hstep⟩ := percolates_iff.1 h
  -- Only finitely many terms of the chain are atoms in `K`.
  have hfin : {n | s n ∈ K}.Finite :=
    ((γ.isIntegerValued.finite_inter_positiveSingletons hK).preimage hs.injOn).subset
      fun n hn ↦ ⟨hn, (Measure.mem_positiveSingletons_iff _ _).2 (hat n)⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine percolates_iff.2 ⟨fun n ↦ s (N + 1 + n), hs.comp (add_right_injective _), fun n ↦ ?_,
    fun n ↦ hstep (N + 1 + n)⟩
  have hK' : s (N + 1 + n) ∈ Kᶜ := fun h ↦ by have := hN h; omega
  rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_mem hK']
  exact hat _

/-- A configuration of finite total mass, that is, with finitely many points, does not
percolate. -/
theorem not_percolates_of_measure_univ_ne_top [MeasurableSingletonClass S]
    (hγ : (γ : Measure S) univ ≠ ∞) : ¬ Percolates r γ := by
  rw [← percolates_restrict_compl_iff hγ, compl_univ, PointMeasure.restrict_empty]
  exact not_percolates_zero

end Percolates

section MetricSpace

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] {r : ℝ} {γ : PointMeasure S}

/-- Only a positive radius can percolate: distinct atoms are at positive distance. -/
theorem Percolates.pos (h : Percolates r γ) : 0 < r := by
  obtain ⟨s, hs, -, hstep⟩ := h
  have := dist_pos.2 (hs.ne (Nat.succ_ne_self 0).symm)
  linarith [hstep 0]

/-- There is no percolation for a radius `r ≤ 0`. -/
theorem not_percolates_of_nonpos (hr : r ≤ 0) : ¬ Percolates r γ :=
  fun h ↦ (h.pos.trans_le hr).false

/-! ### Measurability -/

omit [MeasurableSpace S] in
/-- A chain of `m + 1` distinct points with steps at most `2r` that starts within distance `R₀`
of `x₀`. -/
private def IsStepChain (r : ℝ) (x₀ : S) (R₀ : ℝ) {m : ℕ} (c : Fin (m + 1) → S) : Prop :=
  Injective c ∧ dist (c 0) x₀ ≤ R₀ ∧
    ∀ k (hk : k < m), dist (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩) ≤ 2 * r

omit [MeasurableSpace S] in
/-- The points of a chain are distinct. -/
private theorem IsStepChain.injective {x₀ : S} {R₀ : ℝ} {m : ℕ} {c : Fin (m + 1) → S}
    (hc : IsStepChain r x₀ R₀ c) : Injective c :=
  hc.1

omit [MeasurableSpace S] in
/-- A chain starts within distance `R₀` of `x₀`. -/
private theorem IsStepChain.dist_start {x₀ : S} {R₀ : ℝ} {m : ℕ} {c : Fin (m + 1) → S}
    (hc : IsStepChain r x₀ R₀ c) : dist (c 0) x₀ ≤ R₀ :=
  hc.2.1

omit [MeasurableSpace S] in
/-- Consecutive points of a chain are at distance at most `2r`. -/
private theorem IsStepChain.dist_step {x₀ : S} {R₀ : ℝ} {m : ℕ} {c : Fin (m + 1) → S}
    (hc : IsStepChain r x₀ R₀ c) (k : ℕ) (hk : k < m) :
    dist (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩) ≤ 2 * r :=
  hc.2.2 k hk

omit [MeasurableSpace S] in
/-- A chain stays within distance `R₀ + m ⌈2r⌉` of `x₀`. -/
private theorem IsStepChain.dist_le {x₀ : S} {R₀ : ℝ} {m : ℕ} {c : Fin (m + 1) → S}
    (hc : IsStepChain r x₀ R₀ c) (i : Fin (m + 1)) :
    dist (c i) x₀ ≤ R₀ + m * ⌈2 * r⌉₊ := by
  have hK := Nat.le_ceil (2 * r)
  have key : ∀ k (hk : k < m + 1), dist (c ⟨k, hk⟩) x₀ ≤ R₀ + k * ⌈2 * r⌉₊ := by
    intro k hk
    induction k with
    | zero => simpa using hc.dist_start
    | succ k ih =>
      have h1 := dist_triangle (c ⟨k + 1, hk⟩) (c ⟨k, by omega⟩) x₀
      have h2 := hc.dist_step k (by omega)
      rw [dist_comm] at h2
      push_cast
      linarith [ih (by omega)]
  refine (key i i.isLt).trans ?_
  have : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  nlinarith

variable [ProperSpace S] [BorelSpace S]

/-- Percolation in chain form with a base point: some ball about `x₀` contains starting points of
chains of distinct atoms of every length. The converse direction is König's lemma. -/
private theorem percolates_iff_forall_exists_isStepChain (x₀ : S) :
    Percolates r γ ↔ ∃ R₀ : ℕ, ∀ m : ℕ, ∃ c : Fin (m + 1) → S,
      IsStepChain r x₀ R₀ c ∧ ∀ i, (γ : Measure S) {c i} ≠ 0 := by
  constructor
  · rintro ⟨s, hs, hat, hstep⟩
    refine ⟨⌈dist (s 0) x₀⌉₊, fun m ↦ ⟨fun i ↦ s i, ⟨fun i j h ↦ Fin.ext (hs h), ?_,
      fun k _ ↦ hstep k⟩, fun i ↦ hat i⟩⟩
    exact Nat.le_ceil _
  rintro ⟨R₀, hR₀⟩
  -- The chains of length `m + 1` of atoms form a finite nonempty inverse system.
  let α : ℕ → Type _ := fun m ↦
    {c : Fin (m + 1) → S // IsStepChain r x₀ R₀ c ∧ ∀ i, (γ : Measure S) {c i} ≠ 0}
  let π : {i j : ℕ} → i ≤ j → α j → α i := fun hij c ↦
    ⟨c.val ∘ Fin.castLE (by omega), ⟨c.property.1.injective.comp (Fin.castLE_injective _),
      c.property.1.dist_start, fun k hk ↦ c.property.1.dist_step k (by omega)⟩,
      fun i ↦ c.property.2 _⟩
  have hfin : ∀ m, Finite (α m) := fun m ↦ by
    let F := Metric.closedBall x₀ (R₀ + m * ⌈2 * r⌉₊) ∩ (γ : Measure S).positiveSingletons
    have hF : (Set.pi univ fun _ : Fin (m + 1) ↦ F).Finite :=
      Set.Finite.pi fun _ ↦ γ.isIntegerValued.finite_inter_positiveSingletons
        (isCompact_closedBall x₀ _).measure_lt_top.ne
    have := hF.to_subtype
    exact Finite.of_injective (β := Set.pi univ fun _ : Fin (m + 1) ↦ F)
      (fun c ↦ ⟨c.val, fun i _ ↦ ⟨c.property.1.dist_le i,
        (Measure.mem_positiveSingletons_iff _ _).2 (c.property.2 i)⟩⟩)
      (fun c c' h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have : ∀ m, Nonempty (α m) := fun m ↦
    let ⟨c, hc⟩ := hR₀ m
    ⟨⟨c, hc⟩⟩
  -- `π` restricts a chain to an initial segment. Restricting to all of it, or in two steps, is
  -- `rfl`: `Fin.castLE` only changes the bound proof, so the composites reduce to `c.val` by
  -- unfolding and the structure eta rules of `Fin` and of the subtype.
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π (fun _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ rfl) fun i _ ↦ Set.toFinite _
  -- Each entry of the limit is the corresponding entry of every later chain.
  have hval : ∀ k m (hk : k < m + 1), (f m).val ⟨k, hk⟩ = (f k).val (Fin.last k) := by
    intro k m hk
    have h := congrArg (fun c : α k ↦ c.val (Fin.last k)) (hf (Nat.lt_succ_iff.1 hk))
    simpa [π, Fin.castLE, Fin.last] using h
  refine ⟨fun n ↦ (f n).val (Fin.last n), fun a b hab ↦ ?_, fun n ↦ (f n).property.2 _,
    fun n ↦ ?_⟩
  · simp only at hab
    rw [← hval a (a + b) (by omega), ← hval b (a + b) (by omega)] at hab
    simpa using (f (a + b)).property.1.injective hab
  · simp only
    rw [← hval n (n + 1) (by omega), ← hval (n + 1) (n + 1) (by omega)]
    exact (f (n + 1)).property.1.dist_step n (by omega)

/-- The chains of `m + 1` points of a finite configuration form a measurable set of
configurations. -/
private theorem measurableSet_setOf_exists_isStepChain (x₀ : S) (R₀ : ℝ) (m : ℕ) :
    MeasurableSet {F : Finset S | ∃ c : Fin (m + 1) → S, IsStepChain r x₀ R₀ c ∧ ∀ i, c i ∈ F} := by
  have hC : MeasurableSet {c : Fin (m + 1) → S | IsStepChain r x₀ R₀ c} := by
    simp only [IsStepChain, ofPred_and, ofPred_forall]
    -- Injectivity is an open condition, the distance bounds are closed ones.
    exact isOpen_setOf_injective.measurableSet.inter
      ((isClosed_le ((continuous_apply (A := fun _ ↦ S) 0).dist continuous_const)
        continuous_const).inter (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
          isClosed_le ((continuous_apply (A := fun _ ↦ S) _).dist
            (continuous_apply (A := fun _ ↦ S) _)) continuous_const)).measurableSet
  refine measurableSet_configMeasurableSpace_iff.2 fun n ↦ ?_
  -- A chain among the entries of a tuple `x` is `x ∘ σ` for some choice `σ` of indices.
  have : toConfig (n := n) ⁻¹' {F : Finset S | ∃ c : Fin (m + 1) → S, IsStepChain r x₀ R₀ c ∧
      ∀ i, c i ∈ F} =
        ⋃ σ : Fin (m + 1) → Fin n, (fun x ↦ x ∘ σ) ⁻¹' {c | IsStepChain r x₀ R₀ c} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_toConfig]
    constructor
    · rintro ⟨c, hc, hmem⟩
      choose σ hσ using hmem
      exact ⟨σ, by rwa [show x ∘ σ = c from funext hσ]⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨x ∘ σ, hσ, fun i ↦ ⟨σ i, rfl⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun σ ↦
    measurableSet_preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) hC

/-- In a proper metric space with its Borel σ-algebra, percolation of the Boolean model is a
measurable event. -/
theorem measurableSet_percolates (r : ℝ) : MeasurableSet {γ : PointMeasure S | Percolates r γ} := by
  obtain hS | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S
  · have : {γ : PointMeasure S | Percolates r γ} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun γ (h : Percolates r γ) ↦ by
        obtain ⟨s, -⟩ := h
        exact hS.elim (s 0)
    rw [this]
    exact MeasurableSet.empty
  -- The atoms of a chain of length `m + 1` from the ball of radius `R₀` lie in a fixed ball.
  have key : {γ : PointMeasure S | Percolates r γ} = ⋃ R₀ : ℕ, ⋂ m : ℕ,
      (fun γ : PointMeasure S ↦ (γ : Measure S).localConfig
        (Metric.closedBall x₀ (R₀ + m * ⌈2 * r⌉₊))) ⁻¹'
        {F : Finset S | ∃ c : Fin (m + 1) → S, IsStepChain r x₀ R₀ c ∧ ∀ i, c i ∈ F} := by
    ext γ
    simp only [mem_ofPred_eq, percolates_iff_forall_exists_isStepChain x₀, mem_iUnion,
      mem_iInter, mem_preimage]
    refine exists_congr fun R₀ ↦ forall_congr' fun m ↦ exists_congr fun c ↦
      and_congr_right fun hc ↦ forall_congr' fun i ↦ ?_
    rw [PointMeasure.mem_localConfig _ (isCompact_closedBall _ _).closure]
    exact ⟨fun h ↦ ⟨hc.dist_le i, h⟩, And.right⟩
  rw [key]
  exact MeasurableSet.iUnion fun R₀ ↦ MeasurableSet.iInter fun m ↦
    PointMeasure.measurable_localConfig Metric.isClosed_closedBall.measurableSet
      (measurableSet_setOf_exists_isStepChain x₀ R₀ m)

end MetricSpace

/-! ### The percolation threshold -/

section Threshold

variable {d : ℕ} {r r' : ℝ}

/-- The percolation threshold of the Poisson Boolean model in `ℝ^d` with radius `r`: the
infimum, in `ℝ≥0∞`, of the intensities `z` at which a Poisson point process with intensity
`z • volume` percolates with positive probability. It is `∞` when no intensity percolates. -/
def criticalIntensityAt (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  sInf (((↑) : ℝ≥0 → ℝ≥0∞) '' {z : ℝ≥0 | ∃ Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d))),
    IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume) ∧
      0 < Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates r γ}})

/-- The percolation threshold `z_d` of the Poisson Boolean model in `ℝ^d` with balls of radius
`1/2`. -/
def criticalIntensity (d : ℕ) : ℝ≥0∞ := criticalIntensityAt d (1 / 2)

theorem criticalIntensityAt_def (d : ℕ) (r : ℝ) : criticalIntensityAt d r =
    sInf (((↑) : ℝ≥0 → ℝ≥0∞) '' {z : ℝ≥0 | ∃ Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d))),
      IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume) ∧
        0 < Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates r γ}}) :=
  (rfl)

theorem criticalIntensity_def (d : ℕ) : criticalIntensity d = criticalIntensityAt d (1 / 2) :=
  (rfl)

/-- An intensity at which the Poisson Boolean model percolates with positive probability bounds
the threshold from above. -/
theorem criticalIntensityAt_le {z : ℝ≥0} {Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume))
    (hpos : 0 < Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates r γ}) :
    criticalIntensityAt d r ≤ z :=
  sInf_le ⟨z, ⟨Q, hQ, hpos⟩, rfl⟩

/-- A lower bound for every intensity at which the Poisson Boolean model percolates with positive
probability is a lower bound for the threshold. -/
theorem le_criticalIntensityAt {a : ℝ≥0∞}
    (h : ∀ (z : ℝ≥0) (Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))),
      IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume) →
        0 < Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates r γ} → a ≤ z) :
    a ≤ criticalIntensityAt d r :=
  le_sInf fun _ ⟨z, ⟨Q, hQ, hpos⟩, hz⟩ ↦ hz ▸ h z Q hQ hpos

/-- The percolation threshold is antitone in the radius. -/
theorem criticalIntensityAt_antitone : Antitone (criticalIntensityAt d) := fun _ _ hr ↦
  le_criticalIntensityAt fun _ _ hQ hpos ↦ criticalIntensityAt_le hQ
    (hpos.trans_le (measure_mono fun _ h ↦ Percolates.mono_radius hr h))

/-- If no configuration percolates, the threshold is `∞`. -/
theorem criticalIntensityAt_eq_top_of_forall_not_percolates
    (h : ∀ γ : PointMeasure (EuclideanSpace ℝ (Fin d)), ¬ Percolates r γ) :
    criticalIntensityAt d r = ∞ :=
  top_unique <| le_criticalIntensityAt fun _ _ _ hpos ↦ by
    simp [show {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates r γ} = ∅ from
      eq_empty_iff_forall_notMem.2 h] at hpos

/-- For a radius `r ≤ 0` the Boolean model never percolates, so the threshold is `∞`. -/
theorem criticalIntensityAt_eq_top_of_nonpos (hr : r ≤ 0) : criticalIntensityAt d r = ∞ :=
  criticalIntensityAt_eq_top_of_forall_not_percolates fun _ ↦ not_percolates_of_nonpos hr

/-- In dimension `0` the space is a point and nothing percolates, so the threshold is `∞`. -/
@[simp]
theorem criticalIntensityAt_zero_left (r : ℝ) : criticalIntensityAt 0 r = ∞ :=
  criticalIntensityAt_eq_top_of_forall_not_percolates fun _ ↦ not_percolates_of_subsingleton

/-- In dimension `0` the percolation threshold `z₀` is `∞`. -/
@[simp]
theorem criticalIntensity_zero : criticalIntensity 0 = ∞ :=
  criticalIntensityAt_zero_left _

end Threshold

end TauCeti

namespace TauCeti.Probability

/-- **The subcritical phase.** A Poisson point process in `ℝ^d` with intensity `z • volume`, where
`z` is below the threshold `criticalIntensityAt d r`, percolates with probability `0` for the
radius `r`. -/
theorem IsPoissonPointProcess.measure_percolates_eq_zero_of_lt_criticalIntensityAt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))} {z : ℝ≥0} {r : ℝ}
    (h : IsPoissonPointProcess P N ((z : ℝ≥0∞) • volume))
    (hz : (z : ℝ≥0∞) < criticalIntensityAt d r) : P {ω | Percolates r (N ω)} = 0 := by
  by_contra hne
  refine hz.not_ge (criticalIntensityAt_le h.map_id ?_)
  rw [Measure.map_apply h.measurable (measurableSet_percolates r)]
  exact pos_iff_ne_zero.2 hne

end TauCeti.Probability
