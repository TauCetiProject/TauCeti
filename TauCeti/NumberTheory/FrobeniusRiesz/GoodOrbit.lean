/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.CyclicWindow
public import TauCeti.NumberTheory.FrobeniusRiesz.MarkedTile
public import TauCeti.NumberTheory.FrobeniusRiesz.OrbitProbability
public import TauCeti.NumberTheory.FrobeniusRiesz.TileGap
import TauCeti.Probability.Concentration.BernoulliWindow
import TauCeti.Probability.Concentration.ShortWindow
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.Basic

/-!
# The probability of a bad Frobenius orbit

An orbit fails the selection conditions if a short window has too many tops, a run of
complete tiles has no mark, or a long window has too many tops. Conditioning on a selected
position costs at most one trial in each counting bound and at most one tile in a run.
Each marked tile uses the parity of the full orbit, even when its width is odd.

The three events and their estimates follow Levent Alpöge's
`Formalism.G0.GoodOrbitIntervalTileCondition` and `Formalism.G0.TileConditionFailureProbBound`
in [`GoodOrbitIntervalTileCondition.lean`][alpoege], with variable Bernoulli rates.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SubspaceCounting/GoodOrbitIntervalTileCondition.lean
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.FrobeniusRiesz

/-- The marking rule for a flat tile of `2 * k + 1` cells of width `u`, starting at `start`
in the orbit. Read the entries in cell order and test `markedTile`. -/
def markedTileFlat (start k u : ℕ) : Set (Fin ((2 * k + 1) * u) → Bool) :=
  (fun x j i ↦ x (finProdFinEquiv (j, i))) ⁻¹' markedTile start k u

/-- Reshape a flat tile into cells to check whether it is marked. -/
@[simp] theorem mem_markedTileFlat {start k u : ℕ} {x : Fin ((2 * k + 1) * u) → Bool} :
    x ∈ markedTileFlat start k u ↔
      (fun j i ↦ x (finProdFinEquiv (j, i))) ∈ markedTile start k u := (Iff.rfl)

/-- The tile-product lower bound, for a complete tile in the orbit and cell width
`⌈δ⁻¹⌉₊`. Its occupied cells each have at least `⌊⌈δ⁻¹⌉₊ / 2⌋` eligible positions. -/
theorem markedTileMassBound_le_measureReal {n r : ℕ} (p : Fin n → unitInterval)
    (δ ω : unitInterval) (hupper : ∀ i, (p i : ℝ) ≤ δ)
    (hlower : ∀ i, (δ * ω : unitInterval) ≤ p i) :
    let u := ⌈(δ : ℝ)⁻¹⌉₊
    let w := (2 * (3 * r) + 1) * u
    ∀ t : Fin (n / w), markedTileMassBound r δ ω ≤
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
        ((fun x i ↦ x (completeTileEmbedding n w (t, i))) ⁻¹'
          markedTileFlat (t.val * w) (3 * r) u) := by
  intro u w t
  let e : Fin (2 * (3 * r) + 1) × Fin u ↪ Fin n :=
    (finProdFinEquiv.toEmbedding.trans (Function.Embedding.sectR t _)).trans
      (completeTileEmbedding n w)
  unfold markedTileFlat
  rw [← preimage_comp, Function.comp_def, markedTileMassBound_def]
  simpa only [e, Function.Embedding.trans_apply, Function.Embedding.sectR_apply,
    Equiv.toEmbedding_apply, Set.Icc.coe_mul, mul_left_comm (↑ω : ℝ) (↑δ : ℝ), mul_assoc] using
    le_measureReal_preimage_markedTile (t.val * w) e p δ (δ * ω)
      (fun j i ↦ hupper (e (j, i))) (fun j _ i _ ↦ hlower (e (j, i)))

/-- Joint gap estimate for the marking rules on one orbit, using the single-tile mass bound. -/
private theorem measureReal_selected_inter_unmarked_le {n r M : ℕ}
    (p : Fin n → unitInterval) (a : Fin n) (δ ω : unitInterval)
    (hupper : ∀ i, (p i : ℝ) ≤ δ) (hlower : ∀ i, (δ * ω : unitInterval) ≤ p i)
    (hM : M + 1 ≤ n / ((2 * (3 * r) + 1) * ⌈(δ : ℝ)⁻¹⌉₊)) :
    let u := ⌈(δ : ℝ)⁻¹⌉₊
    let w := (2 * (3 * r) + 1) * u
    (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
      ({x | x a = true} ∩ cyclicUnmarkedRun hM (fun t ↦ markedTileFlat (t.val * w) (3 * r) u)) ≤
      (p a : ℝ) * (n * (1 - markedTileMassBound r δ ω) ^ M) := by
  intro u w
  have hmark := markedTileMassBound_le_measureReal (r := r) p δ ω hupper hlower
  have hb := unitInterval.one_sub_nonneg δ
  have hq₀ : 0 ≤ markedTileMassBound r δ ω := by
    rw [markedTileMassBound_def]
    have hc (j : ℕ) : 0 ≤ (j : ℝ) * (ω : ℝ) * (δ : ℝ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) ω.prop.1) δ.prop.1
    exact mul_nonneg (pow_nonneg hb _) (pow_nonneg (mul_nonneg (hc _) (pow_nonneg hb _)) _)
  let q : unitInterval := ⟨markedTileMassBound r δ ω, hq₀,
    (hmark ⟨0, by omega⟩).trans measureReal_le_one⟩
  refine (measureReal_selected_inter_cyclicUnmarkedRun_le hM p a _ q hmark).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.div_le_self n w)) (pow_nonneg (unitInterval.one_sub_nonneg q) M))
    (p a).prop.1

/-- The event that some window of length `l` contains more than `k` selected positions. -/
private def excessTops {n : ℕ} (l k : ℕ) : Set (Fin n → Bool) :=
  {x | ∃ t : Fin n, k < ((t.cyclicWindow l).filter fun i ↦ x i = true).card}

/-- A bad sample violates a short-window cap `r - 1`, has a run of `M + 1` unmarked complete
tiles, or violates a long-window cap `N`. The tile cells have width `u`. -/
def badOrbit {n r u M : ℕ} (hM : M + 1 ≤ n / ((2 * (3 * r) + 1) * u))
    (L G N : ℕ) : Set (Fin n → Bool) :=
  excessTops L (r - 1) ∪ cyclicUnmarkedRun hM
    (fun t ↦ markedTileFlat (t.val * ((2 * (3 * r) + 1) * u)) (3 * r) u) ∪ excessTops G N

/-- Membership in the bad-orbit event, in terms of the two window counts and the tile gap. -/
@[simp] theorem mem_badOrbit {n r u M L G N : ℕ}
    (hM : M + 1 ≤ n / ((2 * (3 * r) + 1) * u)) {x : Fin n → Bool} :
    x ∈ badOrbit hM L G N ↔
      ((∃ t : Fin n, r - 1 < ((t.cyclicWindow L).filter fun i ↦ x i = true).card) ∨
        x ∈ cyclicUnmarkedRun hM (fun t ↦
          markedTileFlat (t.val * ((2 * (3 * r) + 1) * u)) (3 * r) u)) ∨
      (∃ t : Fin n, N < ((t.cyclicWindow G).filter fun i ↦ x i = true).card) := (Iff.rfl)

/-- Probability of the bad-orbit event jointly with the selection of a specified position.
The selection rates can vary between `δ * ω` and `δ`. The bound uses the short-window
subset count, the marked-tile gap, and a binomial tail for the long-window cap. -/
theorem measureReal_selected_inter_badOrbit_le {n r M L G N : ℕ}
    (p : Fin n → unitInterval) (a : Fin n) (δ ω : unitInterval)
    (hM : M + 1 ≤ n / ((2 * (3 * r) + 1) * ⌈(δ : ℝ)⁻¹⌉₊))
    (hupper : ∀ i, (p i : ℝ) ≤ δ) (hlower : ∀ i, (δ * ω : unitInterval) ≤ p i) :
    (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
      ({x | x a = true} ∩ badOrbit hM L G N) ≤
        (p a : ℝ) * badOrbitProbabilityBound n L r M G (N - 1) δ ω := by
  classical
  let μ := Measure.pi fun i ↦ bernoulliMeasure true false (p i)
  let E (i : Fin n) : Set (Fin n → Bool) := {x | x i = true}
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hX := iIndepFun_pi (μ := fun i ↦ bernoulliMeasure true false (p i)) (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id
  have hE : iIndepSet E μ :=
    hX.iIndepSet_preimage (s := fun _ ↦ {true}) fun _ ↦ measurableSet_singleton _
  have hprob (i : Fin n) : μ.real (E i) = (p i : ℝ) :=
    Probability.measureReal_pi_bernoulliMeasure_eval_eq_true p i
  have hcard (s : Fin n) (l : ℕ) : ((s.cyclicWindow l).erase a).card ≤ l :=
    (card_erase_le).trans (s.card_cyclicWindow_le l)
  let d : ℝ≥0 := ⟨δ, δ.prop.1⟩
  have hshort : μ.real (E a ∩ excessTops L (r - 1)) ≤
      (n : ℝ) * L.choose (r - 1) * (δ : ℝ) ^ (r - 1) * p a := by
    have h := hE.measureReal_inter_exists_lt_card_filter_mem_le a
      (fun t : Fin n ↦ t.cyclicWindow L) (fun t ↦ hcard t L) (p := d) (k := r - 1)
      (fun _ i _ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hprob,
          ENNReal.ofReal_le_coe]
        exact hupper i)
    have hd : (d : ℝ) = (δ : ℝ) := rfl
    rw [hprob, Fintype.card_fin, hd] at h
    convert h using 3
    ext x
    simp only [excessTops, mem_ofPred_eq]
    apply exists_congr
    intro t
    exact iff_of_eq (congrArg (fun s : Finset (Fin n) ↦ r - 1 < s.card)
      (filter_congr_decidable _ (fun i ↦ x i = true) _).symm)
  have hlong : μ.real (E a ∩ excessTops G N) ≤
      (p a : ℝ) * n * (binomial G δ).real (Ici (N - 1)) := by
    have h := hE.measureReal_inter_exists_card_filter_ge_le_binomial
      (fun _ ↦ MeasurableSet.of_discrete) a (univ : Finset (Fin n))
      (fun t ↦ t.cyclicWindow G) (δ := δ) (k := N)
      (fun t _ ↦ (@card_erase_le _ (t.cyclicWindow G) a (Classical.decEq _)).trans
        (t.card_cyclicWindow_le G))
      (fun _ _ i _ ↦ (hprob i).trans_le (hupper i))
    refine (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)).trans
      (by simpa only [card_univ, Fintype.card_fin, hprob] using h)
    rintro x ⟨ha, t, ht⟩
    refine ⟨ha, t, mem_univ _, ?_⟩
    convert ht.le using 2
    exact filter_congr_decidable _ (fun i ↦ x i = true) _
  have hgap := measureReal_selected_inter_unmarked_le p a δ ω hupper hlower hM
  unfold badOrbit
  rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left, badOrbitProbabilityBound_def]
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add (measureReal_union_le _ _) hlong).trans ?_
  nlinarith only [hshort, hgap]

/-- Conditional on a specified position being selected, the orbit failure probability is
bounded by the sum of the three bad-orbit terms. The conditional measure at a null selection
is zero. -/
theorem cond_measureReal_badOrbit_le {n r M L G N : ℕ}
    (p : Fin n → unitInterval) (a : Fin n) (δ ω : unitInterval)
    (hM : M + 1 ≤ n / ((2 * (3 * r) + 1) * ⌈(δ : ℝ)⁻¹⌉₊))
    (hupper : ∀ i, (p i : ℝ) ≤ δ) (hlower : ∀ i, (δ * ω : unitInterval) ≤ p i) :
    (cond (Measure.pi fun i ↦ bernoulliMeasure true false (p i)) {x | x a = true}).real
      (badOrbit hM L G N) ≤ badOrbitProbabilityBound n L r M G (N - 1) δ ω := by
  rw [cond_real_apply MeasurableSet.of_discrete,
    Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  by_cases h : (p a : ℝ) = 0
  · rw [h, div_zero, badOrbitProbabilityBound_def]
    have hb := (markedTileMassBound_le_measureReal (r := r) p δ ω hupper hlower
      ⟨0, by omega⟩).trans measureReal_le_one
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg δ.prop.1 _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hb) _)))
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  · rw [div_le_iff₀ (lt_of_le_of_ne (p a).prop.1 (Ne.symm h)), mul_comm]
    exact measureReal_selected_inter_badOrbit_le p a δ ω hM hupper hlower

end TauCeti.FrobeniusRiesz
