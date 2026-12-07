/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.PositionSpace.Packing
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The near-triple estimate

The near-triple set `I` collects the weakly separated configurations with all positions in a set
`K`, velocities in the ball `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2`, and a particle `i` that has two other
particles `j` and `k` within distance `ε + η`. Its volume is of order `η²`:

`λ_N(I) ≤ N³ μ_X(K)^(N - 2) (ω_d ((ε + η)^d - ε^d))² vol(B^(dN)_R)`.

This is the estimate of three particles close to one another in Gallagher, Saint-Raymond and
Texier, *From Newton to Boltzmann*, Lemma 4.1.1, which drives the short-time steps of Alexander's
theorem. The proof shears the positions of `j` and `k` by the position of `i`
(`TauCeti.measurePreserving_update_sub`), which carries the configurations with a given triple
`(i, j, k)` into a box whose sides at `j` and `k` are the shell `ε ≤ ‖y‖ ≤ ε + η` and whose other
sides are `K`, and then sums over the at most `N³` triples.

## Main definitions

* `TauCeti.HardSphere.nearTripleSet`: the near-triple set `I`.

## Main results

* `TauCeti.HardSphere.pi_nearTripleSet_le`: the estimate for a product of an invariant position
  measure and any σ-finite velocity measure, with the shell volume left unevaluated.
* `TauCeti.HardSphere.volume_nearTripleSet_le`: the estimate of Lemma 4.1.1 in a flat position
  space with diameter `ε > 0` and `ε + η` below the injectivity radius, where the shell has the
  volume `ω_d ((ε + η)^d - ε^d)` (`TauCeti.HardSphere.FlatPositionSpace.volume_shell`) and the
  velocity ball is a Euclidean ball of dimension `N d` (`TauCeti.volume_sum_norm_sq_le`).
-/

public section

open _root_.HardSphere Function MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.HardSphere

section Def

variable {X V : Type*} [PseudoMetricSpace X] [Norm V]

/-- The configurations of the closed hard-core set with positions in `K`, velocities in the ball
`∑ i, ‖v i‖ ^ 2 ≤ R ^ 2`, and a particle `i` with two other particles `j ≠ k` at distance at most
`ε + η` from it. -/
def nearTripleSet (ε η R : ℝ) (K : Set X) (N : ℕ) : Set (Fin N → X × V) :=
  {Z | Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      dist (Z i).1 (Z j).1 ≤ ε + η ∧ dist (Z i).1 (Z k).1 ≤ ε + η}

@[simp]
theorem mem_nearTripleSet_iff {ε η R : ℝ} {K : Set X} {N : ℕ} {Z : Fin N → X × V} :
    Z ∈ nearTripleSet ε η R K N ↔
      Z ∈ hardCoreSet ε N ∧ (∀ l, (Z l).1 ∈ K) ∧ ∑ l, ‖(Z l).2‖ ^ 2 ≤ R ^ 2 ∧
        ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          dist (Z i).1 (Z j).1 ≤ ε + η ∧ dist (Z i).1 (Z k).1 ≤ ε + η :=
  Iff.rfl

/-- With at most two particles there is no triple of distinct labels, so the near-triple set is
empty. -/
theorem nearTripleSet_eq_empty_of_le_two {ε η R : ℝ} {K : Set X} {N : ℕ} (hN : N ≤ 2) :
    (nearTripleSet ε η R K N : Set (Fin N → X × V)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro Z ⟨-, -, -, i, j, k, hij, hik, hjk, -⟩
  rw [Ne, Fin.ext_iff] at hij hik hjk
  omega

end Def

section Estimate

variable {X V : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ] [μ.IsAddRightInvariant]
  [Norm V] [MeasurableSpace V] (ν : Measure V) [SigmaFinite ν]

/-- **The near-triple estimate.** For a right-invariant position measure `μ` and any σ-finite
velocity measure `ν`, the near-triple set has product measure at most `N³` times
`μ K ^ (N - 2)`, the squared measure of the shell `ε ≤ ‖y‖ ≤ ε + η`, and the measure of the
velocity ball. -/
theorem pi_nearTripleSet_le (ε η R : ℝ) (K : Set X) (N : ℕ) :
    Measure.pi (fun _ : Fin N ↦ μ.prod ν) (nearTripleSet ε η R K N) ≤
      N ^ 3 * μ K ^ (N - 2) * μ {y | ε ≤ ‖y‖ ∧ ‖y‖ ≤ ε + η} ^ 2 *
        Measure.pi (fun _ : Fin N ↦ ν) {v | ∑ l, ‖v l‖ ^ 2 ≤ R ^ 2} := by
  set S : Set X := {y | ε ≤ ‖y‖ ∧ ‖y‖ ≤ ε + η}
  let Q : Fin N → Fin N → Fin N → Set (Fin N → X) := fun i j k ↦
    {x | i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ l, x l ∈ K) ∧ x j - x i ∈ S ∧ x k - x i ∈ S}
  have hQ (i j k : Fin N) : Measure.pi (fun _ ↦ μ) (Q i j k) ≤ μ K ^ (N - 2) * μ S ^ 2 := by
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨hij, hik, hjk⟩ := h
      simpa [Q, hij, hik, hjk] using pi_sub_mem_sub_mem_le μ hij hik hjk K S
    · have : Q i j k = ∅ := by
        ext x
        simp only [Q, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp [this]
  have hP : Measure.pi (fun _ ↦ μ) (⋃ i, ⋃ j, ⋃ k, Q i j k) ≤
      N ^ 3 * μ K ^ (N - 2) * μ S ^ 2 := by
    calc _ ≤ ∑ i, ∑ j, ∑ k, Measure.pi (fun _ ↦ μ) (Q i j k) :=
          (measure_iUnion_fintype_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (measure_iUnion_fintype_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
              measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ∑ _k : Fin N, μ K ^ (N - 2) * μ S ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ hQ i j k
      _ = N ^ 3 * μ K ^ (N - 2) * μ S ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let e := MeasurableEquiv.arrowProdEquivProdArrow X V (Fin N)
  have he := measurePreserving_arrowProdEquivProdArrow X V (Fin N) (fun _ ↦ μ) (fun _ ↦ ν)
  have hsub : nearTripleSet ε η R K N ⊆
      e ⁻¹' ((⋃ i, ⋃ j, ⋃ k, Q i j k) ×ˢ {v : Fin N → V | ∑ l, ‖v l‖ ^ 2 ≤ R ^ 2}) := by
    rintro Z ⟨hZ, hK, hR, i, j, k, hij, hik, hjk, hj, hk⟩
    have hshell {a b : Fin N} (hab : a ≠ b) (h : dist (Z a).1 (Z b).1 ≤ ε + η) :
        (Z b).1 - (Z a).1 ∈ S := by
      simp only [S, mem_ofPred_eq, ← dist_eq_norm, dist_comm (Z b).1]
      exact ⟨mem_hardCoreSet_iff.1 hZ hab, h⟩
    refine ⟨mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, ?_⟩⟩⟩, hR⟩
    exact ⟨hij, hik, hjk, hK, hshell hij hj, hshell hik hk⟩
  calc _ ≤ _ := measure_mono hsub
    _ = _ := he.measure_preimage_equiv _
    _ = _ := Measure.prod_prod _ _
    _ ≤ _ := mul_le_mul_left hP _

end Estimate

open FlatPositionSpace in
/-- **The near-triple estimate** (Gallagher, Saint-Raymond and Texier, Lemma 4.1.1). In a flat
position space, for a diameter `ε > 0` with `ε + η` below the injectivity radius and `R ≥ 0`,

`λ_N(I) ≤ N³ μ_X(K)^(N - 2) (ω_d ((ε + η)^d - ε^d))² ω_(N d) R^(N d)`,

where the last two factors are the volume of the velocity ball `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2`. -/
theorem volume_nearTripleSet_le {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasureSpace X] [BorelSpace X] [FlatPositionSpace d X] {ε η R : ℝ} (hε : 0 < ε)
    (hρ : ENNReal.ofReal (ε + η) < radius d X) (hR : 0 ≤ R) (K : Set X) (N : ℕ) :
    volume (nearTripleSet ε η R K N : Set (Fin N → X × EuclideanSpace ℝ (Fin d))) ≤
      N ^ 3 * volume K ^ (N - 2) *
        (unitBallVolume d * ENNReal.ofReal ((ε + η) ^ d - ε ^ d)) ^ 2 *
          (unitBallVolume (N * d) * ENNReal.ofReal R ^ (N * d)) := by
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have hshell : volume {y : X | ε ≤ ‖y‖ ∧ ‖y‖ ≤ ε + η} ≤
      unitBallVolume d * ENNReal.ofReal ((ε + η) ^ d - ε ^ d) := by
    by_cases hη : 0 ≤ η
    · simpa only [sub_zero] using
        (volume_shell (d := d) (0 : X) hε.le (le_add_of_nonneg_right hη) hρ (.inr hε)).le
    · -- For `η < 0` the shell is empty.
      have hempty : {y : X | ε ≤ ‖y‖ ∧ ‖y‖ ≤ ε + η} = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hη (by linarith [hy.1, hy.2])
      simp [hempty]
  have hball := volume_sum_norm_sq_le (ι := Fin N) (κ := Fin d) hR
  rw [Fintype.card_fin, Fintype.card_fin] at hball
  refine (pi_nearTripleSet_le volume volume ε η R K N).trans ?_
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hshell 2)) hball.le

end TauCeti.HardSphere
