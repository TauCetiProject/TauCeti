/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Marginal
public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Dynamics.HardSphere.Configurations.Contact.Invariants
import TauCeti.Dynamics.HardSphere.PositionSpace.Measure

/-!
# Examples: marginals of two hard spheres

For a velocity density `g` let `W(Z) = g(v_0) g(v_1) 1_{|x_0 − x_1| ≥ ε}` be the density of two
hard spheres of diameter `ε` with independent velocities and no preferred position.

* **Excluded volume.** On the unit torus `𝕋^d` with `0 < ε < 1/2`, the first marginal of `W` is
  `g(v) (1 − ω_d ε^d) ∫ g`, with `ω_d ε^d` the volume of a ball of radius `ε`. Without the
  indicator it is `g(v) ∫ g`.
* **The second marginal** is `W` itself, so it vanishes when the two spheres have the same
  position, while the product `g(v_0) g(v_1)` need not.
* **The specular condition is needed for its inheritance.** In `ℝ²` with `ε = 1`, take
  `g(v) = exp(−|v|²)` for `|v| ≤ 1` and `g(v) = 0` otherwise. Then `W` is symmetric and vanishes off
  the hard-core set, but at the contact state `x_0 = (1, 0)`, `x_1 = 0`, `v_0 = (0, 9/10)`,
  `v_1 = (9/10, 0)` its second marginal is `exp(−81/50)`, and it is `0` at the scattered state,
  whose velocities are `(9/10, 9/10)` and `0`. For the full Gaussian `g(v) = exp(−|v|²)` every
  marginal satisfies the specular condition.
-/

public section

noncomputable section

open MeasureTheory Metric TauCeti.HardSphere HardSphere
open scoped ENNReal

namespace TauCeti.Examples.HardSphere.Marginal

section General

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] {ε : ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}

/-- The density `∏ i, g(v_i)` on the closed hard-core set. -/
def velocityDensity (ε : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (Fin N → X × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
  (hardCoreSet ε N).indicator fun Z ↦ ∏ i, g (Z i).2

theorem velocityDensity_of_mem {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hZ : Z ∈ hardCoreSet ε N) : velocityDensity ε g Z = ∏ i, g (Z i).2 :=
  Set.indicator_of_mem hZ _

theorem velocityDensity_of_notMem {Z : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hZ : Z ∉ hardCoreSet ε N) : velocityDensity ε g Z = 0 :=
  Set.indicator_of_notMem hZ _

theorem velocityDensity_comp_perm (τ : Equiv.Perm (Fin N))
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) :
    velocityDensity ε g (Z ∘ τ) = velocityDensity ε g Z := by
  by_cases hZ : Z ∈ hardCoreSet ε N
  · rw [velocityDensity_of_mem hZ, velocityDensity_of_mem ((comp_mem_hardCoreSet_iff τ Z).2 hZ)]
    exact Equiv.prod_comp τ fun i ↦ g (Z i).2
  · rw [velocityDensity_of_notMem hZ,
      velocityDensity_of_notMem fun h ↦ hZ ((comp_mem_hardCoreSet_iff τ Z).1 h)]

end General

section Torus

variable {d : ℕ} {ε : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}

/-- **Check: excluded volume.** On the unit torus the first marginal of the density
`g(v_0) g(v_1)` on the hard-core set of diameter `ε < 1/2` is `g(v) (1 − ω_d ε^d) ∫ g`. -/
theorem finMarginal_one_velocityDensity (hε : ε < 1 / 2) (hg : Measurable g)
    (Z : Fin 1 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume one_le_two (velocityDensity (N := 2) ε g) Z =
      g (Z 0).2 * (1 - volume (ball (0 : EuclideanSpace ℝ (Fin d)) ε)) * ∫⁻ v, g v := by
  have := FlatPositionSpace.secondCountableTopology_of_cover (d := d) (X := UnitFlatTorus d)
  have := FlatPositionSpace.sigmaFinite_volume (d := d) (X := UnitFlatTorus d)
  have : IsProbabilityMeasure (volume : Measure (UnitFlatTorus d)) := ⟨UnitFlatTorus.volume_univ⟩
  have hW : Measurable (velocityDensity (N := 2) (X := UnitFlatTorus d) ε g) :=
    Measurable.indicator (by fun_prop) (isClosed_hardCoreSet ε 2).measurableSet
  have hball : volume (ball (Z 0).1 ε)ᶜ = 1 - volume (ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
    rw [prob_compl_eq_one_sub measurableSet_ball, FlatPositionSpace.volume_ball_eq (d := d)]
    rcases d.eq_zero_or_pos with rfl | hd
    · rw [LatticeTorus.radius_eq, (LatticeTorus.injectivityRadius_eq_top_iff _).2 rfl]
      exact le_top
    · rw [UnitFlatTorus.radius_eq hd]
      exact ENNReal.ofReal_le_ofReal hε.le
  have hsnoc (y : UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) :
      velocityDensity ε g (Fin.snoc Z y : Fin 2 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) =
        (ball (Z 0).1 ε)ᶜ.indicator (fun _ ↦ g (Z 0).2) y.1 * g y.2 := by
    have h0 : (Fin.snoc Z y : Fin 2 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) 0 = Z 0 := rfl
    have h1 : (Fin.snoc Z y : Fin 2 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) 1 = y := rfl
    have hiff : (Fin.snoc Z y : Fin 2 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) ∈
        hardCoreSet ε 2 ↔ y.1 ∈ (ball (Z 0).1 ε)ᶜ := by
      rw [mem_hardCoreSet_iff, Set.mem_compl_iff, mem_ball, not_lt]
      refine ⟨fun h ↦ by simpa [h0, h1] using h (show (1 : Fin 2) ≠ 0 by decide),
        fun h i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [h0, h1, dist_comm] using h
      · simpa [h0, h1] using h
      · exact absurd rfl hij
    by_cases hy : y.1 ∈ (ball (Z 0).1 ε)ᶜ
    · rw [velocityDensity_of_mem (hiff.2 hy), Set.indicator_of_mem hy, Fin.prod_univ_two, h0, h1]
    · rw [velocityDensity_of_notMem (mt hiff.1 hy), Set.indicator_of_notMem hy, zero_mul]
  rw [finMarginal_eq_lintegral_finMarginal_succ hW one_lt_two]
  change ∫⁻ y, finMarginal volume le_rfl (velocityDensity (N := 2) ε g) (Fin.snoc Z y) = _
  simp only [finMarginal_self, hsnoc]
  rw [Measure.volume_eq_prod, lintegral_prod_mul
    (measurable_const.indicator measurableSet_ball.compl).aemeasurable hg.aemeasurable,
    lintegral_indicator_const measurableSet_ball.compl, hball]

/-- **Non-example: without the indicator** the first marginal is `g(v) ∫ g`. -/
theorem finMarginal_one_prod (hg : Measurable g)
    (Z : Fin 1 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)) :
    finMarginal volume one_le_two (fun Z : Fin 2 → _ ↦ ∏ i, g (Z i).2) Z =
      g (Z 0).2 * ∫⁻ v, g v := by
  have := FlatPositionSpace.sigmaFinite_volume (d := d) (X := UnitFlatTorus d)
  have hint : ∫⁻ y : UnitFlatTorus d × EuclideanSpace ℝ (Fin d), g y.2 = ∫⁻ v, g v := by
    simpa [Measure.volume_eq_prod] using
      lintegral_prod_mul (μ := (volume : Measure (UnitFlatTorus d))) (ν := volume)
        (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hg.aemeasurable
  refine (finMarginal_prod (μ := volume)
    (g := fun z : UnitFlatTorus d × EuclideanSpace ℝ (Fin d) ↦ g z.2) (by fun_prop)
    one_le_two Z).trans ?_
  simp [hint]

/-- **Check: the second marginal vanishes at coinciding positions**, for `0 < ε`. -/
theorem finMarginal_two_velocityDensity_eq_zero (hε : 0 < ε)
    {Z : Fin 2 → UnitFlatTorus d × EuclideanSpace ℝ (Fin d)} (hZ : (Z 0).1 = (Z 1).1) :
    finMarginal volume le_rfl (velocityDensity (N := 2) ε g) Z = 0 := by
  refine finMarginal_eq_zero_of_notMem_hardCoreSet (fun _ h ↦ velocityDensity_of_notMem h) _
    fun h ↦ ?_
  have := mem_hardCoreSet_iff.1 h (show (0 : Fin 2) ≠ 1 by decide)
  exact absurd this (by simp [hZ, hε])

end Torus

section Specular

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The Gaussian `exp(−|v|²)`. -/
def gaussian (v : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))

/-- The Gaussian `exp(−|v|²)` cut off at speed `1`. -/
def cutGaussian : E → ℝ≥0∞ := (closedBall 0 1).indicator gaussian

/-- **Check: the Gaussian density satisfies the specular condition**, and so do all its
marginals. -/
theorem finMarginal_gaussian_contactScatter {N s : ℕ} (hs : s ≤ N) (Z : Fin s → E × E) :
    finMarginal volume hs (velocityDensity 1 gaussian) (contactScatter 2 1 Z) =
      finMarginal volume hs (velocityDensity 1 gaussian) Z := by
  have hprod (Z : Fin N → E × E) :
      ∏ i, gaussian (Z i).2 = ENNReal.ofReal (Real.exp (-∑ i, ‖(Z i).2‖ ^ 2)) := by
    simp only [gaussian]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib]
  refine finMarginal_contactScatter_of_hardCoreSet
    (fun _ h ↦ velocityDensity_of_notMem h)
    (fun Z hZ _ _ ↦ ?_) hs Z
  rw [velocityDensity_of_mem hZ, velocityDensity_of_mem
    ((mem_hardCoreSet_congr (contactScatter_fst 1 Z)).2 hZ), hprod, hprod,
    sum_norm_sq_contactScatter]

/-- Two spheres of diameter `1` at contact, at `(1, 0)` and `0`, with velocities `(0, 9/10)` and
`(9/10, 0)`. -/
def fastPair : Fin 2 → E × E := ![(!₂[1, 0], !₂[0, 9 / 10]), (0, !₂[9 / 10, 0])]

theorem fastPair_mem_hardCoreSet : fastPair ∈ hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_iff_norm]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fastPair, EuclideanSpace.norm_eq]

/-- The scattered velocities are `(9/10, 9/10)` and `0`. -/
theorem contactScatter_fastPair :
    (contactScatter 2 1 fastPair 0).2 = !₂[9 / 10, 9 / 10] ∧
      (contactScatter 2 1 fastPair 1).2 = 0 := by
  have hmem : s(0, 1) ∈ contactPairs 1 fastPair := by
    rw [mk_mem_contactPairs]
    exact ⟨by decide, by simp [fastPair, dist_eq_norm, EuclideanSpace.norm_eq]⟩
  have hM : IsContactMatching 1 fastPair := by
    have h : ∀ p ∈ contactPairs (1 : ℝ) fastPair, p = s(0, 1) := by
      intro p hp
      induction p using Sym2.ind with
      | mk i j =>
        have hij := (mk_mem_contactPairs.1 hp).1
        fin_cases i <;> fin_cases j <;> simp_all [Sym2.eq_swap]
    exact isContactMatching_of_subsingleton fun p hp q hq ↦ (h p hp).trans (h q hq).symm
  have hn : contactNormal 2 1 (fastPair 0).1 (fastPair 1).1 = (!₂[1, 0] : E) := by
    simp [fastPair]
  have h := contactScatter_pair (d := 2) hM hmem
  rw [hn, scatter_apply, Prod.mk.injEq] at h
  rw [h.1, h.2]
  constructor <;> ext i <;> fin_cases i <;> simp [fastPair, PiLp.inner_apply]

/-- **Non-example: symmetry, positivity and support do not give the specular condition.** The
second marginal of the density with the Gaussian cut off at speed `1` is `exp(−81/50)` at the
contact state `fastPair`. -/
theorem finMarginal_cutGaussian_fastPair :
    finMarginal volume le_rfl (velocityDensity 1 cutGaussian) fastPair =
      ENNReal.ofReal (Real.exp (-(81 / 50))) := by
  have h0 : ‖(!₂[0, 9 / 10] : E)‖ ^ 2 = 81 / 100 := by
    norm_num [EuclideanSpace.norm_sq_eq]
  have h1 : ‖(!₂[9 / 10, 0] : E)‖ ^ 2 = 81 / 100 := by
    norm_num [EuclideanSpace.norm_sq_eq]
  have hg {v : E} (hv : ‖v‖ ^ 2 = 81 / 100) :
      cutGaussian v = ENNReal.ofReal (Real.exp (-(81 / 100))) := by
    rw [cutGaussian, Set.indicator_of_mem, gaussian, hv]
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg v]
  rw [finMarginal_self, velocityDensity_of_mem fastPair_mem_hardCoreSet, Fin.prod_univ_two]
  change cutGaussian !₂[0, 9 / 10] * cutGaussian !₂[9 / 10, 0] = _
  rw [hg h0, hg h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

/-- At the scattered state the same marginal is `0`. -/
theorem finMarginal_cutGaussian_contactScatter_fastPair :
    finMarginal volume le_rfl (velocityDensity 1 cutGaussian) (contactScatter 2 1 fastPair) =
      0 := by
  have h : ‖(!₂[9 / 10, 9 / 10] : E)‖ ^ 2 = 81 / 50 := by
    norm_num [EuclideanSpace.norm_sq_eq]
  rw [finMarginal_self, velocityDensity_of_mem
    ((mem_hardCoreSet_congr (contactScatter_fst 1 fastPair)).2 fastPair_mem_hardCoreSet),
    Fin.prod_univ_two, contactScatter_fastPair.1, cutGaussian, Set.indicator_of_notMem, zero_mul]
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (!₂[9 / 10, 9 / 10] : E)]

end Specular

end TauCeti.Examples.HardSphere.Marginal
