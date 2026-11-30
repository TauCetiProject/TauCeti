/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Action
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Total variation distance and uniform stationarity for group random walks

For an s-finite step law `μ` on a measurable group `G` and any left-invariant reference measure
`π`, left-translation invariance of total variation implies that the total variation distance from
`(μ.multiplicativeWalk ^ t) x` to `π` is independent of the starting point `x` and equals
`tvDist (μ.mconvPow t) π`. Consequently, the worst-case distance to `π` is
`tvDist (μ.mconvPow t) π / 2` (together with the `@[to_additive]` counterparts for `additiveWalk`).

When `G` is a finite group with measurable singletons, `Measure.uniformOfFinset Finset.univ` is
invariant for `μ.multiplicativeWalk`, and we record the point-mass and trivial-group distance
checks.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in *Probability on Discrete Structures*,
  Encyclopaedia of Mathematical Sciences, vol. 110, Springer, 2004, §2, pp. 263–271.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §2.6 and §4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- The total variation distance from the `t`-step multiplicative random walk started at `x` to a
left-invariant reference measure `π` does not depend on `x`, and equals the distance from
`μ.mconvPow t` to `π`. -/
@[to_additive tvDist_additiveWalk_pow /-- The total variation distance from the `t`-step additive
random walk started at `x` to a left-invariant reference measure `π` does not depend on `x`, and
equals the distance from `μ.convolutionPower t` to `π`. -/]
theorem tvDist_multiplicativeWalk_pow (μ : Measure G) [SFinite μ] (π : Measure G)
    [π.IsMulLeftInvariant] (x : G) (t : ℕ) :
    tvDist ((μ.multiplicativeWalk ^ t) x) π = tvDist (μ.mconvPow t) π := by
  rw [multiplicativeWalk_pow, multiplicativeWalk_apply]
  conv_lhs =>
    rhs
    rw [← Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := π) x]
  exact (MeasurableEquiv.mulLeft x).tvDist_map (μ.mconvPow t) π

/-- The worst-case normalized distance to a left-invariant reference measure `π` for
`μ.multiplicativeWalk` at time `t` is `tvDist (μ.mconvPow t) π / 2`. -/
@[to_additive tvToStationary_additiveWalk /-- The worst-case normalized distance to a
left-invariant reference measure `π` for `μ.additiveWalk` at time `t` is
`tvDist (μ.convolutionPower t) π / 2`. -/]
theorem tvToStationary_multiplicativeWalk (μ : Measure G) [SFinite μ] (π : Measure G)
    [π.IsMulLeftInvariant] (t : ℕ) :
    μ.multiplicativeWalk.tvToStationary π t = tvDist (μ.mconvPow t) π / 2 := by
  rw [Kernel.tvToStationary_def]
  simp_rw [tvDist_multiplicativeWalk_pow]
  exact ciSup_const

end Group

section FiniteGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The uniform measure on a finite group is invariant for every multiplicative random walk driven
by a probability measure. -/
theorem invariant_multiplicativeWalk_uniformOfFinset (μ : Measure G) [IsProbabilityMeasure μ] :
    μ.multiplicativeWalk.Invariant (Measure.uniformOfFinset Finset.univ) :=
  invariant_multiplicativeWalk_of_isMulRightInvariant μ (Measure.uniformOfFinset Finset.univ)

/-- The normalized total variation distance from a convolution power of a point mass to the
uniform law on a finite group is `1 - |G|⁻¹` at every time. -/
theorem tvDist_mconvPow_dirac_uniformOfFinset_div_two (σ : G) (t : ℕ) :
    tvDist ((Measure.dirac σ).mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 =
      1 - (Fintype.card G : ℝ)⁻¹ := by
  rw [mconvPow_dirac, tvDist_dirac_left, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- A convolution power of a point mass equals the uniform law in total variation if and only if
the group is trivial. -/
theorem tvDist_mconvPow_dirac_uniformOfFinset_div_two_eq_zero_iff (σ : G) (t : ℕ) :
    tvDist ((Measure.dirac σ).mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 =
        0 ↔
      Subsingleton G := by
  rw [tvDist_mconvPow_dirac_uniformOfFinset_div_two, sub_eq_zero, eq_comm,
    inv_eq_one, Nat.cast_eq_one]
  exact ⟨fun h ↦ Fintype.card_le_one_iff_subsingleton.mp h.le,
    fun _ ↦ Fintype.card_eq_one_iff.mpr ⟨1, fun x ↦ Subsingleton.elim x 1⟩⟩

omit [MeasurableSingletonClass G] in
/-- On the trivial group, every convolution power of a probability measure has total variation
distance zero to the uniform law. -/
theorem tvDist_mconvPow_uniformOfFinset_div_two_of_subsingleton [Subsingleton G] (μ : Measure G)
    [IsProbabilityMeasure μ] (t : ℕ) :
    tvDist (μ.mconvPow t) (Measure.uniformOfFinset (Finset.univ : Finset G)) / 2 = 0 := by
  rw [(μ.mconvPow t).eq_dirac_of_subsingleton 1,
    (Measure.uniformOfFinset (Finset.univ : Finset G)).eq_dirac_of_subsingleton 1, tvDist_self,
    zero_div]

end FiniteGroup

end MeasureTheory.Measure
