/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.CameronMartin
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.MeasureTheory.Measure.Map.WithDensity
import TauCeti.MeasureTheory.Measure.MutuallySingular
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Independence.HasLawWithDensity

/-!
# The Cameron–Martin theorem for vector Brownian motion

Let `B` be a coordinate vector Brownian motion with finitely many coordinates, `T` a finite horizon
and `h i` deterministic functions on `[0, T]`. The laws of the paths of `B` and of `B + h` on
`[0, T]`, as measures on `ι → Set.Iic T → ℝ`, are either mutually absolutely continuous or mutually
singular. They are mutually absolutely continuous exactly when every `h i` is a Cameron–Martin
shift, that is, `h i t = ∫₀ᵗ u i` for all `t ≤ T` with a velocity `u i` that is square integrable on
`(0, T]`. The law of `B + h` is then the law of `B` under the measure with density
`exp (∑ i, (∫₀ᵀ u i dB i - ½ ∫₀ᵀ (u i)²))`, the product of the densities for the coordinates.

For a Brownian motion `W` with values in a finite-dimensional inner product space `E` and a function
`h` with values in `E`, the same holds with the coordinates of `W` and `h` in any orthonormal basis.
Here `E` has the Borel σ-algebra. For the mutual singularity it is enough that open sets and
translations of `E` are measurable.

The coordinates of `B` are independent, so the density follows from the theorem for one coordinate
(`ProbabilityTheory.IsPreBrownianReal.map_add_eq_map_withDensity`) and the density of independent
variables (`ProbabilityTheory.iIndepFun.hasLaw_pi_withDensity`). One coordinate without a square
integrable velocity is enough to make the laws mutually singular: no joint law of the coordinates is
needed, and in `E` one vector `v` for which `⟪v, h⟫` is not a Cameron–Martin shift suffices.

The laws are written as pushforwards `Measure.map` along the random path, which are the laws of the
paths if the random path is almost everywhere measurable. The results on absolute continuity and
singularity assume this. The formula for the density is an equality of pushforwards that holds
without this assumption; if the random path is not almost everywhere measurable, both sides are the
same default value of `Measure.map`, a Dirac mass, and the equality says nothing about laws.

## Main results

* `TauCeti.Probability.IsPreBrownianVector.map_add_eq_map_withDensity` and
  `TauCeti.Probability.IsPreBrownian.map_add_eq_map_withDensity`: the Cameron–Martin density, as an
  equality of pushforwards.
* `ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add_pi` and
  `TauCeti.Probability.IsPreBrownian.mutuallySingular_map_add_of_inner`: the laws are mutually
  singular if one Brownian coordinate, or one direction, is shifted by a function that is not a
  Cameron–Martin shift.
* `TauCeti.Probability.IsPreBrownianVector.mutuallySingular_map_add` and
  `TauCeti.Probability.IsPreBrownian.mutuallySingular_map_add`: the laws are mutually singular if
  some coordinate of `h` is not a Cameron–Martin shift.
* `TauCeti.Probability.IsPreBrownianVector.map_add_absolutelyContinuous_iff` and
  `TauCeti.Probability.IsPreBrownian.map_add_absolutelyContinuous_iff`: the law of the shifted
  motion is absolutely continuous if and only if every coordinate of `h` is a Cameron–Martin shift.
* `TauCeti.Probability.IsPreBrownianVector.map_add_equiv_iff` and
  `TauCeti.Probability.IsPreBrownian.map_add_equiv_iff`: the laws are mutually absolutely continuous
  if and only if every coordinate of `h` is a Cameron–Martin shift.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter VIII.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §1.4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace TauCeti.Probability

/-- **Singular shifts in one Brownian coordinate.** Let `B` be any family of real processes whose
random path on `[0, T]` is almost everywhere measurable. If some `B i` is a pre-Brownian motion and
`h i` is not a Cameron–Martin shift on `[0, T]`, the laws of `B + h` and `B` on `[0, T]` are
mutually singular. Nothing is assumed on the other coordinates. -/
theorem _root_.ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add_pi {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {h : ι → ℝ≥0 → ℝ}
    {i : ι} (hB : IsPreBrownianReal (B i) P)
    (hm : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω) P)
    (hh : ¬∃ v, IsCameronMartinShift T (h i) v) :
    P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t) ⟂ₘ P.map (fun ω i (t : Iic T) ↦ B i t ω) := by
  have hm' : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω + h i t) P :=
    hm.add_const fun i (t : Iic T) ↦ h i t
  have he : Measurable fun x : ι → Iic T → ℝ ↦ x i := measurable_pi_apply i
  refine .of_map he.aemeasurable he.aemeasurable ?_
  rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable he.aemeasurable hm']
  exact hB.mutuallySingular_map_add (he.comp_aemeasurable hm) hh

namespace IsPreBrownianVector

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {h u : ι → ℝ≥0 → ℝ}

/-- **Cameron–Martin density for vector Brownian motion.** Let `B` be a coordinate vector
pre-Brownian motion with finitely many coordinates, and let every `h i` be a Cameron–Martin shift
with velocity `u i` on `[0, T]`. Then the pushforward of `P` along the path of `B + h` on `[0, T]`
is the pushforward along the path of `B` of the measure with density
`exp (∑ i, (∫₀ᵀ u i dB i - ½ ∫₀ᵀ (u i)²))` with respect to `P`. If the random path of `B` is almost
everywhere measurable, these are the laws of the paths of `B + h` under `P` and of `B` under the
measure with this density. Otherwise both sides are the same default Dirac mass of `Measure.map`. -/
theorem map_add_eq_map_withDensity [Fintype ι] (hB : IsPreBrownianVector B P)
    (hh : ∀ i, IsCameronMartinShift T (h i) (u i)) :
    P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (∑ i,
        ((hB.isPreBrownianReal i).wienerIntegral T ((hh i).memLp.toLp (u i)) ω -
          (∫ s, u i s ^ 2 ∂timeMeasure T) / 2)))).map (fun ω i (t : Iic T) ↦ B i t ω) := by
  have := hB.isProbabilityMeasure
  by_cases hm' : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω) P
  swap
  · exact Measure.map_add_const_eq_map_withDensity_of_not_aemeasurable hm' (fun i t ↦ h i t)
      (by fun_prop) (.of_forall fun _ ↦ by simp [Real.exp_pos])
  have hm := aemeasurable_pi_iff.1 hm'
  -- Write the density of each coordinate as a function `D i` of the path of this coordinate.
  choose g hg hgB using fun i ↦
    (hB.isPreBrownianReal i).exists_measurable_wienerIntegral_ae_eq ((hh i).memLp.toLp (u i))
  let D (i : ι) (x : Iic T → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (g i x - (∫ s, u i s ^ 2 ∂timeMeasure T) / 2))
  have hD (i : ι) : Measurable (D i) := by fun_prop
  have hind : ProbabilityTheory.iIndepFun (fun i ω (t : Iic T) ↦ B i t ω) P :=
    hB.iIndepFun.comp (fun _ x (t : Iic T) ↦ x t) fun _ ↦ by fun_prop
  -- The theorem for one coordinate.
  have h1 (i : ι) : P.map (fun ω (t : Iic T) ↦ B i t ω + h i t) =
      (P.map fun ω (t : Iic T) ↦ B i t ω).withDensity (D i) := by
    rw [(hB.isPreBrownianReal i).map_add_eq_map_withDensity (hh i),
      ← Measure.map_withDensity_comp (hm i) (hD i).aemeasurable]
    congr 1
    refine withDensity_congr_ae ((hgB i).mono fun ω hω ↦ ?_)
    simp only [Function.comp_apply, D, hω]
  -- The coordinates of `B + h` are independent, so its law is a product measure.
  have hadd (i : ι) : Measurable fun (x : Iic T → ℝ) (t : Iic T) ↦ x t + h i t := by fun_prop
  have hind' := hind.comp (fun i (x : Iic T → ℝ) (t : Iic T) ↦ x t + h i t) hadd
  have h2 := (hind'.hasLaw_pi_withDensity
    (fun i ↦ ⟨(hadd i).comp_aemeasurable (hm i), h1 i⟩) hD).map_eq
  simp only [Function.comp_def] at h2
  have hprod : Measurable fun x : ι → Iic T → ℝ ↦ ∏ i, D i (x i) :=
    Finset.measurable_prod _ fun i _ ↦ (hD i).comp (measurable_pi_apply i)
  rw [h2, ← hind.map_fun_eq_pi_map hm,
    ← Measure.map_withDensity_comp hm' hprod.aemeasurable]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_all_iff.2 hgB] with ω hω
  simp only [Function.comp_apply, D, hω, Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm

/-- **Singular shifts of vector Brownian motion.** Let `B` be a coordinate vector pre-Brownian
motion whose random path on `[0, T]` is almost everywhere measurable. If the `h i` are not all
Cameron–Martin shifts on `[0, T]`, the laws of `B + h` and `B` on `[0, T]` are mutually singular. -/
theorem mutuallySingular_map_add (hB : IsPreBrownianVector B P)
    (hm : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω) P)
    (hh : ¬∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (h i) (u i)) :
    P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t) ⟂ₘ P.map (fun ω i (t : Iic T) ↦ B i t ω) := by
  rw [← Classical.skolem, not_forall] at hh
  obtain ⟨i, hi⟩ := hh
  exact (hB.isPreBrownianReal i).mutuallySingular_map_add_pi hm hi

/-- **Absolutely continuous shifts of vector Brownian motion.** Let `B` be a coordinate vector
pre-Brownian motion with finitely many coordinates whose random path on `[0, T]` is almost
everywhere measurable. The law of `B + h` on `[0, T]` is absolutely continuous with respect to that
of `B` if and only if every `h i` is a Cameron–Martin shift on `[0, T]`. -/
theorem map_add_absolutelyContinuous_iff [Finite ι] (hB : IsPreBrownianVector B P)
    (hm : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω) P) :
    P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t) ≪ P.map (fun ω i (t : Iic T) ↦ B i t ω) ↔
      ∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (h i) (u i) := by
  have := hB.isProbabilityMeasure
  have := Fintype.ofFinite ι
  exact Measure.absolutelyContinuous_map_iff_of_mutuallySingular hm
    (hB.mutuallySingular_map_add hm) fun ⟨_, hh⟩ ↦ ⟨_, hB.map_add_eq_map_withDensity hh⟩

/-- **Cameron–Martin theorem for vector Brownian motion.** Let `B` be a coordinate vector
pre-Brownian motion with finitely many coordinates whose random path on `[0, T]` is almost
everywhere measurable. The laws of `B + h` and `B` on `[0, T]` are mutually absolutely continuous if
and only if every `h i` is a Cameron–Martin shift on `[0, T]`. Otherwise they are mutually
singular, by `TauCeti.Probability.IsPreBrownianVector.mutuallySingular_map_add`. -/
theorem map_add_equiv_iff [Finite ι] (hB : IsPreBrownianVector B P)
    (hm : AEMeasurable (fun ω i (t : Iic T) ↦ B i t ω) P) :
    (P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t) ≪ P.map (fun ω i (t : Iic T) ↦ B i t ω) ∧
      P.map (fun ω i (t : Iic T) ↦ B i t ω) ≪ P.map (fun ω i (t : Iic T) ↦ B i t ω + h i t)) ↔
      ∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (h i) (u i) := by
  have := hB.isProbabilityMeasure
  have := Fintype.ofFinite ι
  exact Measure.equiv_map_iff_of_mutuallySingular
    (hB.mutuallySingular_map_add hm) fun ⟨_, hh⟩ ↦ ⟨_, by fun_prop,
      .of_forall fun _ ↦ by simp [Real.exp_pos], hB.map_add_eq_map_withDensity hh⟩

end IsPreBrownianVector

namespace IsPreBrownian

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {W : ℝ≥0 → Ω → E} {T : ℝ≥0} {h : ℝ≥0 → E} {u : ι → ℝ≥0 → ℝ}

/-- **Singular shifts in one direction.** Let `W` be a pre-Brownian motion in `E` whose random path
on `[0, T]` is almost everywhere measurable, and `v` a vector. If `⟪v, h⟫` is not a Cameron–Martin
shift on `[0, T]`, the laws of `W + h` and `W` on `[0, T]` are mutually singular. No orthonormal
basis of `E` is needed. -/
theorem mutuallySingular_map_add_of_inner [OpensMeasurableSpace E] [MeasurableAdd E]
    (hW : IsPreBrownian W P) (hm : AEMeasurable (fun ω (t : Iic T) ↦ W t ω) P) {v : E}
    (hh : ¬∃ u, IsCameronMartinShift T (fun t ↦ ⟪v, h t⟫) u) :
    P.map (fun ω (t : Iic T) ↦ W t ω + h t) ⟂ₘ P.map (fun ω (t : Iic T) ↦ W t ω) := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp only [inner_zero_left] at hh
    exact hh ⟨0, .zero⟩
  -- Map both laws to the laws of the scalar Brownian motion `‖v‖⁻¹ * ⟪v, W⟫` and of its shift.
  have hh' : ¬∃ u, IsCameronMartinShift T (fun t ↦ ‖v‖⁻¹ * ⟪v, h t⟫) u := fun ⟨u, hu⟩ ↦
    hh ⟨‖v‖ • u, by simpa [Pi.smul_def, hv] using hu.const_smul ‖v‖⟩
  have hL : Measurable fun x : E ↦ ‖v‖⁻¹ * ⟪v, x⟫ :=
    (innerSL ℝ v).continuous.measurable.const_mul _
  have hΨ : Measurable fun (x : Iic T → E) (t : Iic T) ↦ ‖v‖⁻¹ * ⟪v, x t⟫ :=
    measurable_pi_iff.2 fun t ↦ hL.comp (measurable_pi_apply t)
  have hm' : AEMeasurable (fun ω (t : Iic T) ↦ W t ω + h t) P := hm.add_const fun t : Iic T ↦ h t
  refine .of_map hΨ.aemeasurable hΨ.aemeasurable ?_
  rw [AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hm']
  simpa [Function.comp_def, inner_add_right, mul_add] using
    (hW.isPreBrownianReal_norm_inv_mul_inner hv).mutuallySingular_map_add
      (hΨ.comp_aemeasurable hm) hh'

/-- **Singular shifts of Brownian motion in an inner product space.** Let `W` be a pre-Brownian
motion in `E` whose random path on `[0, T]` is almost everywhere measurable, and `b` a finite
orthonormal basis of `E`. If the coordinates `⟪b i, h⟫` are not all Cameron–Martin shifts on
`[0, T]`, the laws of `W + h` and `W` on `[0, T]` are mutually singular. -/
theorem mutuallySingular_map_add [OpensMeasurableSpace E] [MeasurableAdd E]
    (hW : IsPreBrownian W P) (hm : AEMeasurable (fun ω (t : Iic T) ↦ W t ω) P)
    (b : OrthonormalBasis ι ℝ E)
    (hh : ¬∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (fun t ↦ ⟪b i, h t⟫) (u i)) :
    P.map (fun ω (t : Iic T) ↦ W t ω + h t) ⟂ₘ P.map (fun ω (t : Iic T) ↦ W t ω) := by
  rw [← Classical.skolem, not_forall] at hh
  obtain ⟨i, hi⟩ := hh
  exact hW.mutuallySingular_map_add_of_inner hm hi

variable [BorelSpace E]

/-- **Cameron–Martin density for Brownian motion in an inner product space.** Let `W` be a
pre-Brownian motion in `E` and `b` a finite orthonormal basis of `E`. If every coordinate `⟪b i, h⟫`
is a Cameron–Martin shift with velocity `u i` on `[0, T]`, then the pushforward of `P` along the
path of `W + h` on `[0, T]` is the pushforward along the path of `W` of the measure with density
`exp (∑ i, (∫₀ᵀ u i d⟪b i, W⟫ - ½ ∫₀ᵀ (u i)²))` with respect to `P`. If the random path of `W` is
almost everywhere measurable, these are the laws of the paths of `W + h` under `P` and of `W` under
the measure with this density. Otherwise both sides are the same default Dirac mass of
`Measure.map`. -/
theorem map_add_eq_map_withDensity (hW : IsPreBrownian W P) (b : OrthonormalBasis ι ℝ E)
    (hh : ∀ i, IsCameronMartinShift T (fun t ↦ ⟪b i, h t⟫) (u i)) :
    P.map (fun ω (t : Iic T) ↦ W t ω + h t) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (∑ i,
        (((hW.isPreBrownianVector_orthonormalBasis b).isPreBrownianReal i).wienerIntegral T
          ((hh i).memLp.toLp (u i)) ω - (∫ s, u i s ^ 2 ∂timeMeasure T) / 2)))).map
        (fun ω (t : Iic T) ↦ W t ω) := by
  have := b.repr.symm.finiteDimensional
  by_cases hm : AEMeasurable (fun ω (t : Iic T) ↦ W t ω) P
  swap
  · exact Measure.map_add_const_eq_map_withDensity_of_not_aemeasurable hm (fun t ↦ h t)
      (by fun_prop) (.of_forall fun _ ↦ by simp [Real.exp_pos])
  -- Both laws are images of laws of the coordinates.
  have key := (hW.isPreBrownianVector_orthonormalBasis b).map_add_eq_map_withDensity hh
  let Φ (x : ι → Iic T → ℝ) (t : Iic T) : E := ∑ i, x i t • b i
  have hΦ : Measurable Φ := by fun_prop
  have hΨ : Measurable fun (x : Iic T → E) i (t : Iic T) ↦ ⟪b i, x t⟫ := by fun_prop
  have hc : AEMeasurable (fun ω i (t : Iic T) ↦ ⟪b i, W t ω⟫) P := hΨ.comp_aemeasurable hm
  have hm' : AEMeasurable (fun ω i (t : Iic T) ↦ ⟪b i, W t ω⟫ + ⟪b i, h t⟫) P :=
    hc.add_const fun i (t : Iic T) ↦ ⟪b i, h t⟫
  have key' := congrArg (Measure.map Φ) key
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hm',
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hc.mono_ac (withDensity_absolutelyContinuous P _))] at key'
  simpa [Φ, Function.comp_def, ← inner_add_right, b.sum_repr'] using key'

/-- **Absolutely continuous shifts of Brownian motion in an inner product space.** Let `W` be a
pre-Brownian motion in `E` whose random path on `[0, T]` is almost everywhere measurable, and `b` a
finite orthonormal basis of `E`. The law of `W + h` on `[0, T]` is absolutely continuous with
respect to that of `W` if and only if every coordinate `⟪b i, h⟫` is a Cameron–Martin shift on
`[0, T]`. -/
theorem map_add_absolutelyContinuous_iff (hW : IsPreBrownian W P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ W t ω) P) (b : OrthonormalBasis ι ℝ E) :
    P.map (fun ω (t : Iic T) ↦ W t ω + h t) ≪ P.map (fun ω (t : Iic T) ↦ W t ω) ↔
      ∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (fun t ↦ ⟪b i, h t⟫) (u i) := by
  have := hW.isProbabilityMeasure
  exact Measure.absolutelyContinuous_map_iff_of_mutuallySingular hm
    (hW.mutuallySingular_map_add hm b) fun ⟨_, hh⟩ ↦ ⟨_, hW.map_add_eq_map_withDensity b hh⟩

/-- **Cameron–Martin theorem for Brownian motion in an inner product space.** Let `W` be a
pre-Brownian motion in `E` whose random path on `[0, T]` is almost everywhere measurable, and `b` a
finite orthonormal basis of `E`. The laws of `W + h` and `W` on `[0, T]` are mutually absolutely
continuous if and only if every coordinate `⟪b i, h⟫` is a Cameron–Martin shift on `[0, T]`.
Otherwise they are mutually singular, by
`TauCeti.Probability.IsPreBrownian.mutuallySingular_map_add`. -/
theorem map_add_equiv_iff (hW : IsPreBrownian W P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ W t ω) P) (b : OrthonormalBasis ι ℝ E) :
    (P.map (fun ω (t : Iic T) ↦ W t ω + h t) ≪ P.map (fun ω (t : Iic T) ↦ W t ω) ∧
      P.map (fun ω (t : Iic T) ↦ W t ω) ≪ P.map (fun ω (t : Iic T) ↦ W t ω + h t)) ↔
      ∃ u : ι → ℝ≥0 → ℝ, ∀ i, IsCameronMartinShift T (fun t ↦ ⟪b i, h t⟫) (u i) := by
  have := hW.isProbabilityMeasure
  exact Measure.equiv_map_iff_of_mutuallySingular
    (hW.mutuallySingular_map_add hm b) fun ⟨_, hh⟩ ↦ ⟨_, by fun_prop,
      .of_forall fun _ ↦ by simp [Real.exp_pos], hW.map_add_eq_map_withDensity b hh⟩

end IsPreBrownian

end TauCeti.Probability
