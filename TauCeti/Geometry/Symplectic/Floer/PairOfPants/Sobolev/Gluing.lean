/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Gluing a cylinder operator into an end of a pair-of-pants operator

At the boundary of a one-parameter family of Floer pairs of pants, a pair of pants `u` breaks off
a Floer cylinder `v` at one of its three ends. Gluing reverses the breaking: for every long neck it
produces a pair of pants near the broken configuration, by a Newton iteration starting from the
pre-glued map (`TauCeti.Floer.preglueEnd`). Its linear input is a right inverse of the
linearized operator along the pre-glued map, bounded independently of the neck length. This file
proves that estimate for first-order operators on the pair of pants `S = ℂ ∖ {0, 1}` into one of
whose ends the operator of a cylinder is glued.

The operator `D` of the pair of pants is realized from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M` on the conformal jets of the cylindrical weight, as for
`TauCeti.SymplecticForm.floerConformalSobolevOperator`, and the operator `D_N` of the cylinder
from `W^{1,2}(ℝ × S¹, V)` to `L²` through an essentially bounded coefficient field `N`
(`TauCeti.jetOperator`). Their ends match at the end `q`: read along the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`) with the jet coefficient of the transfer
(`TauCeti.Floer.endTransferCoeff`), the coefficient field of `D` tends to `G(t)` as the height
`s → +∞`, and `N(s, t)` tends to `G(t)` as `s → -∞`, uniformly in `t`. Gluing along a neck of
length `2R` gives an operator `D'` on `S` whose coefficient field `M'` is `M` below the height `R`
of the end `q` and, read along `φ'_q`, the translate `N(s - 2R, t)` beyond it.

**Stabilized gluing.** The pieces need not be onto. Choose bounded linear maps
`ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²`, the *stabilizers*, such that the stabilized operators
`(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` are onto, and suppose that the sections
`ι₂ σ₂` vanish for `s < -T`, so that they stay away from the end of the cylinder that is glued.
The glued operator is stabilized by
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)`, the second term read on `S` along `φ'_q`
(`TauCeti.Floer.endGluedStabilizer`). Nothing is assumed about the support of `ι₁`: the
pair-of-pants piece of the spliced inverse below is not cut off.

**The main theorem**
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`): if the
stabilized operators of `D` and `D_N` have bounded linear right inverses, then for every bound `B`
there are `δ > 0`, `R₀` and `C` such that for `R ≥ R₀` every `D'` whose coefficient field is
bounded by `B` and is, almost everywhere, within `δ` of `M` below `R` and of the translated `N`
beyond `R` has a stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with a bounded linear
right inverse of norm at most `C`. For surjective pieces no stabilizer is needed, and `D'` itself
has such a right inverse
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`); this is the case of
zero stabilizers. The tolerance `δ` is there for operators that are only approximately glued,
such as the linearization along a pre-glued map, which is that of `u` well below the neck, that of
the translated `v` well beyond it, and close to both in between, where both maps are close to the
asymptotic orbit.

**The spliced inverse.** Let `Q₁` and `Q₂` be right inverses of the stabilized operators of `D`
and of the translated cylinder operator `D_{N(· - 2R, ·)}`, the latter stabilized by the
translated `ι₂`. For `η ∈ L²(S)`, the pair-of-pants piece `(ξ₁, σ₁) = Q₁ η` solves
`D' ξ₁ + ι₁ σ₁ = η` up to the error of `D'` against `D` below `R`, but beyond `R`, where `D'` is
the cylinder operator, it does not solve anything. The cylinder piece corrects this:
`(ξ₂, σ₂) = Q₂ h` solves the stabilized cylinder equation for the part `h` beyond `R` of
`η - D' ξ₁ - ι₁ σ₁`, read along the end chart (`TauCeti.Floer.positiveEndChartLp`), and `ξ₂` is
cut off by the slowly varying cutoff `β_R(s) = ψ(2s / R - 1)` (`TauCeti.Floer.slowCutoff`), equal
to `0` below `R / 2` and to `1` beyond `R`, before being transferred to `S`
(`TauCeti.Floer.farEndTransfer`). Once `R ≥ T`, the translated sections `ι₂ σ₂` vanish below `R`,
where the cutoff is not `1`, so the cutoff does not affect them. Then the stabilized operator of
`D'` applied to `Q₀ η = (ξ₁ + transfer (β_R ξ₂), σ₁, σ₂)` differs from `η` by:

* the error of `D'` against `D` below `R`, of norm at most `δ ‖ξ₁‖`;
* the error of the cylinder piece where `β_R ≠ 0`, which by
  `TauCeti.StripSobolev.norm_jetOperator_cutoffL_sub_le` is at most `(ε + 2 L B τ / R) ‖ξ₂‖`,
  where `B` bounds `M'`, `τ` bounds the jet coefficient of the transfer and `2 L / R` the
  derivative of `β_R`. Here `ε` bounds the difference of the coefficient field of `D'` read along
  the end chart and the translated cylinder field on the support of `β_R`: beyond `R` it is at most
  `δ`, and between `R / 2` and `R` both are close to `G`.

No cutoff is applied to the pair-of-pants piece: the cylinder piece takes up everything beyond
`R`. For `δ` small and `R` large the error is at most `1 / 2` in operator norm, and the Neumann
series corrects `Q₀` to an exact right inverse of norm at most `2 ‖Q₀‖`
(`ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half`).

The transfer to `S` along the end chart (`TauCeti.Floer.farEndTransfer`) uses the end cutoff
`TauCeti.Floer.endCutoff q 1`, which beyond the height `2` of the end chart is `1` to first order
(`TauCeti.Floer.endTransferCoeff_endCutoff_of_add_one_le`), so it does not affect the cut-off
cylinder piece, which lives beyond `R / 2`.

This is the analogue, for a cylinder glued into an end of the pair of pants, of the gluing of
two cylinder operators along a long neck,
`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of the linearized operators along pre-glued maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and the uniformly bounded right inverses.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

/-! ### The stabilizers of the glued operator -/

section Stabilizer

variable {W S₁ S₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The stabilizers of the glued operator.** For a stabilizer `ι₁ : S₁ → L²(S)` of an operator
on the pair of pants and a stabilizer `ι₂ : S₂ → L²` of an operator on the cylinder, the map
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)`, the second term read on `S` along the positive end
chart of `q` (`TauCeti.Floer.positiveEndChartLp`), stabilizes the operator obtained by gluing the
cylinder into the end `q` along a neck of length `2R`. -/
def endGluedStabilizer (q : Puncture)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) :
    S₁ × S₂ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal) :=
  ι₁.coprod ((positiveEndChartLp (W := W) q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((translateLp (E := W) (p := 2) (-(2 * R))).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ι₂))

/-- `TauCeti.Floer.endGluedStabilizer` is `ι₁` plus the translate of `ι₂` read along the end
chart. -/
theorem endGluedStabilizer_def (q : Puncture)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) :
    endGluedStabilizer q ι₁ ι₂ R =
      ι₁.coprod ((positiveEndChartLp (W := W) q).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((translateLp (E := W) (p := 2)
          (-(2 * R))).toContinuousLinearEquiv.toContinuousLinearMap.comp ι₂)) :=
  (rfl)

/-- The glued stabilizer of `(σ₁, σ₂)` is `ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)`, the second term read
along the end chart. -/
@[simp]
theorem endGluedStabilizer_apply (q : Puncture)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) (σ : S₁ × S₂) :
    endGluedStabilizer q ι₁ ι₂ R σ =
      ι₁ σ.1 + positiveEndChartLp q (translateLp (-(2 * R)) (ι₂ σ.2)) :=
  (rfl)

end Stabilizer

/-! ### The pieces of the spliced inverse -/

section Splice

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- The part of `S` beyond the height `R` of the end `q`, the points whose longitudinal coordinate
in the positive end coordinates of `q` is at least `R`, is measurable. -/
theorem measurableSet_le_positiveEndCoord (q : Puncture) (R : ℝ) :
    MeasurableSet {z : ℝ × ℝ | R ≤ (positiveEndCoord q z).1} :=
  measurableSet_le measurable_const (measurable_positiveEndCoord q).fst

/-- Cutting the far-end transfer of a cylinder section off to the part of the end `q` beyond the
height `a` is transferring the part beyond `a` of its image under the jet coefficient of the
transfer. -/
theorem indicatorMultiplication_farEndTransfer (q : Puncture) (a : ℝ)
    (y : CylinderSobolev.H1 V) :
    Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q a)
        (farEndTransfer q y : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      positiveEndChartLp q (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        (jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
          (y : Lp (V × V × V) 2 stripMeasure))) := by
  set g : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal) := (farEndTransfer q y).val
    with hg_def
  have hsymm : (positiveEndChartLp q).symm g = jetOperator 2 stripMeasure
      (endTransferCoeff q (endCutoff q 1)) (y : Lp (V × V × V) 2 stripMeasure) := by
    rw [hg_def, coe_farEndTransfer, endTransfer_apply, LinearIsometryEquiv.symm_apply_apply]
  have hpull := positiveEndChartLp_ae_eq_smul q
    (β := {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}.indicator 1) g
    (f := Lp.indicatorMultiplication ℝ 2
      (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
      (jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
        (y : Lp (V × V × V) 2 stripMeasure))) (by
      rw [hsymm]
      filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ)
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        (jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
          (y : Lp (V × V × V) 2 stripMeasure))] with ζ hζ
      rw [hζ]
      by_cases hζa : a ≤ ζ.1
      · rw [indicator_of_mem (show ζ ∈ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_mem (show positiveEndChart q ζ ∈
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), Pi.one_apply,
          one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_notMem (show positiveEndChart q ζ ∉
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), zero_smul])
  refine Lp.ext ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) (measurableSet_le_positiveEndCoord q a) g,
    hpull]
    with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]

/-- **The slowly varying cutoff** `β_R(s) = ψ(2 s / R - 1)` of the gluing at an end, the right
neck cutoff `TauCeti.neckCutoff (2 / R)` shifted by `R`: it is `0` below `R / 2`
(`TauCeti.Floer.slowCutoff_eventuallyEq_zero`) and `1` beyond `R`
(`TauCeti.Floer.slowCutoff_eventuallyEq_one`), with slope `O(1 / R)`
(`TauCeti.Floer.abs_deriv_slowCutoff_le`). It cuts off the translated cylinder section that is
transferred to the end. -/
@[expose]
def slowCutoff (R : ℝ) : ℝ → ℝ :=
  fun s ↦ neckCutoff (2 / R) (s - R)

/-- The slowly varying cutoff is the right neck cutoff shifted by `R`. -/
theorem slowCutoff_apply (R s : ℝ) : slowCutoff R s = neckCutoff (2 / R) (s - R) :=
  (rfl)

/-- The slowly varying cutoff `β_R(s) = ψ(2 s / R - 1)` is `C²`. -/
theorem contDiff_slowCutoff (R : ℝ) : ContDiff ℝ 2 (slowCutoff R) :=
  (contDiff_neckCutoff _).comp (contDiff_id.sub contDiff_const)

/-- The slowly varying cutoff takes values in `[-1, 1]`. -/
theorem abs_slowCutoff_le_one (R s : ℝ) : |slowCutoff R s| ≤ 1 :=
  abs_neckCutoff_le_one _ _

/-- The derivative of the slowly varying cutoff is that of the right neck cutoff, shifted by `R`. -/
theorem deriv_slowCutoff (R s : ℝ) :
    deriv (slowCutoff R) s = deriv (neckCutoff (2 / R)) (s - R) :=
  deriv_comp_sub_const ..

/-- The derivative of the slowly varying cutoff `β_R(s) = ψ(2 s / R - 1)` is at most `2 L / R`,
for a bound `L` of the derivative of the smooth transition `ψ`. -/
theorem abs_deriv_slowCutoff_le {R L : ℝ} (hR : 0 < R)
    (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L) (s : ℝ) :
    |deriv (slowCutoff R) s| ≤ 2 / R * L := by
  rw [deriv_slowCutoff]
  exact (abs_deriv_neckCutoff_le hL _ _).trans_eq (by rw [abs_of_pos (by positivity)])

/-- The slowly varying cutoff is `1` from the height `R` on. -/
theorem slowCutoff_eq_one {R s : ℝ} (hR : 0 ≤ R) (hs : R ≤ s) : slowCutoff R s = 1 :=
  neckCutoff_two_div_eq_one hR (sub_nonneg.2 hs)

/-- The slowly varying cutoff vanishes up to the height `R / 2`. -/
theorem slowCutoff_eq_zero {R s : ℝ} (hR : 0 < R) (hs : s ≤ R / 2) : slowCutoff R s = 0 :=
  neckCutoff_two_div_eq_zero hR (by linarith)

/-- The slowly varying cutoff vanishes near every `s < R / 2`. -/
theorem slowCutoff_eventuallyEq_zero {R s : ℝ} (hR : 0 < R) (hs : s < R / 2) :
    slowCutoff R =ᶠ[𝓝 s] fun _ ↦ 0 := by
  filter_upwards [Iio_mem_nhds hs] with s' hs'
  exact slowCutoff_eq_zero hR (mem_Iio.1 hs').le

/-- The slowly varying cutoff is `1` near every `s > R`. -/
theorem slowCutoff_eventuallyEq_one {R s : ℝ} (hR : 0 < R) (hs : R < s) :
    slowCutoff R =ᶠ[𝓝 s] fun _ ↦ 1 := by
  filter_upwards [Ioi_mem_nhds hs] with s' hs'
  exact slowCutoff_eq_one hR.le (mem_Ioi.1 hs').le

/-- The right-hand side handed to the cylinder: the part beyond the height `R` of what the
pair-of-pants piece `(ξ₁, σ₁) = Q₁ η` leaves unsolved, `η - D' ξ₁ - ι₁ σ₁`, read along the end
chart. -/
private def endSpliceRhs (q : Puncture) (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁) :
    Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ] Lp W 2 stripMeasure :=
  (positiveEndChartLp (W := W) q).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R)).comp
      (ContinuousLinearMap.id ℝ _ -
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ι₁).comp Q₁))

private theorem endSpliceRhs_apply (q : Puncture) (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁)
    (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    endSpliceRhs q R M' ι₁ Q₁ η =
      (positiveEndChartLp q).symm (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le_positiveEndCoord q R)
          (η - (jetOperator 2 _ M' ((Q₁ η).1 : Lp (V × V × V) 2 _) + ι₁ (Q₁ η).2))) :=
  (rfl)

/-- The **spliced inverse** of the stabilized glued operator: the right inverse `Q₁` of the
stabilized operator of the pair of pants, plus the transfer to the end `q`, cut off by the slowly
varying cutoff, of the right inverse `Q₂` of the stabilized cylinder operator applied to
`endSpliceRhs`; the stabilizing components are those of the two pieces. -/
private def endSplice (q : Puncture) (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁)
    (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) :
    Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp Q₁ + (farEndTransfer q).comp
    ((cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (Q₂.comp (endSpliceRhs q R M' ι₁ Q₁))))).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp Q₁).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (Q₂.comp (endSpliceRhs q R M' ι₁ Q₁))))

private theorem endSplice_apply (q : Puncture) (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁)
    (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    endSplice q R M' ι₁ Q₁ Q₂ hβ η =
      ((Q₁ η).1 + farEndTransfer q (cutoffL 2 (contDiff_slowCutoff R)
        (abs_slowCutoff_le_one R) hβ (Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).1),
        (Q₁ η).2, (Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).2) :=
  (rfl)

/-- The right-hand side handed to the cylinder is bounded by `(1 + (B' + Kι) K₁) ‖η‖`. -/
private theorem norm_endSpliceRhs_le {q : Puncture} {R : ℝ}
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) {B' : ℝ} (hB' : 0 ≤ B')
    (hMB' : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)} {Kι : ℝ}
    (hKι : ‖ι₁‖ ≤ Kι)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁} {K₁ : ℝ}
    (hK₁ : ‖Q₁‖ ≤ K₁) (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    ‖endSpliceRhs q R M' ι₁ Q₁ η‖ ≤ (1 + (B' + Kι) * K₁) * ‖η‖ := by
  rw [endSpliceRhs_apply, LinearIsometryEquiv.norm_map]
  refine (Lp.norm_indicatorMultiplication_apply_le _ _).trans ?_
  have hQ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have h₁ := norm_jetOperator_apply_le hM' hMB'
    ((Q₁ η).1 : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal))
  rw [Submodule.norm_coe] at h₁
  have h₂ : ‖ι₁ (Q₁ η).2‖ ≤ Kι * ‖(Q₁ η).2‖ :=
    (ι₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hKι (norm_nonneg _))
  have hKι0 : 0 ≤ Kι := (norm_nonneg _).trans hKι
  have h₁' : B' * ‖(Q₁ η).1‖ ≤ B' * (K₁ * ‖η‖) :=
    mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hQ) hB'
  have h₂' : Kι * ‖(Q₁ η).2‖ ≤ Kι * (K₁ * ‖η‖) :=
    mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hQ) hKι0
  calc _ ≤ ‖η‖ + (‖jetOperator 2 (volume.restrict thricePuncturedSphereReal) M'
          ((Q₁ η).1 : Lp (V × V × V) 2 _)‖ + ‖ι₁ (Q₁ η).2‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (1 + (B' + Kι) * K₁) * ‖η‖ := by nlinarith

/-- The bound of the spliced inverse. -/
private theorem norm_endSplice_le {q : Puncture} {R : ℝ} {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) {B' : ℝ} (hB'0 : 0 ≤ B')
    (hMB' : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)} {Kι : ℝ}
    (hKι : ‖ι₁‖ ≤ Kι)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁} {K₁ : ℝ}
    (hK₁ : ‖Q₁‖ ≤ K₁) {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂} {K₂ : ℝ}
    (hK₂ : ‖Q₂‖ ≤ K₂) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) :
    ‖endSplice q R M' ι₁ Q₁ Q₂ hβ‖ ≤ K₁ + (τ * 2 + 1) * (K₂ * (1 + (B' + Kι) * K₁)) := by
  have hK₁0 : 0 ≤ K₁ := Q₁.opNorm_nonneg.trans hK₁
  have hK₂0 : 0 ≤ K₂ := Q₂.opNorm_nonneg.trans hK₂
  have hKι0 : 0 ≤ Kι := (norm_nonneg _).trans hKι
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  set P := endSpliceRhs q R M' ι₁ Q₁ η
  have hξ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have hP := norm_endSpliceRhs_le (q := q) (R := R) hM' hB'0 hMB' hKι hK₁ η
  have hx : ‖Q₂ P‖ ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) :=
    (Q₂.le_opNorm _).trans (mul_le_mul hK₂ hP (norm_nonneg _) hK₂0)
  have hy := (norm_cutoffL_apply_le (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ (Q₂ P).1).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hx) (by norm_num))
  have hz := (norm_farEndTransfer_apply_le hτ _).trans (mul_le_mul_of_nonneg_left hy hτ0)
  have hA : 0 ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) := by positivity
  rw [endSplice_apply, norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨(norm_add_le _ _).trans ?_, ((norm_snd_le _).trans hξ).trans ?_,
    ((norm_snd_le _).trans hx).trans ?_⟩
  · nlinarith [(norm_fst_le (Q₁ η)).trans hξ]
  · nlinarith [norm_nonneg η]
  · nlinarith [norm_nonneg η]

/-- If `M'` is within `δ` of `M` almost everywhere on a measurable set `A`, the part on `A` of
`D_{M'} f - D_M f` has norm at most `δ` times the part of `f` on `A`. -/
theorem norm_indicatorMultiplication_jetOperator_sub_le {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {δ : ℝ} {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal))
    (hMM' : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), z ∈ A → ‖M' z - M z‖ ≤ δ)
    (f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :
    ‖Lp.indicatorMultiplication ℝ 2 hA
        (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M' f -
          jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f)‖ ≤
      δ * ‖Lp.indicatorMultiplication ℝ 2 hA f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M' f -
        jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA f,
    Lp.coeFn_sub (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M' f)
      (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f),
    coeFn_jetOperator hM' f, coeFn_jetOperator hM f, hMM'] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz, h₃, Pi.sub_apply, h₄, h₅, ← sub_apply]
    exact ((M' z - M z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₆ hz) (norm_nonneg _))
  · simp [indicator_of_notMem hz]

/-- If `M'` is within `δ` of `M` almost everywhere below the height `R` of the end `q`, the part
below `R` of `D_M f - D_{M'} f` has norm at most `δ ‖f‖`. -/
theorem norm_indicatorMultiplication_compl_jetOperator_sub_le {q : Puncture} {R δ : ℝ}
    (hδ : 0 ≤ δ) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal))
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    (f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :
    ‖Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R).compl
        (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f -
          jetOperator 2 (volume.restrict thricePuncturedSphereReal) M' f)‖ ≤ δ * ‖f‖ := by
  rw [← neg_sub, map_neg, norm_neg]
  exact (norm_indicatorMultiplication_jetOperator_sub_le _ hM hM'
    (hcore.mono fun _ h hz ↦ h (by simpa using hz)) f).trans
      (mul_le_mul_of_nonneg_left (Lp.norm_indicatorMultiplication_apply_le _ f) hδ)

/-- Where the slow cutoff is nonzero, the coefficient field of `D'` read along the end chart is
within `δ (τ + 1) + 2 ε₀` of the translated cylinder field: beyond `R` by hypothesis, and between
`R / 2` and `R` because there `M'` is within `δ` of `M`, whose reading is within `ε₀` of the
common limit `G`, as is the translated cylinder field. -/
theorem ae_norm_comp_endTransferCoeff_sub_le {q : Puncture}
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {G : ℝ → V × V × V →L[ℝ] W} {R δ ε₀ τ T₁ T₂ : ℝ} (hR : 4 ≤ R) (hRT₁ : 2 * T₁ ≤ R)
    (hRT₂ : -T₂ ≤ R) (hδ : 0 ≤ δ) (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ)
    (hT₁ : ∀ s ≥ T₁, ∀ t ∈ Icc (0 : ℝ) 1, dist (G t)
      ((M (positiveEndChart q (s, t))).comp (endTransferCoeff q (fun _ ↦ 1) (s, t))) < ε₀)
    (hT₂ : ∀ s ≤ T₂, ∀ t ∈ Icc (0 : ℝ) 1, dist (G t) (Function.curry N s t) < ε₀)
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hend : ∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) :
    ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ) -
        N (ζ + (-(2 * R), 0))‖ ≤ δ * (τ + 1) + 2 * ε₀ := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc),
    (quasiMeasurePreserving_positiveEndChart q).ae hcore, hend] with ζ hζ hζc hζe hβζ
  have hζ1 : R / 2 < ζ.1 := lt_of_not_ge fun h ↦
    hβζ (slowCutoff_eq_zero (by linarith) h)
  have hNζ : ζ + (-(2 * R), 0) = (ζ.1 - 2 * R, ζ.2) := by ext <;> simp [sub_eq_add_neg]
  have hT1 := endTransferCoeff_endCutoff_of_add_one_le (V := V) (q := q) (T := 1) (ζ := ζ)
    (by linarith)
  have hε₀ : 0 ≤ ε₀ := (dist_nonneg.trans_lt (hT₂ T₂ le_rfl 0 (by simp))).le
  rw [hNζ, hT1]
  by_cases hRζ : R ≤ ζ.1
  · exact (hζe hRζ).trans (by nlinarith [(norm_nonneg _).trans (hτ ζ)])
  have hc := hζc (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
  set T := endTransferCoeff (V := V) q (fun _ ↦ 1) ζ
  have h₁ : ‖(M' (positiveEndChart q ζ) - M (positiveEndChart q ζ)).comp T‖ ≤ δ * τ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hc (hT1 ▸ hτ ζ) (norm_nonneg _) hδ)
  have h₂ : ‖(M (positiveEndChart q ζ)).comp T - G ζ.2‖ < ε₀ := by
    have h := hT₁ ζ.1 (by linarith) ζ.2 hζ.2
    rwa [dist_comm, dist_eq_norm, Prod.mk.eta] at h
  have h₃ : ‖G ζ.2 - N (ζ.1 - 2 * R, ζ.2)‖ < ε₀ := by
    have h := hT₂ (ζ.1 - 2 * R) (by linarith) ζ.2 hζ.2
    rwa [dist_eq_norm, Function.curry_apply] at h
  have hsplit : (M' (positiveEndChart q ζ)).comp T - N (ζ.1 - 2 * R, ζ.2) =
      (M' (positiveEndChart q ζ) - M (positiveEndChart q ζ)).comp T +
        ((M (positiveEndChart q ζ)).comp T - G ζ.2) + (G ζ.2 - N (ζ.1 - 2 * R, ζ.2)) := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [hsplit]
  exact norm_add₃_le.trans (by nlinarith)

/-- Read along the end chart, the cut-off to the part beyond the height `R` vanishes below `R`. -/
private theorem ae_positiveEndChartLp_symm_indicatorMultiplication_eq_zero (q : Puncture)
    (R : ℝ) (g : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    ∀ᵐ ζ ∂stripMeasure, ζ.1 < R →
      (positiveEndChartLp q).symm
        (Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R) g) ζ = 0 := by
  filter_upwards [coeFn_positiveEndChartLp_symm q
      (Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R) g),
    (quasiMeasurePreserving_positiveEndChart q).ae
      (Lp.indicatorMultiplication_ae (𝕜 := ℝ) (measurableSet_le_positiveEndCoord q R) g)]
    with ζ h₁ h₂ hζ
  rw [h₁, h₂, indicator_of_notMem (by simpa using hζ), smul_zero]

/-- The stabilized glued operator applied to the spliced inverse, minus the identity, is the error
of the cylinder piece read on `S`, minus the part below the height `R` of what the pair-of-pants
piece leaves unsolved. -/
private theorem jetOperator_endSplice_sub_eq {q : Puncture} {R : ℝ}
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal))
    (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure)
    (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁)
    (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂)
    (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    jetOperator 2 (volume.restrict thricePuncturedSphereReal) M'
        ((endSplice q R M' ι₁ Q₁ Q₂ hβ η).1 : Lp (V × V × V) 2 _) +
        (ι₁ (endSplice q R M' ι₁ Q₁ Q₂ hβ η).2.1 +
          positiveEndChartLp q (ι₂ (endSplice q R M' ι₁ Q₁ Q₂ hβ η).2.2)) - η =
      positiveEndChartLp q (jetOperator 2 stripMeasure
        (fun ζ ↦ (M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ))
          (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
            (Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).1 : Lp (V × V × V) 2 stripMeasure) -
        (endSpliceRhs q R M' ι₁ Q₁ η - ι₂ (Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).2)) -
      Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R).compl
        (η - (jetOperator 2 _ M' ((Q₁ η).1 : Lp (V × V × V) 2 _) + ι₁ (Q₁ η).2)) := by
  set f := η - (jetOperator 2 _ M'
    ((Q₁ η).1 : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) + ι₁ (Q₁ η).2)
    with hf
  set P := endSpliceRhs q R M' ι₁ Q₁ η with hP
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (Q₂ P).1
  have hD'Tr := jetOperator_endTransfer q (memLp_endTransferCoeff_endCutoff (V := V) q le_rfl) hM'
    (y : Lp (V × V × V) 2 stripMeasure)
  have hchart :
      positiveEndChartLp q P =
        Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R) f := by
    rw [hP, endSpliceRhs_apply, LinearIsometryEquiv.apply_symm_apply]
  have hχ : Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R) f =
      f - Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q R).compl f :=
    eq_sub_of_add_eq
      (Lp.indicatorMultiplication_add_compl (measurableSet_le_positiveEndCoord q R) f)
  rw [endSplice_apply]
  dsimp only
  rw [Submodule.coe_add, map_add, coe_farEndTransfer, hD'Tr, map_sub, map_sub, hchart, hχ, hf]
  abel

/-- The cylinder piece `(ξ₂, σ₂) = Q₂ h` of the spliced inverse solves `D_N ξ₂ = h - ι₂ σ₂`, and
`h - ι₂ σ₂` vanishes below `R`, where the slow cutoff is not `1`: so it is the slow cutoff times
`D_N ξ₂`. -/
private theorem ae_endSpliceRhs_sub_eq_smul {q : Puncture} {R : ℝ} (hR : 0 < R)
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    ∀ᵐ ζ ∂stripMeasure, (endSpliceRhs q R M' ι₁ Q₁ η -
      ι₂ (Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).2) ζ = slowCutoff R ζ.1 •
        jetOperator 2 stripMeasure N
          ((Q₂ (endSpliceRhs q R M' ι₁ Q₁ η)).1 : Lp (V × V × V) 2 stripMeasure) ζ := by
  set P := endSpliceRhs q R M' ι₁ Q₁ η with hP
  have hNP : jetOperator 2 stripMeasure N ((Q₂ P).1 : Lp (V × V × V) 2 stripMeasure) +
      ι₂ (Q₂ P).2 = P := by
    simpa using congrArg (fun T ↦ T P) hQ₂
  have hP0 : ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → P ζ = 0 := by
    rw [hP, endSpliceRhs_apply]
    exact ae_positiveEndChartLp_symm_indicatorMultiplication_eq_zero q R _
  rw [eq_sub_of_add_eq hNP]
  filter_upwards [Lp.coeFn_sub P (ι₂ (Q₂ P).2), hP0, hι₂ (Q₂ P).2] with ζ h₁ h₂ h₃
  by_cases hRζ : R ≤ ζ.1
  · rw [slowCutoff_eq_one hR.le hRζ, one_smul]
  · have hlt := lt_of_not_ge hRζ
    rw [h₁, Pi.sub_apply, h₂ hlt, h₃ hlt, sub_zero, smul_zero]

/-- **The error of the spliced inverse.** The stabilized glued operator applied to the spliced
inverse differs from the identity by the part below `R`, where `D'` is within `δ` of `D`, and by
the error of the cylinder piece, where the coefficient field of `D'` read along the end chart is
within `ε` of the cylinder field and the slow cutoff costs `2 L / R`. The sections of the cylinder
stabilizer `ι₂` must vanish below `R`, where the slow cutoff is not `1`. -/
private theorem norm_jetOperator_endSplice_sub_le {q : Puncture} {R L δ ε : ℝ} (hR : 0 < R)
    (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) {B' τ : ℝ} (hB' : 0 ≤ B')
    (hMB' : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B')
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ)
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)} {Kι : ℝ}
    (hKι : ‖ι₁‖ ≤ Kι) {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _) {K₁ : ℝ} (hK₁ : ‖Q₁‖ ≤ K₁)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) {K₂ : ℝ} (hK₂ : ‖Q₂‖ ≤ K₂)
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ) - N ζ‖ ≤ ε)
    (η : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    ‖jetOperator 2 (volume.restrict thricePuncturedSphereReal) M'
        ((endSplice q R M' ι₁ Q₁ Q₂ hβ η).1 : Lp (V × V × V) 2 _) +
        (ι₁ (endSplice q R M' ι₁ Q₁ Q₂ hβ η).2.1 +
          positiveEndChartLp q (ι₂ (endSplice q R M' ι₁ Q₁ Q₂ hβ η).2.2)) - η‖ ≤
      (δ * K₁ + (ε + 2 / R * L * (B' * τ)) * (K₂ * (1 + (B' + Kι) * K₁))) * ‖η‖ := by
  set P := endSpliceRhs q R M' ι₁ Q₁ η
  set f := η - (jetOperator 2 _ M'
    ((Q₁ η).1 : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) + ι₁ (Q₁ η).2)
  have hGR := (hM'.comp_quasiMeasurePreserving_top
    (quasiMeasurePreserving_positiveEndChart q)).clm_comp ∞
      (memLp_endTransferCoeff_endCutoff q le_rfl)
  have hGRB : ∀ᵐ ζ ∂stripMeasure,
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ)‖ ≤ B' * τ := by
    filter_upwards [(quasiMeasurePreserving_positiveEndChart q).ae hMB'] with ζ hζ
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hζ (hτ ζ) (norm_nonneg _) hB')
  -- The cylinder piece solves the equation beyond `R`, up to a small error.
  have hζ := ae_endSpliceRhs_sub_eq_smul (q := q) (M' := M') (ι₁ := ι₁) (Q₁ := Q₁) hR hι₂ hQ₂ η
  have hcyl := norm_jetOperator_cutoffL_sub_le hGR hN (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ hGRB (abs_deriv_slowCutoff_le hR hL) hε hGN hζ
  -- Below `R` only the pair-of-pants piece acts.
  have hMη : jetOperator 2 _ M ((Q₁ η).1 : Lp (V × V × V) 2 _) + ι₁ (Q₁ η).2 = η := by
    simpa using congrArg (fun T ↦ T η) hQ₁
  have hfD : f = jetOperator 2 _ M ((Q₁ η).1 : Lp (V × V × V) 2 _) -
      jetOperator 2 _ M' ((Q₁ η).1 : Lp (V × V × V) 2 _) := by
    rw [← add_sub_add_right_eq_sub (jetOperator 2 _ M ((Q₁ η).1 : Lp (V × V × V) 2 _)) _
      (ι₁ (Q₁ η).2), hMη]
  have hcore' := norm_indicatorMultiplication_compl_jetOperator_sub_le hδ hM hM' hcore
    ((Q₁ η).1 : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal))
  rw [← hfD, Submodule.norm_coe] at hcore'
  have hQ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have hξ : ‖(Q₁ η).1‖ ≤ K₁ * ‖η‖ := (norm_fst_le _).trans hQ
  have hx : ‖(Q₂ P).1‖ ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) :=
    (norm_fst_le _).trans ((Q₂.le_opNorm _).trans (mul_le_mul hK₂
      (norm_endSpliceRhs_le hM' hB' hMB' hKι hK₁ η) (norm_nonneg _)
      (Q₂.opNorm_nonneg.trans hK₂)))
  have hc : 0 ≤ ε + 2 / R * L * (B' * τ) := hε.trans (le_add_of_nonneg_right (by
    have := (norm_nonneg _).trans (hL 0); have := (norm_nonneg _).trans (hτ 0); positivity))
  rw [jetOperator_endSplice_sub_eq hβ hM' ι₁ ι₂ Q₁ Q₂ η]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  calc _ ≤ (ε + 2 / R * L * (B' * τ)) * (K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖)) +
        δ * (K₁ * ‖η‖) :=
        add_le_add (hcyl.trans (mul_le_mul_of_nonneg_left hx hc))
          (hcore'.trans (mul_le_mul_of_nonneg_left hξ hδ))
    _ = _ := by ring

/-- The arithmetic of the gluing estimate: with `δ = 1 / (8 (K₁ + (τ + 1) A + 1))`,
`ε₀ = 1 / (16 (A + 1))` and `R ≥ 16 L B' τ A + 1`, the error of the spliced inverse is at most
`1 / 2`. -/
private theorem glue_arith {K₁ A τ L B' R δ ε₀ : ℝ} (hK₁ : 0 ≤ K₁) (hA : 0 ≤ A) (hτ : 0 ≤ τ)
    (hR : 0 < R) (hδ : δ = 1 / (8 * (K₁ + (τ + 1) * A + 1))) (hε₀ : ε₀ = 1 / (16 * (A + 1)))
    (hRB : 16 * L * B' * τ * A + 1 ≤ R) :
    δ * K₁ + (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * (B' * τ)) * A ≤ 1 / 2 := by
  have h₁ : δ * (K₁ + (τ + 1) * A) ≤ 1 / 8 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 2 * ε₀ * A ≤ 1 / 8 := by
    have h : 2 * ε₀ * A = A / (8 * (A + 1)) := by
      rw [hε₀]
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 2 / R * L * (B' * τ) * A ≤ 1 / 8 := by
    have h : 2 / R * L * (B' * τ) * A = 2 * (L * B' * τ * A) / R := by ring
    rw [h, div_le_iff₀ hR]
    linarith
  have h : δ * K₁ + (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * (B' * τ)) * A =
      δ * (K₁ + (τ + 1) * A) + 2 * ε₀ * A + 2 / R * L * (B' * τ) * A := by ring
  rw [h]
  linarith

end Splice

/-! ### Gluing a cylinder into an end -/

section Gluing

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **Gluing a stabilized cylinder operator into an end of a stabilized pair-of-pants operator.**
Let `D` be a first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized from
`W^{1,2}_0(S, V)` to `L²(S, W)` through an essentially bounded coefficient field `M` on the
conformal jets of the cylindrical weight, and let `D_N` be a first-order operator on the cylinder
`ℝ × S¹` with an essentially bounded coefficient field `N`. Suppose that their ends match at the
end `q` of `S`: read along the positive end chart `φ'_q`, the coefficient field of `D` converges to
`G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Let
`ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²` be bounded linear maps, the sections `ι₂ σ₂` vanishing for
`s < -T`, and suppose that the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and
`(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height `s` on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`endGluedStabilizer`) has a bounded linear right
inverse of norm at most `C`. So the stabilized operators obtained by gluing the cylinder into the
end `q` along a neck of length `2R` have right inverses bounded independently of `R`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      (endTransferCoeff q (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            (endGluedStabilizer q ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨τ, hτ0, hτT⟩ := exists_forall_norm_endTransferCoeff_endCutoff_le (V := V) q
  have hτ := hτT 1 le_rfl
  -- Opaque names for the constants keep the arithmetic away from the operator norms.
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = ‖Q₁‖ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = ‖Q₂‖ := ⟨_, rfl⟩
  obtain ⟨Kι, hKι⟩ : ∃ K, K = ‖ι₁‖ := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 0 := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ Q₁.opNorm_nonneg
  have hKι0 : 0 ≤ Kι := hKι ▸ ι₁.opNorm_nonneg
  have hB'0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A, A = K₂ * (1 + (B' + Kι) * K₁) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (hK₂ ▸ Q₂.opNorm_nonneg) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (8 * (K₁ + (τ + 1) * A + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (16 * (A + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  refine ⟨δ, hδ0, max (max (max 4 T) (2 * T₁)) (max (-T₂) (max (2 * L) (16 * L * B' * τ * A + 1))),
    2 * (K₁ + (τ * 2 + 1) * A), fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨⟨hR2, hRT⟩, hRT₁⟩, hRT₂, hRL, hRB⟩ := hR
  have hR0 : 0 < R := by linarith
  have hMB' := hMB.mono fun z hz ↦ hz.trans (hB' ▸ le_max_left B 0)
  have hβ (s : ℝ) : |deriv (slowCutoff R) s| ≤ 1 :=
    (abs_deriv_slowCutoff_le hR0 hL s).trans (by rw [div_mul_eq_mul_div, div_le_one hR0]; linarith)
  obtain ⟨Q₂', hQ₂', hQ₂'n⟩ := exists_rightInverse_coprod_jetOperator_comp_add hN hQ₂ (-(2 * R))
  -- Once `R ≥ T`, the translated stabilizer vanishes below `R`.
  have hι₂' (σ : S₂) : ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → translateLp (-(2 * R)) (ι₂ σ) ζ = 0 :=
    (ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ).mono fun _ h hζ ↦ h (by linarith)
  have hGN := ae_norm_comp_endTransferCoeff_sub_le (M := M) hR2 hRT₁ hRT₂ hδ0.le hτ hT₁ hT₂ hcore
    hend
  -- The spliced inverse is within `1 / 2` of a right inverse.
  have hest : ‖(((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)).comp (endSplice q R M' ι₁ Q₁ Q₂' hβ) -
          ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η ↦ ?_
    refine (norm_jetOperator_endSplice_sub_le hR0 hL hβ hδ0.le (by positivity) hM hM' hB'0 hMB'
      hτ (hN.comp_measurePreserving (measurePreserving_add_strip _)) hKι.ge hι₂' hQ₁ hK₁.ge hQ₂'
      (hK₂ ▸ hQ₂'n) hcore hGN η).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hA]
    exact glue_arith hK₁0 hA0 hτ0 hR0 hδ hε₀ hRB
  obtain ⟨Q, hQ, hQn⟩ :=
    ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half _ _ hest
  have hQ₀ := norm_endSplice_le hM' hB'0 hMB' hKι.ge hK₁.ge (hK₂ ▸ hQ₂'n) hτ0 hτ hβ
  rw [← hA] at hQ₀
  exact ⟨Q, hQ, hQn.trans (by linarith)⟩

/-- **Gluing a cylinder operator into an end of a pair-of-pants operator.** Let `D` be a
first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized from `W^{1,2}_0(S, V)` to
`L²(S, W)` through an essentially bounded coefficient field `M` on the conformal jets of the
cylindrical weight, and let `D_N` be a first-order operator on the cylinder `ℝ × S¹` with an
essentially bounded coefficient field `N`. Suppose that their ends match at the end `q` of `S`:
read along the positive end chart `φ'_q`, the coefficient field of `D` converges to `G(t)` as
`s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and
`D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height `s` on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear right inverse of
norm at most `C`. So the operators obtained by gluing the cylinder into the end `q` along a neck
of length `2R` have right inverses bounded independently of `R`. This is the case of zero
stabilizers in `exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      (endTransferCoeff q (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  -- The zero stabilizer on the zero space.
  have h0 : ∀ σ : Unit, ∀ᵐ z ∂stripMeasure,
      (0 : Unit →L[ℝ] Lp W 2 stripMeasure) σ z = 0 := fun σ ↦ by
    filter_upwards [Lp.coeFn_zero W 2 stripMeasure] with z hz
    rw [zero_apply, hz, Pi.zero_apply]
  obtain ⟨δ, hδ, R₀, C, h⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing q
    hM hN hMG hNG (ι₁ := (0 : Unit →L[ℝ] _)) (T := 0) (fun σ ↦ (h0 σ).mono fun z hz _ ↦ hz)
    (Q₁ := Q₁.prod 0) (Q₂ := Q₂.prod 0)
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₁])
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₂]) B
  refine ⟨δ, hδ, R₀, C, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := h R hR M' hM' hMB hcore hend
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).comp Q, ?_, Q.opNorm_fst_comp_le.trans hQn⟩
  have hj : endGluedStabilizer q (0 : Unit →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
      (0 : Unit →L[ℝ] Lp W 2 stripMeasure) R = 0 := by
    ext <;> simp
  rw [← hQ, hj, ContinuousLinearMap.coprod_zero_right, ← ContinuousLinearMap.comp_assoc]

end Gluing

end TauCeti.Floer
