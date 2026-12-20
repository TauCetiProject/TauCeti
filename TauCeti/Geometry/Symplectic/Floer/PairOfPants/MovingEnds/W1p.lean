/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# The Sobolev spaces `W^{1,p}` of a sphere with moving input ends and their Sobolev embedding

The associativity of the pair-of-pants product is proved with a family of spheres whose input
punctures move in `ℂ` while the output stays at `∞` (`TauCeti.Floer.associativityPerturbation`).
For centers `c i`, the sphere with moving input ends is the plane minus the centers, with the
conformal metric `ρ |dw|²` for the cylindrical weight `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹`
(`TauCeti.Floer.movingEndsWeight`). Gluing a Floer cylinder to an end of a member of the family
corrects an approximate solution by the Newton iteration of the nonlinear Floer operator, which is
defined on increments that are continuous, so that they can be inserted into the nonlinear
coefficients `J(u)` and `X_K(u)`; its Sobolev setting is therefore `W^{1,p}` with `p > 2`.

This file proves that this weight has bounded geometry for every choice of centers
(`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`): the ball of radius `1 / (4 √(ρ z))` about a
point `z` of the plane minus the centers stays off the centers, and on it `ρ` stays within the
factor `8` of `ρ z`. Indeed `1 / √(ρ z)` is at most the distance `|w - c i|` to each center
(`TauCeti.Floer.inv_sqrt_movingEndsWeight_le_norm_sub`), so on the ball each of these distances
changes by at most half, and at most `1 + |w|` (`TauCeti.Floer.inv_sqrt_movingEndsWeight_le`), so on
the ball `1 + |w|²` changes by at most the factor `8`. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p` of the sphere with moving input ends embeds continuously into the
bounded continuous functions for `2 < p < ∞` (`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`).
The constants `1 / 4` and `8` do not depend on the centers
(`TauCeti.Floer.forall_ne_and_movingEndsWeight_le_and_le_of_mem_ball`), so neither does the bound
on the norm of the embedding
(`TauCeti.Floer.exists_forall_norm_continuousValue_movingEndsWeight_le`), which the Newton
iteration uses along families of spheres whose input ends move.

The sphere with moving input ends is the plane minus finitely many points
(`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), so the Newton iteration of a
conformal metric applies on it with the bound on the reference map required off the centers only
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`).

A solution near a configuration broken at an end is compared with a pre-glued map through their
difference, which is `C²` off the centers but not compactly supported there. Since
`ρ^(-1/2) ≤ |w - c i|` and `ρ^(-1/2) ≤ 1 + |w|`, the metric `ρ |dw|²` is at least that of a
cylinder near every center and near `∞`, and every map that is `C²` on the plane minus the centers
with orthonormal jet in `Lᵖ(ρ ds dt)`, `1 ≤ p < ∞`, has the class of that jet in `W^{1,p}_0`
(`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_movingEnds`, from
`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_puncturedPlane`).

Such `Lᵖ` norms are estimated piece by piece: for nonzero scales `a i` of the input ends and
`T ≥ 0`, the `Lᵖ(ρ ds dt)` norm of a function is at most the sum of its norms on the compact
truncation `Σ_T` and beyond the height `T` on each end
(`TauCeti.Floer.eLpNorm_le_indicator_puncturedSphereTruncation_add_sum`). Far out on an end,
beyond a height `T ≥ 2`, the `Lᵖ(ρ ds dt)` norm of an orthonormal jet is bounded by the `Lᵖ` norm
on the strip of the jet read in the end chart
(`TauCeti.Floer.exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set MeasureTheory
open TauCeti.ThricePuncturedSphere (puncturedSphereTruncation
  isCompact_preimage_puncturedSphereTruncation)
open scoped ENNReal

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι]

/-- **The balls of bounded geometry of a sphere with moving input ends**: the ball of radius
`1 / (4 √(ρ z))` about a point `z` of the plane minus the centers `c i` lies off the centers, and on
it the weight `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹` stays within the factor `8` of `ρ z`. The
constants `1 / 4` and `8` do not depend on the centers. -/
theorem forall_ne_and_movingEndsWeight_le_and_le_of_mem_ball (c : ι → ℂ) {z y : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hy : y ∈ ball z (1 / 4 / √(movingEndsWeight c z))) :
    (∀ i, Complex.equivRealProdCLM.symm y ≠ c i) ∧
      movingEndsWeight c y ≤ 8 * movingEndsWeight c z ∧
      movingEndsWeight c z ≤ 8 * movingEndsWeight c y := by
  rw [movingEndsWeight_apply c y, movingEndsWeight_apply c z]
  set w := Complex.equivRealProdCLM.symm z
  set w' := Complex.equivRealProdCLM.symm y
  set r := (√(movingEndsWeight c z))⁻¹
  -- The complex distance between the two points is at most `r / 2`.
  have hd : ‖w' - w‖ ≤ r / 2 :=
    (norm_equivRealProdCLM_symm_sub_lt_two_mul_of_mem_ball hy).le.trans_eq (by ring)
  -- Each term `|w - c i|⁻²` changes by at most the factor `4`.
  have hdi (i : ι) : ‖(w' - c i) - (w - c i)‖ ≤ ‖w - c i‖ / 2 := by
    rw [sub_sub_sub_cancel_right]
    linarith [inv_sqrt_movingEndsWeight_le_norm_sub (c := c) i (hz i)]
  have hS₁ : ∑ i, (‖w' - c i‖ ^ 2)⁻¹ ≤ 4 * ∑ i, (‖w - c i‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half (hdi i)
  have hS₂ : 4⁻¹ * ∑ i, (‖w - c i‖ ^ 2)⁻¹ ≤ ∑ i, (‖w' - c i‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half (hdi i)
  -- The term `(1 + |w|²)⁻¹` changes by at most the factor `8`.
  have hr : r ≤ 1 + ‖w‖ := inv_sqrt_movingEndsWeight_le c z
  have hdT : ‖w' - w‖ ≤ (1 + ‖w‖) / 2 := by linarith
  have hT₁ := inv_one_add_norm_sq_le_eight_mul_inv_one_add_norm_sq_of_norm_sub_le hdT
  have hT₂ := inv_eight_mul_inv_one_add_norm_sq_le_inv_one_add_norm_sq_of_norm_sub_le hdT
  refine ⟨fun i ↦ ?_, by linarith, by linarith⟩
  have hp := (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i)))).trans_le
    (half_norm_le_norm_of_norm_sub_le_half (hdi i))
  exact sub_ne_zero.1 (norm_pos_iff.1 hp)

/-- **The cylindrical weight of a sphere with moving input ends has bounded geometry**: the ball
of radius `1 / (4 √(ρ z))` about a point `z` of the plane minus the centers `c i` lies off the
centers, and on it the weight `ρ(w) = ∑ i |w - c i|⁻² + (1 + |w|²)⁻¹` stays within the factor `8` of
`ρ z` (`TauCeti.Floer.forall_ne_and_movingEndsWeight_le_and_le_of_mem_ball`). -/
theorem hasBoundedGeometry_movingEndsWeight (c : ι → ℂ) :
    ConformalSobolev.HasBoundedGeometry {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) where
  isWeight := isWeight_movingEndsWeight c
  exists_ball := ⟨1 / 4, by norm_num, 8, fun _ hz _ hy ↦
    forall_ne_and_movingEndsWeight_le_and_le_of_mem_ball c hz hy⟩

/-- **The Sobolev embedding of a sphere with moving input ends is bounded independently of the
centers.** For `2 < p < ∞` there is a bound `E` on the norm of the Sobolev embedding
`W^{1,p}_0 → C⁰_b` (`TauCeti.ConformalSobolev.continuousValue`) of the plane minus the centers
`c i` with the cylindrical weight `TauCeti.Floer.movingEndsWeight c`, the same for all centers: the
weights have bounded geometry with the common constants `1 / 4` and `8`. So the Newton iteration
applies uniformly along a family of spheres whose input ends move, such as the plumbed spheres of
growing neck length. -/
theorem exists_forall_norm_continuousValue_movingEndsWeight_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ E : ℝ, ∀ c : ι → ℂ,
      ‖ConformalSobolev.continuousValue (V := V) p (hasBoundedGeometry_movingEndsWeight c)‖ ≤
        E := by
  obtain ⟨E, hE⟩ := ConformalSobolev.exists_forall_norm_continuousValue_le (V := V) hp hpt
    (c := 1 / 4) (by norm_num) 8
  exact ⟨E, fun c ↦ hE _ fun _ hz _ hy ↦
    forall_ne_and_movingEndsWeight_le_and_le_of_mem_ball c hz hy⟩

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of a sphere with moving input ends.** For
`1 ≤ p < ∞` and centers `c i`, if a map `ξ` is `C²` on the plane minus the centers and its
orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c` lies in `Lᵖ(ρ ds dt)`, then the class of that jet lies in
`W^{1,p}_0`, although `ξ` need not be compactly supported off the centers. -/
theorem toLp_orthonormalJet_mem_W1p_movingEnds {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ι → ℂ} (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hj : MeasureTheory.MemLp (ConformalSobolev.orthonormalJet (movingEndsWeight c) ξ) p
      (ConformalSobolev.areaMeasure {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c))) :
    hj.toLp (ConformalSobolev.orthonormalJet (movingEndsWeight c) ξ) ∈
      ConformalSobolev.W1p V {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p :=
  ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_puncturedPlane (isWeight_movingEndsWeight c)
    (inv_sqrt_movingEndsWeight_le c) (fun _ i hz ↦ inv_sqrt_movingEndsWeight_le_norm_sub i hz) hpt
    hξ hj

/-- **The truncation and the ends cover the sphere with moving input ends**: for a function `F`,
nonzero scales and `T ≥ 0`, the `Lᵖ(U, ρ ds dt)` norm of `F` is at most the sum of its norms on the
truncation `Σ_T` and beyond the height `T` on each end, for `1 ≤ p`. -/
theorem eLpNorm_le_indicator_puncturedSphereTruncation_add_sum {c a : ι → ℂ} {E : Type*}
    [NormedAddCommGroup E] (ha : ∀ i, a i ≠ 0) (F : ℝ × ℝ → E) {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (hT : 0 ≤ T) :
    eLpNorm F p (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) ≤
      eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T).indicator F) p
          (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) +
        ∑ e, eLpNorm ({z | T < movingEndCoord c a e z}.indicator F) p
          (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) := by
  set μ := ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)
  set K := Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T
  set D : Option ι → Set (ℝ × ℝ) := fun e ↦ {z | T < movingEndCoord c a e z}
  have hKm : MeasurableSet K :=
    (isCompact_preimage_puncturedSphereTruncation c a T).isClosed.measurableSet
  have hDm (e : Option ι) : MeasurableSet (D e) :=
    measurableSet_lt measurable_const (measurable_movingEndCoord c a e)
  -- A point of `U` off `Σ_T` lies beyond the height `T` on some end.
  have hcover : movingEndsDomain c ⊆ ⋃ o : Option (Option ι), o.elim K D := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · exact mem_iUnion.2 ⟨none, hzK⟩
    · obtain ⟨e, he⟩ : ∃ e, T < movingEndCoord c a e z := by
        by_contra! h
        exact hzK ((mem_preimage_puncturedSphereTruncation_iff ha hT).2 ⟨hz, h⟩)
      exact mem_iUnion.2 ⟨some e, he⟩
  have hμ : μ.restrict (movingEndsDomain c) = μ := Measure.restrict_eq_self_of_ae_mem
    (ConformalSobolev.ae_areaMeasure_mem (isOpen_movingEndsDomain c).measurableSet)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
  have hD (e : Option ι) : eLpNorm ({z | T < movingEndCoord c a e z}.indicator F) p μ =
      eLpNorm F p (μ.restrict (D e)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hDm e).nullMeasurableSet
  simp only [hD]
  simpa only [hμ, Fintype.sum_option, Option.elim_none, Option.elim_some] using
    eLpNorm_restrict_le_sum_of_subset_iUnion (μ := μ) F Fact.out hcover

section EndChart

open Real StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`Lᵖ` norms on an end, from the strip.** If the discs `|w - c i| < |a i| / 2` of the input
ends, of nonzero scales, are pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`, then for
every end `e` there is `M` such that, far out on `e`, beyond any height `T ≥ 2`, the
`Lᵖ(U, ρ ds dt)` norm of the orthonormal jet of a map `f`, differentiable at the points of the end
beyond the height `T` and with a.e. strongly measurable orthonormal jet, is at most `M` times the
`Lᵖ` norm on the strip of the jet of `f` read in the end chart beyond the same height, for
`1 ≤ p < ∞`. -/
theorem exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart {c a : ι → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : p ≠ ∞) :
    ∃ M : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ f : ℝ × ℝ → V,
      AEStronglyMeasurable (ConformalSobolev.orthonormalJet (movingEndsWeight c) f)
        (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) →
      (∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (movingEndChart c a e ζ)) →
      eLpNorm ({z | T < movingEndCoord c a e z}.indicator
          (ConformalSobolev.orthonormalJet (movingEndsWeight c) f)) p
          (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) ≤
        ENNReal.ofReal M *
          eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (jet (f ∘ movingEndChart c a e))) p
            stripMeasure := by
  obtain ⟨C, hC⟩ := exists_forall_movingEndBandChart_scale_mul_sqrt_le ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hchart : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  refine ⟨max C 1 * (max C 1 + 2), fun T hT f hfm hf ↦ ?_⟩
  rw [← hchart] at hf ⊢
  -- The chart reads the part of the end beyond the height `T` as the part `s > T` of the strip,
  -- where the conformal factor `r √ρ` lies between `1` and `max C 1`.
  refine Φ.eLpNorm_indicator_orthonormalJet_le (isWeight_movingEndsWeight c) hp
    (measurableSet_lt measurable_const (measurable_movingEndCoord c a e)) (fun ζ ↦ ?_)
    (fun ζ hζ ↦ ⟨?_, ?_⟩) hfm hf
  · rw [Set.mem_ofPred_eq, hchart, movingEndCoord_movingEndChart fun i _ ↦ ha i]
  · rw [hchart]
    exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith)
  · rw [hchart]
    exact (hC ζ (by linarith)).trans (le_max_left _ _)

end EndChart

end TauCeti.Floer
