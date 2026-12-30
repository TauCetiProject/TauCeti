/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Continuity.BandChart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Continuity

/-!
# Continuity of glued PSS planes in the gluing parameter

Let `u` be a map on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and `v` a
cylinder, joined at the end of the plane through a loop `x` to the pre-glued planes
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`. The maps `w_R` do not lie in the Sobolev space
`W^{1,p}(ℂ)` of the cylindrical metric `ρ (ds² + dt²)`, but their differences do: this file proves
that `w_R - w_{R₀}` represents an element of `W^{1,p}(ℂ)` that tends to zero as `R → R₀`
(`TauCeti.Floer.PSSPlane.exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub`). Corrections
`ξ_R` that converge in `W^{1,p}(ℂ)` therefore give maps `w_R + ξ_R` that converge uniformly on the
plane (`TauCeti.Floer.PSSPlane.tendstoUniformly_preglueEnd_add_continuousValue`).

The solutions `w_R + ξ_R` of the Floer equation near `w_R` form a family over the kernel of the
linearized operator, and the end constraint `TauCeti.Floer.PSSPlane.endConstraint`, which asks that
`w_R + ξ_R` meet a given hyperplane at `φ(z₀ + (2R, 0))` for the end lift
`φ(s, t) = exp (2π (s + i t))`, singles out one of them. The solutions so chosen depend continuously
on `R` for large `R`, provided that `ξ_R → 0` as `R → ∞` and that the linearized operators together
with the constraint have left inverses bounded independently of `R` (`TauCeti.Floer.PSSPlane.`
`exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add`).

The estimate for the orthonormal jets splits the plane at the height `R₀ + 2` of the end lift.

* On the disc below that height, a compact set containing the pole, `w_R → w_{R₀}` uniformly with
  first derivatives, since `w_R` is smooth in `R` and the point together
  (`TauCeti.Floer.PSSPlane.contDiffOn_uncurry_preglueEnd`).
* Beyond that height, read in the end lift, `w_R` is the translate `v(s - 2R, t)`, and the
  translation estimate on the strip applies (`TauCeti.ConformalBandChart.`
  `tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub`).

This is the counterpart for PSS planes of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Continuity` for pairs of pants.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open TauCeti.StripSobolev (stripMeasure jet)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

section Difference

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → V} {u v : ℝ × ℝ → V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {R₀ : ℝ}

/-- **The orthonormal jets of `w_R - w_{R₀}` tend to zero in `Lᵖ(ℂ)` as `R → R₀`.** Let
`1 ≤ p < ∞` and `R₀ > 1`, let `u` be `C¹` on the plane, `x` a `C¹` loop and `v` a `C²` map, of
period one in `t`, with the jet of `∂s v` in `Lᵖ` of the strip. Then for `R` near `R₀` the
orthonormal jet of the difference `w_R - w_{R₀}` of the pre-glued planes lies in `Lᵖ(ℂ, ρ ds dt)`,
and its norm tends to zero as `R → R₀`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub (hpt : p ≠ ∞)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) :
    (∀ᶠ R in 𝓝 R₀, MemLp (orthonormalJet cylindricalWeight
        (preglueEnd x u v R - preglueEnd x u v R₀)) p (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun R ↦ eLpNorm (orthonormalJet cylindricalWeight
        (preglueEnd x u v R - preglueEnd x u v R₀)) p (areaMeasure univ cylindricalWeight))
          (𝓝 R₀) (𝓝 0) := by
  have hw {R : ℝ} (hR : 1 < R) := contDiff_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp hR.le
  have hd : ∀ᶠ R in 𝓝 R₀, ContDiffOn ℝ 1 (preglueEnd x u v R - preglueEnd x u v R₀) univ :=
    (eventually_gt_nhds hR₀).mono fun R hR ↦ ((hw hR).sub (hw hR₀)).contDiffOn
  refine eventually_memLp_and_tendsto_eLpNorm_of_tendsto_eLpNorm_indicator (T := R₀ + 2)
    (isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_contDiffOn_uncurry
      (isCompact_setOf_norm_equivRealProdCLM_symm_le _) (subset_univ _) p
      (contDiffOn_uncurry_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp) (Ioi_mem_nhds hR₀)) ?_
  have hΦ := endLiftBandChart_chart
  simp only [preglueEnd_eq_preglueEndChart, ← hΦ] at hd ⊢
  exact endLiftBandChart.tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub
    isWeight_cylindricalWeight hpt (hΦ ▸ isEndChart_realChart_positive)
    (measurableSet_lt measurable_const measurable_endLiftCoord.fst)
    (fun ζ ↦ by
      rw [mem_ofPred_eq, hΦ, endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift])
    (fun _ _ ↦ mem_univ _)
    (fun ζ hζ ↦ ⟨one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith),
      endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ⟩)
    hxp hv hvp hj (by linarith) hd

/-- **Pre-glued planes depend continuously on the gluing parameter in `W^{1,p}(ℂ)`.** Let
`1 ≤ p < ∞` and `R₀ > 1`, let `u` be `C²` on the plane, `x` a `C²` loop and `v` a `C²` map, of
period one in `t`, with the jet of `∂s v` in `Lᵖ` of the strip. Then there are sections
`δ_R ∈ W^{1,p}(ℂ)` that tend to zero as `R → R₀` and, for `R` near `R₀`, represent the orthonormal
jet of the difference `w_R - w_{R₀}` of the pre-glued planes. The maps `w_R` themselves need not lie
in this space. -/
theorem exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub (hpt : p ≠ ∞)
    (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) :
    ∃ δ : ℝ → W1p V univ cylindricalWeight p, Tendsto δ (𝓝 R₀) (𝓝 0) ∧
      ∀ᶠ R in 𝓝 R₀, (δ R : Lp (V × V × V) p (areaMeasure univ cylindricalWeight))
        =ᵐ[areaMeasure univ cylindricalWeight]
          orthonormalJet cylindricalWeight (preglueEnd x u v R - preglueEnd x u v R₀) := by
  obtain ⟨hm, ht⟩ := eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub
    hpt (hx.of_le one_le_two) hxp (hu.of_le one_le_two) hv hvp hj hR₀
  exact Eventually.exists_tendsto_zero_ae_eq_orthonormalJet
    ((eventually_gt_nhds hR₀).mono fun R hR ↦ toLp_orthonormalJet_mem_W1p hpt
      ((contDiff_preglueEnd (n := 2) hx hxp hu hv hvp hR.le).sub
        (contDiff_preglueEnd (n := 2) hx hxp hu hv hvp hR₀.le))) hm ht

/-- **Convergence of the corrections gives uniform convergence of the corrected pre-glued planes.**
Let `2 < p < ∞` and `R₀ > 1`, and let `u`, `x` and `v` be as in `TauCeti.Floer.PSSPlane.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub`. If sections
`ξ_R ∈ W^{1,p}(ℂ)` converge to `ξ₀` as `R → R₀`, along any filter, then the maps `w_R + ξ_R`, read
through the continuous representatives, converge to `w_{R₀} + ξ₀` uniformly on the plane. -/
theorem tendstoUniformly_preglueEnd_add_continuousValue [CompleteSpace V] (hp : 2 < p)
    (hpt : p ≠ ∞) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) {l : Filter ℝ}
    (hl : l ≤ 𝓝 R₀) {ξ : ℝ → W1p V univ cylindricalWeight p}
    {ξ₀ : W1p V univ cylindricalWeight p} (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    TendstoUniformly (fun R z ↦ preglueEnd x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
      (fun z ↦ preglueEnd x u v R₀ z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ₀ z) l :=
  tendstoUniformlyOn_univ.1 <|
    hasBoundedGeometry_cylindricalWeight.tendstoUniformlyOn_add_continuousValue hp hpt
      (((eventually_gt_nhds hR₀).filter_mono hl).mono fun _ hR ↦
        ((contDiff_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp hR.le).sub
          (contDiff_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp hR₀.le)).contDiffOn)
      ((eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub hpt hx hxp hu hv hvp hj
        hR₀).2.mono_left hl) hξ

end Difference

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → V →L[ℝ] V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {G' : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Small glued planes satisfying the end constraint depend continuously on the gluing
parameter.** Let `2 < p < ∞`, let the Floer data on the plane be continuous and bounded in the
metric with two derivatives, and let `u`, `x` and `v` be as in
`TauCeti.Floer.PSSPlane.exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub`. Suppose that for
large `R` the maps `w_R = preglueEnd x u v R` have `ρ^(-1/2) ‖∂t w_R‖ ≤ B`, and the linearized
operator `D_{w_R}` together with the end constraint of `l` at `z₀` has a left inverse of norm at
most `A`.

Let `ξ_R ∈ W^{1,p}(ℂ)` tend to zero as `R → ∞` such that for large `R` the section `ξ_R` satisfies
the end constraint and `w_R + ξ_R` solves the Floer equation in jet form almost everywhere on the
plane. Then `R ↦ ξ_R` is continuous into `W^{1,p}(ℂ)` for large `R`. -/
theorem exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hp : 2 < p) (hpt : p ≠ ∞)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure)
    (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {C : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} {A B : ℝ}
    (hB : ∀ᶠ R in atTop, ∀ z,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1)‖ ≤ B)
    (hA : ∀ᶠ R in atTop, ∃ S : Lp V p (areaMeasure univ cylindricalWeight) × ℝ →L[ℝ]
          W1p V univ cylindricalWeight p,
      S.comp ((ω.floerConformalW1pOperator univ cylindricalWeight p J Ks Kt
        (preglueEnd x u v R)).prod (endConstraint p z₀ l R)) = ContinuousLinearMap.id ℝ _ ∧
          ‖S‖ ≤ A)
    {ξ : ℝ → W1p V univ cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0))
    (hξl : ∀ᶠ R in atTop, endConstraint p z₀ l R (ξ R) = 0)
    (hξF : ∀ᶠ R in atTop, ∀ᵐ z ∂areaMeasure univ cylindricalWeight,
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
          ((ξ R : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
        J z (preglueEnd x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
            ((ξ R : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z (preglueEnd x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) = 0) :
    ∃ R₀, ContinuousOn ξ (Ioi R₀) :=
  ω.exists_continuousOn_Ioi_of_eventually_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight (by simp) hp hpt hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt
    ((eventually_ge_atTop 1).mono fun R hR ↦
      ((contDiff_preglueEnd (n := 2) hx hxp hu hv hvp hR).differentiable
        two_ne_zero).differentiableOn) (hB.mono fun R hR z _ ↦ hR z)
    ((eventually_gt_atTop 1).mono fun R hR ↦
      exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub hpt hx hxp hu hv hvp hj hR)
    (.of_forall fun _ ↦ (continuous_endConstraint hp hpt z₀ l).continuousAt) hA hξ hξl hξF

end Family

end TauCeti.Floer.PSSPlane
