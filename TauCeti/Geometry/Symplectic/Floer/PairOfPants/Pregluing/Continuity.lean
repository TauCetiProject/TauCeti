/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Continuity.BandChart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Continuity

/-!
# Continuity of glued pairs of pants in the gluing parameter

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}` and `v` a cylinder, joined at the end `q` of
`S` through a loop `x` to the pre-glued pairs of pants `w_R = TauCeti.Floer.preglueEnd q x u v R`.
The maps `w_R` do not lie in the Sobolev space `W^{1,p}_0(S)` of the cylindrical metric
`ρ (ds² + dt²)`, but their differences do: this file proves that `w_R - w_{R₀}` represents an
element of `W^{1,p}_0(S)` that tends to zero as `R → R₀`
(`TauCeti.Floer.exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub`). Corrections `ξ_R` that
converge in `W^{1,p}_0(S)` therefore give maps `w_R + ξ_R` that converge uniformly on `S`
(`TauCeti.Floer.tendstoUniformlyOn_preglueEnd_add_continuousValue`). If `ξ_R` depends continuously
on `R` and the data are continuous, then `w_R(z) + ξ_R(z)` is continuous in `(R, z)`
(`TauCeti.Floer.continuousOn_uncurry_preglueEnd_add_continuousValue`).

The solutions `w_R + ξ_R` of the Floer equation near `w_R` form a family over the kernel of the
linearized operator, and the end constraint `TauCeti.Floer.endConstraint`, which asks that
`w_R + ξ_R` meet a given hyperplane at `φ'_q(z₀ + (2R, 0))` for the positive end chart `φ'_q`,
singles out one of them. The solutions so chosen depend continuously on `R` for large `R`, provided
that `ξ_R → 0` as `R → ∞` and that the linearized operators together with the constraint have left
inverses bounded independently of `R`
(`TauCeti.SymplecticForm.exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add`).

The estimate for the orthonormal jets splits `S` into three parts.

* On the truncation of `S` at the height `R₀ + 2`, a compact set, `w_R → w_{R₀}` uniformly with
  first derivatives, since `w_R` is smooth in `R` and the point together
  (`TauCeti.Floer.contDiffOn_uncurry_preglueEnd`,
  `TauCeti.ConformalSobolev.IsWeight.`
  `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_contDiffOn_uncurry`).
* On the ends other than `q`, both maps are `u`.
* Beyond the height `R₀ + 2` of the end `q`, read in the positive end chart, `w_R` is the translate
  `v(s - 2R, t)`. The translation estimate on the strip bounds the `Lᵖ` norm of the jet of the
  difference by a multiple of `|R - R₀|` times that of the jet of `∂s v`
  (`TauCeti.ConformalBandChart.`
  `tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub`).

This is the counterpart, at an end of the pair of pants, of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Continuity` for glued cylinders.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing map.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Filter Set Topology Function MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev
open TauCeti.StripSobolev (stripMeasure jet)
open scoped ENNReal NNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Puncture} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R₀ : ℝ}

/-- **The orthonormal jets of `w_R - w_{R₀}` tend to zero in `Lᵖ(S)` as `R → R₀`.** Let
`1 ≤ p < ∞` and `R₀ > 1`, let `u` be `C¹` on `S`, `x` a `C¹` loop and `v` a `C²` map, of period one
in `t`, with the jet of `∂s v` in `Lᵖ` of the strip. Then for `R` near `R₀` the orthonormal jet of
the difference `w_R - w_{R₀}` of the pre-glued pairs of pants lies in `Lᵖ(S, ρ ds dt)`, and its norm
tends to zero as `R → R₀`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub (hpt : p ≠ ∞)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) :
    (∀ᶠ R in 𝓝 R₀, MemLp (orthonormalJet cylindricalWeight
        (preglueEnd q x u v R - preglueEnd q x u v R₀)) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun R ↦ eLpNorm (orthonormalJet cylindricalWeight
        (preglueEnd q x u v R - preglueEnd q x u v R₀)) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)) (𝓝 R₀) (𝓝 0) := by
  have hw {R : ℝ} (hR : 1 < R) :=
    contDiffOn_preglueEnd (q := q) hx hxp hu (hv.of_le one_le_two) hvp hR.le
  refine eventually_memLp_and_tendsto_eLpNorm_of_tendsto_eLpNorm_indicator (T := R₀ + 2)
    (isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_contDiffOn_uncurry
      (isCompact_preimage_truncation (R₀ + 2))
      (preimage_truncation_subset_thricePuncturedSphereReal (R₀ + 2)) p
      (contDiffOn_uncurry_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp) (Ioi_mem_nhds hR₀))
    fun r ↦ ?_
  by_cases hrq : r = q
  · subst hrq
    have hΦ := positiveEndBandChart_chart r
    simp only [preglueEnd_eq_preglueEndChart, ← hΦ] at hw ⊢
    exact (positiveEndBandChart r).tendsto_eLpNorm_indicator_orthonormalJet_preglueEndChart_sub
      isWeight_cylindricalWeight hpt (hΦ ▸ isEndChart_positiveEndChart r)
      (measurableSet_lt measurable_const (measurable_positiveEndCoord r).fst)
      (fun ζ ↦ by rw [hΦ, mem_ofPred_eq, fst_positiveEndCoord_positiveEndChart])
      (fun ζ hζ ↦ hΦ ▸ positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (fun ζ hζ ↦ ⟨one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight r ζ,
        positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi r (by linarith)⟩)
      hxp hv hvp hj (by linarith) ((eventually_gt_nhds hR₀).mono fun R hR ↦ (hw hR).sub (hw hR₀))
  · -- On the other ends both maps are `u`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_nhds hR₀] with R hR
    rw [eq_comm, eLpNorm_eq_zero_of_ae_zero]
    filter_upwards [ae_areaMeasure_mem isOpen_thricePuncturedSphereReal.measurableSet] with z hz
    by_cases hzr : R₀ + 2 < (positiveEndCoord r z).1
    · have h {R' : ℝ} (hR' : 1 < R') := preglueEnd_eventuallyEq_of_ne (q := q) (x := x) (u := u)
        (v := v) hrq hz (by linarith) hR'
      have he : preglueEnd q x u v R - preglueEnd q x u v R₀ =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [h hR, h hR₀] with y hy hy₀
        simp [hy, hy₀]
      rw [indicator_of_mem (by exact hzr), orthonormalJet_apply, he.fderiv_eq, he.eq_of_nhds]
      simp
    · exact indicator_of_notMem (by exact hzr) _

/-- **Pre-glued pairs of pants depend continuously on the gluing parameter in `W^{1,p}_0(S)`.** Let
`1 ≤ p < ∞` and `R₀ > 1`, let `u` be `C²` on `S`, `x` a `C²` loop and `v` a `C²` map, of period one
in `t`, with the jet of `∂s v` in `Lᵖ` of the strip. Then there are sections
`δ_R ∈ W^{1,p}_0(S)` that tend to zero as `R → R₀` and, for `R` near `R₀`, represent the
orthonormal jet of the difference `w_R - w_{R₀}` of the pre-glued pairs of pants. The maps `w_R`
themselves need not lie in this space. -/
theorem exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub (hpt : p ≠ ∞)
    (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) :
    ∃ δ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p, Tendsto δ (𝓝 R₀) (𝓝 0) ∧
      ∀ᶠ R in 𝓝 R₀, (δ R : Lp (V × V × V) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight))
        =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
          orthonormalJet cylindricalWeight (preglueEnd q x u v R - preglueEnd q x u v R₀) := by
  obtain ⟨hm, ht⟩ := eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub (q := q)
    hpt (hx.of_le one_le_two) hxp (hu.of_le one_le_two) hv hvp hj hR₀
  exact Eventually.exists_tendsto_zero_ae_eq_orthonormalJet
    ((eventually_gt_nhds hR₀).mono fun R hR ↦
      toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
        ((contDiffOn_preglueEnd (n := 2) hx hxp hu hv hvp hR.le).sub
          (contDiffOn_preglueEnd (n := 2) hx hxp hu hv hvp hR₀.le))) hm ht

/-- **Convergence of the corrections gives uniform convergence of the corrected pre-glued pairs of
pants.** Let `2 < p < ∞` and `R₀ > 1`, and let `u`, `x` and `v` be as in
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub`. If sections
`ξ_R ∈ W^{1,p}_0(S)` converge to `ξ₀` as `R → R₀`, along any filter, then the maps `w_R + ξ_R`, read
through the continuous representatives, converge to `w_{R₀} + ξ₀` uniformly on `S`: the maps `w_R`
converge uniformly by Morrey's estimate, and the corrections in the supremum norm. -/
theorem tendstoUniformlyOn_preglueEnd_add_continuousValue [CompleteSpace V] (hp : 2 < p)
    (hpt : p ≠ ∞) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure) (hR₀ : 1 < R₀) {l : Filter ℝ}
    (hl : l ≤ 𝓝 R₀) {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}
    {ξ₀ : W1p V thricePuncturedSphereReal cylindricalWeight p} (hξ : Tendsto ξ l (𝓝 ξ₀)) :
    TendstoUniformlyOn (fun R z ↦ preglueEnd q x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
      (fun z ↦ preglueEnd q x u v R₀ z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ₀ z) l
          thricePuncturedSphereReal :=
  hasBoundedGeometry_cylindricalWeight.tendstoUniformlyOn_add_continuousValue hp hpt
    (((eventually_gt_nhds hR₀).filter_mono hl).mono fun _ hR ↦
      (contDiffOn_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp hR.le).sub
        (contDiffOn_preglueEnd hx hxp hu (hv.of_le one_le_two) hvp hR₀.le))
    ((eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_preglueEnd_sub (q := q) hpt hx hxp hu hv
      hvp hj hR₀).2.mono_left hl) hξ

/-- **The glued maps depend continuously on the gluing parameter and the point.** Let `u` be
continuous on `S`, and let the loop `x` and the map `v` be continuous and of period one in `t`. If
the correction `ξ_R ∈ W^{1,p}_0(S)` depends continuously on `R > R₀`, for some `R₀ ≥ 1`, then
`w_R(z) + ξ_R(z)`, with `w_R = preglueEnd q x u v R`, is continuous in `(R, z)` on `(R₀, ∞) × S`. -/
theorem continuousOn_uncurry_preglueEnd_add_continuousValue [CompleteSpace V]
    (hx : Continuous x) (hxp : Periodic x 1) (hu : ContinuousOn u thricePuncturedSphereReal)
    (hv : Continuous v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p} (hR₀ : 1 ≤ R₀)
    (hξ : ContinuousOn ξ (Ioi R₀)) :
    ContinuousOn (uncurry fun R z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
        (Ioi R₀ ×ˢ thricePuncturedSphereReal) := by
  refine ((contDiffOn_uncurry_preglueEnd (n := 0) (contDiff_zero.2 hx) hxp (contDiffOn_zero.2 hu)
    (contDiff_zero.2 hv) hvp).continuousOn.mono
    (prod_mono (Ioi_subset_Ioi hR₀) Subset.rfl)).add ?_
  have h : ContinuousOn (fun p' : ℝ × (ℝ × ℝ) ↦
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ p'.1))
        (Ioi R₀ ×ˢ thricePuncturedSphereReal) :=
    (continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.comp_continuousOn
      (hξ.comp continuousOn_fst fun _ h ↦ h.1)
  exact h.eval continuousOn_snd

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → V →L[ℝ] V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {G' : ℝ × ℝ → V → V →L[ℝ] V} {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Small glued pairs of pants satisfying the end constraint depend continuously on the gluing
parameter.** Let `2 < p < ∞`, let the Floer data on `S` be continuous and bounded in the metric with
two derivatives, and let `u`, `x` and `v` be as in
`TauCeti.Floer.exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub`. Suppose that for large `R`
the maps `w_R = preglueEnd q x u v R` have `ρ^(-1/2) ‖∂t w_R‖ ≤ B`, and the linearized operator
`D_{w_R}` together with the end constraint of `l` at `z₀` has a left inverse of norm at most `A`.

Let `ξ_R ∈ W^{1,p}_0(S)` tend to zero as `R → ∞` such that for large `R` the section `ξ_R` satisfies
the end constraint and `w_R + ξ_R` solves the Floer equation in jet form almost everywhere on `S`.
Then `R ↦ ξ_R` is continuous into `W^{1,p}_0(S)` for large `R`. -/
theorem exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hp : 2 < p) (hpt : p ≠ ∞)
    (hj : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) p stripMeasure)
    (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {C : ℝ} {K L M N : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} {A B : ℝ}
    (hB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1)‖ ≤ B)
    (hA : ∀ᶠ R in atTop, ∃ S : Lp V p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) × ℝ →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
      S.comp ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
        (preglueEnd q x u v R)).prod (endConstraint q p z₀ l R)) = ContinuousLinearMap.id ℝ _ ∧
          ‖S‖ ≤ A)
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p} (hξ : Tendsto ξ atTop (𝓝 0))
    (hξl : ∀ᶠ R in atTop, endConstraint q p z₀ l R (ξ R) = 0)
    (hξF : ∀ᶠ R in atTop, ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
          ((ξ R : Lp (V × V × V) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
        J z (preglueEnd q x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
            ((ξ R : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z (preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) = 0) :
    ∃ R₀, ContinuousOn ξ (Ioi R₀) :=
  ω.exists_continuousOn_Ioi_of_eventually_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hp hpt hJc hGc
    hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt
    ((eventually_ge_atTop 1).mono fun R hR ↦
      (contDiffOn_preglueEnd (n := 2) hx hxp hu hv hvp hR).differentiableOn two_ne_zero) hB
    ((eventually_gt_atTop 1).mono fun R hR ↦
      exists_tendsto_zero_ae_eq_orthonormalJet_preglueEnd_sub hpt hx hxp hu hv hvp hj hR)
    ((eventually_gt_atTop (-z₀.1 / 2)).mono fun R hR ↦
      (continuousOn_endConstraint hp hpt q z₀ l).continuousAt
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (show 0 < z₀.1 + 2 * R by linarith))) hA hξ hξl hξF

end TauCeti.SymplecticForm
