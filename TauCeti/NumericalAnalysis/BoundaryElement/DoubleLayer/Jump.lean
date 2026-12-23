/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.GaussIntegral
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Integrable

/-!
# The jump relation of the double-layer potential

Let `Ω ⊆ ℝ × E`, `dim E ≥ 1`, be a bounded `C²` domain with boundary `Γ`, surface measure `σ` and
outer unit normal `ν`, and let `D φ z = ∫ ∂Φ(z - y)/∂ν(y) φ y dσ(y)` be the double-layer potential
of a density `φ` continuous on `Γ`. At a boundary point `x` the potential has limits from both
sides, which differ from its value there by half the density:

`D φ z → D φ x - φ x / 2` as `z → x` in `Ω`, and `D φ z → D φ x + φ x / 2` as `z → x` outside
`closure Ω`

(Kress, Theorem 6.18). The jump relation turns the Dirichlet problem for the Laplace equation into
an integral equation of the second kind on `Γ`.

If `φ x = 0`, the potential `D φ` is continuous at `x`
(`Set.IsC2Domain.continuousAt_doubleLayerPotential`). For this, `Γ` need only be compact. Indeed
the part of `Γ` in a small ball about `x`, where `φ` is small, contributes little, uniformly in
`z`, because `∫ |∂Φ(z - y)/∂ν(y)| dσ(y)` is bounded in `z`
(`Set.IsC2Domain.exists_lintegral_eNorm_doubleLayerKernel_le`), and the potential of the rest of
`Γ` is harmonic near `x`. A general density is the sum of the density `φ - φ x`, vanishing at `x`,
and the constant `φ x`, whose potential is given by Gauss's integral: `-φ x` in `Ω`, `-φ x / 2` on
`Γ` and `0` outside `closure Ω`.

## Main results

* `Set.IsC2Domain.continuousAt_doubleLayerPotential`: the double-layer potential of a density
  vanishing at a boundary point is continuous there.
* `Set.IsC2Domain.tendsto_doubleLayerPotential`: the jump relation, for a density on the ambient
  space that is continuous on the boundary. A continuous function on the boundary, extended by zero
  (`ContinuousMap.extendZero`), is such a density by `ContinuousMap.continuousOn_extendZero`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 6.18.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set.IsC2Domain

variable {φ : WithLp 2 (ℝ × E) → ℝ} {x : WithLp 2 (ℝ × E)}

/-- The part of the double-layer potential carried by the boundary outside a ball about `x` is
continuous at `x`. -/
private theorem continuousAt_doubleLayerPotential_restrict_compl_ball (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (hφ : ContinuousOn φ (frontier Ω)) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (doubleLayerPotential ((boundaryMeasure Ω).restrict (ball x r)ᶜ)
      Ω.outerUnitNormal φ) x := by
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  have hm := isClosed_frontier (s := Ω).measurableSet
  -- The density times the normal is integrable, since it is continuous on the compact boundary.
  have hφν : Integrable (fun y ↦ φ y • Ω.outerUnitNormal y) (boundaryMeasure Ω) := by
    have h := hφ.smul hΩ.continuousOn_outerUnitNormal
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn h
    refine .of_bound ?_ M ?_ <;> rw [boundaryMeasure_def]
    · exact h.aestronglyMeasurable hm
    · exact (ae_restrict_iff' hm).2 (.of_forall hM)
  have hσ : (boundaryMeasure Ω).restrict (ball x r)ᶜ (frontier Ω ∩ (ball x r)ᶜ)ᶜ = 0 := by
    rw [Measure.restrict_apply' isOpen_ball.measurableSet.compl, compl_inter,
      union_inter_distrib_right, compl_inter_self, union_empty]
    exact measure_mono_null inter_subset_left (boundaryMeasure_compl_frontier Ω)
  exact (harmonicOnNhd_doubleLayerPotential (hc.inter_right isOpen_ball.isClosed_compl) hσ
    hφν.restrict x fun h ↦ h.2 (mem_ball_self hr)).1.continuousAt

/-- The part of the double-layer potential carried by a measurable set `A`, on which the density is
at most `a` on the boundary, is at most `C a`, where `C` bounds the integral of the kernel. -/
private theorem norm_doubleLayerPotential_restrict_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {A : Set (WithLp 2 (ℝ × E))} (hA : MeasurableSet A) {a : ℝ}
    (ha : 0 ≤ a) (hφ : ∀ y ∈ frontier Ω, y ∈ A → ‖φ y‖ ≤ a) {C : ℝ≥0} {z : WithLp 2 (ℝ × E)}
    (hC : ∫⁻ y, ‖doubleLayerKernel Ω.outerUnitNormal z y‖ₑ ∂boundaryMeasure Ω ≤ C) :
    ‖doubleLayerPotential ((boundaryMeasure Ω).restrict A) Ω.outerUnitNormal φ z‖ ≤ C * a := by
  have hk := hΩ.integrable_doubleLayerKernel hc z
  rw [doubleLayerPotential_def]
  calc _ ≤ ∫ y in A, ‖doubleLayerKernel Ω.outerUnitNormal z y‖ * a ∂boundaryMeasure Ω := by
        refine norm_integral_le_of_norm_le (hk.norm.mul_const a).integrableOn ?_
        rw [boundaryMeasure_def, Measure.restrict_restrict hA]
        refine (ae_restrict_iff' (hA.inter isClosed_frontier.measurableSet)).2
          (.of_forall fun y hy ↦ ?_)
        rw [norm_mul]
        gcongr
        exact hφ y hy.2 hy.1
    _ ≤ (∫ y, ‖doubleLayerKernel Ω.outerUnitNormal z y‖ ∂boundaryMeasure Ω) * a := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          (setIntegral_le_integral hk.norm (.of_forall fun _ ↦ norm_nonneg _)) ha
    _ ≤ C * a := by
        gcongr
        rw [integral_norm_eq_lintegral_eNorm hk.1]
        exact ENNReal.toReal_le_coe_of_le_coe hC

/-- **The double-layer potential of a density vanishing at a boundary point is continuous there**
(Kress, the proof of Theorem 6.18). Here `Ω` is a `C²` domain with compact boundary and `φ` is
continuous on the boundary; at a point `x` off the boundary no condition on `φ` is needed. -/
theorem continuousAt_doubleLayerPotential (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω))
    (hφ : ContinuousOn φ (frontier Ω)) (hφx : x ∈ frontier Ω → φ x = 0) :
    ContinuousAt (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) x := by
  obtain ⟨C, hC⟩ := hΩ.exists_lintegral_eNorm_doubleLayerKernel_le hc
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- Near `x` on the boundary the density is at most `ε'`, with `2 C ε' < ε / 2`.
  set ε' : ℝ := ε / (4 * (C + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y ∈ frontier Ω, dist y x < r → ‖φ y‖ ≤ ε' := by
    by_cases hx : x ∈ frontier Ω
    · obtain ⟨r, hr, h⟩ := Metric.continuousOn_iff.1 hφ x hx ε' hε'
      exact ⟨r, hr, fun y hy hyx ↦ by simpa [hφx hx] using (h y hy hyx).le⟩
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 isClosed_frontier.isOpen_compl x hx
      exact ⟨r, hr, fun y hy hyx ↦ absurd hy (h hyx)⟩
  have hsmall (z) := hΩ.norm_doubleLayerPotential_restrict_le hc (measurableSet_ball (x := x))
    hε'.le (fun y hy hyx ↦ hball y hy hyx) (hC z)
  -- The potential is the sum of the parts carried by the ball and by its complement.
  have hsplit (z : WithLp 2 (ℝ × E)) :
      doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ z =
        doubleLayerPotential ((boundaryMeasure Ω).restrict (ball x r)) Ω.outerUnitNormal φ z +
        doubleLayerPotential ((boundaryMeasure Ω).restrict (ball x r)ᶜ) Ω.outerUnitNormal φ z := by
    simp_rw [doubleLayerPotential_def]
    exact (integral_add_compl measurableSet_ball
      (hΩ.integrable_doubleLayerKernel_mul hc hφ z)).symm
  filter_upwards [Metric.continuousAt_iff'.1
    (hΩ.continuousAt_doubleLayerPotential_restrict_compl_ball hc hφ hr) (ε / 2) (half_pos hε)]
    with z hz
  rw [Real.dist_eq, abs_lt] at hz
  have h1 := abs_le.1 (hsmall z)
  have h2 := abs_le.1 (hsmall x)
  have h3 : C * ε' ≤ ε / 4 := by
    calc C * ε' ≤ (C + 1) * ε' := by gcongr; linarith
      _ = ε / 4 := by simp only [ε']; field_simp
  rw [hsplit z, hsplit x, Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hz.1, hz.2]

/-- The double-layer potential of `φ`, split into the potentials of the density `φ - a` and of the
constant density `a`. -/
private theorem doubleLayerPotential_eq_sub_const_add (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (hφ : ContinuousOn φ (frontier Ω)) (a : ℝ)
    (z : WithLp 2 (ℝ × E)) :
    doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ z =
      doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal (fun y ↦ φ y - a) z +
        (∫ y, doubleLayerKernel Ω.outerUnitNormal z y ∂boundaryMeasure Ω) * a := by
  simp_rw [doubleLayerPotential_def, mul_sub]
  rw [integral_sub (hΩ.integrable_doubleLayerKernel_mul hc hφ z)
    ((hΩ.integrable_doubleLayerKernel hc z).mul_const a), integral_mul_const, sub_add_cancel]

/-- **The jump relation of the double-layer potential** (Kress, Theorem 6.18). Let `Ω` be a bounded
`C²` domain and let `φ` be continuous on its boundary. At a boundary point `x`, the double-layer
potential `D φ` for the outer unit normal has the limit `D φ x - φ x / 2` from the inside and
`D φ x + φ x / 2` from the outside. -/
theorem tendsto_doubleLayerPotential [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hφ : ContinuousOn φ (frontier Ω)) (hx : x ∈ frontier Ω) :
    Tendsto (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) (𝓝[Ω] x)
        (𝓝 (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x - φ x / 2)) ∧
      Tendsto (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) (𝓝[(closure Ω)ᶜ] x)
        (𝓝 (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ x + φ x / 2)) := by
  have hc : IsCompact (frontier Ω) := hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hsplit := hΩ.doubleLayerPotential_eq_sub_const_add hc hφ (φ x)
  have hcont := (hΩ.continuousAt_doubleLayerPotential (φ := fun y ↦ φ y - φ x) hc
    (hφ.sub continuousOn_const) fun _ ↦ sub_self _).tendsto
  have hxval := hsplit x
  rw [hΩ.integral_doubleLayerKernel_of_mem_frontier hb hx] at hxval
  constructor
  · have h := (hcont.mono_left (nhdsWithin_le_nhds (s := Ω))).add_const (-1 * φ x)
    refine (h.congr' ?_).trans_eq (by rw [hxval]; congr 1; ring)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hsplit z, hΩ.integral_doubleLayerKernel_of_mem hb hz]
  · have h := (hcont.mono_left (nhdsWithin_le_nhds (s := (closure Ω)ᶜ))).add_const (0 * φ x)
    refine (h.congr' ?_).trans_eq (by rw [hxval]; congr 1; ring)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hsplit z, hΩ.integral_doubleLayerKernel_of_notMem_closure hb hz]

end Set.IsC2Domain
