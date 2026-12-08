/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture
public import TauCeti.Geometry.Symplectic.Floer.Chart.Structure
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Long annuli of small energy for pseudoholomorphic maps in a closed manifold

In Gromov compactness a bubble is joined to the rest of the limit through a *neck*: a long annulus
`a ≤ |w - w₀| ≤ b` of the domain, conformally a cylinder of length `log (b / a)`, carrying little
energy. For a target a symplectic vector space,
`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck` proves that the energy of a neck is
controlled by the energy near its two boundary circles and that its middle has small image. This
file proves the same for pseudoholomorphic maps into a closed manifold, where a long neck is not
a priori contained in a single chart.

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, taming a smooth almost complex structure `J₀`. As in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Puncture`, sizes in `M` are measured through an
injective differentiable map `e : M → F`, such as a Whitney embedding, with respect to which `J₀`
is uniformly tame. Maps `u` are defined on open sets of `ℝ × ℝ`, `J₀`-holomorphic, `∂ₜu = J₀ ∂ₛu`
(written as the Floer equation with zero perturbation), with energy density
`ρ = ω(∂ₛu, ∂ₜu)`; annuli are read in the complex coordinate `w` of `ℝ × ℝ`
(`Complex.equivRealProdCLM`). The thresholds below depend only on `ω`, `J₀` and `e`, not on the
map, the centre or the modulus `b / a` of the annulus.

* **Small image** (`IsNondegenerate.exists_pos_forall_dist_lt_annulus`). For every `ε > 0` there
  is `δ > 0` such that if `u` is defined on the annulus `a / 4 ≤ |w - w₀| ≤ 2b` with energy less
  than `δ` there, then the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` has image of diameter less than `ε`
  through `e`.
* **Collar control** (`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le`). There
  are `δ > 0` and `C` such that, under the same hypotheses with energy less than `δ` and
  `0 < a ≤ b`, the energy of the neck `a ≤ |w - w₀| ≤ b` is at most `C` times the sum of the
  energies of its collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`.
* **No energy lost in the necks, and the middles shrink**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus`,
  `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus`). For families of maps along a
  filter whose annuli have energy below a fixed threshold, if the energies of the collars tend to
  `0`, so do the energies of the necks, and the images of the middles
  `2a ≤ |w - w₀| ≤ 3b / 4` of the necks have diameters tending to `0`. These are the statements
  used in the bubbling analysis: along a diagonal sequence whose collars shrink to a bubbling point
  and to the node of the rescaled bubble, no energy remains in the necks, and the bubble is
  attached at the limit of the necks.

The proofs go by contradiction through sequences of maps with energies tending to `0`
(`IsNondegenerate.exists_strictMono_annulus_of_tendsto_setIntegral`). Small energy on the annulus
bounds the scaled energy density `|w - w₀|² ρ(w)` on its middle
(`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_setIntegral_lt`, on the discs
of radius `|w - w₀| / 8`). Along a subsequence a point of the inner circle is mapped near a point
`q`. In a chart at `q` in which `J₀` is tamed by a constant form
(`SmoothAlmostComplexStructure.exists_chartStructure_tames`), the inner circle, of small image, lies
near the centre of the chart, and an induction on the outer radius
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`) keeps the whole annulus in a compact ball
of the chart: an annulus mapped into the ball has small scaled derivative and small energy in the
chart, so by the vector-space estimate it has small image in the chart. There the vector-space
estimates for necks apply to the coordinate expression, whose energy density is comparable to `ρ`
with constant factors.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect).
* S. Ivashkovich and V. Shevchishin, *Gromov compactness theorem for J-complex curves with
  boundary*, arXiv:math/9903047, Lemma 3.7 (long cylinders of small energy).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

open SmoothAlmostComplexStructure

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- The energy density of a `C¹` pseudoholomorphic map is continuous. -/
private theorem continuousOn_floerEnergyDensity_zero {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) :
    ContinuousOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) U :=
  ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hU hu
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)

omit [FiniteDimensional ℝ E] in
/-- The energy density of a `C¹` map with zero perturbation, read in the complex coordinate, is
integrable on every closed annulus whose points lie in its domain. -/
theorem integrableOn_floerEnergyDensity_annulus {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {w₀ : ℂ} {r₁ r₂ : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ U) :
    IntegrableOn (fun w ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w))
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} :=
  ((continuousOn_floerEnergyDensity_zero hU hu).comp equivRealProdCLM.continuous.continuousOn
    hAU).integrableOn_compact (isCompact_setOf_le_norm_sub_le w₀ r₁ r₂)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The energy density of a pseudoholomorphic map, read in the complex coordinate, is nonnegative
on every closed annulus whose points lie in its domain. -/
theorem IsNondegenerate.ae_nonneg_floerEnergyDensity_annulus (hω : ω.IsNondegenerate)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) {w₀ : ℂ} {r₁ r₂ : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ U) :
    0 ≤ᵐ[volume.restrict {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}]
      fun w ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) :=
  (ae_restrict_iff' (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet).2
    (Eventually.of_forall fun w hw ↦ floerEnergyDensity_nonneg hω (hJ₀ _) (hhol _ (hAU w hw)))

omit [FiniteDimensional ℝ E] in
/-- The energy of a `C¹` pseudoholomorphic map over a closed annulus is at most its energy over a
closed annulus in its domain containing it. -/
theorem IsNondegenerate.setIntegral_annulus_le_setIntegral_annulus (hω : ω.IsNondegenerate)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) {w₀ : ℂ}
    {r₁ r₂ r₁' r₂' : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ U)
    (h : {w : ℂ | r₁' ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂'} ⊆ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}) :
    ∫ w in {w : ℂ | r₁' ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂'},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) :=
  setIntegral_mono_set (integrableOn_floerEnergyDensity_annulus hU hu hAU)
    (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ hhol hAU) (Eventually.of_forall h)

/-- A `C¹` pseudoholomorphic map is `C³`, by elliptic regularity. -/
private theorem contMDiffOn_three_of_isComplexLinearMap (J₀ : SmoothAlmostComplexStructure I M)
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U :=
  (ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ hU hu hhol).of_le
    (WithTop.coe_le_coe.2 le_top)

/-- **The neck estimates in a chart.** Let `ψ = L ∘ φ` be the chart `φ` of `M` at `q` followed by
linear coordinates `L`, in which `J₀` is bounded by `B` and tamed with constant `1 / 2` by the
constant form `⟪J_c ·, ·⟫` on the ball `closedBall y₀ r`, `y₀ = ψ q`
(`SmoothAlmostComplexStructure.exists_chartStructure_tames`), and let `S r` be the set of points
of the chart source with coordinates in that ball. There are constants `c₁, δ > 0` and `K`, and
a continuous function `D` of two real variables with `D 0 0 = 0`, with the following properties,
for every `C¹` map `u`, `J₀`-holomorphic on an open set containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, read in the complex coordinate, whose energy there is at most
`Eb` with `Eb / c₁ < δ`.

* If an annulus `a / 2 ≤ |w - w₀| ≤ ρ'`, `ρ' ≤ 3b / 2`, is mapped into `S r`, and
  `|w - w₀|² ρ(w) ≤ η` there, then its image under `ψ ∘ u` has diameter at most `D η Eb`.
* If `a ≤ b` and the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` is mapped into `S r`, then the energy of
  the neck `a ≤ |w - w₀| ≤ b` is at most `K` times the energy of its collars
  `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`.

These are the vector-space neck estimates
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le`,
`TauCeti.SymplecticForm.exists_pos_forall_mul_integral_norm_fderiv_one_sq_annulus_le`) for the
coordinate expression `v = ψ ∘ u`, whose energy density `‖∂ₛv‖²` is comparable to `ρ` in `S r`. -/
private theorem IsNondegenerate.exists_neck_estimates_chart (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) (q : M)
    {Jc : AlmostComplexStructure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hJco : ∀ v w, ⟪Jc v, Jc w⟫ = ⟪v, w⟫)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {r B : ℝ}
    (hrsub : closedBall (L (extChartAt I q q)) r ⊆ L.symm ⁻¹' (extChartAt I q).target)
    (hB : ∀ y ∈ closedBall (L (extChartAt I q q)) r, ‖J₀.chartStructure q L y‖ ≤ B)
    (htame : ∀ y ∈ closedBall (L (extChartAt I q q)) r, ∀ v,
      1 / 2 * ‖v‖ ^ 2 ≤ Jc.symplecticForm hJco v (J₀.chartStructure q L y v)) :
    ∃ c₁ > 0, ∃ δ > 0, ∃ K, ∃ D : ℝ → ℝ → ℝ, Continuous (uncurry D) ∧ D 0 0 = 0 ∧
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b Eb : ℝ⦄,
      0 < a → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ U) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤ Eb →
      Eb / c₁ < δ →
      (∀ ⦃η ρ' : ℝ⦄, ρ' ≤ 3 * b / 2 →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ'}
          ((extChartAt I q).source ∩ (fun x ↦ L (extChartAt I q x)) ⁻¹'
            closedBall (L (extChartAt I q q)) r) →
        (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ'},
          ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤
            η) →
        ∀ z ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ'},
        ∀ z' ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ'},
          ‖L (extChartAt I q (u (equivRealProdCLM z))) -
              L (extChartAt I q (u (equivRealProdCLM z')))‖ ≤ D η Eb) ∧
      (a ≤ b →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
          ((extChartAt I q).source ∩ (fun x ↦ L (extChartAt I q x)) ⁻¹'
            closedBall (L (extChartAt I q q)) r) →
        ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤
          K * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w)) +
            ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w))) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set φ := extChartAt I q
  set ω₀ := Jc.symplecticForm hJco
  have hg : ∀ v w, ω₀ v (Jc w) = ⟪v, w⟫ := fun v w ↦ by simp [ω₀, hJco]
  set y₀ := L (φ q)
  have hWo : IsOpen (L.symm ⁻¹' φ.target) :=
    (isOpen_extChartAt_target q).preimage L.symm.continuous
  have hJWsq : ∀ y ∈ closedBall y₀ r, ∀ v,
      J₀.chartStructure q L y (J₀.chartStructure q L y v) = -v :=
    fun y hy v ↦ chartStructure_apply_apply J₀ q L (hrsub hy) v
  obtain ⟨c₁, hc₁, C₁, hC₁, hcmp⟩ := hω.exists_pos_forall_mul_norm_fderiv_chart_sq_le J₀ hJ₀ q L
    (isCompact_closedBall y₀ r) hrsub
  obtain ⟨δd, hδd, hdiam⟩ :=
    SymplecticForm.exists_pos_forall_norm_sub_le_annulus_of_norm_sub_mul_norm_fderiv_le hg hWo
      (contDiffOn_chartStructure J₀ q L (n := 2)) (isCompact_closedBall y₀ r) hrsub hJWsq
  obtain ⟨δc, hδc, hcol⟩ :=
    SymplecticForm.exists_pos_forall_mul_integral_norm_fderiv_one_sq_annulus_le hg hWo
      (contDiffOn_chartStructure J₀ q L (n := 2)) (isCompact_closedBall y₀ r) hrsub hJWsq
  -- The diameter bound of the vector-space neck estimate, read with the energy of `v`.
  refine ⟨c₁, hc₁, min δd δc, lt_min hδd hδc, C₁ * (64 * (1 + B) ^ 2) / c₁,
    fun η Eb ↦ 6 * (π + 1) * ((1 + B) * √(η / c₁)) +
      2 * ((1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2)) * √(32 * (Eb / c₁) / π)),
    by fun_prop, by simp, fun u U w₀ a b Eb ha hU hu hhol hAU hEb hEbδ ↦ ?_⟩
  set A : ℝ → ℝ → Set ℂ := fun r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u
  set S := φ.source ∩ (fun x ↦ L (φ x)) ⁻¹' closedBall y₀ r
  set v : ℂ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ L (φ (u (L' w)))
  have hu3 := contMDiffOn_three_of_isComplexLinearMap J₀ hU hu hhol
  have hmid {r₁ r₂ : ℝ} (h₁ : a / 2 ≤ r₁) (h₂ : r₂ ≤ 3 * b / 2) : A r₁ r₂ ⊆ A (a / 4) (2 * b) :=
    fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.1, hw.2, norm_nonneg (w - w₀)]⟩
  have hint {r₁ r₂ : ℝ} (h : A r₁ r₂ ⊆ A (a / 4) (2 * b)) :
      IntegrableOn (fun w ↦ ρ (L' w)) (A r₁ r₂) :=
    integrableOn_floerEnergyDensity_annulus hU hu fun w hw ↦ hAU w (h hw)
  have hEle {r₁ r₂ : ℝ} (h : A r₁ r₂ ⊆ A (a / 4) (2 * b)) : ∫ w in A r₁ r₂, ρ (L' w) ≤ Eb :=
    (hω.setIntegral_annulus_le_setIntegral_annulus hJ₀ hU hu hhol hAU h).trans hEb
  /- **The coordinate expression.** Where `u` lies in the chart, `v = L ∘ φ ∘ u` is `C³` and
  solves `∂ₜv = J(v) ∂ₛv`; where it lies in `S`, `c₁ ‖∂ₛv‖² ≤ ρ ≤ C₁ ‖∂ₛv‖²`. -/
  have hvCR {w : ℂ} (hw : w ∈ A (a / 4) (2 * b)) (hws : u (L' w) ∈ φ.source) :=
    contDiffAt_and_fderiv_I_eq_chartStructure ω J₀ q L hU hu3 hhol (hAU w hw) hws
  have hcmpS {w : ℂ} (hw : w ∈ A (a / 4) (2 * b)) (hS : u (L' w) ∈ S) :
      c₁ * ‖fderiv ℝ v w 1‖ ^ 2 ≤ ρ (L' w) ∧ ρ (L' w) ≤ C₁ * ‖fderiv ℝ v w 1‖ ^ 2 := by
    have hv : fderiv ℝ v w 1 = fderiv ℝ (fun z ↦ L (φ (u z))) (L' w) stdComplexLineReal :=
      fderiv_comp_equivRealProdCLM_one (fun z ↦ L (φ (u z))) w
    rw [hv]
    exact hcmp hS.1 hS.2 ((hu3.mdifferentiableOn (by norm_num)).mdifferentiableAt
      (hU.mem_nhds (hAU w hw))) (hhol _ (hAU w hw))
  have hvint {r₁ r₂ : ℝ} (h : A r₁ r₂ ⊆ A (a / 4) (2 * b))
      (hS : MapsTo (fun w ↦ u (L' w)) (A r₁ r₂) S) :
      IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2) (A r₁ r₂) := by
    refine ContinuousOn.integrableOn_compact (isCompact_setOf_le_norm_sub_le _ _ _) fun w hw ↦ ?_
    exact ((((hvCR (h hw) (hS hw).1).1.fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).norm.pow 2).continuousWithinAt
  -- On an annulus mapped into `S` the energies of `u` and `v` are comparable.
  have hvE {r₁ r₂ : ℝ} (h : A r₁ r₂ ⊆ A (a / 4) (2 * b))
      (hS : MapsTo (fun w ↦ u (L' w)) (A r₁ r₂) S) :
      ∫ w in A r₁ r₂, ‖fderiv ℝ v w 1‖ ^ 2 ≤ (∫ w in A r₁ r₂, ρ (L' w)) / c₁ := by
    rw [le_div_iff₀ hc₁, ← integral_mul_const]
    exact setIntegral_mono_on ((hvint h hS).mul_const c₁) (hint h)
      (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet fun w hw ↦ by
        linarith [(hcmpS (h hw) (hS hw)).1]
  have huE {r₁ r₂ : ℝ} (h : A r₁ r₂ ⊆ A (a / 4) (2 * b))
      (hS : MapsTo (fun w ↦ u (L' w)) (A r₁ r₂) S) :
      ∫ w in A r₁ r₂, ρ (L' w) ≤ C₁ * ∫ w in A r₁ r₂, ‖fderiv ℝ v w 1‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint h) ((hvint h hS).const_mul C₁)
      (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet fun w hw ↦
        (hcmpS (h hw) (hS hw)).2
  have hvEb {r₁ r₂ : ℝ} (h₁ : a / 2 ≤ r₁) (h₂ : r₂ ≤ 3 * b / 2)
      (hS : MapsTo (fun w ↦ u (L' w)) (A r₁ r₂) S) :
      ∫ w in A r₁ r₂, ‖fderiv ℝ v w 1‖ ^ 2 ≤ Eb / c₁ :=
    (hvE (hmid h₁ h₂) hS).trans (div_le_div_of_nonneg_right (hEle (hmid h₁ h₂)) hc₁.le)
  refine ⟨fun η ρ' hρ' hS hη z hz z' hz' ↦ ?_, fun hab hS ↦ ?_⟩
  · /- **Small image.** A bound `η` on the scaled energy density bounds the scaled derivative of
    `v` by `(1 + B) √(η / c₁)`, and the energy of `v` by `Eb / c₁`. -/
    have hsub : A (a / 2) ρ' ⊆ A (a / 4) (2 * b) := hmid le_rfl hρ'
    have hvd (w : ℂ) (hw : w ∈ A (a / 2) ρ') : ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ (1 + B) * √(η / c₁) := by
      have hd := (fderiv ℝ v w).norm_le_of_apply_I_eq (hvCR (hsub hw) (hS hw).1).2 (hB _ (hS hw).2)
        le_rfl
      have hB0 : 0 ≤ 1 + B := by linarith [(norm_nonneg _).trans (hB _ (hS hw).2)]
      calc ‖w - w₀‖ * ‖fderiv ℝ v w‖ ≤ ‖w - w₀‖ * ((1 + B) * ‖fderiv ℝ v w 1‖) := by gcongr
        _ = (1 + B) * (‖w - w₀‖ * ‖fderiv ℝ v w 1‖) := by ring
        _ ≤ (1 + B) * √(η / c₁) := by
            -- `c₁ (|w - w₀| ‖∂ₛv‖)² ≤ |w - w₀|² ρ ≤ η`.
            refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hB0
            rw [le_div_iff₀ hc₁]
            nlinarith [mul_le_mul_of_nonneg_left (hcmpS (hsub hw) (hS hw)).1
              (sq_nonneg ‖w - w₀‖), hη w hw]
    refine (hdiam (half_pos ha) one_half_pos (fun w hw ↦ (hvCR (hsub hw) (hS hw).1).1)
      (fun w hw ↦ (hvCR (hsub hw) (hS hw).1).2) (fun w hw ↦ htame _ (hS hw).2)
      (fun w hw ↦ hB _ (hS hw).2) (fun w hw ↦ (hS hw).2)
      ((hvEb le_rfl hρ' hS).trans_lt (hEbδ.trans_le (min_le_left _ _))) hvd z hz z' hz').trans ?_
    have hK₀ : 0 ≤ (1 + B) * (2 * π + (1 + B) ^ 2 / (1 / 2)) := by
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hS hz).2)
      positivity
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ?_) hK₀) zero_le_two)
    gcongr
    exact hvEb le_rfl hρ' hS
  · /- **Collar control.** The vector-space collar estimate for `v`, and the comparison of the
    energies of `u` and `v`. -/
    have hS' {r₁ r₂ : ℝ} (h₁ : a / 2 ≤ r₁) (h₂ : r₂ ≤ 3 * b / 2) :
        MapsTo (fun w ↦ u (L' w)) (A r₁ r₂) S := fun w hw ↦ hS ⟨h₁.trans hw.1, hw.2.trans h₂⟩
    have hcollar {r₁ r₂ : ℝ} (h₁ : a / 2 ≤ r₁) (h₂ : r₂ ≤ 3 * b / 2) :
        ∫ w in A r₁ r₂, ‖fderiv ℝ v w 1‖ ^ 2 < δc :=
      (hvEb h₁ h₂ (hS' h₁ h₂)).trans_lt (hEbδ.trans_le (min_le_right _ _))
    have hcl := hcol (u := v) (z₀ := w₀) (a := a) (b := b) (c := 1 / 2) (M := B)
      (fun w hw ↦ (hvCR (hmid le_rfl le_rfl hw) (hS hw).1).1)
      (fun w hw ↦ (hvCR (hmid le_rfl le_rfl hw) (hS hw).1).2)
      (fun w hw ↦ htame _ (hS' (by linarith) (by linarith) hw).2)
      (fun w hw ↦ hB _ (hS' (by linarith) (by linarith) hw).2)
      (fun w hw ↦ (hS' le_rfl (by linarith) hw).2) (fun w hw ↦ (hS' (by linarith) le_rfl hw).2)
      (hcollar le_rfl (by linarith)) (hcollar (by linarith) le_rfl)
    calc ∫ w in A a b, ρ (L' w)
        ≤ C₁ * ∫ w in A a b, ‖fderiv ℝ v w 1‖ ^ 2 :=
          huE (hmid (by linarith) (by linarith)) (hS' (by linarith) (by linarith))
      _ ≤ C₁ * (64 * (1 + B) ^ 2 * ((∫ w in A (a / 2) (3 * a / 2), ‖fderiv ℝ v w 1‖ ^ 2) +
            ∫ w in A (b / 2) (3 * b / 2), ‖fderiv ℝ v w 1‖ ^ 2)) := by gcongr; linarith
      _ ≤ C₁ * (64 * (1 + B) ^ 2 * ((∫ w in A (a / 2) (3 * a / 2), ρ (L' w)) / c₁ +
            (∫ w in A (b / 2) (3 * b / 2), ρ (L' w)) / c₁)) := by
          gcongr
          · exact hvE (hmid le_rfl (by linarith)) (hS' le_rfl (by linarith))
          · exact hvE (hmid (by linarith) le_rfl) (hS' (by linarith) le_rfl)
      _ = C₁ * (64 * (1 + B) ^ 2) / c₁ * ((∫ w in A (a / 2) (3 * a / 2), ρ (L' w)) +
            ∫ w in A (b / 2) (3 * b / 2), ρ (L' w)) := by
          field_simp

variable [NormedAddCommGroup F] [NormedSpace ℝ F]


omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A circle of small scaled energy density has small image.** Let `u` be `C¹` and
`J₀`-holomorphic on an open set `U` containing the circle `|w - w₀| = t`, `t > 0`, read in the
complex coordinate, with `|w - w₀|² ρ(w) ≤ η` on the circle, and let `J₀` be uniformly tame with
respect to `e : M → F` with constant `c > 0`. Then any two points of the circle have images
within `2π √(η / c)` of each other through `e`: the derivative of `e ∘ u` is at most
`2 √(η / c) / t` on the circle. -/
private theorem IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hhol : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap)
    {w₀ : ℂ} {t η : ℝ} (ht : 0 < t) (hcU : ∀ w : ℂ, ‖w - w₀‖ = t → equivRealProdCLM w ∈ U)
    (hη : ∀ w : ℂ, ‖w - w₀‖ = t →
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤ η)
    {z z' : ℂ} (hz : ‖z - w₀‖ = t) (hz' : ‖z' - w₀‖ = t) :
    dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤ 2 * π * √(η / c) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hL'1 : ‖(L' : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      have h := norm_le_norm_equivRealProdCLM_symm (L' w)
      rw [L'.symm_apply_apply] at h
      rwa [one_mul, ContinuousLinearEquiv.coe_coe]
  have hud {w : ℂ} (hw : ‖w - w₀‖ = t) :=
    (hu.mdifferentiableOn one_ne_zero).mdifferentiableAt (hU.mem_nhds (hcU w hw))
  have hfd {w : ℂ} (hw₁ : t ≤ ‖w - w₀‖) (hw₂ : ‖w - w₀‖ ≤ t) :
      ‖fderiv ℝ ((e ∘ u) ∘ L') w‖ ≤ 2 * (√(η / t ^ 2 / c) + 0) := by
    have hwt : ‖w - w₀‖ = t := le_antisymm hw₂ hw₁
    have hρη : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (L' w) ≤ η / t ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm, ← hwt]
      exact hη w hwt
    rw [L'.comp_right_fderiv]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hL'1)).trans ?_
    exact hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he _) (hud hwt) (hJc _)
      (norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _)
      (norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _) (hhol _ (hcU w hwt)) hρη
  rw [dist_eq_norm]
  refine (norm_sub_le_of_norm_fderiv_le_annulus (u := (e ∘ u) ∘ L')
    (fun w hw₁ hw₂ ↦ (mdifferentiableAt_iff_differentiableAt.1
      ((he _).comp _ (hud (le_antisymm hw₂ hw₁)))).comp w L'.differentiableAt)
    (fun w hw₁ hw₂ ↦ hfd hw₁ hw₂) ⟨hz.ge, hz.le⟩ ⟨hz'.ge, hz'.le⟩).trans_eq ?_
  rw [show η / t ^ 2 / c = η / c / t ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg t),
    Real.sqrt_sq ht.le]
  field_simp
  ring

section Closed

variable [CompactSpace M]

/-- **Small energy on an annulus bounds the scaled energy density in its middle.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_floerEnergyDensity_lt_of_setIntegral_lt`, for
every `η > 0` there is `δ > 0` with the following property. Let `u` be `C¹` and `J₀`-holomorphic
on an open set `U ⊆ ℝ × ℝ` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, read in the complex
coordinate `w`. If the energy of the annulus is less than `δ`, then `|w - w₀|² ρ(w) < η` on the
annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`: the disc of radius `|w - w₀| / 8` about `w`, in the sup norm
of `ℝ × ℝ`, lies in the larger annulus. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ U) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) < δ →
      ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) <
          η := by
  obtain ⟨δ, hδ, hsmall⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_setIntegral_lt
    J₀ hJ₀ he he_inj hc hJc (by positivity : 0 < η / 64)
  refine ⟨δ, hδ, fun u U w₀ a b hU hu hhol hAU hE w hw ↦ ?_⟩
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set A := {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u
  set t := ‖w - w₀‖
  rcases (norm_nonneg (w - w₀)).eq_or_lt with ht | ht
  · rw [show t = 0 from ht.symm]
    simpa using hη
  -- The closed disc of radius `t / 8` about `w`, in the sup norm, lies in the annulus `A`.
  have hsub : closedBall (L' w) (t / 8) ⊆ L'.symm ⁻¹' A := by
    intro z hz
    have h1 : ‖w - L'.symm z‖ ≤ 2 * ‖L' w - z‖ := norm_sub_equivRealProdCLM_symm_le_two_mul w z
    have h2 : ‖L' w - z‖ ≤ t / 8 := by rwa [← dist_eq_norm, dist_comm]
    have h3 : ‖L'.symm z - w₀‖ ≤ ‖w - w₀‖ + ‖w - L'.symm z‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ w _).trans_eq
        (by rw [norm_sub_rev (L'.symm z), add_comm])
    have h4 : ‖w - w₀‖ ≤ ‖w - L'.symm z‖ + ‖L'.symm z - w₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    refine ⟨?_, by linarith [hw.2]⟩
    rcases le_or_gt 0 a with _ | _ <;> linarith [hw.1, norm_nonneg (L'.symm z - w₀)]
  have hcU : closedBall (L' w) (t / 8) ⊆ U := fun z hz ↦ by
    simpa only [L'.apply_symm_apply] using hAU _ (hsub hz)
  have hρc := continuousOn_floerEnergyDensity_zero (ω := ω) hU hu
  have hAc : IsCompact (L'.symm ⁻¹' A) :=
    L'.symm.toHomeomorph.isCompact_preimage.2 (isCompact_setOf_le_norm_sub_le w₀ _ _)
  have hAint : IntegrableOn ρ (L'.symm ⁻¹' A) :=
    (hρc.mono fun z hz ↦ by simpa only [L'.apply_symm_apply] using hAU _ hz).integrableOn_compact
      hAc
  -- The energy of the disc is at most that of the annulus.
  have hE' : ∫ z in ball (L' w) (t / 8), ρ z < δ := by
    refine lt_of_le_of_lt ?_ ((setIntegral_preimage_equivRealProdCLM_symm ρ A).trans_lt hE)
    exact setIntegral_mono_set hAint ((ae_restrict_iff' hAc.isClosed.measurableSet).2
      (Eventually.of_forall fun z hz ↦ floerEnergyDensity_nonneg hω (hJ₀ _)
        (hhol z (by simpa only [L'.apply_symm_apply] using hAU _ hz))))
      (Eventually.of_forall (ball_subset_closedBall.trans hsub))
  have h := hsmall (by positivity : 0 < t / 8)
    ((contMDiffOn_three_of_isComplexLinearMap J₀ hU hu hhol).mono
      (ball_subset_closedBall.trans hcU))
    (fun z hz ↦ hhol z (hcU (ball_subset_closedBall hz)))
    (((hρc.mono hcU).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) hE'
  calc t ^ 2 * ρ (L' w) = 64 * ((t / 8) ^ 2 * ρ (L' w)) := by ring
    _ < 64 * (η / 64) := by gcongr
    _ = η := by ring


/-- **The neck estimates along a sequence.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_floerEnergyDensity_lt_of_setIntegral_lt`, let `uₙ` be `C¹` and
`J₀`-holomorphic on open sets `Uₙ` containing the annuli `aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`,
`0 < aₙ ≤ 3bₙ`, read in the complex coordinate, whose energies tend to `0`. Then along a
subsequence the images of the annuli `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` have diameters through `e`
tending to `0`, and there is a constant `K` such that eventually, if `aₙ ≤ bₙ`, the energy of the
neck `aₙ ≤ |w - w₀ₙ| ≤ bₙ` is at most `K` times the sum of the energies of its collars
`aₙ / 2 ≤ |w - w₀ₙ| ≤ 3aₙ / 2` and `bₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2`.

The subsequence is chosen so that the images of the points `pₙ = w₀ₙ + aₙ / 2` converge to a point
`q`. In a chart at `q` in which `J₀` is tamed by a constant form, the annuli are eventually mapped
into a fixed compact ball (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`): the inner
circles have small image (`IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle`), and
annuli mapped into the ball have small image in the chart. There the estimates of
`IsNondegenerate.exists_neck_estimates_chart` apply. -/
private theorem IsNondegenerate.exists_strictMono_annulus_of_tendsto_setIntegral
    (hω : ω.IsNondegenerate) (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {u : ℕ → ℝ × ℝ → M} {U : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ 3 * b n) (hU : ∀ n, IsOpen (U n))
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (U n))
    (hhol : ∀ n, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u n z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) z).toLinearMap)
    (hAU : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ U n)
    (hE : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w₁ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
        ∀ w₂ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
          dist (e (u (σ k) (equivRealProdCLM w₁))) (e (u (σ k) (equivRealProdCLM w₂))) < ε) ∧
      ∃ K, ∀ᶠ k in atTop, a (σ k) ≤ b (σ k) →
        ∫ w in {w : ℂ | a (σ k) ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ b (σ k)},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u (σ k)) (equivRealProdCLM w) ≤
          K * ((∫ w in {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧
                ‖w - w₀ (σ k)‖ ≤ 3 * a (σ k) / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u (σ k)) (equivRealProdCLM w)) +
            ∫ w in {w : ℂ | b (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u (σ k)) (equivRealProdCLM w)) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set A : ℕ → ℝ → ℝ → Set ℂ := fun n r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂}
  set ρ : ℕ → ℝ × ℝ → ℝ := fun n ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n)
  set En : ℕ → ℝ := fun n ↦ ∫ w in A n (a n / 4) (2 * b n), ρ n (L' w)
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  /- **The subsequence.** The images of the points `pₙ = w₀ₙ + aₙ / 2` of the inner circles
  converge to a point `q` along a subsequence, through the closed embedding `e`. -/
  set p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  have hp (n : ℕ) : ‖p n - w₀ n‖ = a n / 2 := by
    simp only [p, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos (ha n))]
  obtain ⟨_, ⟨q, rfl⟩, σ, hσ, hlim⟩ := (isCompact_range hecont).tendsto_subseq
    (x := fun n ↦ e (u n (L' (p n)))) fun n ↦ mem_range_self _
  have hq : Tendsto (fun k ↦ u (σ k) (L' (p (σ k)))) atTop (𝓝 q) :=
    (hecont.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2 hlim
  /- **The chart at `q`**, read in linear coordinates `L`, in which `J₀` is tamed by a constant
  form on the ball `closedBall y₀ r`; `S ρ'` is the set of points of the chart source with
  coordinates in `closedBall y₀ ρ'`. -/
  obtain ⟨Jc, hJco, L, r, B, hr, hrsub, hB, htame⟩ := exists_chartStructure_tames J₀ q
  set φ := extChartAt I q
  set y₀ := L (φ q)
  set ψ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ L (φ x)
  have hψ : ContinuousOn ψ φ.source := L.continuous.comp_continuousOn (continuousOn_extChartAt q)
  set S : ℝ → Set M := fun ρ' ↦ φ.source ∩ ψ ⁻¹' closedBall y₀ ρ'
  have hScl {ρ' : ℝ} (hρ' : ρ' ≤ r) : IsClosed (S ρ') := by
    have hK : L.symm '' closedBall y₀ ρ' ⊆ φ.target :=
      image_subset_iff.2 fun y hy ↦ hrsub (closedBall_subset_closedBall hρ' hy)
    have h := ((isCompact_closedBall y₀ ρ').image L.symm.continuous).isClosed_extChartAt_symm_image
      q hK
    rwa [φ.symm_image_eq_source_inter_preimage hK, L.image_symm_eq_preimage] at h
  obtain ⟨c₁, -, δ, hδ, K, D, hDc, hD0, hneck⟩ :=
    hω.exists_neck_estimates_chart J₀ hJ₀ q hJco L hrsub hB htame
  -- Points close through `e` to a point of `S (r / 8)` lie in the chart, within `r / 4` of `y₀`.
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (by linarith : r / 8 ≤ r))
    (hψ.isOpen_inter_preimage (isOpen_extChartAt_source q) (isOpen_ball (x := y₀) (ε := r / 4)))
    fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  /- **Localization.** If `pₙ` is mapped near `q`, the scaled energy density is below `η` and the
  energy below `Eb`, then the annulus `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` is mapped into
  `S (3 r / 8)`. -/
  have hloc {n : ℕ} {η Eb : ℝ} (hpS : u n (L' (p n)) ∈ φ.source ∩ ψ ⁻¹' ball y₀ (r / 8))
      (hη : ∀ w ∈ A n (a n / 2) (3 * b n / 2), ‖w - w₀ n‖ ^ 2 * ρ n (L' w) < η)
      (hEb : En n < Eb) (hEbδ : Eb / c₁ < δ) (hηm : 2 * π * √(η / c) < m)
      (hDr : D η Eb ≤ r / 4) :
      MapsTo (fun w ↦ u n (L' w)) (A n (a n / 2) (3 * b n / 2)) (S (3 * r / 8)) := by
    have hab' : a n / 2 ≤ 3 * b n / 2 := by linarith [hab n]
    have hsubA : A n (a n / 2) (3 * b n / 2) ⊆ A n (a n / 4) (2 * b n) := fun w hw ↦
      ⟨by linarith [ha n, hw.1], by linarith [hw.2, hab n, ha n]⟩
    refine mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (isOpen_extChartAt_source q) hψ hr
      (hScl (by linarith)) (half_pos (ha n)).le
      ((hu n).continuousOn.comp L'.continuous.continuousOn fun w hw ↦ hAU n w (hsubA hw)) hpS
      (fun z hz ↦ hsep _ _ ⟨hpS.1, ball_subset_closedBall hpS.2⟩
        ((hω.dist_le_of_sq_mul_floerEnergyDensity_le_circle J₀ he hc hJc (hU n) (hu n) (hhol n)
          (half_pos (ha n)) (fun w hw ↦ hAU n w (hsubA ⟨hw.ge, hw.le.trans hab'⟩))
          (fun w hw ↦ (hη w ⟨hw.ge, hw.le.trans hab'⟩).le) hz (hp n)).trans_lt hηm))
      fun ρ' hρ' hS z hz ↦ ?_
    exact ((hneck (ha n) (hU n) (hu n) (hhol n) (hAU n) hEb.le hEbδ).1 hρ' hS
      (fun w hw ↦ (hη w ⟨hw.1, hw.2.trans hρ'⟩).le) z hz (p n)
      ⟨(hp n).ge, (hp n).le.trans (hz.1.trans hz.2)⟩).trans hDr
  /- **Eventual smallness along the subsequence.** The scaled energy densities and the energies
  tend to `0`, and the images of `pₙ` tend to `q`. -/
  have hev {x : ℝ} (hx : 0 < x) (hxm : 2 * π * √(x / c) < m) (hxD : D x x ≤ r / 4)
      (hxd : x / c₁ < δ) : ∀ᶠ k in atTop,
        MapsTo (fun w ↦ u (σ k) (L' w)) (A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2))
          (S (3 * r / 8)) ∧
        (∀ w ∈ A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2),
          ‖w - w₀ (σ k)‖ ^ 2 * ρ (σ k) (L' w) < x) ∧ En (σ k) < x := by
    obtain ⟨δx, hδx, hsmall⟩ :=
      hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus J₀ hJ₀ he he_inj hc hJc hx
    have hpσ : ∀ᶠ k in atTop, u (σ k) (L' (p (σ k))) ∈ φ.source ∩ ψ ⁻¹' ball y₀ (r / 8) :=
      hq.eventually ((hψ.isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source q, mem_ball_self (by positivity)⟩)
    filter_upwards [hpσ, hσ.tendsto_atTop.eventually (hE.eventually (gt_mem_nhds hδx)),
      (hE.comp hσ.tendsto_atTop).eventually (gt_mem_nhds hx)] with k hpk hδk hEk
    have hηk := hsmall (hU _) (hu _) (hhol _) (hAU _) hδk
    exact ⟨hloc hpk hηk hEk hxd hxm hxD, hηk, hEk⟩
  /- The bounds above are continuous in `x` and vanish at `0`, so for every `β > 0` a small `x > 0`
  makes them less than `m`, `β` and `δ`. -/
  have hsmall {β : ℝ} (hβ : 0 < β) :
      ∃ x, 0 < x ∧ 2 * π * √(x / c) < m ∧ D x x < β ∧ x / c₁ < δ := by
    have hlt {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {β : ℝ} (hβ : 0 < β) :
        ∀ᶠ x in 𝓝[>] 0, g x < β :=
      ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (hg0 ▸ gt_mem_nhds hβ)
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact (hpos.and
      ((hlt (g := fun x ↦ 2 * π * √(x / c)) (by fun_prop) (by simp) hm).and
        ((hlt (g := fun x ↦ D x x) (hDc.comp (continuous_id.prodMk continuous_id)) hD0 hβ).and
          (hlt (g := fun x ↦ x / c₁) (by fun_prop) (by simp) hδ)))).exists
  have hSr {k : ℕ} (hS : MapsTo (fun w ↦ u (σ k) (L' w))
      (A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2)) (S (3 * r / 8))) :
      MapsTo (fun w ↦ u (σ k) (L' w)) (A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2)) (S r) :=
    fun w hw ↦ ⟨(hS hw).1, closedBall_subset_closedBall (by linarith) (hS hw).2⟩
  refine ⟨σ, hσ, fun ε hε ↦ ?_, ?_⟩
  · /- **Small image.** On the ball `closedBall y₀ r` the map `g y = e (φ⁻¹ (L⁻¹ y))` is uniformly
    continuous, and the images of the annuli in the chart have diameter at most `D x x`. -/
    set g := fun y ↦ e (φ.symm (L.symm y))
    have hgc : ContinuousOn g (closedBall y₀ r) :=
      hecont.comp_continuousOn ((continuousOn_extChartAt_symm q).comp
        L.symm.continuous.continuousOn fun y hy ↦ hrsub hy)
    obtain ⟨δg, hδg, hgu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall y₀ r).uniformContinuousOn_of_continuous hgc) ε hε
    obtain ⟨x, hx, hxm, hxD, hxd⟩ := hsmall (lt_min (by positivity : 0 < r / 4) hδg)
    filter_upwards [hev hx hxm ((lt_min_iff.1 hxD).1.le) hxd] with k hk w₁ hw₁ w₂ hw₂
    obtain ⟨hS, hηk, hEk⟩ := hk
    have hd := (hneck (ha _) (hU _) (hu _) (hhol _) (hAU _) hEk.le hxd).1 le_rfl (hSr hS)
      (fun w hw ↦ (hηk w hw).le) w₁ hw₁ w₂ hw₂
    have h := hgu _ (hSr hS hw₁).2 _ (hSr hS hw₂).2
      (by rw [dist_eq_norm]; exact hd.trans_lt (lt_min_iff.1 hxD).2)
    have hgv {w : ℂ} (hw : w ∈ A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2)) :
        g (ψ (u (σ k) (L' w))) = e (u (σ k) (L' w)) := by
      simp only [g, ψ, L.symm_apply_apply, φ.left_inv (hS hw).1]
    rwa [hgv hw₁, hgv hw₂] at h
  · -- **Collar control.** Eventually the annuli are mapped into `S r`.
    obtain ⟨x, hx, hxm, hxD, hxd⟩ := hsmall (by positivity : 0 < r / 4)
    refine ⟨K, ?_⟩
    filter_upwards [hev hx hxm hxD.le hxd] with k hk hkab
    exact (hneck (ha _) (hU _) (hu _) (hhol _) (hAU _) hk.2.2.le hxd).2 hkab (hSr hk.1)

/-- **A long annulus of small energy has small image.** Let `ω` be a nondegenerate two-form on a
compact boundaryless manifold `M`, such as a closed symplectic manifold, taming a smooth almost
complex structure `J₀`, and let `e : M → F` be an injective differentiable map into a normed space,
such as a Whitney embedding, with `J₀` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J₀ v)` with `c > 0`. For every `ε > 0` there is `δ > 0` with the following
property. Let `u` be `C¹` and `J₀`-holomorphic on an open set `U ⊆ ℝ × ℝ` containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, read in the complex coordinate `w` of `ℝ × ℝ`. If the energy
`∫ ρ` of `u` on this annulus is less than `δ`, then any two points of the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2` have images within `ε` of each other through `e`. The threshold does
not depend on the modulus `b / a` of the annulus: a long neck of small energy has small image. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_annulus (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ U) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) < δ →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  -- Otherwise there are maps of energies less than `1 / (n + 1)` with two points `ε` apart.
  by_contra! h
  choose u U w₀ a b ha hU hu hhol hAU hE w₁ hw₁ w₂ hw₂ hdist using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hE0 : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg_of_ae
      (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ (hhol n) (hAU n)))
      (fun n ↦ (hE n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ, -, hdiam, -⟩ := hω.exists_strictMono_annulus_of_tendsto_setIntegral J₀ hJ₀ he he_inj
    hc hJc ha (fun n ↦ by linarith [(hw₁ n).1, (hw₁ n).2]) hU hu hhol hAU hE0
  obtain ⟨k, hk⟩ := (hdiam ε hε).exists
  exact (hdist (σ k)).not_gt (hk _ (hw₁ _) _ (hw₂ _))

/-- **The energy of a long annulus of small energy is controlled by its collars.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus`, there are `δ > 0` and `C` with
the following property. Let `u` be `C¹` and `J₀`-holomorphic on an open set `U ⊆ ℝ × ℝ` containing
the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, read in the complex coordinate `w` of `ℝ × ℝ`,
with energy less than `δ` there. Then the energy of the neck `a ≤ |w - w₀| ≤ b` is at most `C`
times the sum of the energies of its collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and
`b / 2 ≤ |w - w₀| ≤ 3b / 2`, whatever the modulus `b / a` of the neck. -/
theorem IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ U) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) < δ →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w)) +
          ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) u (equivRealProdCLM w)) := by
  -- Otherwise there are maps of energies less than `1 / (n + 1)` whose necks carry more than `n`
  -- times the energy of their collars.
  by_contra! h
  choose u U w₀ a b ha hab hU hu hhol hAU hE hlt using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hρ0 {n : ℕ} {r₁ r₂ : ℝ} (h₁ : a n / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b n) :
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w) :=
    integral_nonneg_of_ae (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ (hhol n)
      fun w hw ↦ hAU n w ⟨h₁.trans hw.1, hw.2.trans h₂⟩)
  have hE0 : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u n) (equivRealProdCLM w)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ hρ0 le_rfl le_rfl) (fun n ↦ (hE n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ, hσ, -, K, hK⟩ := hω.exists_strictMono_annulus_of_tendsto_setIntegral J₀ hJ₀ he
    he_inj hc hJc ha (fun n ↦ by linarith [ha n, hab n]) hU hu hhol hAU hE0
  obtain ⟨k, hk, hkK⟩ := (hK.and (eventually_ge_atTop ⌈K⌉₊)).exists
  have hak := ha (σ k)
  have habk := hab (σ k)
  have hcol := add_nonneg
    (hρ0 (n := σ k) (r₁ := a (σ k) / 2) (r₂ := 3 * a (σ k) / 2) (by linarith) (by linarith))
    (hρ0 (n := σ k) (r₁ := b (σ k) / 2) (r₂ := 3 * b (σ k) / 2) (by linarith) (by linarith))
  have hKσ : K ≤ σ k := (Nat.le_ceil K).trans (by exact_mod_cast hkK.trans (hσ.id_le k))
  exact (hlt (σ k)).not_ge ((hk (hab _)).trans (mul_le_mul_of_nonneg_right hKσ hcol))

/-- **No energy is lost in the necks.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_dist_lt_annulus`, there is `δ > 0` with the following property.
Let `u i` be `C¹` and `J₀`-holomorphic on open sets `U i` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ b i`, read in the complex coordinate, for `i`
eventually along a filter `l`, with energy less than `δ` there. If the energies of the collars
`a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and `b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` tend to `0`, then so do
the energies of the necks `a i ≤ |w - w₀ i| ≤ b i`, whatever their lengths
(`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le`). In the bubbling analysis of
Gromov compactness this says that no energy remains in the long necks joining a bubble to the
rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {U : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
      {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) → (∀ᶠ i in l, IsOpen (U i)) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u i) (U i)) →
      (∀ᶠ i in l, ∀ z ∈ U i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u i z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) z).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ U i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ b i},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w)) l (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC⟩ :=
    hω.exists_pos_exists_forall_setIntegral_annulus_le J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, fun ha hab hU hu hhol hAU hE hEa hEb ↦ ?_⟩
  have hsum := (hEa.add hEb).const_mul C
  rw [add_zero, mul_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [ha, hab, hhol, hAU] with i ha hab hhol hAU
    exact integral_nonneg_of_ae (hω.ae_nonneg_floerEnergyDensity_annulus hJ₀ hhol
      fun w hw ↦ hAU w ⟨by linarith [hw.1], by linarith [hw.1, hw.2]⟩)
  · filter_upwards [ha, hab, hU, hu, hhol, hAU, hE] with i ha hab hU hu hhol hAU hE
    exact hC ha hab hU hu hhol hAU hE

/-- **The middles of the necks shrink to points.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus`, there is `δ > 0` such that the
images of the middles `2 a i ≤ |w - w₀ i| ≤ 3 b i / 4` of the necks have diameters through `e`
tending to `0`: for every `ε > 0`, eventually any two of their points have images within `ε` of
each other. The energies of the necks tend to `0`, and a neck of small energy has a middle of small
image (`IsNondegenerate.exists_pos_forall_dist_lt_annulus`). In the bubbling analysis of Gromov
compactness this is the step showing that the two ends of a neck converge to the same point, so
that a bubble is attached to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus (hω : ω.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ₀ : ∀ x, (hω.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) {e : M → F}
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v)) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {U : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
      {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) → (∀ᶠ i in l, IsOpen (U i)) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u i) (U i)) →
      (∀ᶠ i in l, ∀ z ∈ U i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₀.almostComplexStructureAt (u i z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) z).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ U i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      ∀ ε > 0, ∀ᶠ i in l, ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
        ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
          dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  obtain ⟨δ, hδ, hneck⟩ := hω.exists_pos_forall_tendsto_setIntegral_annulus J₀ hJ₀ he he_inj hc hJc
  refine ⟨δ, hδ, ?_⟩
  intro ι l u U w₀ a b ha hab hU hu hhol hAU hE hEa hEb ε hε
  obtain ⟨δ', hδ', hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus J₀ hJ₀ he he_inj hc hJc hε
  -- The neck `a i ≤ |w - w₀ i| ≤ b i` is the annulus `4 a i / 4 ≤ |w - w₀ i| ≤ 2 (b i / 2)`.
  filter_upwards [ha, hU, hu, hhol, hAU,
    (hneck ha hab hU hu hhol hAU hE hEa hEb).eventually (gt_mem_nhds hδ')]
    with i ha hU hu hhol hAU hEi w₁ hw₁ w₂ hw₂
  have h4 : 4 * a i / 4 = a i := by ring
  have h2 : 2 * (b i / 2) = b i := by ring
  refine hsmall (w₀ := w₀ i) (a := 4 * a i) (b := b i / 2) (by positivity) hU hu hhol
    (fun w hw ↦ hAU w ⟨?_, ?_⟩) (by rwa [h4, h2]) w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  · linarith [hw.1]
  · linarith [hw.1, hw.2]

end Closed

end TauCeti.SmoothTwoForm
