/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Energy
public import TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Annuli of small energy for Floer solutions in a closed manifold

In Gromov–Floer compactness a bubble is joined to the rest of the limit through *necks*: annuli
`a ≤ |w - w₀| ≤ b` of the domain, read in the complex coordinate `w` of `ℝ × ℝ`
(`Complex.equivRealProdCLM`), carrying little energy, whose moduli `b / a` may be unbounded. For
Floer solutions whose necks are mapped into one chart, the neck estimates are
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart`. In a closed manifold a long neck is
not a priori in one chart. This file proves that a neck of small energy and small size is mapped
into one chart, and from there the neck estimates in a closed manifold, for solutions `u` of the
Floer equation `(du - X_K)^{0,1} = 0` for perturbations `K = K_s ds + K_t dt` and domain-dependent
structures `J(z, x)`, with the Floer energy density `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet`, sizes in `M` are measured through
an injective differentiable map `e : M → F`, such as a Whitney embedding, with the structures
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B`, on a compact window `D` of the domain. In the first
two results the data may also depend on a parameter in a compact window.

* **Small scaled energy density on annuli**
  (`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus`, in the namespace
  `TauCeti.SmoothTwoForm`). For every `η > 0` there is `δ > 0` such that if the annulus
  `a / 4 ≤ |w - w₀| ≤ 2b` has energy less than `δ` and `b² < δ`, then `|w - w₀|² ρ(w) < η` on the
  annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`. The disc of radius `|w - w₀| / 8` about `w`, in the sup norm
  of `ℝ × ℝ`, lies in the larger annulus, and small energy on a small disc bounds the scaled energy
  density at its centre
  (`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt`).
* **The circles of an annulus of small energy have small image**
  (`IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus`). For every `ε > 0` there is
  `δ > 0` such that, under the energy and radius bounds above, every circle `|w - w₀| = t` with
  `a / 2 ≤ t ≤ 3b / 2` has image of diameter less than `ε` through `e`. On such a circle
  `|w - w₀|² ρ(w) ≤ η` bounds the diameter of the image by `2π (√(η / c) + B t)`
  (`IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle`).

For data `J(z, x)`, `K_s(z)`, `K_t(z)` depending on the domain point only, `C²` in charts over an
open set `O ⊇ D` on which `J` is tamed by `ω`, the neck estimates follow:

* **Small image** (`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`). For every
  `ε > 0` there is `δ > 0` such that if `u` is defined on the annulus `a / 4 ≤ |w - w₀| ≤ 2b` with
  energy less than `δ` there and `b² < δ`, then the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` has image of
  diameter less than `ε` through `e`.
* **Collar control** (`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`).
  There are `δ > 0` and `C` such that, under the same hypotheses and `0 < a ≤ b`, the energy of the
  neck `a ≤ |w - w₀| ≤ b` is at most `C (E_a + E_b + b²)`, where `E_a`, `E_b` are the energies of
  its collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`.
* **No energy lost in the necks, and the middles shrink**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto`,
  `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto`). There is `δ > 0`
  such that, along a filter, for annuli `a / 4 ≤ |w - w₀| ≤ 2b` with `0 < a ≤ b` and of energy
  eventually less than `δ`, if the energies of the collars and the outer radii tend to `0`, so do
  the energies of the necks, and the images of their middles `2a ≤ |w - w₀| ≤ 3b / 4` have
  diameters tending to `0`. These are the statements used in the bubbling analysis of
  Gromov–Floer compactness: no energy remains in the necks between a bubble and its bubbling
  point, and the bubble is attached at the limit of the necks.

The thresholds do not depend on the modulus `b / a`. The proofs go by contradiction through
sequences of solutions with energies and outer radii tending to `0`
(`IsNondegenerate.exists_strictMono_annulus_of_lt_one_div`), as for pseudoholomorphic maps in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Neck`, where the energy density is scale invariant
and no condition on `b` is imposed. Along a subsequence a point of the inner circle converges in
the domain and its image converges to a point `q` of `M`. In the chart at `q` the inner circles,
of small image, lie near its centre, and an induction on the outer radius
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`) keeps the whole annulus in a compact ball of
the chart: an annulus mapped into the ball has small image in the chart
(`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`). There the
collar estimate in a chart applies
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

section Closed

variable [I.Boundaryless] [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Small energy on an annulus bounds the scaled energy density of Floer solutions in its
middle.** Let `M` be compact. Under the hypotheses of
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt` in the
namespace `TauCeti.SmoothTwoForm` with `Q = M`, so that `e` is differentiable and injective on all
of `M` and the tameness and the bounds hold at every point, for every `η > 0` there is `δ > 0` with
the following property.
Let `u` be a `C³` solution of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p(z, u)` on an
open set `Ω ⊆ D`, for a parameter `p ∈ C`, and let `Ω` contain the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, read in the complex coordinate `w`. If the energy of the annulus is less
than `δ` and `b² < δ`, then `|w - w₀|² ρ(w) < η` on the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2`, for the
Floer energy density `ρ`. The threshold does not depend on the modulus `b / a`. -/
theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < η := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨δ, hδ, hsmall⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt isCompact_univ
      (fun x _ ↦ he x) he_inj.injOn hW hC hD hCDW hJ hXs hXt
      (fun p hp z hz x _ ↦ hJt p hp z hz x) hc (fun p hp z hz x _ ↦ hJc p hp z hz x)
      (fun p hp z hz x _ ↦ hBs p hp z hz x) (fun p hp z hz x _ ↦ hBt p hp z hz x)
      (by positivity : 0 < η / 64)
  refine ⟨δ / 2, by positivity, fun p u Ω w₀ a b hp hΩ hΩD hu hfl hAU hE hb w hw ↦ ?_⟩
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set A := {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}
  set ρ := ω.floerEnergyDensity (Ks p) (Kt p) u
  set t := ‖w - w₀‖
  rcases (norm_nonneg (w - w₀)).eq_or_lt with ht | ht
  · rw [show t = 0 from ht.symm]
    simpa using hη
  have hAΩ : L'.symm ⁻¹' A ⊆ Ω := fun z hz ↦ by
    simpa only [L'.apply_symm_apply] using hAU _ hz
  -- The closed disc of radius `t / 8` about `w`, in the sup norm, lies in the annulus `A`.
  have ha : a / 4 ≤ t - 2 * (t / 8) := by linarith [hw.1]
  have hb' : t + 2 * (t / 8) ≤ 2 * b := by linarith [hw.2]
  have hcU : closedBall (L' w) (t / 8) ⊆ Ω := fun z hz ↦ hAΩ <| by
    obtain ⟨h₁, h₂⟩ := closedBall_equivRealProdCLM_subset_preimage_setOf_le_norm_sub_le w₀ w _ hz
    exact ⟨ha.trans h₁, h₂.trans hb'⟩
  have hρc : ContinuousOn ρ Ω :=
    continuousOn_floerEnergyDensity_of_parametric
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ
      (fun y hy ↦ hCDW ⟨hp, hΩD hy⟩) (hu.of_le (by norm_num))
  -- The energy of the disc is at most that of the annulus.
  have hE' : ∫ z in ball (L' w) (t / 8), ρ z < δ / 2 :=
    (setIntegral_ball_le_setIntegral_setOf_le_norm_sub_le ha hb'
      ((hρc.mono hAΩ).integrableOn_compact (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
        (isCompact_setOf_le_norm_sub_le w₀ _ _))) fun z hz ↦
      floerEnergyDensity_nonneg hω (hJt p hp _ (hΩD (hAΩ hz)) _) (hfl z (hAΩ hz))).trans_lt hE
  have ht8 : (t / 8) ^ 2 < δ / 2 := by
    nlinarith [mul_self_le_mul_self ht.le hw.2]
  have h := hsmall hp hΩ hΩD (mapsTo_univ _ _) hu hfl (by positivity) hcU (by linarith)
  calc t ^ 2 * ρ (L' w) = 64 * ((t / 8) ^ 2 * ρ (L' w)) := by ring
    _ < 64 * (η / 64) := by gcongr
    _ = η := by ring

/-- **The circles of an annulus of small energy have small image.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus` in the namespace
`TauCeti.SmoothTwoForm`, for every `ε > 0` there is `δ > 0` with the following property. Let `u`
be a `C³` solution of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p(z, u)` on an open set
`Ω ⊆ D`, for a parameter `p ∈ C`, and let `Ω` contain the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, read in
the complex coordinate `w`. If the energy of the annulus is less than `δ` and `b² < δ`, then for
every `t > 0` with `a / 2 ≤ t ≤ 3b / 2`, any two points of the circle `|w - w₀| = t` have images
within `ε` of each other through `e`. The threshold does not depend on the modulus `b / a`. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity (Ks p) (Kt p) u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ t, 0 < t → a / 2 ≤ t → t ≤ 3 * b / 2 → ∀ z z' : ℂ, ‖z - w₀‖ = t → ‖z' - w₀‖ = t →
        dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) < ε := by
  -- The scaled density `c (ε / (4π))²` makes the first term of the circle bound `ε / 2`.
  have hηc : √(c * (ε / (4 * π)) ^ 2 / c) = ε / (4 * π) := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    exact Real.sqrt_sq (by positivity)
  obtain ⟨δ, hδ, hann⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus he he_inj hW
    hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt (by positivity : 0 < c * (ε / (4 * π)) ^ 2)
  refine ⟨min δ ((ε / (6 * π * (|B| + 1))) ^ 2), by positivity,
    fun p u Ω w₀ a b hp hΩ hΩD hu hfl hAU hE hb t ht hat htb z z' hz hz' ↦ ?_⟩
  have hb0 : 0 ≤ b := by linarith
  have hb' : b < ε / (6 * π * (|B| + 1)) :=
    (pow_lt_pow_iff_left₀ hb0 (by positivity) two_ne_zero).1 (hb.trans_le (min_le_right _ _))
  have hmid (w : ℂ) (hw : ‖w - w₀‖ = t) :
      w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} := ⟨hw ▸ hat, hw ▸ htb⟩
  have hsub : ∀ w : ℂ, ‖w - w₀‖ = t → equivRealProdCLM w ∈ Ω := fun w hw ↦
    hAU w ⟨by linarith [(hmid w hw).1], by linarith [(hmid w hw).2]⟩
  have hcirc := hω.dist_le_of_sq_mul_floerEnergyDensity_le_circle hΩ (hu.of_le (by norm_num))
    hfl (fun y _ ↦ he _) hc (fun y hy ↦ hJc p hp y (hΩD hy) _)
    (fun y hy ↦ hBs p hp y (hΩD hy) _) (fun y hy ↦ hBt p hp y (hΩD hy) _) ht hsub
    (fun w hw ↦ (hann hp hΩ hΩD hu hfl hAU (hE.trans_le (min_le_left _ _))
      (hb.trans_le (min_le_left _ _)) w (hmid w hw)).le) hz hz'
  -- The second term `2π B t ≤ 3π (|B| + 1) b` is less than `ε / 2`.
  have hBt' : 2 * π * (B * t) < ε / 2 := by
    have h₁ : b * (6 * π * (|B| + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hb'
    have h₂ : B * t ≤ (|B| + 1) * (3 * b / 2) :=
      (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (by linarith)) ht.le).trans
        (mul_le_mul_of_nonneg_left htb (by positivity))
    calc 2 * π * (B * t) ≤ 2 * π * ((|B| + 1) * (3 * b / 2)) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = b * (6 * π * (|B| + 1)) / 2 := by ring
      _ < ε / 2 := by linarith
  have hπ : 2 * π * (ε / (4 * π)) = ε / 2 := by
    field_simp [Real.pi_pos.ne']
    ring
  calc dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
        2 * π * (√(c * (ε / (4 * π)) ^ 2 / c) + B * t) := hcirc
    _ = ε / 2 + 2 * π * (B * t) := by rw [hηc, mul_add, hπ]
    _ < ε := by linarith

end Closed

section Neck

variable [I.Boundaryless] [CompactSpace M] {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The two estimates above for Floer data `J`, `K_s`, `K_t` depending only on the domain point:
for every `η, m > 0` there is `δ > 0` such that, on an annulus `a / 4 ≤ |w - w₀| ≤ 2b` of energy
less than `δ`, with `b² < δ`, the scaled energy density is less than `η` on the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2`, and the circles of that annulus have images of diameter less than
`m` through `e`. They are the case of a one-point parameter window. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_lt_and_dist_lt_circle
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) {η m : ℝ}
    (hη : 0 < η) (hm : 0 < m) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < η) ∧
      ∀ t, 0 < t → a / 2 ≤ t → t ≤ 3 * b / 2 → ∀ z z' : ℂ, ‖z - w₀‖ = t → ‖z' - w₀‖ = t →
        dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) < m := by
  -- The data as constant families over the one-point window `{0}` of the parameter space `ℝ`.
  have hπ (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ O) ×ˢ (extChartAt I α).target) (O ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hW : IsOpen (univ ×ˢ O : Set (ℝ × (ℝ × ℝ))) := isOpen_univ.prod hO
  have hCDW : ({0} : Set ℝ) ×ˢ D ⊆ univ ×ˢ O := prod_mono (subset_univ _) hDO
  have hJ₁ (α : M) := Floer.contDiffOn_almostComplexInChartAt_uncurry_const (R := ℝ) (hJ α) (hπ α)
  have hXs₁ (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ) (hXs α) (hπ α)
  have hXt₁ (α : M) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ) (hXt α) (hπ α)
  obtain ⟨δ₁, hδ₁, hsq⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus
    (J := fun _ : ℝ ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) he he_inj hW isCompact_singleton hD
    hCDW hJ₁ hXs₁ hXt₁ (fun _ _ z hz x ↦ hJt z (hDO hz) x) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs)
    (fun _ _ ↦ hBt) hη
  obtain ⟨δ₂, hδ₂, hcirc⟩ := hω.exists_pos_forall_dist_lt_circle_of_annulus
    (J := fun _ : ℝ ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) he he_inj hW isCompact_singleton hD
    hCDW hJ₁ hXs₁ hXt₁ (fun _ _ z hz x ↦ hJt z (hDO hz) x) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs)
    (fun _ _ ↦ hBt) hm
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u Ω w₀ a b hΩ hΩD hu hfl hAΩ hE hb ↦
    ⟨hsq (mem_singleton 0) hΩ hΩD hu hfl hAΩ (hE.trans_le (min_le_left _ _))
      (hb.trans_le (min_le_left _ _)),
    hcirc (mem_singleton 0) hΩ hΩD hu hfl hAΩ (hE.trans_le (min_le_right _ _))
      (hb.trans_le (min_le_right _ _))⟩⟩

omit [CompactSpace M] in
/-- **The estimates in a chart with a common radius.** Under the hypotheses on `ω`, `J`, `K_s`,
`K_t` and `O` of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, let `q ∈ M` and
`z₁ ∈ O`. There is `r > 0`, with the closed ball of radius `r` about `φ q` in the target of the
chart `φ` at `q`, for which both the small-image estimate
(`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`) and the
collar control
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`) hold
for annuli within `r` of `z₁` mapped into the chart within `r` of `φ q`. -/
private theorem IsNondegenerate.exists_pos_estimates_inChartAt (hω : ω.IsNondegenerate)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (q : M) {z₁ : ℝ × ℝ}
    (hz₁ : z₁ ∈ O) :
    ∃ r > 0, closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
        IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
        IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
          {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
        ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ) →
        ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
            ε) ∧
      ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, a ≤ b →
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} →
      ∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ →
      ∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      0 ≤ ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2) := by
  have hWo : IsOpen (O ×ˢ (extChartAt I q).target) := hO.prod (isOpen_extChartAt_target q)
  have hp₀ : (z₁, extChartAt I q q) ∈ O ×ˢ (extChartAt I q).target :=
    ⟨hz₁, mem_extChartAt_target q⟩
  have hJt' : ∀ p ∈ O ×ˢ (extChartAt I q).target, (hω.symplecticFormAt
      ((extChartAt I q).symm p.2)).Tames (J p.1 ((extChartAt I q).symm p.2)) :=
    fun p hp ↦ hJt p.1 hp.1 _
  obtain ⟨r₁, hr₁, hdiam⟩ := hω.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt
    q hWo (hJ q) (hXs q) (hXt q) hJt' hp₀ (mem_extChartAt_target q)
  obtain ⟨r₂, hr₂, δ, hδ, C, hcol⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt q hWo (hJ q) (hXs q)
      (hXt q) hJt' hp₀ (mem_extChartAt_target q)
  obtain ⟨r₃, hr₃, hr₃t⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := I) q).mem_nhds (mem_extChartAt_target (I := I) q))
  -- Both estimates remain true for the smaller radius `r`.
  set r := min (min r₁ r₂) r₃
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r, lt_min (lt_min hr₁ hr₂) hr₃,
    (closedBall_subset_closedBall (min_le_right _ _)).trans hr₃t, fun ε hε ↦ ?_, δ, hδ, C,
    fun u U w₀ a b hab hU hu hfl hAU hAK ↦ hcol hab hU hu hfl
      (fun w hw ↦ ⟨(hAU w hw).1, closedBall_subset_closedBall hrr₂ (hAU w hw).2⟩)
      fun w hw ↦ ⟨(hAK hw).1, closedBall_subset_closedBall hrr₂ (hAK hw).2⟩⟩
  obtain ⟨δ', hδ', h⟩ := hdiam ε hε
  exact ⟨δ', hδ', fun u U w₀ a b ha hU hu hfl hAU hAK ↦ h ha hU hu hfl
    (fun w hw ↦ ⟨(hAU w hw).1, closedBall_subset_closedBall hrr₁ (hAU w hw).2⟩)
    fun w hw ↦ ⟨(hAK hw).1, closedBall_subset_closedBall hrr₁ (hAK hw).2⟩⟩

/-- **A neck whose inner circle is mapped near the centre of a chart lies in the chart.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, let `φ` be the chart
at `q ∈ M`, let `r > 0` with the closed ball of radius `r` about `φ q` in its target, and let the
small-image estimate in the chart hold for annuli within `r` of `z₁` mapped within `r` of `φ q`,
as given by `IsNondegenerate.exists_pos_estimates_inChartAt`. For every `ε > 0` there is `δ > 0`
with the following property. Let `u` be a `C³` solution of the Floer equation on an open set
`Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a`, within `r` of `z₁`, and let
`u` map the point `w₀ + a / 2` into the chart within `r / 8` of `φ q`. If the energy of the annulus
is less than `δ` and `b < δ`, then `u` maps the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` into the chart,
within `r` of `φ q`, to a set of diameter less than `ε`.

The inner circle has small image, hence lies within `r / 4` of `φ q`, and an induction on the outer
radius (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`) keeps the annulus in the chart, since
an annulus mapped into the ball has small image there. -/
private theorem IsNondegenerate.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) {q : M} {z₁ : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r)
    (hrt : closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target)
    (hchart : ∀ ε > 0, ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
        IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}, equivRealProdCLM w ∈ U ∩ closedBall z₁ r) →
        MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
        IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
          {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b} →
        ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
        (∀ w ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ) →
        ∀ w₁ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
        ∀ w₂ ∈ {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
            ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        equivRealProdCLM w ∈ Ω ∩ closedBall z₁ r) →
      u (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) ∈
        (extChartAt I q).source ∩ extChartAt I q ⁻¹' ball (extChartAt I q q) (r / 8) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) ∧
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧
        ‖w - w₀‖ ≤ 3 * b / 2},
        ‖extChartAt I q (u (equivRealProdCLM w₁)) - extChartAt I q (u (equivRealProdCLM w₂))‖ <
          ε := by
  set φ := extChartAt I q
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) :=
    (isCompact_closedBall (φ q) ρ).isClosed_extChartAt_source_inter_preimage q
      ((closedBall_subset_closedBall hρ).trans hrt)
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (by linarith : r / 8 ≤ r)) ((continuousOn_extChartAt q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) (isOpen_ball (x := φ q) (ε := r / 4)))
    fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  -- One diameter bound both keeps the image in the chart and gives the requested precision.
  obtain ⟨δ₁, hδ₁, hdiam⟩ := hchart (min (r / 4) ε) (lt_min (by positivity) hε)
  obtain ⟨δ₂, hδ₂, hest⟩ := hω.exists_pos_forall_sq_mul_lt_and_dist_lt_circle he he_inj hO hD
    hDO hJ hXs hXt hJt hc hJc hBs hBt hδ₁ hm
  refine ⟨min (δ₁ / 2) (min δ₂ 1), by positivity, fun u Ω w₀ a b ha hΩ hΩD hu hfl
    hAΩ hpS hE hb ↦ ?_⟩
  rcases lt_or_ge (3 * b) a with hab | hab
  · constructor <;> rintro w ⟨h₁, h₂⟩ <;> linarith
  rw [lt_min_iff, lt_min_iff] at hE hb
  have hAU := fun w hw ↦ (hAΩ w hw).1
  obtain ⟨hsq, hcirc⟩ := hest hΩ hΩD hu hfl hAU hE.2.1 (by nlinarith [hb.2.1, hb.2.2])
  have hi := integrableOn_floerEnergyDensity_annulus
    (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ (hΩD.trans hDO)
    (hu.of_le (by norm_num)) hAU
  set A := fun t : ℝ ↦ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t}
  have hsub {t : ℝ} (ht : t ≤ 3 * b / 2) : A t ⊆ {w | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b} :=
    setOf_le_norm_sub_le_subset (by linarith) (by linarith)
  have key (t : ℝ) (ht : t ≤ 3 * b / 2) (hS : MapsTo (fun w ↦ u (equivRealProdCLM w)) (A t)
      (φ.source ∩ φ ⁻¹' closedBall (φ q) r)) := by
    have hle := hω.setIntegral_annulus_le_setIntegral_annulus hfl
      (fun y hy ↦ hJt y (hDO (hΩD hy)) _) hAU hi (hsub ht)
    exact hdiam (half_pos ha) hΩ hu hfl (fun w hw ↦ hAΩ w (hsub ht hw)) hS
      (hi.mono_set (hsub ht)) (hle.trans_lt (by linarith [hE.1])) (by linarith [hb.1])
      (fun w hw ↦ hsq w ⟨hw.1, hw.2.trans ht⟩)
  have hp : ‖w₀ + ((a / 2 : ℝ) : ℂ) - w₀‖ = a / 2 := by
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos ha)]
  have hloc := mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (isOpen_extChartAt_source q)
    (continuousOn_extChartAt q) hr (hScl (by linarith)) (half_pos ha).le
    (hu.continuousOn.comp equivRealProdCLM.continuous.continuousOn
      fun w hw ↦ hAU w (hsub le_rfl hw)) hpS
    (fun z hz ↦ hsep _ _ ⟨hpS.1, ball_subset_closedBall hpS.2⟩
      (hcirc _ (half_pos ha) le_rfl (by linarith) z _ hz hp))
    fun t ht hS z hz ↦ (lt_min_iff.mp (key t ht hS z hz _ ⟨hp.ge, hp.le.trans
      (hz.1.trans hz.2)⟩)).1.le
  have hS := hloc.mono_right (inter_subset_inter_right φ.source
    (preimage_mono (closedBall_subset_closedBall (by linarith : 3 * r / 8 ≤ r))))
  exact ⟨hS, fun w hw z hz ↦ (lt_min_iff.mp (key _ le_rfl hS w hw z hz)).2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If the energies of a sequence of annuli and the squares of their outer scale parameters
are bounded above by `1 / (n + 1)`, the energies and scales tend to zero. Tameness and the Floer
equation give nonnegativity without regularity assumptions. -/
private theorem IsNondegenerate.tendsto_setIntegral_annulus_and_tendsto_of_floer
    (hω : ω.IsNondegenerate) {V : Set (ℝ × ℝ)}
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (hΩV : ∀ n, Ω n ⊆ V)
    (hfl : ∀ n, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hAU : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ Ω n)
    (hE : ∀ n : ℕ, ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < 1 / (n + 1))
    (hb : ∀ n : ℕ, b n ^ 2 < 1 / (n + 1)) :
    Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w)) atTop (𝓝 0) ∧
      Tendsto b atTop (𝓝 0) := by
  refine ⟨squeeze_zero (fun n ↦ setIntegral_nonneg_of_ae_restrict
    (hω.ae_nonneg_floerEnergyDensity_annulus (hfl n) (fun y hy ↦ hJt y (hΩV n hy) _) (hAU n)))
    (fun n ↦ (hE n).le) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact Real.tendsto_sq_nhds_zero_iff.mp (squeeze_zero (fun n ↦ sq_nonneg (b n))
    (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Along a subsequence the images of the marked points `w₀ₙ + aₙ / 2` converge, and the
whole annuli shrink to a single point of `D`. No regularity of the maps is needed. -/
private theorem exists_strictMono_tendsto_of_shrinking_annuli {X : Type*} [TopologicalSpace X]
    [SeqCompactSpace X] (u : ℕ → ℝ × ℝ → X) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    {w₀ : ℕ → ℂ} {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ 4 * b n)
    (hA : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ D) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q z₁, z₁ ∈ D ∧
      Tendsto (fun k ↦ u (σ k) (equivRealProdCLM (w₀ (σ k) + ((a (σ k) / 2 : ℝ) : ℂ))))
        atTop (𝓝 q) ∧
      ∀ ⦃r : ℝ⦄, 0 < r → ∀ᶠ k in atTop,
        ∀ w ∈ {w : ℂ | a (σ k) / 4 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 2 * b (σ k)},
          equivRealProdCLM w ∈ closedBall z₁ r := by
  let p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  have hp (n : ℕ) : ‖p n - w₀ n‖ = a n / 2 := by
    simp only [p, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (ha n) zero_le_two)]
  obtain ⟨z₁, hz₁, τ, hτ, hz⟩ := hD.tendsto_subseq (x := fun n ↦ equivRealProdCLM (p n))
    fun n ↦ hA n _ ⟨by rw [hp]; linarith [ha n], by rw [hp]; linarith [hab n]⟩
  obtain ⟨q, φ, hφ, hq⟩ := SeqCompactSpace.tendsto_subseq
    (fun n ↦ u (τ n) (equivRealProdCLM (p (τ n))))
  refine ⟨τ ∘ φ, hτ.comp hφ, q, z₁, hz₁, hq, fun r hr ↦ ?_⟩
  have hR : Tendsto (fun n ↦ 4 * b (τ n)) atTop (𝓝 0) := by
    simpa using (hb.comp hτ.tendsto_atTop).const_mul 4
  have hdisc := eventually_forall_equivRealProdCLM_mem_closedBall (p := p ∘ τ) hz hR hr
  filter_upwards [hφ.tendsto_atTop.eventually hdisc] with k hk w hw
  apply hk
  refine (norm_sub_le_norm_sub_add_norm_sub w (w₀ (τ (φ k))) _).trans ?_
  rw [Function.comp_apply, norm_sub_rev (w₀ _), hp]
  simp only [Function.comp_apply] at hw
  linarith [hw.2, hab (τ (φ k))]

/-- **The neck estimates along a sequence.** Under the hypotheses on `ω`, `e`, `J`, `K_s`, `K_t`,
`O` and `D` of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, let `uₙ` be `C³`
solutions of the Floer equation on open sets `Ωₙ ⊆ D` containing the annuli
`aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`, `0 < aₙ ≤ 3bₙ`, whose energies and `bₙ²` are less than `1 / (n + 1)`,
as in the contradiction arguments of the statements below. Then along a
subsequence the images of the annuli `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` have diameters through `e`
tending to `0`, and there is a constant `K` such that eventually, if `aₙ ≤ bₙ`, the energy of the
neck `aₙ ≤ |w - w₀ₙ| ≤ bₙ` is at most `K` times the sum of the energies of its collars
`aₙ / 2 ≤ |w - w₀ₙ| ≤ 3aₙ / 2` and `bₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` and of `bₙ²`.

The subsequence is chosen so that the points `pₙ = w₀ₙ + aₙ / 2` converge in the domain, to a
point `z₁ ∈ D`, and their images converge to a point `q`. In the chart at `q`, the annuli are
eventually mapped into a fixed ball (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`): the
inner circles have small image, and an annulus mapped into the ball has small image in the chart
(`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt`). There the
collar estimate in a chart applies
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`). -/
private theorem IsNondegenerate.exists_strictMono_annulus_of_lt_one_div
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ 3 * b n) (hΩ : ∀ n, IsOpen (Ω n))
    (hΩD : ∀ n, Ω n ⊆ D) (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n))
    (hfl : ∀ n, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hAΩ : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ Ω n)
    (hE : ∀ n : ℕ, ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < 1 / (n + 1))
    (hb : ∀ n : ℕ, b n ^ 2 < 1 / (n + 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w₁ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
        ∀ w₂ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
          dist (e (u (σ k) (equivRealProdCLM w₁))) (e (u (σ k) (equivRealProdCLM w₂))) < ε) ∧
      ∃ K, ∀ᶠ k in atTop, a (σ k) ≤ b (σ k) →
        ∫ w in {w : ℂ | a (σ k) ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ b (σ k)},
            ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w) ≤
          K * ((∫ w in {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * a (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) +
            (∫ w in {w : ℂ | b (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) + b (σ k) ^ 2) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  let A := fun n ↦ {w : ℂ | a n / 2 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 3 * b n / 2}
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : FirstCountableTopology M :=
    (hecont.isClosedEmbedding he_inj).isInducing.firstCountableTopology
  obtain ⟨hE₀, hb₀⟩ := hω.tendsto_setIntegral_annulus_and_tendsto_of_floer hJt
    (fun n ↦ (hΩD n).trans hDO) hfl hAΩ hE hb
  obtain ⟨σ, hσ, q, z₁, hz₁, hq, hdiscs⟩ := exists_strictMono_tendsto_of_shrinking_annuli u hD
    (fun n ↦ (ha n).le) (fun n ↦ by linarith [ha n, hab n]) (fun n w hw ↦ hΩD n (hAΩ n w hw)) hb₀
  have hEσ := hE₀.comp hσ.tendsto_atTop
  have hbσ : Tendsto (fun k ↦ b (σ k)) atTop (𝓝 0) := hb₀.comp hσ.tendsto_atTop
  have hb2 : Tendsto (fun k ↦ b (σ k) ^ 2) atTop (𝓝 0) := by simpa using hbσ.pow 2
  obtain ⟨r, hr, hrt, hchart, δ₂, hδ₂, C₂, hcol⟩ :=
    hω.exists_pos_estimates_inChartAt hO hJ hXs hXt hJt q (hDO hz₁)
  -- **Localization.** Eventually the annuli are mapped into the chart, with small image there.
  have hev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      MapsTo (fun w ↦ u (σ k) (L' w)) (A (σ k))
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) ∧
      ∀ w₁ ∈ A (σ k), ∀ w₂ ∈ A (σ k),
        ‖extChartAt I q (u (σ k) (L' w₁)) - extChartAt I q (u (σ k) (L' w₂))‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus he he_inj hO hD hDO
      hJ hXs hXt hJt hc hJc hBs hBt hr hrt hchart hε
    have hnear := hq.eventually (inter_mem (extChartAt_source_mem_nhds (I := I) q)
      ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds
        (ball_mem_nhds _ (by positivity : 0 < r / 8))))
    filter_upwards [hdiscs hr, hnear, hEσ.eventually (gt_mem_nhds hδ),
      hbσ.eventually (gt_mem_nhds hδ)] with k hdk hk hEk hbk
    exact h (ha _) (hΩ _) (hΩD _) (hu _) (hfl _)
      (fun w hw ↦ ⟨hAΩ _ w hw, hdk w hw⟩) hk hEk hbk
  refine ⟨σ, hσ, fun ε hε ↦ ?_, C₂, ?_⟩
  · obtain ⟨δ, hδ, hg⟩ := hecont.exists_pos_forall_norm_extChartAt_sub_lt_dist_lt q hrt hε
    filter_upwards [hev hδ] with k hk w₁ hw₁ w₂ hw₂
    exact hg _ (hk.1 hw₁) _ (hk.1 hw₂) (hk.2 w₁ hw₁ w₂ hw₂)
  · -- **Collar control** in the chart, into which the annuli are eventually mapped.
    filter_upwards [hev (by positivity : 0 < r / 4), hdiscs hr, hEσ.eventually (gt_mem_nhds hδ₂),
      hb2.eventually (gt_mem_nhds hδ₂)] with k hk hdk hEk hbk hkab
    have hi := integrableOn_floerEnergyDensity_annulus
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) (hΩ (σ k))
      ((hΩD _).trans hDO) ((hu _).of_le (by norm_num)) (hAΩ _)
    have hle {r₁ r₂ : ℝ} (h₁ : a (σ k) / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b (σ k)) :=
      hω.setIntegral_annulus_le_setIntegral_annulus (hfl (σ k))
        (fun y hy ↦ hJt y (hDO (hΩD _ hy)) _) (hAΩ _) hi
        (setOf_le_norm_sub_le_subset h₁ h₂)
    have hak := ha (σ k)
    have hmid : A (σ k) ⊆ {w | a (σ k) / 4 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 2 * b (σ k)} :=
      setOf_le_norm_sub_le_subset (by linarith) (by linarith)
    exact (hcol hkab (hΩ _) (hu _) (hfl _)
      (fun w hw ↦ ⟨hAΩ _ w (hmid hw), hdk w (hmid hw)⟩) hk.1 (hi.mono_set hmid)
      ((hle (by linarith) (by linarith)).trans_lt hEk)
      ((hle (by linarith) (by linarith)).trans_lt hEk) hbk).2

/-- **A long annulus of small energy of a Floer solution in a closed manifold has small image.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let `e : M → F` be
an injective differentiable map into a normed space, such as a Whitney embedding. Let the
structures `J(z, x)` and the Hamiltonian vector fields of `K_s`, `K_t`, read in every chart, be
`C²` on `O × (chart target)` for an open set `O ⊆ ℝ × ℝ` of domain points, with `J(z, x)` tamed by
`ω` for `z ∈ O`, and over a compact window `D ⊆ O` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, with `‖d e (X_{K_s})‖, ‖d e (X_{K_t})‖ ≤ B`. For every
`ε > 0` there is `δ > 0` with the following property. Let `u` be a `C³` solution of the Floer
equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on an open set `Ω ⊆ D` containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, read in the complex coordinate `w` of `ℝ × ℝ`. If the energy of
this annulus is less than `δ` and `b² < δ`, then any two points of the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2` have images within `ε` of each other through `e`. The threshold does
not depend on the modulus `b / a`: a long neck of small energy and small size has small image, so
it lies in a single chart. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen Ω → Ω ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  -- Otherwise there are solutions with energies and `b²` less than `1 / (n + 1)` and two points
  -- `ε` apart.
  by_contra! h
  choose u Ω w₀ a b ha hΩ hΩD hu hfl hAΩ hE hb w₁ hw₁ w₂ hw₂ hdist using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨σ, -, hdiam, -⟩ := hω.exists_strictMono_annulus_of_lt_one_div he he_inj hO hD hDO hJ hXs
    hXt hJt hc hJc hBs hBt ha
    (fun n ↦ by linarith [(hw₁ n).1, (hw₁ n).2]) hΩ hΩD hu hfl hAΩ hE hb
  obtain ⟨k, hk⟩ := (hdiam ε hε).exists
  exact (hdist (σ k)).not_gt (hk _ (hw₁ _) _ (hw₂ _))

/-- **The energy of a neck of a Floer solution in a closed manifold is controlled by its
collars.** Under the hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`,
there are `δ > 0` and `C` with the following property. Let `u` be a `C³` solution of the Floer
equation on an open set `Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, read
in the complex coordinate `w`, with energy less than `δ` there and with `b² < δ`. Then the energy of
the neck `a ≤ |w - w₀| ≤ b` is at most `C (E_a + E_b + b²)`, where `E_a` and `E_b` are the energies
of its collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`, whatever the modulus
`b / a` of the neck. -/
theorem IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2) := by
  -- Otherwise there are solutions with energies and `b²` less than `1 / (n + 1)` whose necks carry
  -- more than `n (E_a + E_b + b²)`.
  by_contra! h
  choose u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hE hb hlt using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hρ0 {n : ℕ} {r₁ r₂ : ℝ} (h₁ : a n / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b n) :
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) :=
    setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus (hfl n)
      (fun y hy ↦ hJt y (hDO (hΩD n hy)) _) fun w hw ↦ hAΩ n w ⟨h₁.trans hw.1, hw.2.trans h₂⟩)
  obtain ⟨σ, hσ, -, K, hK⟩ := hω.exists_strictMono_annulus_of_lt_one_div he he_inj hO hD hDO hJ hXs
    hXt hJt hc hJc hBs hBt ha
    (fun n ↦ by linarith [ha n, hab n]) hΩ hΩD hu hfl hAΩ hE hb
  obtain ⟨k, hk, hkK⟩ := (hK.and (eventually_ge_atTop ⌈K⌉₊)).exists
  have hak := ha (σ k)
  have habk := hab (σ k)
  have hcol := add_nonneg (add_nonneg
    (hρ0 (n := σ k) (r₁ := a (σ k) / 2) (r₂ := 3 * a (σ k) / 2) (by linarith) (by linarith))
    (hρ0 (n := σ k) (r₁ := b (σ k) / 2) (r₂ := 3 * b (σ k) / 2) (by linarith) (by linarith)))
    (sq_nonneg (b (σ k)))
  have hKσ : K ≤ σ k := (Nat.le_ceil K).trans (by exact_mod_cast hkK.trans (hσ.id_le k))
  exact (hlt (σ k)).not_ge ((hk habk).trans (mul_le_mul_of_nonneg_right hKσ hcol))

/-- **No energy is lost in the necks of Floer solutions in a closed manifold.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, there is `δ > 0` with
the following property. Along a filter `l`, let `u i` be `C³` solutions of the Floer equation on
open sets `Ω i ⊆ D` containing the annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ b i`, with
energy less than `δ` there. If the energies of the collars `a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and
`b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` and the outer radii `b i` tend to `0`, then the energies of the
necks `a i ≤ |w - w₀ i| ≤ b i` tend to `0`, whatever their moduli
(`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`). In the bubbling
analysis of Gromov–Floer compactness this says that no energy remains in the long necks joining a
bubble to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ y ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u i y)) (ω.perturbedMFDeriv Ks Kt (u i) y).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ Ω i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ b i},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_add_sq he he_inj hO
    hD hDO hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, ?_⟩
  intro ι l u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C
  rw [add_zero, add_zero, mul_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [ha, hab, hΩD, hfl, hAΩ] with i ha hab hΩD hfl hAΩ
    exact setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus hfl
      (fun y hy ↦ hJt y (hDO (hΩD hy)) _)
      fun w hw ↦ hAΩ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  · filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAΩ, hE, hb2.eventually (gt_mem_nhds hδ)]
      with i ha hab hΩ hΩD hu hfl hAΩ hE hb2
    exact hC ha hab hΩ hΩD hu hfl hAΩ hE hb2

/-- **The middles of the necks of Floer solutions in a closed manifold shrink to points.** Under
the hypotheses of `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto`, there
is `δ > 0` such that the images of the middles `2 a i ≤ |w - w₀ i| ≤ 3 b i / 4` of the necks have
diameters through `e` tending to `0`: for every `ε > 0`, eventually any two of their points have
images within `ε` of each other. The energies of the necks tend to `0`, and a neck of small energy
and small size has small image (`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`). In
the bubbling analysis of Gromov–Floer compactness this is the step showing that the two ends of a
neck converge to the same point, so that a bubble is attached to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {O D : Set (ℝ × ℝ)} (hO : IsOpen O) (hD : IsCompact D) (hDO : D ⊆ O)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (O ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (O ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (O ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ y ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u i y)) (ω.perturbedMFDeriv Ks Kt (u i) y).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ Ω i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l,
        ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
        ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
          dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  obtain ⟨δ, hδ, hneck⟩ := hω.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto he he_inj
    hO hD hDO hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, ?_⟩
  intro ι l u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb ε hε
  obtain ⟨δ', hδ', hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt he he_inj hO hD hDO
    hJ hXs hXt hJt hc hJc hBs hBt hε
  have hb2 : Tendsto (fun i ↦ (b i / 2) ^ 2) l (𝓝 0) := by simpa using (hb.div_const 2).pow 2
  -- The neck `a i ≤ |w - w₀ i| ≤ b i` is the annulus `4 a i / 4 ≤ |w - w₀ i| ≤ 2 (b i / 2)`.
  filter_upwards [ha, hΩ, hΩD, hu, hfl, hAΩ,
    (hneck ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb).eventually (gt_mem_nhds hδ'),
    hb2.eventually (gt_mem_nhds hδ')] with i ha hΩ hΩD hu hfl hAΩ hEi hbi w₁ hw₁ w₂ hw₂
  have h4 : 4 * a i / 4 = a i := by ring
  have h2 : 2 * (b i / 2) = b i := by ring
  refine hsmall (w₀ := w₀ i) (a := 4 * a i) (b := b i / 2) (by positivity) hΩ hΩD hu hfl
    (fun w hw ↦ hAΩ w ⟨?_, ?_⟩) (by rwa [h4, h2]) hbi w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  · linarith [hw.1]
  · linarith [hw.1, hw.2]

end Neck

end TauCeti.SmoothTwoForm
