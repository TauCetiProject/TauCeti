/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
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

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in `M` are measured through an
injective differentiable map `e : M → F`, such as a Whitney embedding, with the structures uniformly
tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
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
middle.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt` in the
namespace `TauCeti.SmoothTwoForm`, for every `η > 0` there is `δ > 0` with the following property.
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
  obtain ⟨δ, hδ, hsmall⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt he he_inj hW hC
      hD hCDW hJ hXs hXt hJt hc hJc hBs hBt (by positivity : 0 < η / 64)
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
  have h := hsmall hp hΩ hΩD hu hfl (by positivity) hcU (by linarith)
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The energy of a solution of the Floer equation over an annulus in its domain is nonnegative,
since `J` is tamed by `ω`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_annulus_nonneg
    (hω : ω.IsNondegenerate) {O : Set (ℝ × ℝ)}
    (hJt : ∀ z ∈ O, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ)} (hΩO : Ω ⊆ O)
    (hfl : ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) {w₀ : ℂ} {r₁ r₂ : ℝ}
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω) :
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
      ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) :=
  setIntegral_nonneg (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet fun w hw ↦
    floerEnergyDensity_nonneg hω (hJt _ (hΩO (hAΩ w hw)) _) (hfl _ (hAΩ w hw))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- On an annulus `s₁ ≤ |w - w₀| ≤ s₂` in its domain, the Floer energy density of a `C¹` solution
for structures tamed by `ω` is integrable, and the energy of every smaller annulus
`r₁ ≤ |w - w₀| ≤ r₂` is nonnegative and at most that of the larger one. -/
theorem IsNondegenerate.integrableOn_and_setIntegral_le_of_floer (hω : ω.IsNondegenerate)
    {V : Set (ℝ × ℝ)}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω)
    (hfl : ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) {w₀ : ℂ} {r₁ r₂ s₁ s₂ : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂}, equivRealProdCLM w ∈ Ω)
    (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂}) :
    IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂} ∧
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        ∫ w in {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) := by
  have hρc : ContinuousOn (ω.floerEnergyDensity Ks Kt u) Ω :=
    ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ hu
      (fun α ↦ (hXs α).mono (prod_mono hΩV subset_rfl))
      (fun α ↦ (hXt α).mono (prod_mono hΩV subset_rfl))
  have hint : IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
      {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂} :=
    (hρc.comp equivRealProdCLM.continuous.continuousOn hAU).integrableOn_compact
      (isCompact_setOf_le_norm_sub_le w₀ s₁ s₂)
  have hnn := ae_restrict_of_forall_mem (μ := volume)
    (isCompact_setOf_le_norm_sub_le w₀ s₁ s₂).isClosed.measurableSet fun w hw ↦
      floerEnergyDensity_nonneg hω (hJt _ (hΩV (hAU w hw)) _) (hfl _ (hAU w hw))
  exact ⟨hint, hω.setIntegral_floerEnergyDensity_annulus_nonneg hJt hΩV hfl
    (fun w hw ↦ hAU w (hsub hw)), setIntegral_mono_set hint hnn (Eventually.of_forall hsub)⟩

/-- The two estimates above for Floer data `J`, `K_s`, `K_t` depending only on the domain point:
for every `η > 0` there is `δ > 0` such that, on an annulus `a / 4 ≤ |w - w₀| ≤ 2b` of energy less
than `δ`, with `b² < δ`, the scaled energy density is less than `η` on the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2`, and the circles of that annulus have images of diameter less than
`η` through `e`. They are the case of a one-point parameter window. -/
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
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) {η : ℝ}
    (hη : 0 < η) :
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
        dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) < η := by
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
    (fun _ _ ↦ hBt) hη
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
`Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ 3b`, within `r` of `z₁`, and let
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
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → a ≤ 3 * b →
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
  set y₀ := φ q
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  have hScl {ρ' : ℝ} (hρ' : ρ' ≤ r) : IsClosed (φ.source ∩ φ ⁻¹' closedBall y₀ ρ') := by
    have hK : closedBall y₀ ρ' ⊆ φ.target := (closedBall_subset_closedBall hρ').trans hrt
    have h := (isCompact_closedBall y₀ ρ').isClosed_extChartAt_symm_image q hK
    rwa [φ.symm_image_eq_source_inter_preimage hK] at h
  -- Points close through `e` to a point within `r / 8` of `y₀` lie in the chart within `r / 4`.
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (by linarith : r / 8 ≤ r)) ((continuousOn_extChartAt q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) (isOpen_ball (x := y₀) (ε := r / 4)))
    fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  -- The thresholds of the chart estimate for `r / 4` and `ε`, and of the circle bound for `m`.
  obtain ⟨δ₁, hδ₁, hC₁⟩ := hchart (r / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hC₂⟩ := hchart ε hε
  obtain ⟨δ₃, hδ₃, hs₃⟩ := hω.exists_pos_forall_sq_mul_lt_and_dist_lt_circle he he_inj hO hD hDO hJ
    hXs hXt hJt hc hJc hBs hBt (lt_min hδ₁ hδ₂)
  obtain ⟨δ₄, hδ₄, hs₄⟩ := hω.exists_pos_forall_sq_mul_lt_and_dist_lt_circle he he_inj hO hD hDO hJ
    hXs hXt hJt hc hJc hBs hBt hm
  set δ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) 1
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)) one_pos
  have hδ₁₂ : δ ≤ min δ₁ δ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃₄ : δ ≤ min δ₃ δ₄ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨2 * δ / 3, by positivity, fun u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hpS hE hb ↦ ?_⟩
  set A : ℝ → ℝ → Set ℂ := fun r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}
  have hE' : ∫ w in A (a / 4) (2 * b), ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ := by
    linarith
  have hb2 : b ^ 2 < δ := by nlinarith [min_le_right (min (min δ₁ δ₂) (min δ₃ δ₄)) 1]
  have hp : ‖w₀ + ((a / 2 : ℝ) : ℂ) - w₀‖ = a / 2 := by
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos ha)]
  have hsub {ρ' : ℝ} (hρ' : ρ' ≤ 3 * b / 2) : A (a / 2) ρ' ⊆ A (a / 4) (2 * b) :=
    fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hsq := (hs₃ hΩ hΩD hu hfl (fun w hw ↦ (hAΩ w hw).1) (hE'.trans_le (hδ₃₄.trans
    (min_le_left _ _))) (hb2.trans_le (hδ₃₄.trans (min_le_left _ _)))).1
  -- An annulus `a / 2 ≤ |w - w₀| ≤ ρ'` mapped within `r` of `y₀` has image of diameter less than
  -- `r / 4` and than `ε` in the chart.
  have key : ∀ ρ' ≤ 3 * b / 2, MapsTo (fun w ↦ u (equivRealProdCLM w)) (A (a / 2) ρ')
      (φ.source ∩ φ ⁻¹' closedBall y₀ r) → ∀ w₁ ∈ A (a / 2) ρ', ∀ w₂ ∈ A (a / 2) ρ',
        ‖φ (u (equivRealProdCLM w₁)) - φ (u (equivRealProdCLM w₂))‖ < min (r / 4) ε := by
    intro ρ' hρ' hS w₁ hw₁ w₂ hw₂
    obtain ⟨hi, -, hEle⟩ := hω.integrableOn_and_setIntegral_le_of_floer
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hJt hΩ (hΩD.trans hDO)
      (hu.of_le (by norm_num)) hfl (fun w hw ↦ (hAΩ w hw).1) (hsub hρ')
    have hint := hi.mono_set (hsub hρ')
    have hdom (w : ℂ) (hw : w ∈ A (a / 2) ρ') := hAΩ w (hsub hρ' hw)
    have hsq' (w : ℂ) (hw : w ∈ A (a / 2) ρ') := hsq w ⟨hw.1, hw.2.trans hρ'⟩
    exact lt_min (hC₁ (half_pos ha) hΩ hu hfl hdom hS hint (by linarith [min_le_left δ₁ δ₂])
      (by linarith [min_le_left δ₁ δ₂]) (fun w hw ↦ (hsq' w hw).trans_le (min_le_left _ _)) w₁ hw₁
      w₂ hw₂) (hC₂ (half_pos ha) hΩ hu hfl hdom hS hint (by linarith [min_le_right δ₁ δ₂])
      (by linarith [min_le_right δ₁ δ₂]) (fun w hw ↦ (hsq' w hw).trans_le (min_le_right _ _)) w₁
      hw₁ w₂ hw₂)
  -- The inner circle has small image, so it lies within `r / 4` of `y₀`, and the induction on the
  -- outer radius keeps the whole annulus within `3 r / 8` of `y₀`.
  have hloc : MapsTo (fun w ↦ u (equivRealProdCLM w)) (A (a / 2) (3 * b / 2))
      (φ.source ∩ φ ⁻¹' closedBall y₀ (3 * r / 8)) :=
    mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (isOpen_extChartAt_source q)
      (continuousOn_extChartAt q) hr (hScl (by linarith)) (half_pos ha).le
      (hu.continuousOn.comp equivRealProdCLM.continuous.continuousOn
        fun w hw ↦ (hAΩ w (hsub le_rfl hw)).1) hpS
      (fun z hz ↦ hsep _ _ ⟨hpS.1, ball_subset_closedBall hpS.2⟩
        ((hs₄ hΩ hΩD hu hfl (fun w hw ↦ (hAΩ w hw).1) (hE'.trans_le (hδ₃₄.trans (min_le_right _ _)))
          (hb2.trans_le (hδ₃₄.trans (min_le_right _ _)))).2 _ (half_pos ha) le_rfl (by linarith) z
            _ hz hp))
      fun ρ' hρ' hS z hz ↦ ((key ρ' hρ' hS z hz _ ⟨hp.ge, hp.le.trans (hz.1.trans hz.2)⟩).trans_le
        (min_le_left _ _)).le
  have hS : MapsTo (fun w ↦ u (equivRealProdCLM w)) (A (a / 2) (3 * b / 2))
      (φ.source ∩ φ ⁻¹' closedBall y₀ r) :=
    hloc.mono_right fun x hx ↦ ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩
  exact ⟨hS, fun w₁ hw₁ w₂ hw₂ ↦ (key _ le_rfl hS w₁ hw₁ w₂ hw₂).trans_le (min_le_right _ _)⟩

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
  refine ⟨squeeze_zero (fun n ↦ hω.setIntegral_floerEnergyDensity_annulus_nonneg hJt
    (hΩV n) (hfl n) (hAU n)) (fun n ↦ (hE n).le) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact Real.tendsto_sq_nhds_zero_iff.mp (squeeze_zero (fun n ↦ sq_nonneg (b n))
    (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat)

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
  set A : ℕ → ℝ → ℝ → Set ℂ := fun n r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂}
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  /- **The subsequence.** The points `pₙ = w₀ₙ + aₙ / 2` of the inner circles converge in `D` along
  a subsequence, to `z₁`, and their images converge to `q`, through the closed embedding `e`. -/
  set p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  have hp (n : ℕ) : ‖p n - w₀ n‖ = a n / 2 := by
    simp only [p, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos (ha n))]
  obtain ⟨⟨_, z₁⟩, ⟨⟨q, rfl⟩, hz₁⟩, σ, hσ, hlim⟩ :=
    ((isCompact_range hecont).prod hD).tendsto_subseq
      (x := fun n ↦ (e (u n (L' (p n))), L' (p n))) fun n ↦ ⟨mem_range_self _, hΩD n (hAΩ n _
        ⟨by rw [hp]; linarith [ha n], by rw [hp]; linarith [hab n, ha n]⟩)⟩
  have hq : Tendsto (fun k ↦ u (σ k) (L' (p (σ k)))) atTop (𝓝 q) :=
    (hecont.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2
      ((continuous_fst.tendsto _).comp hlim)
  have hz : Tendsto (fun k ↦ L' (p (σ k))) atTop (𝓝 z₁) := (continuous_snd.tendsto _).comp hlim
  obtain ⟨hE₀, hb₀⟩ := hω.tendsto_setIntegral_annulus_and_tendsto_of_floer hJt
    (fun n ↦ (hΩD n).trans hDO) hfl hAΩ hE hb
  have hEσ := hE₀.comp hσ.tendsto_atTop
  have hbσ : Tendsto (fun k ↦ b (σ k)) atTop (𝓝 0) := hb₀.comp hσ.tendsto_atTop
  have hb2 : Tendsto (fun k ↦ b (σ k) ^ 2) atTop (𝓝 0) := by simpa using hbσ.pow 2
  -- **The chart at `q`**, with a radius `r` for which the estimates in the chart hold.
  obtain ⟨r, hr, hrt, hchart, δ₂, hδ₂, C₂, hcol⟩ :=
    hω.exists_pos_estimates_inChartAt hO hJ hXs hXt hJt q (hDO hz₁)
  -- Eventually the annuli lie within `r` of `z₁` in the domain.
  have hdom : ∀ᶠ k in atTop, ∀ w ∈ A (σ k) (a (σ k) / 4) (2 * b (σ k)),
      L' w ∈ closedBall z₁ r := by
    filter_upwards [hz.eventually (ball_mem_nhds z₁ (half_pos hr)),
      (hbσ.const_mul 4).eventually (gt_mem_nhds (by rw [mul_zero]; exact half_pos hr))]
      with k hk hbk w hw
    have hwp : dist w (p (σ k)) ≤ 4 * b (σ k) := by
      have h := norm_sub_le_norm_sub_add_norm_sub w (w₀ (σ k)) (p (σ k))
      rw [norm_sub_rev (w₀ _) (p _), hp] at h
      rw [dist_eq_norm]
      linarith [hw.2, hab (σ k), ha (σ k)]
    have hL : dist (L' w) (L' (p (σ k))) ≤ dist w (p (σ k)) := by
      simpa [L'] using Complex.lipschitz_equivRealProd.dist_le_mul w (p (σ k))
    exact mem_closedBall.2 ((dist_triangle _ _ _).trans (by linarith [mem_ball.1 hk]))
  -- **Localization.** Eventually the annuli are mapped into the chart, with small image there.
  have hev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop,
      MapsTo (fun w ↦ u (σ k) (L' w)) (A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2))
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) ∧
      ∀ w₁ ∈ A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2),
      ∀ w₂ ∈ A (σ k) (a (σ k) / 2) (3 * b (σ k) / 2),
        ‖extChartAt I q (u (σ k) (L' w₁)) - extChartAt I q (u (σ k) (L' w₂))‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_mapsTo_and_norm_sub_lt_annulus he he_inj hO hD hDO
      hJ hXs hXt hJt hc hJc hBs hBt hr hrt hchart hε
    exact (hdom.and ((hq.eventually (((continuousOn_extChartAt q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_ball).mem_nhds ⟨mem_extChartAt_source q,
        mem_ball_self (by positivity)⟩)).and ((hEσ.eventually (gt_mem_nhds hδ)).and
          (hbσ.eventually (gt_mem_nhds hδ))))).mono fun k hk ↦ h (ha _) (hab _) (hΩ _) (hΩD _)
            (hu _) (hfl _) (fun w hw ↦ ⟨hAΩ _ w hw, hk.1 w hw⟩) hk.2.1 hk.2.2.1 hk.2.2.2
  refine ⟨σ, hσ, fun ε hε ↦ ?_, C₂, ?_⟩
  · -- **Small image.** On the ball `closedBall (φ q) r` the map `e ∘ φ⁻¹` is uniformly continuous.
    obtain ⟨δg, hδg, hgu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall _ r).uniformContinuousOn_of_continuous
        (hecont.comp_continuousOn ((continuousOn_extChartAt_symm q).mono hrt))) ε hε
    filter_upwards [hev hδg] with k hk w₁ hw₁ w₂ hw₂
    have h := hgu _ (hk.1 hw₁).2 _ (hk.1 hw₂).2 (by rw [dist_eq_norm]; exact hk.2 w₁ hw₁ w₂ hw₂)
    rwa [Function.comp_apply, Function.comp_apply, (extChartAt I q).left_inv (hk.1 hw₁).1,
      (extChartAt I q).left_inv (hk.1 hw₂).1] at h
  · -- **Collar control** in the chart, into which the annuli are eventually mapped.
    filter_upwards [hev (by positivity : 0 < r / 4), hdom, hEσ.eventually (gt_mem_nhds hδ₂),
      hb2.eventually (gt_mem_nhds hδ₂)] with k hk hdk hEk hbk hkab
    have hle {r₁ r₂ : ℝ} (h₁ : a (σ k) / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b (σ k)) :=
      hω.integrableOn_and_setIntegral_le_of_floer
        (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hJt (hΩ (σ k))
        ((hΩD _).trans hDO) ((hu _).of_le (by norm_num)) (hfl _) (hAΩ _)
        (setOf_le_norm_sub_le_subset h₁ h₂)
    have hmid : a (σ k) / 4 ≤ a (σ k) / 2 ∧ 3 * b (σ k) / 2 ≤ 2 * b (σ k) :=
      ⟨by linarith [ha (σ k)], by linarith [ha (σ k), hab (σ k)]⟩
    exact (hcol hkab (hΩ _) (hu _) (hfl _)
      (fun w hw ↦ ⟨hAΩ _ w ⟨hmid.1.trans hw.1, hw.2.trans hmid.2⟩,
        hdk w ⟨hmid.1.trans hw.1, hw.2.trans hmid.2⟩⟩) hk.1
      ((hle hmid.1 hmid.2).1.mono_set (setOf_le_norm_sub_le_subset hmid.1 hmid.2))
      ((hle (by linarith [ha (σ k)]) (by linarith)).2.2.trans_lt hEk)
      ((hle (by linarith [ha (σ k)]) (by linarith)).2.2.trans_lt hEk) hbk).2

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
    hω.setIntegral_floerEnergyDensity_annulus_nonneg hJt ((hΩD n).trans hDO) (hfl n)
      fun w hw ↦ hAΩ n w ⟨h₁.trans hw.1, hw.2.trans h₂⟩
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
    exact hω.setIntegral_floerEnergyDensity_annulus_nonneg hJt (hΩD.trans hDO) hfl
      fun w hw ↦ hAΩ w ⟨by linarith [hw.1], by linarith [hw.2]⟩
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
