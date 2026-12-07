/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Annuli of small energy for Floer solutions in a closed manifold

In Gromov–Floer compactness a bubble is joined to the rest of the limit through *necks*: annuli
`a ≤ |w - w₀| ≤ b` of the domain, read in the complex coordinate `w` of `ℝ × ℝ`
(`Complex.equivRealProdCLM`), carrying little energy, whose moduli `b / a` may be unbounded. For
Floer solutions whose necks are mapped into one chart, the neck estimates are
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart`. In a closed manifold a long neck is
not a priori in one chart, and the first step towards placing it in one is that its circles have
small image. This file proves this for solutions `u` of the Floer equation
`(du - X_K)^{0,1} = 0` for perturbations `K = K_s ds + K_t dt` and domain-dependent structures
`J(z, x)`, with the Floer energy density `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`.

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in `M` are measured through an
injective differentiable map `e : M → F`, such as a Whitney embedding, with the structures uniformly
tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B`; the data may depend on a parameter in a compact
window.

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

For pseudoholomorphic maps, where the energy density is scale invariant and no condition on `b`
is imposed, these are the first steps of `TauCeti.Geometry.Symplectic.Floer.Compactness.Neck`.
Here the outer radius is assumed small, as in the mean-value inequality for the perturbed
equation.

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
  have hAΩ : L'.symm ⁻¹' A ⊆ Ω := fun z hz ↦ by
    simpa only [L'.apply_symm_apply] using hAU _ hz
  have hcU : closedBall (L' w) (t / 8) ⊆ Ω := hsub.trans hAΩ
  have hρc : ContinuousOn ρ Ω :=
    continuousOn_floerEnergyDensity_of_parametric hXs hXt hΩ (fun y hy ↦ hCDW ⟨hp, hΩD hy⟩) hu
  have hAc : IsCompact (L'.symm ⁻¹' A) :=
    L'.symm.toHomeomorph.isCompact_preimage.2 (isCompact_setOf_le_norm_sub_le w₀ _ _)
  -- The energy of the disc is at most that of the annulus.
  have hE' : ∫ z in ball (L' w) (t / 8), ρ z < δ / 2 := by
    refine lt_of_le_of_lt ?_ ((setIntegral_preimage_equivRealProdCLM_symm ρ A).trans_lt hE)
    exact setIntegral_mono_set ((hρc.mono hAΩ).integrableOn_compact hAc)
      ((ae_restrict_iff' hAc.isClosed.measurableSet).2 (Eventually.of_forall fun z hz ↦
        floerEnergyDensity_nonneg hω (hJt p hp _ (hΩD (hAΩ hz)) _) (hfl z (hAΩ hz))))
      (Eventually.of_forall (ball_subset_closedBall.trans hsub))
  have ht8 : (t / 8) ^ 2 < δ / 2 := by
    nlinarith [mul_self_le_mul_self ht.le hw.2]
  have h := hsmall hp hΩ hΩD hu hfl (by positivity) hcU
    (((hρc.mono hcU).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) (by linarith)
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

end TauCeti.SmoothTwoForm
