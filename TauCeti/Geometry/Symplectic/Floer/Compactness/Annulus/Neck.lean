/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# No energy is lost in the necks of Floer solutions in a closed manifold

In Gromov–Floer compactness a sphere bubble is joined to the rest of the limit of a sequence of
Floer solutions through *necks*: annuli `a ≤ |w - w₀| ≤ b` of the domain, read in the complex
coordinate `w` of `ℝ × ℝ` (`Complex.equivRealProdCLM`), whose moduli `b / a` may be unbounded and
whose outer radii shrink to the bubbling point. For necks mapped into one chart of the target the
neck estimates are `TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart`. This file proves
them for necks in a closed manifold, which are not assumed to lie in one chart.

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, and let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for a perturbation
`K = K_s ds + K_t dt` and structures `J(z, x)` tamed by `ω`, depending on the domain point `z`, with
Floer energy density `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`. The structures and the Hamiltonian
vector fields, read in every chart, are `C²` on `V ×` the chart target for an open set `V`
containing a compact domain window `D`. As in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed`, sizes in `M` are measured through an
injective differentiable map `e : M → F`, such as a Whitney embedding, with the structures uniformly
tame with respect to `e` on `D`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B`. The thresholds below depend only on these data, not on
the solution, the centre or the modulus of the neck.

* **Small image** (`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_floer`, in the namespace
  `TauCeti.SmoothTwoForm`). For every `ε > 0` there is `δ > 0` such that if `u` is defined on the
  annulus `a / 4 ≤ |w - w₀| ≤ 2b` in `D` with energy less than `δ` there, and `b² < δ`, then the
  annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` has image of diameter less than `ε` through `e`.
* **Collar control** (`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_of_floer`).
  There are `δ > 0` and `C` such that, under the same hypotheses with `0 < a ≤ b`, the energy of the
  neck `a ≤ |w - w₀| ≤ b` is at most `C (E_a + E_b + b²)` for the energies `E_a`, `E_b` of its
  collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`.
* **No energy is lost in the necks, and their middles shrink**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_floer`,
  `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer`). Along a filter, if the
  energies of the collars and the outer radii tend to `0`, so do the energies of the necks, and the
  images of the middles `2a ≤ |w - w₀| ≤ 3b / 4` have diameters tending to `0`.

The proofs go by contradiction through sequences of solutions whose energies and outer radii tend to
`0`, as in `TauCeti.Geometry.Symplectic.Floer.Compactness.Neck` for pseudoholomorphic maps. Along a
subsequence a point of the inner circles converges in the domain and its image converges to a point
`q` of `M`. An induction on the outer radius (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`),
carried out through `e`, keeps the whole neck near `q`, hence in the chart at `q`: the inner circle
has small image (`IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus`), and a neck mapped
into the chart has small image. For the last point, the middle of the neck has small image in the
chart (`IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt`), and every
point of the neck lies in a collar of bounded modulus meeting the middle, where the scaled energy
density `|w - w₀|² ρ(w)` is small
(`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus`) and bounds the derivative
of `e ∘ u`. In the chart the collar estimate
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`) applies.

The structures and perturbations here depend on the domain point but not on a further parameter.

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
  {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
/-- **A collar of bounded modulus and small scaled energy density has small image.** Under the
hypotheses of `IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus` in the namespace
`TauCeti.SmoothTwoForm`, on an annulus `t₁ ≤ |w - w₀| ≤ t₂` with `t₂ ≤ 9 t₁` any two points have
images within `18 (π + 1) (√(η / c) + B t₁)` of each other through `e`. -/
private theorem IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus_of_le_nine_mul
    (hω : ω.IsNondegenerate) {e : M → F} {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hJt : ∀ z ∈ Ω, (hω.symplecticFormAt (u z)).Tames (J z (u z)))
    (he : ∀ z ∈ Ω, MDifferentiableAt I 𝓘(ℝ, F) e (u z)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ω, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z (u z) v))
    (hBs : ∀ z ∈ Ω, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ Ω, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    {w₀ : ℂ} {t₁ t₂ η : ℝ} (ht₁ : 0 < t₁) (ht : t₂ ≤ 9 * t₁)
    (hAΩ : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}, equivRealProdCLM w ∈ Ω)
    (hη : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂},
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η)
    {w w' : ℂ} (hw : w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂})
    (hw' : w' ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :
    dist (e (u (equivRealProdCLM w))) (e (u (equivRealProdCLM w'))) ≤
      18 * (π + 1) * (√(η / c) + B * t₁) := by
  refine (hω.dist_le_of_sq_mul_floerEnergyDensity_le_annulus hΩ hu hfl hJt he hc hJc hBs hBt ht₁
    hAΩ hη hw hw').trans ?_
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBs _ (hAΩ w hw))
  -- `(√(η / c) / t₁ + B) (π t₂ + (t₂ - t₁)) ≤ 9 (π + 1) (√(η / c) + B t₁)`.
  have h₁ : π * t₂ + (t₂ - t₁) ≤ 9 * (π + 1) * t₁ := by nlinarith [Real.pi_pos]
  calc 2 * (√(η / c) / t₁ + B) * (π * t₂ + (t₂ - t₁))
      ≤ 2 * (√(η / c) / t₁ + B) * (9 * (π + 1) * t₁) := by gcongr
    _ = 18 * (π + 1) * (√(η / c) + B * t₁) := by field_simp; ring

omit [FiniteDimensional ℝ E] in
/-- **A neck lies within two collars of its middle.** Under the hypotheses of
`IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus` on the annulus
`a / 2 ≤ |w - w₀| ≤ ρ`, `0 < a`, with `|w - w₀|² ρ(w) ≤ η` there, if any two points of the middle
`2a ≤ |w - w₀| ≤ 4ρ / 9` have images within `m ≥ 0` of each other through `e`, then any two points
of the whole annulus have images within `m + 36 (π + 1) (√(η / c) + B ρ)` of each other: every
point lies in a collar `a / 2 ≤ |w - w₀| ≤ 2a` or `4ρ / 9 ≤ |w - w₀| ≤ ρ` of bounded modulus meeting
the middle, or in the middle itself, and a neck of modulus at most `9` is a single collar. -/
private theorem IsNondegenerate.dist_le_add_of_dist_le_middle
    (hω : ω.IsNondegenerate) {e : M → F} {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hJt : ∀ z ∈ Ω, (hω.symplecticFormAt (u z)).Tames (J z (u z)))
    (he : ∀ z ∈ Ω, MDifferentiableAt I 𝓘(ℝ, F) e (u z)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ω, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z (u z) v))
    (hBs : ∀ z ∈ Ω, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ Ω, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    {w₀ : ℂ} {a ρ η m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hAΩ : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}, equivRealProdCLM w ∈ Ω)
    (hη : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ},
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η)
    (hmid : ∀ w₁ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9},
      ∀ w₂ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) ≤ m)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ})
    (hw₂ : w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}) :
    dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) ≤
      m + 36 * (π + 1) * (√(η / c) + B * ρ) := by
  set col := 18 * (π + 1) * (√(η / c) + B * ρ)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBs _ (hAΩ w₁ hw₁))
  have hρ0 : 0 ≤ ρ := by linarith [hw₁.1.trans hw₁.2]
  have hcol0 : 0 ≤ col := by positivity
  -- Two points of a collar `t₁ ≤ |w - w₀| ≤ t₂ ≤ 9 t₁` inside the annulus are within `col`.
  have hcollar {t₁ t₂ : ℝ} (h₁ : a / 2 ≤ t₁) (h₂ : t₂ ≤ ρ) (ht : t₂ ≤ 9 * t₁) {w w' : ℂ}
      (hw : w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂})
      (hw' : w' ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :
      dist (e (u (equivRealProdCLM w))) (e (u (equivRealProdCLM w'))) ≤ col := by
    have hsub : {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂} ⊆
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ} := setOf_le_norm_sub_le_subset h₁ h₂
    refine (hω.dist_le_of_sq_mul_floerEnergyDensity_le_annulus_of_le_nine_mul hΩ hu hfl hJt he hc
      hJc hBs hBt (by linarith) ht (fun w hw ↦ hAΩ w (hsub hw)) (fun w hw ↦ hη w (hsub hw)) hw
      hw').trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (by linarith [hw.1.trans hw.2]) hB) _) (by positivity)
  rcases le_or_gt ρ (9 * a / 2) with hρ | hρ
  · -- A short neck is a single collar.
    linarith [hcollar le_rfl le_rfl (by linarith) hw₁ hw₂]
  -- Every point is within `col` of a point of the middle.
  have hnorm {t : ℝ} (ht : 0 ≤ t) : ‖w₀ + (t : ℂ) - w₀‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht]
  have hproj {w : ℂ} (hw : w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}) :
      ∃ p ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9},
        dist (e (u (equivRealProdCLM w))) (e (u (equivRealProdCLM p))) ≤ col := by
    rcases lt_or_ge ‖w - w₀‖ (2 * a) with h₁ | h₁
    · refine ⟨w₀ + ((2 * a : ℝ) : ℂ), ?_, hcollar le_rfl (by linarith) (by linarith)
        ⟨hw.1, h₁.le⟩ ?_⟩ <;> rw [mem_ofPred_eq, hnorm (by linarith)]
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    rcases le_or_gt ‖w - w₀‖ (4 * ρ / 9) with h₂ | h₂
    · exact ⟨w, ⟨h₁, h₂⟩, by rw [dist_self]; exact hcol0⟩
    · refine ⟨w₀ + ((4 * ρ / 9 : ℝ) : ℂ), ?_, hcollar (by linarith) le_rfl (by linarith)
        ⟨h₂.le, hw.2⟩ ?_⟩ <;> rw [mem_ofPred_eq, hnorm (by linarith)]
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨le_rfl, by linarith⟩
  obtain ⟨p₁, hp₁, h₁⟩ := hproj hw₁
  obtain ⟨p₂, hp₂, h₂⟩ := hproj hw₂
  calc dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂)))
      ≤ dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM p₁))) +
          dist (e (u (equivRealProdCLM p₁))) (e (u (equivRealProdCLM p₂))) +
          dist (e (u (equivRealProdCLM p₂))) (e (u (equivRealProdCLM w₂))) :=
        dist_triangle4 _ _ _ _
    _ ≤ col + m + col := by
        gcongr
        · exact hmid p₁ hp₁ p₂ hp₂
        · rw [dist_comm]; exact h₂
    _ = m + 36 * (π + 1) * (√(η / c) + B * ρ) := by ring

variable [I.Boundaryless]

/-- **The middles of the necks of Floer solutions in a chart have small image, uniformly.** Under
the hypotheses on `ω`, `J`, `K_s`, `K_t` and `(z₀, y₀) ∈ W` of
`IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt`, there is `r > 0` such
that for every `ε > 0` there is `δ > 0` with the following property. Let `u` be a `C³` solution of
the Floer equation for structures `J(z, u)` tamed by `ω` on an open set `U` which contains the
annulus `a / 2 ≤ |w - w₀| ≤ ρ`, `0 < a`, `3a / 2 ≤ ρ < δ`, within `r` of `z₀`, and let `u` map the
annulus into the chart source with chart coordinates within `r` of `y₀`, with integrable energy
density of total less than `δ`. Then any two points of the middle `2a ≤ |w - w₀| ≤ 4ρ / 9` have
chart coordinates within `ε` of each other. -/
private theorem IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_inChartAt
    (hω : ω.IsNondegenerate) (α : M) {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) W)
    (hXs : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) W)
    (hJt : ∀ p ∈ W, (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2)))
    {z₀ : ℝ × ℝ} {y₀ : E} (hp₀ : (z₀, y₀) ∈ W) (hy₀ : y₀ ∈ (extChartAt I α).target) :
    ∃ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a ρ : ℝ⦄,
      0 < a → 3 * a / 2 ≤ ρ → ρ < δ → IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ z ∈ U, (hω.symplecticFormAt (u z)).Tames (J z (u z))) →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}, equivRealProdCLM w ∈ U ∩ closedBall z₀ r) →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}
        ((extChartAt I α).source ∩ extChartAt I α ⁻¹' closedBall y₀ r) →
      IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ} →
      ∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ →
      ∀ w₁ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9},
      ∀ w₂ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9},
        ‖extChartAt I α (u (equivRealProdCLM w₁)) - extChartAt I α (u (equivRealProdCLM w₂))‖ <
          ε := by
  obtain ⟨r, hr, hmid⟩ :=
    hω.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt α hW hJ hXs hXt hJt hp₀ hy₀
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  -- Otherwise there are solutions of energies and outer radii below `1 / (n + 1)` violating it.
  by_contra! h
  choose u U w₀ a ρ ha haρ hρδ hU hu hfl hJt' hAU hAK hint hE w₁ hw₁ w₂ hw₂ hε' using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  set A : ℕ → ℝ → ℝ → Set ℂ := fun n r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ r₂}
  have hρ0 (n : ℕ) : 0 < ρ n := by linarith [ha n, haρ n]
  -- The energies of parts of the annuli tend to `0`.
  have hpart {r₁ r₂ : ℕ → ℝ} (h₁ : ∀ n, a n / 2 ≤ r₁ n) (h₂ : ∀ n, r₂ n ≤ ρ n) :
      Tendsto (fun n ↦ ∫ w in A n (r₁ n) (r₂ n),
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w)) atTop (𝓝 0) := by
    have hnn (n : ℕ) : ∀ w ∈ A n (a n / 2) (ρ n),
        0 ≤ ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) := fun w hw ↦
      floerEnergyDensity_nonneg hω (hJt' n _ (hAU n w hw).1) (hfl n _ (hAU n w hw).1)
    refine squeeze_zero (fun n ↦ setIntegral_nonneg_of_ae_restrict ?_) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact (ae_restrict_iff' (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet).2
        (Eventually.of_forall fun w hw ↦ hnn n w (setOf_le_norm_sub_le_subset (h₁ n) (h₂ n) hw))
    · refine (setIntegral_mono_set (hint n) ((ae_restrict_iff'
        (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet).2
          (Eventually.of_forall (hnn n))) (Eventually.of_forall
            (setOf_le_norm_sub_le_subset (h₁ n) (h₂ n)))).trans (hE n).le
  have hb : Tendsto (fun n ↦ 2 * ρ n / 3) atTop (𝓝 0) := by
    simpa using ((squeeze_zero (fun n ↦ (hρ0 n).le) (fun n ↦ (hρδ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2).div_const 3
  have h32 (n : ℕ) : 3 * (2 * ρ n / 3) / 2 = ρ n := by ring
  have hEa := @hpart (fun n ↦ a n / 2) (fun n ↦ 3 * a n / 2) (fun n ↦ le_rfl) haρ
  have hEb := @hpart (fun n ↦ 2 * ρ n / 3 / 2) (fun n ↦ ρ n) (fun n ↦ by linarith [haρ n])
    fun n ↦ le_rfl
  have hmid' := hmid (l := atTop) (u := u) (U := U) (w₀ := w₀) (a := a)
    (b := fun n ↦ 2 * ρ n / 3) (Eventually.of_forall ha)
    (Eventually.of_forall fun n ↦ by linarith [haρ n]) (Eventually.of_forall hU)
    (Eventually.of_forall hu) (Eventually.of_forall hfl)
    (Eventually.of_forall fun n ↦ by simpa only [h32] using hAU n)
    (Eventually.of_forall fun n ↦ by simpa only [h32] using hAK n)
    (Eventually.of_forall fun n ↦ by simpa only [h32] using hint n)
    hEa (by simpa only [h32] using hEb) hb ε hε
  obtain ⟨n, hn⟩ := hmid'.exists
  exact (hε' n).not_gt (hn _ ⟨(hw₁ n).1, by linarith [(hw₁ n).2]⟩ _
    ⟨(hw₂ n).1, by linarith [(hw₂ n).2]⟩)

omit [FiniteDimensional ℝ E] in
/-- On an annulus `s₁ ≤ |w - w₀| ≤ s₂` in its domain, the Floer energy density of a `C³` solution
for structures tamed by `ω` is integrable, and the energy of every smaller annulus
`r₁ ≤ |w - w₀| ≤ r₂` is nonnegative and at most that of the larger one. -/
private theorem IsNondegenerate.integrableOn_and_setIntegral_le_of_floer (hω : ω.IsNondegenerate)
    {V : Set (ℝ × ℝ)}
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω)
    (hfl : ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) {w₀ : ℂ} {r₁ r₂ s₁ s₂ : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂}, equivRealProdCLM w ∈ Ω)
    (h₁ : s₁ ≤ r₁) (h₂ : r₂ ≤ s₂) :
    IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂} ∧
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        ∫ w in {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) := by
  have hρc : ContinuousOn (ω.floerEnergyDensity Ks Kt u) Ω :=
    ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ (hu.of_le (by norm_num))
      (fun α ↦ (hXs α).continuousOn.mono (prod_mono hΩV subset_rfl))
      (fun α ↦ (hXt α).continuousOn.mono (prod_mono hΩV subset_rfl))
  have hint : IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
      {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂} :=
    (hρc.comp equivRealProdCLM.continuous.continuousOn hAU).integrableOn_compact
      (isCompact_setOf_le_norm_sub_le w₀ s₁ s₂)
  have hsub := setOf_le_norm_sub_le_subset (c := w₀) h₁ h₂
  have hnn (r₁ r₂ : ℝ) (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | s₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ s₂}) :
      0 ≤ᵐ[volume.restrict {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}]
        fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) :=
    (ae_restrict_iff' (isCompact_setOf_le_norm_sub_le _ _ _).isClosed.measurableSet).2
      (Eventually.of_forall fun w hw ↦ floerEnergyDensity_nonneg hω
        (hJt _ (hΩV (hAU w (hsub hw))) _) (hfl _ (hAU w (hsub hw))))
  exact ⟨hint, integral_nonneg_of_ae (hnn r₁ r₂ hsub),
    setIntegral_mono_set hint (hnn s₁ s₂ subset_rfl) (Eventually.of_forall hsub)⟩

variable [CompactSpace M]

/-- **Small energy on an annulus bounds the scaled energy density of Floer solutions in its
middle.** This is `IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus` in the
namespace `TauCeti.SmoothTwoForm` for data `J`, `K_s`, `K_t` without a parameter, `C²` in every
chart on `V ×` the chart target for an open set `V` containing the compact domain window `D`. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < η := by
  -- The constant family over the one-point parameter space `Unit`, on `univ × V`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ V) ×ˢ (extChartAt I α).target) (V ×ˢ (extChartAt I α).target) :=
    fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus he he_inj
    (P := Unit) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (J := fun _ ↦ J) (W := univ ×ˢ V)
    (C := univ) (D := D) (isOpen_univ.prod hV) isCompact_univ hD (prod_mono subset_rfl hDV)
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
    (fun _ _ z hz ↦ hJt z (hDV hz)) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs) (fun _ _ ↦ hBt) hη
  exact ⟨δ, hδ, fun u Ω w₀ a b hΩ hΩD hu hfl ↦ h (mem_univ ()) hΩ hΩD hu hfl⟩

/-- **The circles of an annulus of small energy have small image.** This is
`IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus` in the namespace
`TauCeti.SmoothTwoForm` for data `J`, `K_s`, `K_t` without a parameter, as in
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer`. -/
private theorem IsNondegenerate.exists_pos_forall_dist_lt_circle_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ t, 0 < t → a / 2 ≤ t → t ≤ 3 * b / 2 → ∀ z z' : ℂ, ‖z - w₀‖ = t → ‖z' - w₀‖ = t →
        dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) < ε := by
  -- The constant family over the one-point parameter space `Unit`, on `univ × V`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ V) ×ˢ (extChartAt I α).target) (V ×ˢ (extChartAt I α).target) :=
    fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_dist_lt_circle_of_annulus he he_inj
    (P := Unit) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (J := fun _ ↦ J) (W := univ ×ˢ V)
    (C := univ) (D := D) (isOpen_univ.prod hV) isCompact_univ hD (prod_mono subset_rfl hDV)
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
    (fun _ _ z hz ↦ hJt z (hDV hz)) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs) (fun _ _ ↦ hBt) hε
  exact ⟨δ, hδ, fun u Ω w₀ a b hΩ hΩD hu hfl ↦ h (mem_univ ()) hΩ hΩD hu hfl⟩

omit [CompactSpace M] in
/-- The real coordinates of a point `w` with `|w - w₀| ≤ 3b / 2` are within `3b` plus the distance
from the real coordinates of `w₀ + a / 2`, `0 < a ≤ 3b`, of any point `z₀`. -/
private theorem dist_equivRealProdCLM_le_add {w₀ w : ℂ} {a b : ℝ} (z₀ : ℝ × ℝ) (ha : 0 < a)
    (hab : a ≤ 3 * b) (hw : ‖w - w₀‖ ≤ 3 * b / 2) :
    dist (equivRealProdCLM w) z₀ ≤
      3 * b + dist (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) z₀ := by
  have h := norm_equivRealProdCLM_sub_le w (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ)))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have h' := norm_sub_le_norm_sub_add_norm_sub w w₀ (w₀ + ((a / 2 : ℝ) : ℂ))
  rw [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h'
  rw [← dist_eq_norm] at h
  linarith [dist_triangle (equivRealProdCLM w) (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) z₀]

omit [CompactSpace M] in
/-- The arithmetic closing the small-image estimate: if `0 ≤ ρ ≤ 3b / 2` and
`b < ε / (324 (π + 1) (|B| + 1))`, then a distance at most `ε / 3 + 36 (π + 1) (κ + B ρ)`, with
`κ = √(c κ'² / c)` for `κ' = ε / (216 (π + 1))`, is less than `ε`. -/
private theorem lt_of_le_div_three_add {ε c B b ρ d : ℝ} (hε : 0 < ε) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hρb : ρ ≤ 3 * b / 2) (hb : b < ε / (324 * (π + 1) * (|B| + 1)))
    (hd : d ≤ ε / 3 + 36 * (π + 1) * (√(c * (ε / (216 * (π + 1))) ^ 2 / c) + B * ρ)) :
    d < ε := by
  have hκ : √(c * (ε / (216 * (π + 1))) ^ 2 / c) = ε / (216 * (π + 1)) := by
    rw [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq (by positivity)]
  have hBρ : B * ρ ≤ (|B| + 1) * (3 * b / 2) :=
    (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (by linarith)) hρ).trans
      (mul_le_mul_of_nonneg_left hρb (by positivity))
  have hbB : b * (324 * (π + 1) * (|B| + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hb
  have hπκ : 36 * (π + 1) * (ε / (216 * (π + 1))) = ε / 6 := by
    field_simp
    ring
  rw [hκ] at hd
  nlinarith [Real.pi_pos, abs_nonneg B]

/-- **Annuli of small energy mapped near a point have small image, uniformly.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer`,
for every `q ∈ M` and `z₀ ∈ V` there is `r > 0` such that for every `ε > 0` there is `δ > 0` with
the following property. Let `u` be a `C³` solution of the Floer equation on an open set `Ω ⊆ D`
containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a`, with energy less than `δ` there, `b < δ`,
and the real coordinates of `w₀ + a / 2` within `δ` of `z₀`. If, for some `ρ ≤ 3b / 2`, the annulus
`a / 2 ≤ |w - w₀| ≤ ρ` is mapped into the chart at `q`, with chart coordinates within `r` of
those of `q`, then any two of its points have images within `ε` of each other through `e`. -/
private theorem IsNondegenerate.exists_pos_forall_exists_pos_forall_dist_lt_of_mapsTo
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (q : M) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ V) :
    ∃ r > 0, ∀ ε > 0, ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b ρ : ℝ⦄,
      0 < a → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
      dist (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) z₀ < δ → ρ ≤ 3 * b / 2 →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  obtain ⟨r₁, hr₁, hmid⟩ := hω.exists_pos_forall_exists_pos_forall_norm_sub_lt_inChartAt q
    (hV.prod (isOpen_extChartAt_target q)) (hJ q) (hXs q) (hXt q) (fun x hx ↦ hJt x.1 hx.1 _)
    (z₀ := z₀) (y₀ := extChartAt I q q) ⟨hz₀, mem_extChartAt_target q⟩ (mem_extChartAt_target q)
  obtain ⟨r₃, hr₃, hr₃t⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target q) (extChartAt I q q)
    (mem_extChartAt_target q)
  set r := min r₁ (r₃ / 2)
  refine ⟨r, lt_min hr₁ (half_pos hr₃), fun ε hε ↦ ?_⟩
  -- `e ∘ φ⁻¹` is uniformly continuous on the closed ball of the chart.
  obtain ⟨δg, hδg, hg⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (hecont.comp_continuousOn ((continuousOn_extChartAt_symm q).mono
        ((closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₃))).trans
          hr₃t)))) (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hmid⟩ := hmid δg hδg
  -- The scaled energy density bound `c κ²` makes the collars contribute at most `ε / 6`.
  set κ := ε / (216 * (π + 1))
  obtain ⟨δη, hδη, hη⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer
    he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt (η := c * κ ^ 2) (by positivity)
  refine ⟨min (min (min (2 * δ₂ / 3) δη) (r / 8)) (min √δη (ε / (324 * (π + 1) * (|B| + 1)))),
    by positivity, fun u Ω w₀ a b ρ ha hΩ hΩD hu hfl hAU hE hb hz hρb hS w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simp only [lt_min_iff] at hE hb hz
  have hb0 : 0 < b := by linarith [hw₁.1.trans hw₁.2]
  have hsub : {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ ρ} ⊆
      {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b} :=
    setOf_le_norm_sub_le_subset (by linarith) (by linarith)
  have hJtΩ (z : ℝ × ℝ) (hz : z ∈ Ω) := hJt z (hDV (hΩD hz)) (u z)
  obtain ⟨hint, -, hEρ⟩ := hω.integrableOn_and_setIntegral_le_of_floer hXs hXt hJt hΩ
    (hΩD.trans hDV) hu hfl hAU (r₁ := a / 2) (r₂ := ρ) (by linarith) (by linarith)
  -- The middle `2a ≤ |w - w₀| ≤ 4ρ / 9` has image of diameter at most `ε / 3`.
  have hmid' (v₁ : ℂ) (hv₁ : v₁ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9})
      (v₂ : ℂ) (hv₂ : v₂ ∈ {w : ℂ | 2 * a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 4 * ρ / 9}) :
      dist (e (u (equivRealProdCLM v₁))) (e (u (equivRealProdCLM v₂))) ≤ ε / 3 := by
    have hm := setOf_le_norm_sub_le_subset (c := w₀) (by linarith : a / 2 ≤ 2 * a)
      (by linarith [hv₁.1.trans hv₁.2] : 4 * ρ / 9 ≤ ρ)
    have hd := hmid ha (by linarith [hv₁.1.trans hv₁.2]) (by linarith) hΩ hu hfl hJtΩ
      (fun w hw ↦ ⟨hAU w (hsub hw), (dist_equivRealProdCLM_le_add z₀ ha (by linarith [hw₁.1,
        hw₁.2]) (hw.2.trans hρb)).trans (by linarith [min_le_left r₁ (r₃ / 2)])⟩)
      (fun w hw ↦ ⟨(hS hw).1, closedBall_subset_closedBall (min_le_left _ _) (hS hw).2⟩)
      (hint.mono_set hsub) (hEρ.trans_lt (hE.1.1.1.trans (by linarith))) v₁ hv₁ v₂ hv₂
    have hd' := hg _ (hS (hm hv₁)).2 _ (hS (hm hv₂)).2 (by rwa [dist_eq_norm])
    simpa only [comp_apply, (extChartAt I q).left_inv (hS (hm hv₁)).1,
      (extChartAt I q).left_inv (hS (hm hv₂)).1] using hd'.le
  have hd := hω.dist_le_add_of_dist_le_middle hΩ (hu.of_le (by norm_num)) hfl hJtΩ
    (fun z _ ↦ he (u z)) hc (fun z hz ↦ hJc z (hΩD hz) (u z)) (fun z hz ↦ hBs z (hΩD hz) (u z))
    (fun z hz ↦ hBt z (hΩD hz) (u z)) ha (by positivity : 0 ≤ ε / 3) (fun w hw ↦ hAU w (hsub hw))
    (fun w hw ↦ (hη hΩ hΩD hu hfl hAU hE.1.1.2 (by nlinarith [Real.sq_sqrt hδη.le]) w
      ⟨hw.1, hw.2.trans hρb⟩).le) hmid' hw₁ hw₂
  exact lt_of_le_div_three_add hε hc (by linarith [hw₁.1.trans hw₁.2]) hρb hb.2.2 hd

/-- **A neck of small energy whose inner circle is mapped near a point stays in its chart.** Under
the hypotheses of `IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer`,
for every `q ∈ M` and `z₀ ∈ V` there is `r₀ > 0` such that for every `r ∈ (0, r₀]` there is
`δ > 0` with the following property. Let `u` be a `C³` solution of the Floer equation on an open set
`Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ 3b`, with energy less than `δ`
there and `b < δ`, and let the point `p = w₀ + a / 2` of the inner circle have real coordinates
within `δ` of `z₀` and image within `δ` of `e q` through `e`. Then the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2` is mapped into the chart at `q`, with chart coordinates within `r` of
those of `q`.

The proof is an induction on the outer radius (`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`)
through `e`: the inner circle has small image near `e q`
(`IsNondegenerate.exists_pos_forall_dist_lt_circle_of_annulus`), and every annulus inside the neck
mapped near `q` has small image
(`IsNondegenerate.exists_pos_forall_exists_pos_forall_dist_lt_of_mapsTo`), so it cannot reach the
boundary of a small ball about `e q`, whose points lie in the chart. -/
private theorem IsNondegenerate.exists_pos_forall_exists_pos_mapsTo_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (q : M) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ V) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄
      ⦃a b : ℝ⦄, 0 < a → a ≤ 3 * b → IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
      dist (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) z₀ < δ →
      dist (e (u (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))))) (e q) < δ →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) := by
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  obtain ⟨r₀, hr₀, hsmall⟩ :=
    hω.exists_pos_forall_exists_pos_forall_dist_lt_of_mapsTo
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt q hz₀
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  -- Points within `m` of `q` through `e` lie in the chart, within `r` of `q`.
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (isClosed_singleton (x := q)) ((continuousOn_extChartAt q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) (isOpen_ball (x := extChartAt I q q) (ε := r)))
    (singleton_subset_iff.2 ⟨mem_extChartAt_source q, mem_ball_self hr⟩)
  have hloc (x : M) (hx : dist (e x) (e q) ≤ m / 2) :
      x ∈ (extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r := by
    have h := hsep x q (mem_singleton q) (by linarith)
    exact ⟨h.1, ball_subset_closedBall h.2⟩
  obtain ⟨δs, hδs, hs⟩ := hsmall (m / 2 / 4) (by positivity)
  obtain ⟨δc, hδc, hcirc⟩ :=
    hω.exists_pos_forall_dist_lt_circle_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt (by positivity : 0 < m / 2 / 8)
  refine ⟨min (min δs (min δc √δc)) (m / 2 / 8), by positivity,
    fun u Ω w₀ a b ha hab hΩ hΩD hu hfl hAU hE hb hzp hek ↦ ?_⟩
  simp only [lt_min_iff] at hE hb hzp hek
  set p := w₀ + ((a / 2 : ℝ) : ℂ)
  have hp : ‖p - w₀‖ = a / 2 := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb2 : b ^ 2 < δc := by nlinarith [Real.sq_sqrt hδc.le, hb.1.2.2]
  have hsph (z : ℂ) (hz : ‖z - w₀‖ = a / 2) :
      dist (e (u (equivRealProdCLM z))) (e q) < m / 2 / 4 := by
    have h := hcirc hΩ hΩD hu hfl hAU hE.1.2.1 hb2 _ (by positivity) le_rfl (by linarith) z p hz hp
    linarith [dist_triangle (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM p))) (e q)]
  have h := mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (s := univ) (ψ := e) (y₀ := e q)
    (r := m / 2) isOpen_univ hecont.continuousOn (by positivity)
    (by simpa only [univ_inter] using isClosed_closedBall.preimage hecont)
    (f := fun w ↦ u (equivRealProdCLM w)) (c := w₀) (p := p) (a := a / 2) (b := 3 * b / 2)
    (by positivity) (hu.continuousOn.comp equivRealProdCLM.continuous.continuousOn fun w hw ↦
      hAU w ⟨by linarith [hw.1], by linarith [hw.2]⟩) ⟨trivial, hek.2⟩
    (fun z hz ↦ ⟨trivial, mem_ball.2 (hsph z hz)⟩)
    fun ρ hρ hS z hz ↦ by
      rw [← dist_eq_norm]
      exact (hs ha hΩ hΩD hu hfl hAU hE.1.1 hb.1.1 hzp.1.1 hρ (fun w hw ↦
        ⟨(hloc _ (hS hw).2).1, closedBall_subset_closedBall hrr₀ (hloc _ (hS hw).2).2⟩) z hz p
          ⟨hp.ge, hp.le.trans (hz.1.trans hz.2)⟩).le
  exact fun w hw ↦ hloc _ ((h hw).2.trans (by linarith))

omit [CompactSpace M] in
/-- **The collar estimate for necks near a point.** Let the structures `J(z, x)`, tamed by `ω`, and
the Hamiltonian vector fields of `K_s` and `K_t`, read in every chart, be `C²` on `V ×` the chart
target for an open set `V`. For every `q ∈ M` and `z₀ ∈ V` there are `r > 0`, `δ > 0` and `C` with
the following property. Let `u` be a `C³` solution of the Floer equation on an open set `Ω ⊆ V`
containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, with energy less than `δ` there,
`b < δ`, and the real coordinates of `w₀ + a / 2` within `δ` of `z₀`. If the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2` is mapped into the chart at `q`, with chart coordinates within `r` of
those of `q`, then the energy of the neck `a ≤ |w - w₀| ≤ b` is at most `C (E_a + E_b + b²)` for the
energies `E_a`, `E_b` of its collars, by the collar estimate in the chart
(`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`). -/
private theorem IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_of_mapsTo
    (hω : ω.IsNondegenerate) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (q : M) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ V) :
    ∃ r > 0, ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a →
      a ≤ b → IsOpen Ω → Ω ⊆ V → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b < δ →
      dist (equivRealProdCLM (w₀ + ((a / 2 : ℝ) : ℂ))) z₀ < δ →
      MapsTo (fun w ↦ u (equivRealProdCLM w)) {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}
        ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2) := by
  obtain ⟨r, hr, δ₁, hδ₁, C, hcol⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt q
      (hV.prod (isOpen_extChartAt_target q)) (hJ q) (hXs q) (hXt q) (fun x hx ↦ hJt x.1 hx.1 _)
      (z₀ := z₀) (y₀ := extChartAt I q q) ⟨hz₀, mem_extChartAt_target q⟩
      (mem_extChartAt_target q)
  refine ⟨r, hr, min (min δ₁ √δ₁) (r / 6), by positivity, C,
    fun u Ω w₀ a b ha hab hΩ hΩV hu hfl hAU hE hb hz hS ↦ ?_⟩
  simp only [lt_min_iff] at hE hb hz
  have hEle {r₁ r₂ : ℝ} (h₁ : a / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b) :=
    hω.integrableOn_and_setIntegral_le_of_floer hXs hXt hJt hΩ hΩV hu hfl hAU h₁ h₂
  have hsub : {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2} ⊆
      {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b} :=
    setOf_le_norm_sub_le_subset (by linarith) (by linarith)
  exact (hcol hab hΩ hu hfl (fun w hw ↦ ⟨hAU w (hsub hw),
    (dist_equivRealProdCLM_le_add z₀ ha (by linarith) hw.2).trans (by linarith)⟩) hS
    ((hEle le_rfl le_rfl).1.mono_set hsub)
    ((hEle (by linarith) (by linarith)).2.2.trans_lt hE.1.1)
    ((hEle (by linarith) (by linarith)).2.2.trans_lt hE.1.1)
    (by nlinarith [Real.sq_sqrt hδ₁.le, hb.1.2])).2

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- Along a sequence of `C³` solutions of the Floer equation on open sets `Ωₙ ⊆ D` containing the
annuli `aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`, `0 < aₙ ≤ 3bₙ`, with energies and squared outer radii `bₙ²` less
than `1 / (n + 1)`, the energies and the outer radii tend to `0`. -/
private theorem IsNondegenerate.tendsto_setIntegral_annulus_and_tendsto_of_floer
    (hω : ω.IsNondegenerate) {V D : Set (ℝ × ℝ)} (hDV : D ⊆ V)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ 3 * b n) (hΩ : ∀ n, IsOpen (Ω n))
    (hΩD : ∀ n, Ω n ⊆ D) (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n))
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
  refine ⟨squeeze_zero (fun n ↦ (hω.integrableOn_and_setIntegral_le_of_floer hXs hXt hJt (hΩ n)
    ((hΩD n).trans hDV) (hu n) (hfl n) (hAU n) le_rfl le_rfl).2.1) (fun n ↦ (hE n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  have h := (squeeze_zero (fun n ↦ sq_nonneg (b n)) (fun n ↦ (hb n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun n ↦ ?_
  rw [Real.sqrt_sq (by linarith [ha n, hab n])]

/-- **The neck estimates along a sequence.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus_of_floer`, let `uₙ` be `C³`
solutions of the Floer equation on open sets `Ωₙ ⊆ D` containing the annuli
`aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`, `0 < aₙ ≤ 3bₙ`, whose energies and outer radii `bₙ` tend to `0`. Then
along a subsequence the images of the annuli `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` have diameters through
`e` tending to `0`, and there is a constant `C` such that eventually, if `aₙ ≤ bₙ`, the energy of
the neck `aₙ ≤ |w - w₀ₙ| ≤ bₙ` is at most `C (E_a + E_b + bₙ²)` for the energies `E_a`, `E_b` of its
collars `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3aₙ / 2` and `bₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2`.

The subsequence is chosen so that the points `pₙ = w₀ₙ + aₙ / 2` of the inner circles converge to a
point `z₀ ∈ D` and their images to a point `q`. The annuli then eventually stay in the chart at `q`
(`IsNondegenerate.exists_pos_forall_exists_pos_mapsTo_of_floer`), where they have small image and
the collar estimate in a chart applies. -/
private theorem IsNondegenerate.exists_strictMono_annulus_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ 3 * b n) (hΩ : ∀ n, IsOpen (Ω n))
    (hΩD : ∀ n, Ω n ⊆ D) (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n))
    (hfl : ∀ n, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hAU : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ Ω n)
    (hE : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w₁ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
        ∀ w₂ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
          dist (e (u (σ k) (equivRealProdCLM w₁))) (e (u (σ k) (equivRealProdCLM w₂))) < ε) ∧
      ∃ C, ∀ᶠ k in atTop, a (σ k) ≤ b (σ k) →
        ∫ w in {w : ℂ | a (σ k) ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ b (σ k)},
            ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w) ≤
          C * ((∫ w in {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧
                ‖w - w₀ (σ k)‖ ≤ 3 * a (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) +
            (∫ w in {w : ℂ | b (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) + b (σ k) ^ 2) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  -- **The subsequence**, along which `L' pₙ → z₀ ∈ D` and `e (uₙ (L' pₙ)) → e q`.
  have hp (n : ℕ) : p n ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n} := by
    simp only [mem_ofPred_eq, p, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (half_pos (ha n)).le]
    constructor <;> linarith [ha n, hab n]
  obtain ⟨⟨z₀, _⟩, ⟨hz₀, q, rfl⟩, σ, hσ, hlim⟩ := (hD.prod (isCompact_range
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt))).tendsto_subseq
      (x := fun n ↦ (L' (p n), e (u n (L' (p n))))) fun n ↦
        ⟨hΩD n (hAU n _ (hp n)), mem_range_self _⟩
  have hEσ := hE.comp hσ.tendsto_atTop
  have hbσ := hb.comp hσ.tendsto_atTop
  -- **The chart at `q`**, and a radius `r` for which all three estimates apply.
  obtain ⟨r₁, hr₁, δ₁, hδ₁, C₁, hcol⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_of_mapsTo hV hJ hXs hXt hJt q
      (hDV hz₀)
  obtain ⟨r₂, hr₂, hsmall⟩ :=
    hω.exists_pos_forall_exists_pos_forall_dist_lt_of_mapsTo
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt q (hDV hz₀)
  obtain ⟨r₀, hr₀, hloc⟩ := hω.exists_pos_forall_exists_pos_mapsTo_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt q (hDV hz₀)
  set r := min r₁ (min r₂ r₀)
  obtain ⟨δ, hδ, hmaps⟩ := hloc r (by positivity) ((min_le_right _ _).trans (min_le_right _ _))
  have hnear (ε : ℝ) (hε : 0 < ε) := (((continuous_fst.tendsto _).comp hlim).eventually
    (ball_mem_nhds z₀ hε)).and (((continuous_snd.tendsto _).comp hlim).eventually
      (ball_mem_nhds (e q) hε))
  -- Eventually the annuli are mapped into the chart at `q`, within `r` of `q`.
  have hS : ∀ᶠ k in atTop, MapsTo (fun w ↦ u (σ k) (L' w))
      {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2}
      ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) := by
    filter_upwards [hEσ.eventually (gt_mem_nhds hδ), hbσ.eventually (gt_mem_nhds hδ),
      hnear δ hδ] with k hEk hbk hk
    exact hmaps (ha _) (hab _) (hΩ _) (hΩD _) (hu _) (hfl _) (hAU _) hEk hbk hk.1 hk.2
  refine ⟨σ, hσ, fun ε hε ↦ ?_, C₁, ?_⟩
  · obtain ⟨δs, hδs, hs⟩ := hsmall ε hε
    filter_upwards [hS, hEσ.eventually (gt_mem_nhds hδs), hbσ.eventually (gt_mem_nhds hδs),
      hnear δs hδs] with k hSk hEk hbk hk
    exact hs (ha _) (hΩ _) (hΩD _) (hu _) (hfl _) (hAU _) hEk hbk hk.1 le_rfl fun w hw ↦
      ⟨(hSk hw).1, closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
        (hSk hw).2⟩
  -- **Collar control** in the chart.
  · filter_upwards [hS, hEσ.eventually (gt_mem_nhds hδ₁), hbσ.eventually (gt_mem_nhds hδ₁),
      hnear δ₁ hδ₁] with k hSk hEk hbk hk hkab
    exact hcol (ha _) hkab (hΩ _) ((hΩD _).trans hDV) (hu _) (hfl _) (hAU _) hEk hbk hk.1
      fun w hw ↦ ⟨(hSk hw).1, closedBall_subset_closedBall (min_le_left _ _) (hSk hw).2⟩

/-- **A long annulus of small energy has small image.** Let `ω` be a nondegenerate two-form on a
compact boundaryless manifold `M`, such as a closed symplectic manifold, and let `e : M → F` be an
injective differentiable map into a normed space, such as a Whitney embedding. Let `J(z, x)` be
structures tamed by `ω` and `K = K_s ds + K_t dt` a perturbation, depending on the domain point
`z ∈ ℝ × ℝ`, whose structures and Hamiltonian vector fields read in every chart are `C²` on
`V ×` the chart target for an open set `V` containing a compact domain window `D`, with the
structures uniformly tame with respect to `e` on `D`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and
the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most `B` there. For every `ε > 0` there is
`δ > 0` with the following property. Let `u` be a `C³` solution of the Floer equation
`(du - X_K)^{0,1} = 0` for `J(z, u)` on an open set `Ω ⊆ D` containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a`, read in the complex coordinate `w` of `ℝ × ℝ`. If the energy of
`u` on this annulus is less than `δ` and `b² < δ`, then any two points of the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2` have images within `ε` of each other through `e`. The threshold does
not depend on the modulus `b / a`: a long neck of small energy and small outer radius has small
image, although it is not assumed to lie in one chart. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen Ω →
      Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  -- Otherwise there are solutions of energies and squared outer radii below `1 / (n + 1)` with
  -- two points `ε` apart.
  by_contra! h
  choose u Ω w₀ a b ha hΩ hΩD hu hfl hAU hE hb w₁ hw₁ w₂ hw₂ hdist using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hab (n : ℕ) : a n ≤ 3 * b n := by linarith [(hw₁ n).1.trans (hw₁ n).2]
  obtain ⟨hE0, hb0⟩ := hω.tendsto_setIntegral_annulus_and_tendsto_of_floer hDV hXs hXt hJt ha hab
    hΩ hΩD hu hfl hAU hE hb
  obtain ⟨σ, -, hdiam, -⟩ := hω.exists_strictMono_annulus_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt ha hab hΩ hΩD hu hfl
    hAU hE0 hb0
  obtain ⟨k, hk⟩ := (hdiam ε hε).exists
  exact (hdist (σ k)).not_gt (hk _ (hw₁ _) _ (hw₂ _))

/-- **The energy of a long annulus of small energy is controlled by its collars.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_floer` in the namespace
`TauCeti.SmoothTwoForm`, there are `δ > 0` and `C` with the following property. Let `u` be a `C³`
solution of the Floer equation on an open set `Ω ⊆ D` containing the annulus
`a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, read in the complex coordinate, with energy less than `δ`
there, and let `b² < δ`. Then the energy of the neck `a ≤ |w - w₀| ≤ b` is at most
`C (E_a + E_b + b²)`, where `E_a` and `E_b` are the energies of its collars
`a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2`, whatever the modulus `b / a` of the
neck. -/
theorem IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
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
  -- Otherwise there are solutions of small energy whose necks carry more than `n` times the
  -- energy of their collars plus the squared outer radius.
  by_contra! h
  choose u Ω w₀ a b ha hab hΩ hΩD hu hfl hAU hE hb hlt using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hEle {n : ℕ} {r₁ r₂ : ℝ} (h₁ : a n / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b n) :=
    hω.integrableOn_and_setIntegral_le_of_floer hXs hXt hJt (hΩ n) ((hΩD n).trans hDV) (hu n)
      (hfl n) (hAU n) h₁ h₂
  obtain ⟨hE0, hb0⟩ := hω.tendsto_setIntegral_annulus_and_tendsto_of_floer hDV hXs hXt hJt ha
    (fun n ↦ by linarith [ha n, hab n]) hΩ hΩD hu hfl hAU hE hb
  obtain ⟨σ, hσ, -, C, hC⟩ := hω.exists_strictMono_annulus_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt ha
    (fun n ↦ by linarith [ha n, hab n]) hΩ hΩD hu hfl hAU hE0 hb0
  obtain ⟨k, hk, hkC⟩ := (hC.and (eventually_ge_atTop ⌈C⌉₊)).exists
  have hak := ha (σ k)
  have habk := hab (σ k)
  have hcol := add_nonneg (add_nonneg (hEle (n := σ k) (r₁ := a (σ k) / 2)
    (r₂ := 3 * a (σ k) / 2) (by linarith) (by linarith)).2.1
    (hEle (n := σ k) (r₁ := b (σ k) / 2) (r₂ := 3 * b (σ k) / 2) (by linarith)
      (by linarith)).2.1) (sq_nonneg (b (σ k)))
  have hCσ : C ≤ σ k := (Nat.le_ceil C).trans (by exact_mod_cast hkC.trans (hσ.id_le k))
  exact (hlt (σ k)).not_ge ((hk (hab _)).trans (mul_le_mul_of_nonneg_right hCσ hcol))

/-- **No energy is lost in the necks of Floer solutions in a closed manifold.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_floer` in the namespace
`TauCeti.SmoothTwoForm`, there is `δ > 0` with the following property. Along a filter `l`, let
`u i` be `C³` solutions of the Floer equation on open sets `Ω i ⊆ D` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ b i`, read in the complex coordinate, with energy less
than `δ` there. If the energies of the collars `a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and
`b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` tend to `0` and the outer radii `b i` tend to `0`, then the
energies of the necks `a i ≤ |w - w₀ i| ≤ b i` tend to `0`, whatever their moduli. In the bubbling
analysis of Gromov–Floer compactness this says that no energy remains in the long necks joining a
bubble to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
      {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) → (∀ᶠ i in l, IsOpen (Ω i)) →
      (∀ᶠ i in l, Ω i ⊆ D) → (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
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
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, ?_⟩
  intro ι l u Ω w₀ a b ha hab hΩ hΩD hu hfl hAU hE hEa hEb hb
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C
  rw [add_zero, add_zero, mul_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAU] with i ha hab hΩ hΩD hu hfl hAU
    exact (hω.integrableOn_and_setIntegral_le_of_floer hXs hXt hJt hΩ (hΩD.trans hDV) hu hfl hAU
      (by linarith) (by linarith)).2.1
  · filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAU, hE, hb2.eventually (gt_mem_nhds hδ)]
      with i ha hab hΩ hΩD hu hfl hAU hE hb2
    exact hC ha hab hΩ hΩD hu hfl hAU hE hb2

/-- **The middles of the necks of Floer solutions in a closed manifold shrink to points.** Under
the hypotheses of `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_floer` in the
namespace `TauCeti.SmoothTwoForm`, there is `δ > 0` such that the images of the middles
`2 a i ≤ |w - w₀ i| ≤ 3 b i / 4` of the necks have diameters through `e` tending to `0`: for every
`ε > 0`, eventually any two of their points have images within `ε` of each other. In the bubbling
analysis of Gromov–Floer compactness this is the step showing that the two ends of a neck converge
to the same point, so that a bubble is attached to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
      {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) → (∀ᶠ i in l, IsOpen (Ω i)) →
      (∀ᶠ i in l, Ω i ⊆ D) → (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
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
      ∀ ε > 0, ∀ᶠ i in l, ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
        ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
          dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  obtain ⟨δ, hδ, hneck⟩ := hω.exists_pos_forall_tendsto_setIntegral_annulus_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, ?_⟩
  intro ι l u Ω w₀ a b ha hab hΩ hΩD hu hfl hAU hE hEa hEb hb ε hε
  obtain ⟨δ', hδ', hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_floer
      he he_inj hV hD hDV hJ hXs hXt hJt hc hJc hBs hBt hε
  have hb2 : Tendsto (fun i ↦ (b i / 2) ^ 2) l (𝓝 0) := by simpa using (hb.div_const 2).pow 2
  -- The neck `a i ≤ |w - w₀ i| ≤ b i` is the annulus `4 a i / 4 ≤ |w - w₀ i| ≤ 2 (b i / 2)`.
  filter_upwards [ha, hΩ, hΩD, hu, hfl, hAU,
    (hneck ha hab hΩ hΩD hu hfl hAU hE hEa hEb hb).eventually (gt_mem_nhds hδ'),
    hb2.eventually (gt_mem_nhds hδ')] with i ha hΩ hΩD hu hfl hAU hEi hbi w₁ hw₁ w₂ hw₂
  have h4 : 4 * a i / 4 = a i := by ring
  have h2 : 2 * (b i / 2) = b i := by ring
  refine hsmall (w₀ := w₀ i) (a := 4 * a i) (b := b i / 2) (by positivity) hΩ hΩD hu hfl
    (fun w hw ↦ hAU w ⟨?_, ?_⟩) (by rwa [h4, h2]) hbi w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  · linarith [hw.1]
  · linarith [hw.1, hw.2]

end TauCeti.SmoothTwoForm
