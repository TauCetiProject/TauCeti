/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# No energy is lost in the necks of Floer solutions in a closed manifold

In Gromov–Floer compactness a sphere bubble is joined to the rest of the limit through *necks*:
annuli `a ≤ |w - w₀| ≤ b` of the domain, read in the complex coordinate `w` of `ℝ × ℝ`
(`Complex.equivRealProdCLM`), carrying little energy, whose moduli `b / a` may be unbounded. This
file proves the neck estimates for solutions `u` of the Floer equation `(du - X_K)^{0,1} = 0` in a
closed manifold, for a perturbation `K = K_s ds + K_t dt` and structures `J(z, x)` depending on the
domain point, with the Floer energy density `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`. For solutions
whose necks are mapped into one chart they are
`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Chart`; here a long neck is not assumed to
lie in one chart.

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, and let `e : M → F` be an injective differentiable map into a normed space,
such as a Whitney embedding, through which sizes in `M` are measured. Let `J` and the Hamiltonian
vector fields of `K_s`, `K_t`, read in every chart, be `C²` on `U × M` for an open set
`U ⊆ ℝ × ℝ`, with `J` tamed by `ω` there, and let `D ⊆ U` be a compact window on which `J` is
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` are at most `B`. The thresholds below depend only on these data,
not on the solution, the centre or the modulus `b / a` of the annulus. As in the mean-value
inequality for the perturbed equation, the outer radius `b` is assumed small as well.

* **Small image** (`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, in the namespace
  `TauCeti.SmoothTwoForm`). For every `ε > 0` there is `δ > 0` such that if a solution on an open
  set `Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, has energy less than `δ`
  there and `b² < δ`, then the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` has image of diameter less
  than `ε` through `e`.
* **Collar control** (`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_of_sq_lt`).
  There are `δ > 0` and `C` such that under the same hypotheses with `a ≤ b`, the energy of the
  neck `a ≤ |w - w₀| ≤ b` is at most `C` times the sum of the energies of its collars
  `a / 2 ≤ |w - w₀| ≤ 3a / 2`, `b / 2 ≤ |w - w₀| ≤ 3b / 2` and of `b²`.
* **No energy is lost in the necks, and the middles shrink**
  (`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_zero`,
  `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_zero`). Along a filter,
  for annuli of energy below a fixed threshold, if the energies of the collars and the outer radii
  tend to `0`, so do the energies of the necks, and the images of the middles
  `2a ≤ |w - w₀| ≤ 3b / 4` have diameters tending to `0`. In the bubbling analysis these say that
  no energy remains in the necks and that a bubble is attached to the rest of the limit.

The proofs go by contradiction through sequences of solutions whose energies and outer radii tend
to `0` (`IsNondegenerate.exists_strictMono_annulus_of_tendsto_setIntegral`). Along a subsequence a
point of the inner circle `|w - w₀| = a / 2` converges to a point `z₁` of `D` and its image to a
point `q` of `M`. Small energy bounds the scaled energy density `|w - w₀|² ρ` on the annulus and
the diameters of the images of its circles
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed`). An induction on the outer radius
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`) then keeps the annulus in a ball of the
chart at `q`: an annulus mapped into the ball has small image, its middle by the chart estimates
and its two collars, of bounded modulus, by their small scaled energy density
(`IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus`). In that chart the collar
control is the chart estimate. For pseudoholomorphic maps, for which no condition on `b` is
needed, the same argument is `TauCeti.Geometry.Symplectic.Floer.Compactness.Neck`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
* S. Ivashkovich and V. Shevchishin, *Gromov compactness theorem for J-complex curves with
  boundary*, arXiv:math/9903047, Lemma 3.7 (long cylinders of small energy).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}
  [I.Boundaryless] [CompactSpace M] {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The scaled energy density and the circles of an annulus of small energy.** The two
estimates of `TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed`, for data which do not
depend on a parameter: for `η, ε > 0` there is `δ > 0` such that if the annulus
`a / 4 ≤ |w - w₀| ≤ 2b` has energy less than `δ` and `b² < δ`, then `|w - w₀|² ρ < η` on
`a / 2 ≤ |w - w₀| ≤ 3b / 2`, and the circles `|w - w₀| = t` with `a / 2 ≤ t ≤ 3b / 2` have
images of diameter less than `ε` through `e`. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_lt_and_dist_lt (hω : ω.IsNondegenerate)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      (∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < η) ∧
      ∀ t, 0 < t → a / 2 ≤ t → t ≤ 3 * b / 2 → ∀ z z' : ℂ, ‖z - w₀‖ = t → ‖z' - w₀‖ = t →
        dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) < ε := by
  -- The data as a family over the parameter `0 ∈ ℝ`, on which they do not depend.
  have hW : IsOpen (univ ×ˢ U : Set (ℝ × (ℝ × ℝ))) := isOpen_univ.prod hU
  have hCDW : ({0} : Set ℝ) ×ˢ D ⊆ univ ×ˢ U := prod_mono (subset_univ _) hDU
  have hT (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  have hJ' (α : M) := Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hT α)
  have hXs' (α : M) := ω.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hT α)
  have hXt' (α : M) := ω.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hT α)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hω.exists_pos_forall_sq_mul_floerEnergyDensity_lt_annulus he he_inj
    hW isCompact_singleton hD hCDW hJ' hXs' hXt' (fun _ _ z hz x ↦ hJt z (hDU hz) x) hc
    (fun _ _ z hz x v ↦ hJc z hz x v) (fun _ _ z hz x ↦ hBs z hz x)
    (fun _ _ z hz x ↦ hBt z hz x) hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := hω.exists_pos_forall_dist_lt_circle_of_annulus he he_inj
    hW isCompact_singleton hD hCDW hJ' hXs' hXt' (fun _ _ z hz x ↦ hJt z (hDU hz) x) hc
    (fun _ _ z hz x v ↦ hJc z hz x v) (fun _ _ z hz x ↦ hBs z hz x)
    (fun _ _ z hz x ↦ hBt z hz x) hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u Ω w₀ a b hΩ hΩD hu hfl hAΩ hE hb ↦
    ⟨h₁ (p := 0) rfl hΩ hΩD hu hfl hAΩ (hE.trans_le (min_le_left _ _))
      (hb.trans_le (min_le_left _ _)),
    h₂ (p := 0) rfl hΩ hΩD hu hfl hAΩ (hE.trans_le (min_le_right _ _))
      (hb.trans_le (min_le_right _ _))⟩⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- On an annulus of `Ω` the energy density of a solution is integrable and nonnegative. -/
private theorem IsNondegenerate.integrableOn_and_nonneg_annulus (hω : ω.IsNondegenerate)
    {e : M → F} {U D : Set (ℝ × ℝ)} (hDU : D ⊆ U)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) {w₀ : ℂ} {r₁ r₂ : ℝ}
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω) :
    IntegrableOn (fun w ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w))
        {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ∧
      ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        0 ≤ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) := by
  have hΩU : Ω ⊆ U := hΩD.trans hDU
  have hρc := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
    (hu.of_le (by norm_num)) (fun α ↦ (hXs α).continuousOn.mono (prod_mono hΩU subset_rfl))
    (fun α ↦ (hXt α).continuousOn.mono (prod_mono hΩU subset_rfl))
  exact ⟨(hρc.comp equivRealProdCLM.continuous.continuousOn hAΩ).integrableOn_compact
      (isCompact_setOf_le_norm_sub_le w₀ r₁ r₂),
    fun w hw ↦ hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc _ (hΩD (hAΩ w hw)) _)
      (hfl _ (hAΩ w hw))⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- The energy of a solution over an annulus is nonnegative and at most its energy over a
larger annulus in `Ω`. -/
private theorem IsNondegenerate.setIntegral_annulus_nonneg_and_le (hω : ω.IsNondegenerate)
    {e : M → F} {U D : Set (ℝ × ℝ)} (hDU : D ⊆ U)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) {w₀ : ℂ} {R₁ R₂ r₁ r₂ : ℝ}
    (hAΩ : ∀ w ∈ {w : ℂ | R₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ R₂}, equivRealProdCLM w ∈ Ω)
    (h₁ : R₁ ≤ r₁) (h₂ : r₂ ≤ R₂) :
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ∧
      ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        ∫ w in {w : ℂ | R₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ R₂},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) := by
  have hsub := setOf_le_norm_sub_le_subset (c := w₀) h₁ h₂
  obtain ⟨hint, hnn⟩ := hω.integrableOn_and_nonneg_annulus hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ
  have hmeas {r r' : ℝ} : MeasurableSet {w : ℂ | r ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r'} :=
    (isCompact_setOf_le_norm_sub_le w₀ r r').isClosed.measurableSet
  exact ⟨setIntegral_nonneg hmeas fun w hw ↦ hnn w (hsub hw),
    setIntegral_mono_set hint ((ae_restrict_iff' hmeas).2 (Eventually.of_forall hnn))
      (Eventually.of_forall hsub)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **An annulus of bounded modulus and small scaled energy density has small image.** On an
annulus `r₁ ≤ |w - w₀| ≤ r₂` of `Ω` with `r₂ ≤ 9 r₁` and `r₂ ≤ R`, a bound `η` on the scaled
energy density `|w - w₀|² ρ` bounds the distance through `e` between the images of any two points
by `2 (π + 1) (9 √(η / c) + B R)`. -/
private theorem IsNondegenerate.dist_le_of_sq_mul_le_annulus_of_le_nine_mul
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    {D : Set (ℝ × ℝ)} {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω)
    (hfl : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) {w₀ : ℂ} {r₁ r₂ R η : ℝ} (hr₁ : 0 < r₁)
    (hr : r₂ ≤ 9 * r₁) (hR : r₂ ≤ R)
    (hAΩ : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, equivRealProdCLM w ∈ Ω)
    (hη : ∀ w ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂},
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η)
    {z z' : ℂ} (hz : z ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂})
    (hz' : z' ∈ {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}) :
    dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
      2 * (π + 1) * (9 * √(η / c) + B * R) := by
  have h := hω.dist_le_of_sq_mul_floerEnergyDensity_le_annulus hΩ (hu.of_le (by norm_num)) hfl
    (fun _ _ ↦ he _) hc (fun y hy ↦ hJc y (hΩD hy) _) (fun y hy ↦ hBs y (hΩD hy) _)
    (fun y hy ↦ hBt y (hΩD hy) _) hr₁ (fun w hw₁ hw₂ ↦ hAΩ w ⟨hw₁, hw₂⟩)
    (fun w hw₁ hw₂ ↦ hη w ⟨hw₁, hw₂⟩) hz hz'
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBs _ (hΩD (hAΩ z hz)) (u (equivRealProdCLM z)))
  have hs : 0 ≤ √(η / c) := Real.sqrt_nonneg _
  have h₁ : π * r₂ + (r₂ - r₁) ≤ (π + 1) * r₂ := by linarith
  have h₂ : √(η / c) / r₁ * r₂ ≤ 9 * √(η / c) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr₁]
    nlinarith
  calc dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
        2 * (√(η / c) / r₁ + B) * (π * r₂ + (r₂ - r₁)) := h
    _ ≤ 2 * (√(η / c) / r₁ + B) * ((π + 1) * r₂) := by gcongr
    _ = 2 * (π + 1) * (√(η / c) / r₁ * r₂ + B * r₂) := by ring
    _ ≤ 2 * (π + 1) * (9 * √(η / c) + B * R) := by gcongr

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- Along a filter, the energies of solutions over annuli `r₁ i ≤ |w - w₀ i| ≤ r₂ i` inside the
annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i` of `Ω i` tend to `0` when the energies over the latter do. -/
private theorem IsNondegenerate.tendsto_setIntegral_annulus_of_le (hω : ω.IsNondegenerate)
    {e : M → F} {U D : Set (ℝ × ℝ)} (hDU : D ⊆ U)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
    {a b r₁ r₂ : ι → ℝ} (hΩ : ∀ᶠ i in l, IsOpen (Ω i)) (hΩD : ∀ᶠ i in l, Ω i ⊆ D)
    (hu : ∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i))
    (hfl : ∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap)
    (hAΩ : ∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
      equivRealProdCLM w ∈ Ω i)
    (hE : Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
      ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0))
    (h₁ : ∀ᶠ i in l, a i / 4 ≤ r₁ i) (h₂ : ∀ᶠ i in l, r₂ i ≤ 2 * b i) :
    Tendsto (fun i ↦ ∫ w in {w : ℂ | r₁ i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂ i},
      ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hE <;>
  filter_upwards [hΩ, hΩD, hu, hfl, hAΩ, h₁, h₂] with i hΩ hΩD hu hfl hAΩ h₁ h₂
  exacts [(hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ h₁ h₂).1,
    (hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ h₁ h₂).2]

omit [CompactSpace M] in
/-- **The middles of annuli mapped into one chart shrink, through `e`.** Let `q ∈ M` and `z₁ ∈ U`.
There is a radius `r > 0`, with the closed ball of radius `r` about the chart coordinates of `q`
inside the chart target, such that the following holds along every filter. Let `u i` solve the
Floer equation on open sets `Ω i ⊆ D` containing the annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, with
energies there and outer radii `b i` tending to `0`, and let `9 a i ≤ 2 ρ i ≤ 3 b i`. If the
annuli `a i / 2 ≤ |w - w₀ i| ≤ ρ i` lie within `r` of `z₁` and are mapped into the chart at `q`,
within `r` of the coordinates of `q`, then the images through `e` of their middles
`2 a i ≤ |w - w₀ i| ≤ 4 ρ i / 9` have diameters tending to `0`. This is the chart estimate
`IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt` for the annuli with
outer radii `2 ρ i / 3`, read through `e` (`exists_pos_forall_norm_extChartAt_sub_lt_dist_lt`). -/
private theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_middle_of_mapsTo
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (q : M) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ U) :
    ∃ r > 0, closedBall (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
        {a b ρ : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, 9 * a i ≤ 2 * ρ i) →
        (∀ᶠ i in l, ρ i ≤ 3 * b i / 2) → (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
        (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
        (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          equivRealProdCLM w ∈ Ω i) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i},
          equivRealProdCLM w ∈ closedBall z₁ r) →
        (∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
          {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r)) →
        Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
        Tendsto b l (𝓝 0) →
        ∀ ε > 0, ∀ᶠ i in l,
          ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 4 * ρ i / 9},
          ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 4 * ρ i / 9},
            dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  set φ := extChartAt I q
  obtain ⟨r₀, hr₀, hmid⟩ := hω.exists_pos_forall_eventually_norm_sub_lt_annulus_inChartAt q
    (hU.prod (isOpen_extChartAt_target (I := I) q)) (hJ q) (hXs q) (hXt q)
    (fun p hp ↦ hJt p.1 hp.1 _) (z₀ := z₁) (y₀ := φ q) ⟨hz₁, mem_extChartAt_target (I := I) q⟩
    (mem_extChartAt_target q)
  obtain ⟨r₁, hr₁, hr₁t⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := I) q).mem_nhds (mem_extChartAt_target q))
  have hrt : closedBall (φ q) (min r₀ r₁) ⊆ φ.target :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans hr₁t
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, hrt, ?_⟩
  intro ι l u Ω w₀ a b ρ ha h9 hρb hΩ hΩD hu hfl hAΩ hAz hS hE hb ε hε
  -- On the ball, points close in the chart are close through `e`.
  obtain ⟨δg, hδg, hg⟩ := exists_pos_forall_norm_extChartAt_sub_lt_dist_lt
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) q hrt hε
  have hsub : ∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i},
      w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i} := by
    filter_upwards [ha, hρb] with i ha hρb w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2, norm_nonneg (w - w₀ i)]⟩
  have hcol {r₁ r₂ : ι → ℝ} (h₁ : ∀ᶠ i in l, a i / 4 ≤ r₁ i) (h₂ : ∀ᶠ i in l, r₂ i ≤ 2 * b i) :=
    hω.tendsto_setIntegral_annulus_of_le hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ hE h₁ h₂
  -- The chart estimate for the annuli with outer radii `2 ρ i / 3`.
  have h := hmid (l := l) (u := u) (U := Ω) (w₀ := w₀) (a := a) (b := fun i ↦ 2 * ρ i / 3) ha
    (by filter_upwards [ha, h9] with i ha h9; linarith) hΩ hu hfl
    (by
      filter_upwards [hAΩ, hAz, hsub] with i hAΩ hAz hsub w hw
      have hw' : w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i} :=
        ⟨hw.1, by linarith [hw.2]⟩
      exact ⟨hAΩ w (hsub w hw'), closedBall_subset_closedBall (min_le_left _ _) (hAz w hw')⟩)
    (by
      filter_upwards [hS] with i hS w hw
      have hw' := hS ⟨hw.1, (by linarith [hw.2] : ‖w - w₀ i‖ ≤ ρ i)⟩
      exact ⟨hw'.1, closedBall_subset_closedBall (min_le_left _ _) hw'.2⟩)
    (by
      filter_upwards [hΩ, hΩD, hu, hfl, hAΩ, hsub] with i hΩ hΩD hu hfl hAΩ hsub
      refine (hω.integrableOn_and_nonneg_annulus hDU hXs hXt hc hJc hΩ hΩD hu hfl
        fun w hw ↦ hAΩ w (hsub w hw)).1.mono_set fun w hw ↦ ⟨hw.1, ?_⟩
      linarith [hw.2])
    (hcol (by filter_upwards [ha] with i ha; linarith)
      (by filter_upwards [ha, h9, hρb] with i ha h9 hρb; linarith))
    (hcol (by filter_upwards [ha, h9] with i ha h9; linarith)
      (by filter_upwards [ha, h9, hρb] with i ha h9 hρb; linarith))
    (squeeze_zero' (by filter_upwards [ha, h9] with i ha h9; linarith)
      (by filter_upwards [hρb] with i hρb; linarith) hb) δg hδg
  filter_upwards [h, hS, ha] with i h hS ha w₁ hw₁ w₂ hw₂
  have hm {w : ℂ} (hw : w ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 4 * ρ i / 9}) :
      u i (equivRealProdCLM w) ∈ φ.source ∩ φ ⁻¹' closedBall (φ q) (min r₀ r₁) := by
    obtain ⟨hw₁, hw₂⟩ := hw
    exact hS (x := w) ⟨by linarith, by linarith⟩
  exact hg _ (hm hw₁) _ (hm hw₂)
    (h w₁ ⟨hw₁.1, by linarith [hw₁.2]⟩ w₂ ⟨hw₂.1, by linarith [hw₂.2]⟩)

/-- **The collars of annuli of small energy have small image.** Along a filter, let `u i` solve
the Floer equation on open sets `Ω i ⊆ D` containing the annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i`,
`a i > 0`, with energies there and outer radii `b i` tending to `0`, and let `ρ i ≤ 3 b i / 2`.
For every `ε > 0`, eventually every annulus `r₁ ≤ |w - w₀ i| ≤ r₂` with `a i / 2 ≤ r₁`,
`r₂ ≤ ρ i` and `r₂ ≤ 9 r₁` has image of diameter less than `ε` through `e`: on it the scaled energy
density is small (`IsNondegenerate.exists_pos_forall_sq_mul_lt_and_dist_lt`), and so is `r₂`. -/
private theorem IsNondegenerate.eventually_dist_lt_annulus_of_le_nine_mul
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
    {a b ρ : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i) (hρb : ∀ᶠ i in l, ρ i ≤ 3 * b i / 2)
    (hΩ : ∀ᶠ i in l, IsOpen (Ω i)) (hΩD : ∀ᶠ i in l, Ω i ⊆ D)
    (hu : ∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i))
    (hfl : ∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap)
    (hAΩ : ∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
      equivRealProdCLM w ∈ Ω i)
    (hE : Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
      ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0))
    (hb : Tendsto b l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ r₁ r₂, a i / 2 ≤ r₁ → r₂ ≤ ρ i → r₂ ≤ 9 * r₁ →
      ∀ z ∈ {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂},
      ∀ z' ∈ {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂},
        dist (e (u i (equivRealProdCLM z))) (e (u i (equivRealProdCLM z'))) < ε := by
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, 2 * (π + 1) * (9 * √(η / c)) < ε / 2 := by
    have hlim : Tendsto (fun x : ℝ ↦ 2 * (π + 1) * (9 * √(x / c))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
        ((((continuous_id.div_const c).sqrt).const_mul 9).const_mul (2 * (π + 1))).tendsto 0)
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact (hpos.and ((tendsto_order.1 hlim).2 _ (by positivity))).exists
  have hBb : Tendsto (fun i ↦ 2 * (π + 1) * (B * (3 * b i / 2))) l (𝓝 0) := by
    simpa using (((hb.const_mul 3).div_const 2).const_mul B).const_mul (2 * (π + 1))
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hω.exists_pos_forall_sq_mul_lt_and_dist_lt he he_inj hU hD hDU hJ
    hXs hXt hJt hc hJc hBs hBt hη one_pos
  filter_upwards [ha, hρb, hΩ, hΩD, hu, hfl, hAΩ, hE.eventually (gt_mem_nhds hδ₀),
    (by simpa using hb.pow 2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0)).eventually (gt_mem_nhds hδ₀),
    hBb.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))]
    with i ha hρb hΩ hΩD hu hfl hAΩ hEi hbi hBi r₁ r₂ h₁ h₂ h₉ z hz z' hz'
  have hsub : {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂} ⊆
      {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i} := fun w hw ↦
    ⟨by linarith [hw.1], by linarith [hw.2, norm_nonneg (w - w₀ i)]⟩
  calc dist (e (u i (equivRealProdCLM z))) (e (u i (equivRealProdCLM z'))) ≤
        2 * (π + 1) * (9 * √(η / c) + B * (3 * b i / 2)) :=
      hω.dist_le_of_sq_mul_le_annulus_of_le_nine_mul he hc hJc hBs hBt hΩ hΩD hu hfl
        (by linarith) h₉ (h₂.trans hρb) (fun w hw ↦ hAΩ w (hsub hw))
        (fun w hw ↦ ((hsmall hΩ hΩD hu hfl hAΩ hEi hbi).1 w ⟨by linarith [hw.1],
          by linarith [hw.2]⟩).le) hz hz'
    _ = 2 * (π + 1) * (9 * √(η / c)) + 2 * (π + 1) * (B * (3 * b i / 2)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hηε hBi
    _ = ε := by ring

/-- **Annuli of small energy mapped into one chart have small image.** Let `q ∈ M` and `z₁ ∈ U`.
There is a radius `r > 0`, with the closed ball of radius `r` about the chart coordinates of `q`
inside the chart target, such that the following holds for every `r' ≤ r` along every filter. Let
`u i` solve the Floer equation on open sets `Ω i ⊆ D` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `a i > 0`, with energies there and outer radii `b i` tending to
`0`, and let `ρ i ≤ 3 b i / 2`. If the annuli `a i / 2 ≤ |w - w₀ i| ≤ ρ i` lie within `r'` of `z₁`
and are mapped into the chart at `q`, within `r'` of the coordinates of `q`, then their images
through `e` have diameters tending to `0`. Where `9 a i ≤ 2 ρ i`, the middle
`2 a i ≤ |w - w₀ i| ≤ 4 ρ i / 9` is controlled in the chart
(`IsNondegenerate.exists_pos_forall_eventually_dist_lt_middle_of_mapsTo`), and the collars
`a i / 2 ≤ |w - w₀ i| ≤ 2 a i` and `4 ρ i / 9 ≤ |w - w₀ i| ≤ ρ i`, of modulus at most `4`, by their
small scaled energy density; otherwise the whole annulus has modulus at most `9`. -/
private theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_of_mapsTo
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (q : M) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ U) :
    ∃ r₀ > 0, closedBall (extChartAt I q q) r₀ ⊆ (extChartAt I q).target ∧ ∀ r ≤ r₀,
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
        {a b ρ : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, ρ i ≤ 3 * b i / 2) →
        (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
        (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
        (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          equivRealProdCLM w ∈ Ω i) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i},
          equivRealProdCLM w ∈ closedBall z₁ r) →
        (∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
          {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r)) →
        Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
        Tendsto b l (𝓝 0) →
        ∀ ε > 0, ∀ᶠ i in l,
          ∀ w₁ ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i},
          ∀ w₂ ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ i},
            dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  obtain ⟨r, hr, hrt, hmid⟩ := hω.exists_pos_forall_eventually_dist_lt_middle_of_mapsTo he hU hDU
    hJ hXs hXt hJt hc hJc q hz₁
  refine ⟨r, hr, hrt, fun r' hr' ι l u Ω w₀ a b ρ ha hρb hΩ hΩD hu hfl hAΩ hAz hS hE hb ε hε ↦ ?_⟩
  set A : ι → ℝ → ℝ → Set ℂ := fun i r₁ r₂ ↦ {w : ℂ | r₁ ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ r₂}
  set f : ι → ℂ → F := fun i w ↦ e (u i (equivRealProdCLM w))
  have hcol := hω.eventually_dist_lt_annulus_of_le_nine_mul he he_inj hU hD hDU hJ hXs hXt hJt hc
    hJc hBs hBt ha hρb hΩ hΩD hu hfl hAΩ hE hb (by positivity : 0 < ε / 4)
  -- **The middles**, where `9 a i ≤ 2 ρ i`, for the hypotheses with `r' ≤ r`.
  have hm := hmid (l := l ⊓ 𝓟 {i | 9 * a i ≤ 2 * ρ i}) (u := u) (Ω := Ω) (w₀ := w₀) (a := a)
    (b := b) (ρ := ρ) (ha.filter_mono inf_le_left) (eventually_inf_principal.2
      (Eventually.of_forall fun _ h ↦ h)) (hρb.filter_mono inf_le_left)
    (hΩ.filter_mono inf_le_left) (hΩD.filter_mono inf_le_left) (hu.filter_mono inf_le_left)
    (hfl.filter_mono inf_le_left) (hAΩ.filter_mono inf_le_left)
    ((hAz.filter_mono inf_le_left).mono fun i h w hw ↦ closedBall_subset_closedBall hr' (h w hw))
    ((hS.filter_mono inf_le_left).mono fun i h w hw ↦
      ⟨(h hw).1, closedBall_subset_closedBall hr' (h hw).2⟩)
    (hE.mono_left inf_le_left) (hb.mono_left inf_le_left) (ε / 4) (by positivity)
  filter_upwards [eventually_inf_principal.1 hm, hcol, ha] with i hm hcol ha w₁ hw₁ w₂ hw₂
  by_cases h₉ : 9 * a i ≤ 2 * ρ i
  · -- Every point is within `ε / 2` of the point `m` of the circle of radius `2 a i`.
    set m : ℂ := w₀ i + ((2 * a i : ℝ) : ℂ)
    set m' : ℂ := w₀ i + ((4 * ρ i / 9 : ℝ) : ℂ)
    have hmn : ‖m - w₀ i‖ = 2 * a i := by simp [m, abs_of_pos ha]
    have hm'n : ‖m' - w₀ i‖ = 4 * ρ i / 9 := by
      have hρ : 0 ≤ ρ i := by linarith
      simp [m', hρ]
    have hmA : m ∈ A i (2 * a i) (4 * ρ i / 9) := ⟨hmn.ge, by linarith⟩
    have hm'A : m' ∈ A i (2 * a i) (4 * ρ i / 9) := ⟨by linarith, hm'n.le⟩
    have hclose (w : ℂ) (hw : w ∈ A i (a i / 2) (ρ i)) : dist (f i w) (f i m) < ε / 2 := by
      rcases le_or_gt ‖w - w₀ i‖ (2 * a i) with h₁ | h₁
      · exact (hcol _ _ le_rfl (by linarith) (by linarith) w ⟨hw.1, h₁⟩ m
          ⟨by linarith, hmn.le⟩).trans (by linarith)
      rcases le_or_gt ‖w - w₀ i‖ (4 * ρ i / 9) with h₂ | h₂
      · exact (hm h₉ w ⟨h₁.le, h₂⟩ m hmA).trans (by linarith)
      calc dist (f i w) (f i m) ≤ dist (f i w) (f i m') + dist (f i m') (f i m) :=
            dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add (hcol _ _ (by linarith) le_rfl (by linarith) w
            ⟨h₂.le, hw.2⟩ m' ⟨hm'n.ge, by linarith⟩) (hm h₉ m' hm'A m hmA)
        _ = ε / 2 := by ring
    calc dist (f i w₁) (f i w₂) ≤ dist (f i w₁) (f i m) + dist (f i w₂) (f i m) :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hclose w₁ hw₁) (hclose w₂ hw₂)
      _ = ε := by ring
  · -- Otherwise the annulus has modulus at most `9`.
    exact (hcol _ _ le_rfl le_rfl (by linarith) w₁ hw₁ w₂ hw₂).trans (by linarith)

/-- **Annuli of small energy mapped into one chart have small chart diameter, whatever their
outer radius.** Let `q ∈ M` and `z₁ ∈ U`. There is `r₀ > 0`, with the closed ball of radius `r₀`
about the chart coordinates of `q` inside the chart target, such that for every `0 < r ≤ r₀` the
following holds along every filter. Let `u i` solve the Floer equation on open sets `Ω i ⊆ D`
containing the annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `a i > 0`, with energies there and outer
radii `b i` tending to `0`, and let `a i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` lie within `r` of `z₁`.
Then eventually, for every `ρ ≤ 3 b i / 2` such that `a i / 2 ≤ |w - w₀ i| ≤ ρ` is mapped into the
chart at `q` within `r` of the coordinates of `q`, any two points of this annulus have images with
chart coordinates less than `r / 8` apart. Were this to fail frequently, it would fail for a choice
of such radii along the filter restricted to the failing indices, where the annuli have small
image through `e` (`IsNondegenerate.exists_pos_forall_eventually_dist_lt_of_mapsTo`), hence in
the chart (`TauCeti.exists_pos_forall_dist_lt_dist_lt_of_subset`). -/
private theorem IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_of_mapsTo
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (q : M) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ U) :
    ∃ r₀ > 0, closedBall (extChartAt I q q) r₀ ⊆ (extChartAt I q).target ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
        {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, IsOpen (Ω i)) →
        (∀ᶠ i in l, Ω i ⊆ D) → (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
        (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          equivRealProdCLM w ∈ Ω i) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
          equivRealProdCLM w ∈ closedBall z₁ r) →
        Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
        Tendsto b l (𝓝 0) →
        ∀ᶠ i in l, ∀ ρ ≤ 3 * b i / 2, MapsTo (fun w ↦ u i (equivRealProdCLM w))
          {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) →
          ∀ z ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ},
          ∀ z' ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ},
            ‖extChartAt I q (u i (equivRealProdCLM z)) -
              extChartAt I q (u i (equivRealProdCLM z'))‖ < r / 8 := by
  obtain ⟨r₀, hr₀, hr₀t, hB⟩ := hω.exists_pos_forall_eventually_dist_lt_of_mapsTo he he_inj hU hD
    hDU hJ hXs hXt hJt hc hJc hBs hBt q hz₁
  refine ⟨r₀, hr₀, hr₀t, fun r hr hrr ι l u Ω w₀ a b ha hΩ hΩD hu hfl hAΩ hdom hE hb ↦ ?_⟩
  set φ := extChartAt I q
  set A : ι → ℝ → Set ℂ := fun i ρ ↦ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ ρ}
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  -- On the ball of radius `r`, points close through `e` are close in the chart.
  obtain ⟨m, hm, hconv⟩ := exists_pos_forall_dist_lt_dist_lt_of_subset hecont he_inj
    ((isCompact_closedBall _ _).isClosed_extChartAt_source_inter_preimage q
      ((closedBall_subset_closedBall hrr).trans hr₀t))
    (isOpen_extChartAt_source q) (fun x hx ↦ hx.1) (continuousOn_extChartAt q)
    (by positivity : 0 < r / 8)
  by_contra hcon
  set T := {i | ¬ ∀ ρ ≤ 3 * b i / 2, MapsTo (fun w ↦ u i (equivRealProdCLM w)) (A i ρ)
    (φ.source ∩ φ ⁻¹' closedBall (φ q) r) → ∀ z ∈ A i ρ, ∀ z' ∈ A i ρ,
      ‖φ (u i (equivRealProdCLM z)) - φ (u i (equivRealProdCLM z'))‖ < r / 8}
  have hne : (l ⊓ 𝓟 T).NeBot := frequently_iff_neBot.1 (not_eventually.1 hcon)
  have hex (i : ι) (hi : i ∈ T) : ∃ ρ ≤ 3 * b i / 2, MapsTo (fun w ↦ u i (equivRealProdCLM w))
      (A i ρ) (φ.source ∩ φ ⁻¹' closedBall (φ q) r) ∧ ∃ z ∈ A i ρ, ∃ z' ∈ A i ρ,
        r / 8 ≤ ‖φ (u i (equivRealProdCLM z)) - φ (u i (equivRealProdCLM z'))‖ := by
    simpa only [T, mem_ofPred_eq, not_forall, not_lt, exists_prop] using hi
  choose! ρ hρb hρS z hz z' hz' hzr using hex
  have hT : ∀ᶠ i in l ⊓ 𝓟 T, i ∈ T := eventually_inf_principal.2 (Eventually.of_forall fun _ ↦ id)
  -- Along the restricted filter, the annuli of radii `ρ i` have images of diameter less than `m`.
  have h := hB r hrr (l := l ⊓ 𝓟 T) (u := u) (Ω := Ω) (w₀ := w₀) (a := a) (b := b) (ρ := ρ)
    (ha.filter_mono inf_le_left) (hT.mono hρb) (hΩ.filter_mono inf_le_left)
    (hΩD.filter_mono inf_le_left) (hu.filter_mono inf_le_left) (hfl.filter_mono inf_le_left)
    (hAΩ.filter_mono inf_le_left)
    ((hT.and (hdom.filter_mono inf_le_left)).mono fun i hi w hw ↦
      hi.2 w ⟨hw.1, hw.2.trans (hρb i hi.1)⟩)
    (hT.mono hρS) (hE.mono_left inf_le_left) (hb.mono_left inf_le_left) m hm
  obtain ⟨i, hi, hiT⟩ := (h.and hT).exists
  have hd := hconv _ (hρS i hiT (hz i hiT)) _ (hρS i hiT (hz' i hiT))
    (hi _ (hz i hiT) _ (hz' i hiT))
  rw [dist_eq_norm] at hd
  exact (hzr i hiT).not_gt hd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Along a filter, if the points `w₀ i + a i / 2` tend to `z₁`, `a i ≤ 3 b i` and `b i → 0`, then
the annuli `a i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` eventually lie within any `r > 0` of `z₁`. -/
private theorem eventually_forall_mem_closedBall_annulus {ι : Type*} {l : Filter ι}
    {w₀ : ι → ℂ} {a b : ι → ℝ} {z₁ : ℝ × ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hab : ∀ᶠ i in l, a i ≤ 3 * b i) (hb : Tendsto b l (𝓝 0))
    (hz : Tendsto (fun i ↦ equivRealProdCLM (w₀ i + ((a i / 2 : ℝ) : ℂ))) l (𝓝 z₁)) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
      equivRealProdCLM w ∈ closedBall z₁ r := by
  filter_upwards [ha, hab, hz.eventually (ball_mem_nhds z₁ (half_pos hr)),
    (by simpa using hb.const_mul 3 : Tendsto (fun i ↦ 3 * b i) l (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hr))] with i ha hab hzi hbi w hw
  set p := w₀ i + ((a i / 2 : ℝ) : ℂ)
  have hp : ‖p - w₀ i‖ = a i / 2 := by simp [p, abs_of_pos ha]
  -- `‖L' w - L' p‖ ≤ ‖w - p‖ ≤ 3 b i / 2 + a i / 2 ≤ 3 b i`.
  have h₁ : ‖equivRealProdCLM w - equivRealProdCLM p‖ ≤ 3 * b i := by
    refine (norm_equivRealProdCLM_sub_le w _).trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    calc ‖w - p‖ ≤ ‖w - w₀ i‖ + ‖p - w₀ i‖ := by
          simpa only [norm_sub_rev p] using norm_sub_le_norm_sub_add_norm_sub w (w₀ i) p
      _ ≤ 3 * b i := by linarith [hw.2]
  rw [mem_closedBall, dist_eq_norm]
  rw [dist_eq_norm] at hzi
  calc ‖equivRealProdCLM w - z₁‖ ≤ ‖equivRealProdCLM w - equivRealProdCLM p‖ +
        ‖equivRealProdCLM p - z₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r := by linarith

/-- **Long annuli of small energy are mapped into one chart.** Let `q ∈ M` and `z₁ ∈ U`. There is
a radius `r₀ > 0`, with the closed ball of radius `r₀` about the chart coordinates of `q` inside
the chart target, such that the following holds for every `0 < r ≤ r₀` along every filter. Let
`u i` solve the Floer equation on open sets `Ω i ⊆ D` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ 3 b i`, with energies there and outer radii `b i`
tending to `0`. If the points `p i = w₀ i + a i / 2` of the inner circles tend to `z₁` and
`u i (p i) → q`, then eventually the annuli `a i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` are mapped into the
chart at `q`, within `r` of the coordinates of `q`.

The proof is an induction on the outer radius
(`TauCeti.mapsTo_setOf_le_norm_sub_le_of_norm_sub_le`): the inner circles have small image
through `e`, hence lie near `q`, and an annulus
`a i / 2 ≤ |w - w₀ i| ≤ ρ` mapped into the ball of radius `r` has chart diameter less than `r / 8`
(`IsNondegenerate.exists_pos_forall_eventually_norm_sub_lt_of_mapsTo`). -/
private theorem IsNondegenerate.exists_pos_forall_eventually_mapsTo_of_tendsto
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (q : M) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ U) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
        {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ 3 * b i) →
        (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
        (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
        (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          equivRealProdCLM w ∈ Ω i) →
        Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
        Tendsto b l (𝓝 0) →
        Tendsto (fun i ↦ equivRealProdCLM (w₀ i + ((a i / 2 : ℝ) : ℂ))) l (𝓝 z₁) →
        Tendsto (fun i ↦ u i (equivRealProdCLM (w₀ i + ((a i / 2 : ℝ) : ℂ)))) l (𝓝 q) →
        ∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
          {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r) := by
  obtain ⟨r₀, hr₀, hr₀t, hdiam⟩ := hω.exists_pos_forall_eventually_norm_sub_lt_of_mapsTo he he_inj
    hU hD hDU hJ hXs hXt hJt hc hJc hBs hBt q hz₁
  refine ⟨r₀, hr₀, fun r hr hrr ι l u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hE hb hz hq ↦ ?_⟩
  set φ := extChartAt I q
  set p : ι → ℂ := fun i ↦ w₀ i + ((a i / 2 : ℝ) : ℂ)
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have : T2Space M := T2Space.of_injective_continuous he_inj hecont
  have hφ : ContinuousOn φ φ.source := continuousOn_extChartAt q
  have hScl {ρ : ℝ} (hρ : ρ ≤ r) : IsClosed (φ.source ∩ φ ⁻¹' closedBall (φ q) ρ) :=
    (isCompact_closedBall _ _).isClosed_extChartAt_source_inter_preimage q
      ((closedBall_subset_closedBall (hρ.trans hrr)).trans hr₀t)
  -- Points close through `e` to a point of the ball of radius `r / 8` lie in the ball of
  -- radius `r / 4`.
  obtain ⟨m, hm, hsep⟩ := exists_pos_forall_dist_lt_mem_of_subset hecont he_inj
    (hScl (by linarith : r / 8 ≤ r))
    (hφ.isOpen_inter_preimage (isOpen_extChartAt_source q) (isOpen_ball (x := φ q) (ε := r / 4)))
    fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  -- The inner circles have images of diameter less than `m`.
  obtain ⟨δ, hδ, hsmall⟩ := hω.exists_pos_forall_sq_mul_lt_and_dist_lt he he_inj hU hD hDU hJ hXs
    hXt hJt hc hJc hBs hBt one_pos hm
  have hcirc : ∀ᶠ i in l, ∀ z : ℂ, ‖z - w₀ i‖ = a i / 2 →
      dist (e (u i (equivRealProdCLM z))) (e (u i (equivRealProdCLM (p i)))) < m := by
    filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAΩ, hE.eventually (gt_mem_nhds hδ),
      (by simpa using hb.pow 2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0)).eventually (gt_mem_nhds hδ)]
      with i ha hab hΩ hΩD hu hfl hAΩ hEi hbi z hz
    exact (hsmall hΩ hΩD hu hfl hAΩ hEi hbi).2 _ (half_pos ha) le_rfl (by linarith) z (p i) hz
      (by simp [p, abs_of_pos ha])
  filter_upwards [ha, hab, hu, hAΩ, hcirc, hdiam r hr hrr ha hΩ hΩD hu hfl hAΩ
    (eventually_forall_mem_closedBall_annulus ha hab hb hz hr) hE hb, hq.eventually
    ((hφ.isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source q, mem_ball_self (by positivity : 0 < r / 8)⟩)]
    with i ha hab hu hAΩ hcirc hstep hpq
  have hp : ‖p i - w₀ i‖ = a i / 2 := by simp [p, abs_of_pos ha]
  -- The induction on the outer radius, from the inner circle.
  refine (mapsTo_setOf_le_norm_sub_le_of_norm_sub_le (f := fun w ↦ u i (equivRealProdCLM w))
    (c := w₀ i) (p := p i) (b := 3 * b i / 2) (isOpen_extChartAt_source q) hφ hr
    (hScl (by linarith)) (half_pos ha).le ?_ hpq
    (fun z hz ↦ hsep _ _ ⟨hpq.1, ball_subset_closedBall hpq.2⟩ (hcirc z hz))
    fun ρ hρ hS z hz ↦ (hstep ρ hρ hS z hz (p i) ⟨hp.ge, hp.le.trans (hz.1.trans hz.2)⟩).le.trans
      (by linarith)).mono_right fun x hx ↦ ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩
  exact hu.continuousOn.comp equivRealProdCLM.continuous.continuousOn fun w hw ↦
    hAΩ w ⟨by linarith [hw.1], by linarith [hw.2, norm_nonneg (w - w₀ i)]⟩

omit [CompactSpace M] in
/-- **Collar control in one chart, along a filter.** Let `q ∈ M` and `z₁ ∈ U`. There are a radius
`r₀ > 0` and a constant `K` such that the following holds for every `r ≤ r₀` along every filter.
Let `u i` solve the Floer equation on open sets `Ω i ⊆ D` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `a i > 0`, with energies there and outer radii `b i` tending to `0`.
If the annuli `a i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` lie within `r` of `z₁` and are mapped into the
chart at `q`, within `r` of the coordinates of `q`, then eventually, if `a i ≤ b i`, the energy of
the neck `a i ≤ |w - w₀ i| ≤ b i` is at most `K` times the sum of the energies of its collars and
of `b i²`. This is
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt`, whose
thresholds the energies and `b i²` eventually meet. -/
private theorem IsNondegenerate.exists_pos_exists_eventually_setIntegral_annulus_le_of_mapsTo
    (hω : ω.IsNondegenerate) {e : M → F} {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (q : M) {z₁ : ℝ × ℝ} (hz₁ : z₁ ∈ U) :
    ∃ r₀ > 0, ∃ K, ∀ r ≤ r₀,
      ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)} {w₀ : ι → ℂ}
        {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, IsOpen (Ω i)) →
        (∀ᶠ i in l, Ω i ⊆ D) → (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
        (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          equivRealProdCLM w ∈ Ω i) →
        (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
          equivRealProdCLM w ∈ closedBall z₁ r) →
        (∀ᶠ i in l, MapsTo (fun w ↦ u i (equivRealProdCLM w))
          {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2}
          ((extChartAt I q).source ∩ extChartAt I q ⁻¹' closedBall (extChartAt I q q) r)) →
        Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
          ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) l (𝓝 0) →
        Tendsto b l (𝓝 0) →
        ∀ᶠ i in l, a i ≤ b i →
          ∫ w in {w : ℂ | a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ b i},
              ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w) ≤
            K * ((∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
                ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) +
              (∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
                ω.floerEnergyDensity Ks Kt (u i) (equivRealProdCLM w)) + b i ^ 2) := by
  obtain ⟨r₀, hr₀, δ, hδ, K, hcol⟩ :=
    hω.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt q
      (hU.prod (isOpen_extChartAt_target (I := I) q)) (hJ q) (hXs q) (hXt q)
      (fun p hp ↦ hJt p.1 hp.1 _) (z₀ := z₁) (y₀ := extChartAt I q q)
      ⟨hz₁, mem_extChartAt_target q⟩ (mem_extChartAt_target q)
  refine ⟨r₀, hr₀, K, fun r hr ι l u Ω w₀ a b ha hΩ hΩD hu hfl hAΩ hdom hS hE hb ↦ ?_⟩
  filter_upwards [ha, hΩ, hΩD, hu, hfl, hAΩ, hdom, hS, hE.eventually (gt_mem_nhds hδ),
    (by simpa using hb.pow 2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0)).eventually (gt_mem_nhds hδ)]
    with i ha hΩ hΩD hu hfl hAΩ hdom hS hEi hbi hab
  have hsub : ∀ w ∈ {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
      w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i} := fun w hw ↦
    ⟨by linarith [hw.1], by linarith [hw.2, norm_nonneg (w - w₀ i)]⟩
  have hle {r₁ r₂ : ℝ} (h₁ : a i / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b i) :=
    hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ h₁ h₂
  exact (hcol hab hΩ hu hfl
    (fun w hw ↦ ⟨hAΩ w (hsub w hw), closedBall_subset_closedBall hr (hdom w hw)⟩)
    (fun w hw ↦ ⟨(hS hw).1, closedBall_subset_closedBall hr (hS hw).2⟩)
    (hω.integrableOn_and_nonneg_annulus hDU hXs hXt hc hJc hΩ hΩD hu hfl
      fun w hw ↦ hAΩ w (hsub w hw)).1
    ((hle (by linarith) (by linarith)).2.trans_lt hEi)
    ((hle (by linarith) (by linarith)).2.trans_lt hEi) hbi).2

/-- **The neck estimates along a sequence.** Let `uₙ` solve the Floer equation on open sets
`Ωₙ ⊆ D` containing the annuli `aₙ / 4 ≤ |w - w₀ₙ| ≤ 2bₙ`, `0 < aₙ ≤ 3bₙ`, with energies there and
outer radii `bₙ` tending to `0`. Then along a subsequence the images through `e` of the annuli
`aₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` have diameters tending to `0`, and there is a constant `K` such that
eventually, if `aₙ ≤ bₙ`, the energy of the neck `aₙ ≤ |w - w₀ₙ| ≤ bₙ` is at most `K` times the sum
of the energies of its collars `aₙ / 2 ≤ |w - w₀ₙ| ≤ 3aₙ / 2`, `bₙ / 2 ≤ |w - w₀ₙ| ≤ 3bₙ / 2` and
of `bₙ²`. The subsequence is chosen so that the points `pₙ = w₀ₙ + aₙ / 2` converge to a point `z₁`
of `D` and their images to a point `q` of `M`; eventually the annuli are mapped into the chart at
`q` (`IsNondegenerate.exists_pos_forall_eventually_mapsTo_of_tendsto`), where the chart estimates
apply. -/
private theorem IsNondegenerate.exists_strictMono_annulus_of_tendsto_setIntegral
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    {u : ℕ → ℝ × ℝ → M} {Ω : ℕ → Set (ℝ × ℝ)} {w₀ : ℕ → ℂ} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hab : ∀ n, a n ≤ 3 * b n) (hΩ : ∀ n, IsOpen (Ω n)) (hΩD : ∀ n, Ω n ⊆ D)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n))
    (hfl : ∀ n, ∀ z ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedMFDeriv Ks Kt (u n) z).toLinearMap)
    (hAΩ : ∀ n, ∀ w ∈ {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      equivRealProdCLM w ∈ Ω n)
    (hE : Tendsto (fun n ↦ ∫ w in {w : ℂ | a n / 4 ≤ ‖w - w₀ n‖ ∧ ‖w - w₀ n‖ ≤ 2 * b n},
      ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        ∀ w₁ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
        ∀ w₂ ∈ {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
          dist (e (u (σ k) (equivRealProdCLM w₁))) (e (u (σ k) (equivRealProdCLM w₂))) < ε) ∧
      ∃ K, ∀ᶠ k in atTop, a (σ k) ≤ b (σ k) →
        ∫ w in {w : ℂ | a (σ k) ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ b (σ k)},
            ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w) ≤
          K * ((∫ w in {w : ℂ | a (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧
                ‖w - w₀ (σ k)‖ ≤ 3 * a (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) +
            (∫ w in {w : ℂ | b (σ k) / 2 ≤ ‖w - w₀ (σ k)‖ ∧ ‖w - w₀ (σ k)‖ ≤ 3 * b (σ k) / 2},
              ω.floerEnergyDensity Ks Kt (u (σ k)) (equivRealProdCLM w)) + b (σ k) ^ 2) := by
  set p : ℕ → ℂ := fun n ↦ w₀ n + ((a n / 2 : ℝ) : ℂ)
  -- **The subsequence**, along which `pₙ → z₁ ∈ D` and `uₙ(pₙ) → q`; `M` is first countable,
  -- being embedded in `F` by `e`.
  have : FirstCountableTopology M := ((continuous_iff_continuousAt.2 fun x ↦
    (he x).continuousAt).isClosedEmbedding he_inj).isInducing.firstCountableTopology
  obtain ⟨⟨q, z₁⟩, ⟨-, hz₁⟩, σ, hσ, hlim⟩ := (isCompact_univ.prod hD).tendsto_subseq
    (x := fun n ↦ (u n (equivRealProdCLM (p n)), equivRealProdCLM (p n))) fun n ↦
      ⟨mem_univ _, hΩD n (hAΩ n (p n) (by
        have hp : ‖p n - w₀ n‖ = a n / 2 := by simp [p, abs_of_pos (ha n)]
        exact ⟨by linarith [ha n], by linarith [ha n, hab n]⟩))⟩
  -- **The radii.** One radius `r` for the chart at `q`, small for every estimate in the chart.
  obtain ⟨r₁, hr₁, hloc⟩ := hω.exists_pos_forall_eventually_mapsTo_of_tendsto he he_inj hU hD hDU
    hJ hXs hXt hJt hc hJc hBs hBt q (hDU hz₁)
  obtain ⟨r₂, hr₂, -, hdiam⟩ := hω.exists_pos_forall_eventually_dist_lt_of_mapsTo he he_inj hU hD
    hDU hJ hXs hXt hJt hc hJc hBs hBt q (hDU hz₁)
  obtain ⟨r₃, hr₃, K, hcol⟩ := hω.exists_pos_exists_eventually_setIntegral_annulus_le_of_mapsTo hU
    hDU hJ hXs hXt hJt hc hJc q (hDU hz₁)
  set r := min (min r₁ r₂) r₃
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  have hE' := hE.comp hσ.tendsto_atTop
  have hb' := hb.comp hσ.tendsto_atTop
  have hz := (continuous_snd.tendsto _).comp hlim
  have hmaps := hloc r hr ((min_le_left _ _).trans (min_le_left _ _)) (l := atTop)
    (u := fun k ↦ u (σ k)) (Ω := fun k ↦ Ω (σ k)) (w₀ := fun k ↦ w₀ (σ k))
    (a := fun k ↦ a (σ k)) (b := fun k ↦ b (σ k)) (.of_forall fun k ↦ ha _)
    (.of_forall fun k ↦ hab _) (.of_forall fun k ↦ hΩ _) (.of_forall fun k ↦ hΩD _)
    (.of_forall fun k ↦ hu _) (.of_forall fun k ↦ hfl _) (.of_forall fun k ↦ hAΩ _) hE' hb' hz
    ((continuous_fst.tendsto _).comp hlim)
  have hdom := eventually_forall_mem_closedBall_annulus (.of_forall fun k ↦ ha (σ k))
    (.of_forall fun k ↦ hab (σ k)) hb' hz hr
  refine ⟨σ, hσ, fun ε hε ↦ hdiam r ((min_le_left _ _).trans (min_le_right _ _)) (l := atTop)
    (u := fun k ↦ u (σ k)) (Ω := fun k ↦ Ω (σ k)) (w₀ := fun k ↦ w₀ (σ k))
    (a := fun k ↦ a (σ k)) (b := fun k ↦ b (σ k)) (ρ := fun k ↦ 3 * b (σ k) / 2)
    (.of_forall fun k ↦ ha _) (.of_forall fun k ↦ le_rfl) (.of_forall fun k ↦ hΩ _)
    (.of_forall fun k ↦ hΩD _) (.of_forall fun k ↦ hu _) (.of_forall fun k ↦ hfl _)
    (.of_forall fun k ↦ hAΩ _) hdom hmaps hE' hb' ε hε, K, ?_⟩
  exact hcol r (min_le_right _ _) (.of_forall fun k ↦ ha _) (.of_forall fun k ↦ hΩ _)
    (.of_forall fun k ↦ hΩD _) (.of_forall fun k ↦ hu _) (.of_forall fun k ↦ hfl _)
    (.of_forall fun k ↦ hAΩ _) hdom hmaps hE' hb'

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] in
/-- If `0 ≤ bₙ` and `bₙ² < 1 / (n + 1)`, then `bₙ → 0`. -/
private theorem tendsto_of_sq_lt_one_div {b : ℕ → ℝ} (hb₀ : ∀ n, 0 ≤ b n)
    (hb : ∀ n, b n ^ 2 < 1 / ((n : ℝ) + 1)) : Tendsto b atTop (𝓝 0) := by
  have h2 : Tendsto (fun n ↦ b n ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [Real.sqrt_sq (hb₀ _)] using h2.sqrt

/-- **A long annulus of small energy has small image.** Let `ω` be a nondegenerate two-form on a
compact boundaryless manifold `M`, such as a closed symplectic manifold, and let `e : M → F` be an
injective differentiable map into a normed space, such as a Whitney embedding. Let the structures
`J(z, x)` and the Hamiltonian vector fields of `K_s`, `K_t`, read in every chart, be `C²` on
`U × M` for an open set `U ⊆ ℝ × ℝ`, with `J(z, x)` tamed by `ω` there, and let `D ⊆ U` be compact,
with `J` uniformly tame with respect to `e` on `D`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the
pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most `B`. For every `ε > 0` there is `δ > 0` with
the following property. Let `u` be a `C³` solution of the Floer equation `(du - X_K)^{0,1} = 0` for
`J(z, u)` on an open set `Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `a > 0`, read in
the complex coordinate `w` of `ℝ × ℝ`. If the energy of `u` on this annulus is less than `δ` and
`b² < δ`, then any two points of the annulus `a / 2 ≤ |w - w₀| ≤ 3b / 2` have images within `ε` of
each other through `e`. The threshold does not depend on the modulus `b / a`: a long neck of small
energy has small image, although it need not a priori lie in one chart. -/
theorem IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → IsOpen Ω →
      Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∀ w₁ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ∀ w₂ ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
        dist (e (u (equivRealProdCLM w₁))) (e (u (equivRealProdCLM w₂))) < ε := by
  -- Otherwise there are solutions with energies and `b²` below `1 / (n + 1)` and two points of
  -- their annuli `ε` apart through `e`.
  by_contra! h
  choose u Ω w₀ a b ha hΩ hΩD hu hfl hAΩ hE hb w₁ hw₁ w₂ hw₂ hdist using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hab (n : ℕ) : a n ≤ 3 * b n := by linarith [(hw₁ n).1, (hw₁ n).2]
  obtain ⟨σ, -, hdiam, -⟩ := hω.exists_strictMono_annulus_of_tendsto_setIntegral he he_inj hU hD
    hDU hJ hXs hXt hJt hc hJc hBs hBt ha hab hΩ hΩD hu hfl hAΩ
    (squeeze_zero (fun n ↦ (hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc (hΩ n) (hΩD n)
      (hu n) (hfl n) (hAΩ n) le_rfl le_rfl).1) (fun n ↦ (hE n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    (tendsto_of_sq_lt_one_div (fun n ↦ by linarith [ha n, hab n]) hb)
  obtain ⟨k, hk⟩ := (hdiam ε hε).exists
  exact (hdist (σ k)).not_gt (hk _ (hw₁ _) _ (hw₂ _))

/-- **The energy of a long annulus of small energy is controlled by its collars.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, there are `δ > 0` and
`C` with the following property. Let `u` be a `C³` solution of the Floer equation on an open set
`Ω ⊆ D` containing the annulus `a / 4 ≤ |w - w₀| ≤ 2b`, `0 < a ≤ b`, with energy less than `δ`
there, and let `b² < δ`. Then the energy of the neck `a ≤ |w - w₀| ≤ b` is at most `C` times the
sum of the energies of its collars `a / 2 ≤ |w - w₀| ≤ 3a / 2` and `b / 2 ≤ |w - w₀| ≤ 3b / 2` and
of `b²`, whatever the modulus `b / a` of the neck. -/
theorem IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_of_sq_lt
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2) := by
  -- Otherwise there are solutions with energies and `b²` below `1 / (n + 1)` whose necks carry
  -- more than `n` times the energy of their collars plus `b²`.
  by_contra! h
  choose u Ω w₀ a b ha hab hΩ hΩD hu hfl hAΩ hE hb hlt using
    fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hle (n : ℕ) {r₁ r₂ : ℝ} (h₁ : a n / 4 ≤ r₁) (h₂ : r₂ ≤ 2 * b n) :=
    hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc (hΩ n) (hΩD n) (hu n) (hfl n) (hAΩ n)
      h₁ h₂
  obtain ⟨σ, hσ, -, K, hK⟩ := hω.exists_strictMono_annulus_of_tendsto_setIntegral he he_inj hU hD
    hDU hJ hXs hXt hJt hc hJc hBs hBt ha
    (fun n ↦ by linarith [ha n, hab n]) hΩ hΩD hu hfl hAΩ
    (squeeze_zero (fun n ↦ (hle n le_rfl le_rfl).1) (fun n ↦ (hE n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    (tendsto_of_sq_lt_one_div (fun n ↦ by linarith [ha n, hab n]) hb)
  obtain ⟨k, hk, hkK⟩ := (hK.and (eventually_ge_atTop ⌈K⌉₊)).exists
  have hak := ha (σ k)
  have habk := hab (σ k)
  have hcol := add_nonneg (add_nonneg (hle (σ k) (r₁ := a (σ k) / 2) (r₂ := 3 * a (σ k) / 2)
    (by linarith) (by linarith)).1 (hle (σ k) (r₁ := b (σ k) / 2) (r₂ := 3 * b (σ k) / 2)
    (by linarith) (by linarith)).1) (sq_nonneg (b (σ k)))
  have hKσ : K ≤ σ k := (Nat.le_ceil K).trans (by exact_mod_cast hkK.trans (hσ.id_le k))
  exact (hlt (σ k)).not_ge ((hk habk).trans (mul_le_mul_of_nonneg_right hKσ hcol))

/-- **No energy is lost in the necks.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`, there is `δ > 0` with the following
property. Let `u i` be `C³` solutions of the Floer equation on open sets `Ω i ⊆ D` containing the
annuli `a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ b i`, for `i` eventually along a filter `l`, with
energy less than `δ` there. If the energies of the collars `a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and
`b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` and the outer radii `b i` tend to `0`, then so do the energies
of the necks `a i ≤ |w - w₀ i| ≤ b i`, whatever their moduli
(`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_of_sq_lt`). In the bubbling
analysis of Gromov–Floer compactness this says that no energy remains in the necks joining a
sphere bubble to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_zero
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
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
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_of_sq_lt he he_inj hU
    hD hDU hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun {ι l u Ω w₀ a b} ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb ↦ ?_⟩
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C
  rw [add_zero, add_zero, mul_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAΩ] with i ha hab hΩ hΩD hu hfl hAΩ
    exact (hω.setIntegral_annulus_nonneg_and_le hDU hXs hXt hc hJc hΩ hΩD hu hfl hAΩ
      (by linarith) (by linarith)).1
  · filter_upwards [ha, hab, hΩ, hΩD, hu, hfl, hAΩ, hE, hb2.eventually (gt_mem_nhds hδ)]
      with i ha hab hΩ hΩD hu hfl hAΩ hE hb2
    exact hC ha hab hΩ hΩD hu hfl hAΩ hE hb2

/-- **The middles of the necks shrink to points.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_zero`, there is `δ > 0`
such that the images through `e` of the middles `2 a i ≤ |w - w₀ i| ≤ 3 b i / 4` of the necks have
diameters tending to `0`: for every `ε > 0`, eventually any two of their points have images within
`ε` of each other. The energies of the necks tend to `0`, and a neck of small energy has a middle
of small image (`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt`). In the bubbling
analysis of Gromov–Floer compactness this is the step showing that the two ends of a neck converge
to the same point, so that a bubble is attached to the rest of the limit. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_zero
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → M} {Ω : ι → Set (ℝ × ℝ)}
      {w₀ : ι → ℂ} {a b : ι → ℝ}, (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ z ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u i z)) (ω.perturbedMFDeriv Ks Kt (u i) z).toLinearMap) →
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
  obtain ⟨δ, hδ, hneck⟩ := hω.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_zero he
    he_inj hU hD hDU hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun {ι l u Ω w₀ a b} ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt he he_inj hU hD hDU hJ
    hXs hXt hJt hc hJc hBs hBt hε
  -- The neck `a i ≤ |w - w₀ i| ≤ b i` is the annulus `4 a i / 4 ≤ |w - w₀ i| ≤ 2 (b i / 2)`.
  filter_upwards [ha, hΩ, hΩD, hu, hfl, hAΩ,
    (hneck ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb).eventually (gt_mem_nhds hδ'),
    (by simpa using (hb.div_const 2).pow 2 : Tendsto (fun i ↦ (b i / 2) ^ 2) l (𝓝 0)).eventually
      (gt_mem_nhds hδ')] with i ha hΩ hΩD hu hfl hAΩ hEi hbi w₁ hw₁ w₂ hw₂
  have h4 : 4 * a i / 4 = a i := by ring
  have h2 : 2 * (b i / 2) = b i := by ring
  refine hsmall (w₀ := w₀ i) (a := 4 * a i) (b := b i / 2) (by positivity) hΩ hΩD hu hfl
    (fun w hw ↦ hAΩ w ⟨?_, ?_⟩) (by rwa [h4, h2]) hbi w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  · linarith [hw.1]
  · linarith [hw.1, hw.2]

end TauCeti.SmoothTwoForm
