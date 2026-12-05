/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Manifold.ContMDiff.AddSmul
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence of Floer solutions rescaled at a bubbling point

At a point `z₀` where the energy of Floer solutions `uₙ` concentrates, Gromov–Floer compactness
builds the bubble tree by rescaling: for centres `cₙ → z₀` and scales `εₙ → 0⁺` the rescaled maps
`u'ₙ(w) = uₙ(cₙ + εₙ w)` solve the Floer equation for the rescaled perturbation `εₙ K(cₙ + εₙ w)`
and the structures `J(cₙ + εₙ w, ·)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_rescale_iff`),
and they have the same energy as `uₙ` over corresponding sets
(`TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_rescale`). The centres and scales of the bubble
tree are those of a *soft* rescaling
(`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`), at which a fixed
part `a` of the concentrating mass is first captured by a ball; unlike the Hofer rescaling of
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit`, their energy densities are not bounded, and
the rescaled maps may bubble again. This file proves that they converge off finitely many points.

**Compactness of the rescaled maps** (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`). Let
`M` be a closed manifold with a nondegenerate two-form `ω`, and let the Floer data `J`, `K_s`, `K_t`
be `C²` in the charts of `M` near `closedBall z₀ ρ`, with the structures tamed by `ω`. For each
radius `R > 0` there is a threshold `δ > 0` with the following property. Let `uₙ` be smooth Floer
solutions on `B_ρ(z₀)` of energy at most `A`, and let `εₙ → 0⁺` and `cₙ → z₀`. Then along a
subsequence there are a finite set `Z ⊆ B_R(0)` and a map `v`, such that on `B_R(0) \ Z`

* the rescaled maps `u'ₙ` converge to `v` in `C¹`: through an injective map `e : M → F` such as the
  Whitney embedding, and in every chart;
* `v` is holomorphic for the structure `J(z₀, ·)` frozen at the bubbling point, with no
  perturbation, and has finite area;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `r > 0` the energies of `uₙ` over the
  discs `B_{εₙ r}(cₙ + εₙ z)` converge to `m z` plus the area of `v` over the punctured disc
  `B_r(z) \ {z}`;
* the area of `v` and the masses together are at most `A`.

The rescaled data `(c, ε) ↦ (ε K(c + ε w), J(c + ε w, ·))` form a family over the parameter
`(c, ε)`, `C²` in the charts of `M` wherever `c + ε w` lies near `closedBall z₀ ρ`, which at
`(z₀, 0)` is the unperturbed equation of `J(z₀, ·)`. The statement is therefore Gromov–Floer
compactness over a compact window of parameters
(`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`),
upgraded to `C¹` convergence
(`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`) and to the
accounting of the energy at the bubbling points
(`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le` in
`TauCeti.SmoothTwoForm.IsNondegenerate`),
with the energies of the rescaled maps read back as energies of `uₙ`
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale_ball`).

The masses are stated through the energies of `uₙ` over the discs `B_{εₙ r}(cₙ + εₙ z)` so that
they can be compared with the energies a soft rescaling controls. When the centres and scales come
from a soft rescaling with captured energy `a` and asymptotic energy `b` outside `B_{εₙ}(cₙ)`, the
masses are at most `a` at every point of `Z`
(`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le`) and at most `b` at
the points of `Z` outside the closed unit ball `closedBall 0 1`
(`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_one_lt_norm`). Since every bubbling point
carries a bubble of area at most its mass
(`TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration`), a `b` below the least area of a
bubble leaves no bubbling point outside `closedBall 0 1`: there the next level of the bubble tree
forms. As elsewhere for maps of `ℝ × ℝ`, balls are taken for its sup norm, so `B_R(0)` and
`closedBall 0 1` are squares.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point) and
  the proof of Theorem 5.3.1 (the convergence of the softly rescaled curves off finitely many
  points of the closed unit disc).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}

/-! ### The window of rescaled parameters -/

/-- For centres `c` within `ρ / 2` of `z₀` and scales `0 ≤ ε ≤ ρ / (4R)`, the rescaling
`w ↦ c + ε w` maps the closed disc of radius `R` into `closedBall z₀ ρ`. -/
private theorem add_smul_mem_closedBall_of_mem_prod {z₀ c w : ℝ × ℝ} {ε ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (hc : c ∈ closedBall z₀ (ρ / 2)) (hε : ε ∈ Icc 0 (min 1 (ρ / (4 * R))))
    (hw : w ∈ closedBall (0 : ℝ × ℝ) R) : c + ε • w ∈ closedBall z₀ ρ := by
  have hεR : ε * R ≤ ρ / 4 := by
    calc ε * R ≤ ρ / (4 * R) * R := mul_le_mul_of_nonneg_right (hε.2.trans (min_le_right _ _))
          hR.le
      _ = ρ / 4 := by field_simp
  have h₁ := add_smul_mem_closedBall (c := c) hε.1 hw
  rw [mem_closedBall] at hc h₁ ⊢
  linarith [dist_triangle (c + ε • w) c z₀]

/-- For centres `c` within `ρ / 4` of `z₀` and scales `0 < ε ≤ ρ / (4R)`, the rescaling
`w ↦ c + ε w` maps the open disc of radius `R` into `B_ρ(z₀)`. -/
private theorem add_smul_mem_ball_of_mem_ball {z₀ c w : ℝ × ℝ} {ε ρ R : ℝ} (hρ : 0 < ρ)
    (hR : 0 < R) (hc : c ∈ ball z₀ (ρ / 4)) (hε : ε ∈ Ioc 0 (min 1 (ρ / (4 * R))))
    (hw : w ∈ ball (0 : ℝ × ℝ) R) : c + ε • w ∈ ball z₀ ρ := by
  have hεR : ε * R ≤ ρ / 4 := by
    calc ε * R ≤ ρ / (4 * R) * R := mul_le_mul_of_nonneg_right (hε.2.trans (min_le_right _ _))
          hR.le
      _ = ρ / 4 := by field_simp
  have h₁ := add_smul_mem_ball (c := c) hε.1 hw
  rw [mem_ball] at hc h₁ ⊢
  linarith [dist_triangle (c + ε • w) c z₀]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Hamiltonian vector field of the rescaled Hamiltonian `ε K(c + ε w)`, for `|ε| ≤ 1`, has a
pushforward through `e` no larger than the bound `B` for `K` at `c + ε w`. -/
private theorem norm_mvfderiv_hamiltonianVectorField_rescale_le {e : M → F} {K : ℝ × ℝ → M → ℝ}
    {c w : ℝ × ℝ} {ε B : ℝ} (hε : |ε| ≤ 1) (x : M)
    (hB : ‖mvfderiv I e x (ω.hamiltonianVectorField (K (c + ε • w)) x)‖ ≤ B) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField (fun x ↦ ε * K (c + ε • w) x) x)‖ ≤ B := by
  have h : ω.hamiltonianVectorField (fun x ↦ ε * K (c + ε • w) x) x =
      ε • ω.hamiltonianVectorField (K (c + ε • w)) x :=
    ω.hamiltonianVectorField_const_smul (f := K (c + ε • w)) ε x
  rw [h, map_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans hB

section RescaledData

omit [FiniteDimensional ℝ E] in
/-- The map `(((c, ε), w), y) ↦ (c + ε w, y)` through which the rescaled data are read. -/
private theorem contDiffOn_rescale_prod {s : Set ((((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) × E)} :
    ContDiffOn ℝ 2 (fun q : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) × E ↦ (q.1.1.1 + q.1.1.2 • q.1.2, q.2)) s :=
  by fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The map `(((c, ε), w), y) ↦ (c + ε w, y)` sends the points with `c + ε w ∈ U` and `y ∈ T` into
`U ×ˢ T`. -/
private theorem mapsTo_rescale_prod (U : Set (ℝ × ℝ)) (T : Set E) :
    MapsTo (fun q : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) × E ↦ (q.1.1.1 + q.1.1.2 • q.1.2, q.2))
      (((fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) ↦ q.1.1 + q.1.2 • q.2) ⁻¹' U) ×ˢ T) (U ×ˢ T) :=
  fun _ hq ↦ ⟨hq.1, hq.2⟩

omit [I.Boundaryless] in
/-- The structures of the rescaled data `J(c + ε w, ·)`, as a family over `((c, ε), w)`, read in
the chart at `α`, are `C²` wherever `c + ε w` lies in a set on which `J` read in the chart is. -/
private theorem contDiffOn_almostComplexInChartAt_rescale {α : M}
    (hJ : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α
        (uncurry fun (p : (ℝ × ℝ) × ℝ) (w : ℝ × ℝ) ↦ J (p.1 + p.2 • w)))
      (((fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) ↦ q.1.1 + q.1.2 • q.2) ⁻¹' U) ×ˢ
        (extChartAt I α).target) := by
  refine (hJ.comp (contDiffOn_rescale_prod (E := E)) (mapsTo_rescale_prod U _)).congr ?_
  rintro ⟨⟨p, w⟩, y⟩ -
  rw [Floer.almostComplexInChartAt_uncurry]
  exact Floer.almostComplexInChartAt_comp (J := J) (fun w ↦ p.1 + p.2 • w) (w, y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Hamiltonian vector fields of the rescaled perturbation `ε K(c + ε w)`, as a family over
`((c, ε), w)`, read in the chart at `α`, are `C²` wherever `c + ε w` lies in a set on which the
vector field of `K` read in the chart is. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_rescale {α : M} {K : ℝ × ℝ → M → ℝ}
    (hX : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
        (uncurry fun (p : (ℝ × ℝ) × ℝ) (w : ℝ × ℝ) (x : M) ↦ p.2 * K (p.1 + p.2 • w) x))
      (((fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) ↦ q.1.1 + q.1.2 • q.2) ⁻¹' U) ×ˢ
        (extChartAt I α).target) := by
  have hs : ContDiff ℝ 2 fun q : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) × E ↦ q.1.1.2 := by fun_prop
  refine (hs.contDiffOn.smul (hX.comp (contDiffOn_rescale_prod (E := E))
    (mapsTo_rescale_prod U _))).congr ?_
  rintro ⟨⟨p, w⟩, y⟩ -
  rw [ω.hamiltonianVectorFieldInChartAt_uncurry]
  exact ω.hamiltonianVectorFieldInChartAt_rescale α K p.1 p.2 w y

end RescaledData

section Energy

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a rescaled map over a disc.** For `ε > 0`, the Floer energy of the rescaled map
`w ↦ u(c + ε w)` for the rescaled perturbation `ε K(c + ε w)` over the disc `B_r(z)` is the energy
of `u` over the disc `B_{ε r}(c + ε z)`, when the energy density of `u` is nonnegative and
integrable there and that of the rescaled map is a.e. strongly measurable on `B_r(z)`. -/
theorem setIntegral_floerEnergyDensity_rescale_ball {u : ℝ × ℝ → M} {c z : ℝ × ℝ} {ε r : ℝ}
    (hε : 0 < ε)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball (c + ε • z) (ε * r)))
    (h0 : ∀ y ∈ ball (c + ε • z) (ε * r), 0 ≤ ω.floerEnergyDensity Ks Kt u y)
    (hmeas : AEStronglyMeasurable (ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
      (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w))) (volume.restrict (ball z r))) :
    ∫ w in ball z r, ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
        (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w)) w =
      ∫ y in ball (c + ε • z) (ε * r), ω.floerEnergyDensity Ks Kt u y := by
  have hmaps : MapsTo (fun w : ℝ × ℝ ↦ c + ε • w) (ball z r) (ball (c + ε • z) (ε * r)) := by
    rw [← image_add_smul_ball hε]
    exact mapsTo_image _ _
  have h0' : 0 ≤ᵐ[volume.restrict (ball z r)] ω.floerEnergyDensity
      (fun w x ↦ ε * Ks (c + ε • w) x) (fun w x ↦ ε * Kt (c + ε • w) x)
      (fun w ↦ u (c + ε • w)) :=
    (ae_restrict_iff' measurableSet_ball).2 <| Eventually.of_forall fun w hw ↦ by
      rw [floerEnergyDensity_rescale]
      exact mul_nonneg (sq_nonneg ε) (h0 _ (hmaps hw))
  rw [integral_eq_lintegral_of_nonneg_ae h0' hmeas,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall h0)) hint.aestronglyMeasurable,
    lintegral_floerEnergyDensity_rescale ω hε.ne' measurableSet_ball, image_add_smul_ball hε]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The energy of a rescaled Floer solution.** Let `u` solve the Floer equation on a measurable
set `Ω` for structures tamed by `ω`, with integrable energy density of integral at most `A`, and
let `B_{ε R}(c) ⊆ Ω` with `ε > 0`. If the energy density of the rescaled map `w ↦ u(c + ε w)` for
the rescaled perturbation is continuous on `B_R(0)`, it is integrable there, of integral at
most `A`. -/
private theorem integrableOn_and_setIntegral_floerEnergyDensity_rescale_le
    (hω : ω.IsNondegenerate) {u : ℝ × ℝ → M} {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {c : ℝ × ℝ} {ε R A : ℝ} (hε : 0 < ε) (hsub : ball c (ε * R) ⊆ Ω)
    (hJt : ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J y x))
    (hfl : ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) Ω)
    (hA : ∫ y in Ω, ω.floerEnergyDensity Ks Kt u y ≤ A)
    (hcont : ContinuousOn (ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
      (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w))) (ball 0 R)) :
    IntegrableOn (ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
        (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w))) (ball 0 R) ∧
      ∫ w in ball 0 R, ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
        (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w)) w ≤ A := by
  have h0 (y : ℝ × ℝ) (hy : y ∈ Ω) : 0 ≤ ω.floerEnergyDensity Ks Kt u y :=
    floerEnergyDensity_nonneg hω (hJt y hy _) (hfl y hy)
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : ℝ × ℝ) R)] ω.floerEnergyDensity
      (fun w x ↦ ε * Ks (c + ε • w) x) (fun w x ↦ ε * Kt (c + ε • w) x)
      (fun w ↦ u (c + ε • w)) :=
    (ae_restrict_iff' measurableSet_ball).2 <| Eventually.of_forall fun w hw ↦ by
      rw [floerEnergyDensity_rescale]
      exact mul_nonneg (sq_nonneg ε) (h0 _ (hsub (add_smul_mem_ball hε hw)))
  refine integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le
    (hcont.aestronglyMeasurable measurableSet_ball) hnn subset_rfl
    ((setIntegral_nonneg hΩ h0).trans hA) ?_
  rw [lintegral_floerEnergyDensity_rescale ω hε.ne' measurableSet_ball, image_add_smul_ball hε,
    smul_zero, add_zero]
  calc ∫⁻ y in ball c (ε * R), ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u y)
      ≤ ∫⁻ y in Ω, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u y) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ y in Ω, ω.floerEnergyDensity Ks Kt u y) :=
      (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hΩ h0)).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hA

omit [FiniteDimensional ℝ E] in
/-- **One rescaled Floer solution.** Let `u` be a smooth Floer solution on `B_ρ(z₀)` with
integrable energy density of integral at most `A`, for data whose Hamiltonian vector fields read in
the charts are `C²` on `U ⊇ closedBall z₀ ρ` and whose structures are tamed by `ω` there. For a
centre `s` within `ρ / 4` of `z₀` and a scale `0 < ε ≤ min 1 (ρ / (4R))`, the rescaled map
`w ↦ u(s + ε w)` is smooth on `B_R(0)` and solves the rescaled equation there, and its energy
density for the rescaled perturbation is continuous and integrable on `B_R(0)`, of integral at
most `A`. -/
private theorem rescale_floer_solution (hω : ω.IsNondegenerate) {z₀ : ℝ × ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hρU : closedBall z₀ ρ ⊆ U)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℝ × ℝ → M} {s : ℝ × ℝ} {ε A : ℝ} (hs : s ∈ ball z₀ (ρ / 4))
    (hε : ε ∈ Ioc 0 (min 1 (ρ / (4 * R))))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (ball z₀ ρ))
    (hfl : ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (ball z₀ ρ))
    (hA : ∫ y in ball z₀ ρ, ω.floerEnergyDensity Ks Kt u y ≤ A) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u (s + ε • w)) (ball 0 R) ∧
      (∀ w ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (s + ε • w) (u (s + ε • w))) (ω.perturbedMFDeriv (fun w x ↦ ε * Ks (s + ε • w) x)
          (fun w x ↦ ε * Kt (s + ε • w) x) (fun w ↦ u (s + ε • w)) w).toLinearMap) ∧
      ContinuousOn (ω.floerEnergyDensity (fun w x ↦ ε * Ks (s + ε • w) x)
        (fun w x ↦ ε * Kt (s + ε • w) x) (fun w ↦ u (s + ε • w))) (ball 0 R) ∧
      IntegrableOn (ω.floerEnergyDensity (fun w x ↦ ε * Ks (s + ε • w) x)
        (fun w x ↦ ε * Kt (s + ε • w) x) (fun w ↦ u (s + ε • w))) (ball 0 R) ∧
      ∫ w in ball 0 R, ω.floerEnergyDensity (fun w x ↦ ε * Ks (s + ε • w) x)
        (fun w x ↦ ε * Kt (s + ε • w) x) (fun w ↦ u (s + ε • w)) w ≤ A := by
  have hball (w : ℝ × ℝ) (hw : w ∈ ball 0 R) : s + ε • w ∈ ball z₀ ρ :=
    add_smul_mem_ball_of_mem_ball hρ hR hs hε hw
  have hC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u (s + ε • w)) (ball 0 R) :=
    (hu.comp_add_smul s ε).mono hball
  -- The rescaled Hamiltonian vector fields read in the charts are continuous on `B_R(0)`.
  have hX {K : ℝ × ℝ → M → ℝ}
      (hK : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K)
        (U ×ˢ (extChartAt I α).target)) (α : M) :
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (fun w x ↦ ε * K (s + ε • w) x))
        (ball 0 R ×ˢ (extChartAt I α).target) :=
    (continuousOn_const.smul ((hK α).continuousOn.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × E ↦ (s + ε • q.1, q.2)).continuousOn
      fun q (hq : q ∈ ball 0 R ×ˢ (extChartAt I α).target) ↦
        ⟨hρU (ball_subset_closedBall (hball q.1 hq.1)), hq.2⟩)).congr fun q _ ↦
        ω.hamiltonianVectorFieldInChartAt_rescale α K s ε q.1 q.2
  have hcont := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
    (hC.of_le (by norm_cast)) (hX hXs) (hX hXt)
  have hsub : ball s (ε * R) ⊆ ball z₀ ρ := by
    have h := image_add_smul_ball (c := s) hε.1 (0 : ℝ × ℝ) R
    rw [smul_zero, add_zero] at h
    rw [← h]
    exact image_subset_iff.2 fun w hw ↦ hball w hw
  refine ⟨hC, fun w hw ↦ (isComplexLinearMap_perturbedMFDeriv_rescale_iff ω hε.1.ne').2
    (hfl _ (hball w hw)), hcont, integrableOn_and_setIntegral_floerEnergyDensity_rescale_le hω
    measurableSet_ball hε.1 hsub (fun y hy x ↦ hJt y (ball_subset_closedBall hy) x) hfl hint hA
    hcont⟩

end Energy

section Compactness

variable [CompactSpace M]

namespace IsNondegenerate

/-- **Floer solutions rescaled at a point converge off finitely many points.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold, and let the structures `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`,
read in the chart at every point, be `C²` on `U × (extChartAt I α).target` for an open set `U`
containing `closedBall z₀ ρ`, `ρ > 0`, with `J(z, x)` tamed by `ω` for `z ∈ closedBall z₀ ρ`. Let
`e : M → F` be an injective differentiable map, such as the Whitney embedding, with the structures
uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B` there. For every `R > 0` there is a threshold `δ > 0`
with the following property.

Let `uₙ` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `B_ρ(z₀)` with
integrable energy densities of integral at most `A`, and let `εₙ → 0⁺` and `sₙ → z₀`. Then there
are a subsequence `φ`, a finite set `Z ⊆ B_R(0)`, a map `v` and masses `m` such that, for the
rescaled maps `u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* every point of `Z` carries a mass `m z ≥ δ`;
* on `B_R(0) \ Z` the maps `u'ₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise
  in `M`, and with their derivatives in every chart;
* `v` is `C¹` and holomorphic for the structure `J(z₀, ·)` frozen at `z₀`, with no perturbation,
  and its area density is integrable over `B_R(0) \ Z`;
* for `z ∈ Z` and small `r > 0`, the energies of `u_{φ n}` over the discs
  `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` converge to `m z` plus the area of `v` over
  `B_r(z) \ {z}`;
* the area of `v` over `B_R(0) \ Z` and the masses together are at most `A`.

The threshold depends on the data and on `R`, not on the solutions, the centres or the scales. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) (hU : IsOpen U) {z₀ : ℝ × ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hρU : closedBall z₀ ρ ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ closedBall z₀ ρ, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃A : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity Ks Kt (u n) y ≤ A) →
      Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ ball (0 : ℝ × ℝ) R ∧ (∀ z ∈ Z, δ ≤ m z) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (ball 0 R \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
          atTop (ball 0 R \ ↑Z) ∧
        (∀ y ∈ ball 0 R \ ↑Z,
          Tendsto (fun n ↦ u (φ n) (s (φ n) + ε (φ n) • y)) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ ball 0 R \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z₀ (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z) ∧
        (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
          (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • z) (ε (φ n) * r),
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∫ y in ball 0 R \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          ∑ z ∈ Z, m z ≤ A := by
  -- The proof applies three theorems over the same family of rescaled data and the same shifted
  -- sequence: compactness off finitely many points over a parameter window, its upgrade to `C¹`
  -- convergence, and the accounting of the energy at the bubbling points.
  -- The rescaled data `(c, ε) ↦ (ε K(c + ε w), J(c + ε w, ·))` over a compact parameter window.
  set J' : (ℝ × ℝ) × ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
    fun p w ↦ J (p.1 + p.2 • w)
  set Ks' : (ℝ × ℝ) × ℝ → ℝ × ℝ → M → ℝ := fun p w x ↦ p.2 * Ks (p.1 + p.2 • w) x
  set Kt' : (ℝ × ℝ) × ℝ → ℝ × ℝ → M → ℝ := fun p w x ↦ p.2 * Kt (p.1 + p.2 • w) x
  set W : Set (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) := (fun q ↦ q.1.1 + q.1.2 • q.2) ⁻¹' U
  set η := min 1 (ρ / (4 * R))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set C : Set ((ℝ × ℝ) × ℝ) := closedBall z₀ (ρ / 2) ×ˢ Icc 0 η
  have hmem (p : (ℝ × ℝ) × ℝ) (hp : p ∈ C) (w : ℝ × ℝ) (hw : w ∈ closedBall 0 R) :
      p.1 + p.2 • w ∈ closedBall z₀ ρ := add_smul_mem_closedBall_of_mem_prod hρ hR hp.1 hp.2 hw
  have hWo : IsOpen W := hU.preimage (by fun_prop)
  have hCW : C ×ˢ closedBall 0 R ⊆ W := fun q hq ↦ hρU (hmem _ hq.1 _ hq.2)
  have hη1 (p : (ℝ × ℝ) × ℝ) (hp : p ∈ C) : |p.2| ≤ 1 := by
    rw [abs_of_nonneg hp.2.1]
    exact hp.2.2.trans (min_le_left _ _)
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset (J := J')
    (Ks := Ks') (Kt := Kt') he he_inj hWo
    ((isCompact_closedBall _ _).prod isCompact_Icc) (isCompact_closedBall _ _) hCW
    (fun α ↦ contDiffOn_almostComplexInChartAt_rescale (hJ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXs α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXt α))
    (fun p hp z hz x ↦ hJt _ (hmem p hp z hz) x) hc
    (fun p hp z hz x v ↦ hJc _ (hmem p hp z hz) x v)
    (fun p hp z hz x ↦ norm_mvfderiv_hamiltonianVectorField_rescale_le (hη1 p hp) x
      (hBs _ (hmem p hp z hz) x))
    (fun p hp z hz x ↦ norm_mvfderiv_hamiltonianVectorField_rescale_le (hη1 p hp) x
      (hBt _ (hmem p hp z hz) x))
  refine ⟨δ, hδ, fun u ε s A hu hfl hint hA hε hs ↦ ?_⟩
  -- Far along the sequence the parameters `(sₙ, εₙ)` lie in `C`, and the rescaled discs in
  -- `B_ρ(z₀)`; the sequence is shifted by `N` to start there.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hs.eventually (ball_mem_nhds z₀
    (by positivity : 0 < ρ / 4))).and (hε.eventually (Ioc_mem_nhdsGT hη0)))
  set p : ℕ → (ℝ × ℝ) × ℝ := fun k ↦ (s (k + N), ε (k + N))
  set u' : ℕ → ℝ × ℝ → M := fun k w ↦ u (k + N) (s (k + N) + ε (k + N) • w)
  have hk (k : ℕ) := rescale_floer_solution hω hρ hR hρU hXs hXt hJt
    (hN _ (Nat.le_add_left N k)).1 (hN _ (Nat.le_add_left N k)).2 (hu (k + N)) (hfl _) (hint _)
    (hA _)
  have hεk (k : ℕ) : 0 < ε (k + N) := (hN _ (Nat.le_add_left N k)).2.1
  have himg (k : ℕ) {z : ℝ × ℝ} {r : ℝ} (hzr : ball z r ⊆ ball 0 R) :
      ball (s (k + N) + ε (k + N) • z) (ε (k + N) * r) ⊆ ball z₀ ρ := by
    rw [← image_add_smul_ball (hεk k)]
    exact image_subset_iff.2 fun w hw ↦ add_smul_mem_ball_of_mem_ball hρ hR
      (hN _ (Nat.le_add_left N k)).1 (hN _ (Nat.le_add_left N k)).2 (hzr hw)
  have hpC (k : ℕ) : p k ∈ C :=
    ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (hN _ (Nat.le_add_left N k)).1, Ioc_subset_Icc_self (hN _ (Nat.le_add_left N k)).2⟩
  -- Compactness over the parameter window, whose limit parameter is `(z₀, 0)`.
  obtain ⟨φ₁, hφ₁, p₀, hp₀C, hp₀, Z, hZ, -, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h1 (Ω := ball 0 R) (p := p) (u := u') (E₀ := A) isOpen_ball ball_subset_closedBall hpC
      (fun k ↦ (hk k).1.of_le (by norm_cast)) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2)
  have hplim : Tendsto p atTop (𝓝 (z₀, 0)) :=
    (hs.comp (tendsto_add_atTop_nat N)).prodMk_nhds
      ((tendsto_nhds_of_tendsto_nhdsWithin hε).comp (tendsto_add_atTop_nat N))
  obtain rfl : p₀ = (z₀, 0) := tendsto_nhds_unique hp₀ (hplim.comp hφ₁.tendsto_atTop)
  -- The convergence holds in `C¹`, and the limit solves the equation of the limit data.
  have hS : IsOpen (ball (0 : ℝ × ℝ) R \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have he' : ContinuousOn e univ :=
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt).continuousOn
  obtain ⟨hvC1, hdconv, hveq, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := J') (Ks := Ks') (Kt := Kt') hS isCompact_univ hWo
      (fun q hq ↦ hCW ⟨hq.1, ball_subset_closedBall hq.2.1⟩)
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_rescale (hJ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXs α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXt α)) he' he_inj.injOn
      (fun q hq z hz x ↦ hJt _ (hmem q hq z (ball_subset_closedBall hz.1)) x)
      (fun n ↦ hpC (φ₁ n)) hp₀C hp₀ (fun n ↦ (hk (φ₁ n)).1.mono sdiff_subset)
      (fun _ ↦ mapsTo_univ _ _) (fun n z hz ↦ (hk (φ₁ n)).2.1 z hz.1)
      (fun y hy ↦ by
        obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS y hy
        obtain ⟨A', hA'⟩ := hbd (closedBall y (r / 2)) (isCompact_closedBall _ _)
          ((closedBall_subset_ball (half_lt_self hr)).trans hrS)
        exact ⟨closedBall y (r / 2), closedBall_mem_nhds y (half_pos hr), A',
          .of_forall fun n z hz ↦ hA' n z hz⟩)
      hv (mapsTo_univ _ _) hconv hpt
  -- The energy is accounted for at the bubbling points.
  obtain ⟨ψ, m, hψ, hintv, -, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (J := J') (Ks := Ks') (Kt := Kt') (W := W) isCompact_univ
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXs α)).continuousOn)
      (fun α _ ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXt α)).continuousOn)
      he' he_inj.injOn isOpen_ball hZ hp₀
      (fun z _ ↦ hWo.mem_nhds (by
        simpa [W] using hρU (mem_closedBall_self hρ.le)))
      (fun n z hz x ↦ hJt _ (hmem _ (hpC _) z (ball_subset_closedBall hz)) x)
      (fun n ↦ (hk (φ₁ n)).1.mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ (hk (φ₁ n)).2.1) (fun n ↦ (hk (φ₁ n)).2.2.2.1) (fun n ↦ (hk (φ₁ n)).2.2.2.2) hconc
      hvC1 (mapsTo_univ _ _) hconv hdconv
  -- At `(z₀, 0)` the rescaled data are the unperturbed structure `J(z₀, ·)`.
  have hK0 (K : ℝ × ℝ → M → ℝ) :
      (fun (w : ℝ × ℝ) (x : M) ↦ (0 : ℝ) * K (z₀ + (0 : ℝ) • w) x) = fun _ _ ↦ 0 := by
    funext w x
    exact zero_mul _
  simp only [Ks', Kt', hK0] at hveq hintv hm hmE
  refine ⟨fun n ↦ φ₁ (ψ n) + N, Z, v, m, fun a b hab ↦ Nat.add_lt_add_right (hφ₁ (hψ hab)) N,
    hZ, hδm, hvC1, hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp
    hψ.tendsto_atTop, fun α ↦ (hdconv α (mem_univ α)).comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ by simpa [J'] using hveq y hy, hintv, fun z hz ↦ ?_, hmE⟩
  -- The energies of the rescaled maps over `B_r(z)` are those of `uₙ` over the image discs.
  obtain ⟨r₀, hr₀, hr₀R⟩ := Metric.isOpen_iff.1 isOpen_ball z (hZ hz)
  filter_upwards [hm z hz, Ioo_mem_nhdsGT hr₀] with r hr hrr
  refine hr.congr fun n ↦ ?_
  have hsub : ball z r ⊆ ball 0 R := (ball_subset_ball hrr.2.le).trans hr₀R
  exact setIntegral_floerEnergyDensity_rescale_ball (hεk _) ((hint _).mono_set (himg _ hsub))
    (fun y hy ↦ floerEnergyDensity_nonneg hω
      (hJt _ (ball_subset_closedBall (himg _ hsub hy)) _) (hfl _ _ (himg _ hsub hy)))
    (((hk _).2.2.1.mono hsub).aestronglyMeasurable measurableSet_ball)

end IsNondegenerate

end Compactness

end TauCeti.SmoothTwoForm
