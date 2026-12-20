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
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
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
the rescaled maps may bubble again. This file proves that they converge off finitely many points,
also when the solutions belong to a family: `uₙ` solves the Floer equation for data `K_p`, `J_p`
depending on a parameter `p`, at parameters `pₙ → p₀`, as along the one-parameter families of Floer
data (continuation, exchange, associativity, capping) whose moduli spaces compactness treats over a
parameter window.

**Compactness of the rescaled maps** (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`).
Let `M` be a closed manifold with a nondegenerate two-form `ω`, and let the Floer data `J_p`,
`K_{s,p}`, `K_{t,p}` be jointly `C²` in the parameter and in the charts of `M` near
`C × closedBall z₀ ρ`, for a neighbourhood `C` of `p₀`, with the structures tamed by `ω`. For each
radius `R > 0` there is a threshold `δ > 0` with the following property. Let `uₙ` be smooth Floer
solutions on `B_ρ(z₀)` for the data at parameters `pₙ → p₀`, of energy at most `A`, and let
`εₙ → 0⁺` and `cₙ → z₀`. Then along a subsequence there are a finite set `Z ⊆ B_R(0)` and a map
`v`, such that on `B_R(0) \ Z`

* the rescaled maps `u'ₙ` converge to `v` in `C¹`: through an injective map `e : M → F` such as the
  Whitney embedding, and in every chart;
* `v` is holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and the
  bubbling point, with no perturbation, and has finite area;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `r > 0` the energies of `uₙ` over the
  discs `B_{εₙ r}(cₙ + εₙ z)` converge to `m z` plus the area of `v` over the punctured disc
  `B_r(z) \ {z}`;
* the area of `v` and the masses together are at most `A`.

The rescaled data `((p, c), ε) ↦ (ε K_p(c + ε w), J_p(c + ε w, ·))` form a family over the
parameter `((p, c), ε)`, `C²` in the charts of `M` wherever `(p, c + ε w)` lies near
`C × closedBall z₀ ρ` (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_rescale`,
`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_rescale`), which at
`((p₀, z₀), 0)` is the unperturbed equation of `J_{p₀}(z₀, ·)`. The statement is therefore
Gromov–Floer compactness over a compact window of parameters
(`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`),
upgraded to `C¹` convergence
(`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`) and to the
accounting of the energy at the bubbling points
(`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le` in
`TauCeti.SmoothTwoForm.IsNondegenerate`),
with the energies of the rescaled maps read back as energies of `uₙ`
(`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale_ball`). For data that do not depend
on a parameter the statement is
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset`, the
case of the one-point parameter space `Unit`.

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
  {ω : SmoothTwoForm I M}

/-! ### The window of rescaled parameters -/

/-- A scale `ε ≤ min 1 (ρ / (4R))` of the window shrinks the radius `R > 0` to at most `ρ / 4`. -/
private theorem mul_le_div_four_of_le_min {ε ρ R : ℝ} (hR : 0 < R)
    (hε : ε ≤ min 1 (ρ / (4 * R))) : ε * R ≤ ρ / 4 := by
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)).1 (hε.trans (min_le_right _ _))
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The Hamiltonian vector field of the rescaled Hamiltonian `ε K(c + ε w)`, for `|ε| ≤ 1`, has a
pushforward through `e` no larger than the bound `B` for `K` at `c + ε w`. -/
private theorem norm_mvfderiv_hamiltonianVectorField_rescale_le {e : M → F} {K : ℝ × ℝ → M → ℝ}
    {c w : ℝ × ℝ} {ε B : ℝ} (hε : |ε| ≤ 1) (x : M)
    (hB : ‖mvfderiv I e x (ω.hamiltonianVectorField (K (c + ε • w)) x)‖ ≤ B) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField (fun x ↦ ε * K (c + ε • w) x) x)‖ ≤ B :=
  ω.norm_mvfderiv_hamiltonianVectorField_const_mul_le hε hB

section Energy

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {U : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **One rescaled Floer solution.** Let `u` be a smooth Floer solution on `B_ρ(z₀)` with
integrable energy density of integral at most `A`, for data whose Hamiltonian vector fields read in
the charts are continuous on `U ⊇ closedBall z₀ ρ` and whose structures are tamed by `ω` there. For
a centre `s` within `ρ / 4` of `z₀` and a scale `0 < ε ≤ min 1 (ρ / (4R))`, the rescaled map
`w ↦ u(s + ε w)` is smooth on `B_R(0)` and solves the rescaled equation there, and its energy
density for the rescaled perturbation is continuous and integrable on `B_R(0)`, of integral at
most `A`. -/
private theorem rescale_floer_solution (hω : ω.IsNondegenerate) {z₀ : ℝ × ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hρU : closedBall z₀ ρ ⊆ U)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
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
    ball_subset_ball (by linarith [mul_le_div_four_of_le_min hR hε.2])
      (add_smul_mem_ball_of_mem_ball hs hε.1.le (ball_subset_closedBall hw))
  have hC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u (s + ε • w)) (ball 0 R) :=
    (hu.comp_add_smul s ε).mono hball
  -- The rescaled Hamiltonian vector fields read in the charts are continuous on `B_R(0)`.
  have hX {K : ℝ × ℝ → M → ℝ}
      (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
        (U ×ˢ (extChartAt I α).target)) (α : M) :
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (fun w x ↦ ε * K (s + ε • w) x))
        (ball 0 R ×ˢ (extChartAt I α).target) :=
    (continuousOn_const.smul ((hK α).comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × E ↦ (s + ε • q.1, q.2)).continuousOn
      fun q (hq : q ∈ ball 0 R ×ˢ (extChartAt I α).target) ↦
        ⟨hρU (ball_subset_closedBall (hball q.1 hq.1)), hq.2⟩)).congr fun q _ ↦
        ω.hamiltonianVectorFieldInChartAt_rescale α K s ε q.1 q.2
  have hcont := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
    (hC.of_le (by norm_cast)) (hX hXs) (hX hXt)
  have hsub : (fun w ↦ s + ε • w) '' ball 0 R ⊆ ball z₀ ρ := image_subset_iff.2 hball
  refine ⟨hC, fun w hw ↦ (isComplexLinearMap_perturbedMFDeriv_rescale_iff ω hε.1.ne').2
    (hfl _ (hball w hw)), hcont, ω.integrableOn_floerEnergyDensity_rescale
      (hint.mono_set hsub), ?_⟩
  rw [ω.setIntegral_floerEnergyDensity_rescale]
  exact (hω.setIntegral_floerEnergyDensity_mono_set hsub hint
    (fun y hy ↦ hJt y (ball_subset_closedBall hy) _) hfl).trans hA

end Energy

section Compactness

variable [CompactSpace M]

namespace IsNondegenerate

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Floer solutions of a family, rescaled at a point, converge off finitely many points.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold. Let the structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and
`K_{t,p}` depend on a parameter `p` of a finite-dimensional normed space `P`, and, read in the
chart at every point, be jointly `C²` on `W × (extChartAt I α).target` for an open set
`W ⊆ P × (ℝ × ℝ)` containing `C × closedBall z₀ ρ`, `ρ > 0`, where `C` is a neighbourhood of `p₀`,
with `J_p(z, x)` tamed by `ω` for `p ∈ C` and `z ∈ closedBall z₀ ρ`. Let `e : M → F` be an injective
differentiable map, such as the Whitney embedding, with the structures uniformly tame with respect
to `e`, `c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, and the pushforwards `d e (X_{K_{s,p}})`,
`d e (X_{K_{t,p}})` at most `B` there. For every `R > 0` there is a threshold `δ > 0` with the
following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation `(du - X_{K_{pₙ}})^{0,1} = 0` for
`J_{pₙ}`, with parameters `pₙ → p₀`, integrable energy densities of integral at most `A`, and let
`εₙ → 0⁺` and `sₙ → z₀`. Then there are a subsequence `φ`, a finite set `Z ⊆ B_R(0)`, a map `v` and
masses `m` such that, for the rescaled maps `u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* every point of `Z` carries a mass `m z ≥ δ`;
* on `B_R(0) \ Z` the maps `u'ₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise
  in `M`, and with their derivatives in every chart;
* `v` is `C¹` and holomorphic for the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and
  at `z₀`, with no perturbation, and its area density is integrable over `B_R(0) \ Z`;
* for `z ∈ Z` and small `r > 0`, the energies of `u_{φ n}` over the discs
  `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` converge to `m z` plus the area of `v` over
  `B_r(z) \ {z}`;
* the area of `v` over `B_R(0) \ Z` and the masses together are at most `A`.

The threshold depends on the data and on `R`, not on the solutions, their parameters, the centres
or the scales. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ R : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hR : 0 < R)
    (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃ε : ℕ → ℝ⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃A : ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) → Tendsto ε atTop (𝓝[>] 0) → Tendsto s atTop (𝓝 z₀) →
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
        (∀ y ∈ ball 0 R \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J p₀ z₀ (v y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R \ ↑Z) ∧
        (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
          (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • z) (ε (φ n) * r),
            ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z r \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∫ y in ball 0 R \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          ∑ z ∈ Z, m z ≤ A := by
  -- The proof applies three theorems over the same family of rescaled data and the same shifted
  -- sequence: compactness off finitely many points over a parameter window, its upgrade to `C¹`
  -- convergence, and the accounting of the energy at the bubbling points.
  -- The rescaled data `((p, c), ε) ↦ (ε K_p(c + ε w), J_p(c + ε w, ·))` over a compact window.
  set J' : (P × (ℝ × ℝ)) × ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
    fun q w ↦ J q.1.1 (q.1.2 + q.2 • w)
  set Ks' : (P × (ℝ × ℝ)) × ℝ → ℝ × ℝ → M → ℝ := fun q w x ↦ q.2 * Ks q.1.1 (q.1.2 + q.2 • w) x
  set Kt' : (P × (ℝ × ℝ)) × ℝ → ℝ × ℝ → M → ℝ := fun q w x ↦ q.2 * Kt q.1.1 (q.1.2 + q.2 • w) x
  set W' : Set (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) :=
    (fun q ↦ (q.1.1.1, q.1.1.2 + q.1.2 • q.2)) ⁻¹' W
  obtain ⟨r₀, hr₀, hr₀C⟩ := nhds_basis_closedBall.mem_iff.1 hC
  set η := min 1 (ρ / (4 * R))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set C' : Set ((P × (ℝ × ℝ)) × ℝ) := (closedBall p₀ r₀ ×ˢ closedBall z₀ (ρ / 2)) ×ˢ Icc 0 η
  have hmem (q : (P × (ℝ × ℝ)) × ℝ) (hq : q ∈ C') (w : ℝ × ℝ) (hw : w ∈ closedBall 0 R) :
      q.1.2 + q.2 • w ∈ closedBall z₀ ρ :=
    closedBall_subset_closedBall (by linarith [mul_le_div_four_of_le_min hR hq.2.2])
      (add_smul_mem_closedBall_of_mem_closedBall hq.1.2 hq.2.1 hw)
  have hWo : IsOpen W' := hW.preimage (by fun_prop)
  have hCW' : C' ×ˢ closedBall 0 R ⊆ W' := fun q hq ↦ hCW ⟨hr₀C hq.1.1.1, hmem _ hq.1 _ hq.2⟩
  have hη1 (q : (P × (ℝ × ℝ)) × ℝ) (hq : q ∈ C') : |q.2| ≤ 1 := by
    rw [abs_of_nonneg hq.2.1]
    exact hq.2.2.trans (min_le_left _ _)
  have hJ' (α : M) := Floer.contDiffOn_almostComplexInChartAt_rescale
    (S := W' ×ˢ (extChartAt I α).target) (hJ α) fun q hq ↦ ⟨hq.1, hq.2⟩
  have hXs' (α : M) := ω.contDiffOn_hamiltonianVectorFieldInChartAt_rescale
    (S := W' ×ˢ (extChartAt I α).target) (hXs α) fun q hq ↦ ⟨hq.1, hq.2⟩
  have hXt' (α : M) := ω.contDiffOn_hamiltonianVectorFieldInChartAt_rescale
    (S := W' ×ˢ (extChartAt I α).target) (hXt α) fun q hq ↦ ⟨hq.1, hq.2⟩
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset (J := J')
    (Ks := Ks') (Kt := Kt') he he_inj hWo
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc)
    (isCompact_closedBall _ _) hCW' hJ' hXs' hXt'
    (fun q hq z hz x ↦ hJt _ (hr₀C hq.1.1) _ (hmem q hq z hz) x) hc
    (fun q hq z hz x v ↦ hJc _ (hr₀C hq.1.1) _ (hmem q hq z hz) x v)
    (fun q hq z hz x ↦ norm_mvfderiv_hamiltonianVectorField_rescale_le (hη1 q hq) x
      (hBs _ (hr₀C hq.1.1) _ (hmem q hq z hz) x))
    (fun q hq z hz x ↦ norm_mvfderiv_hamiltonianVectorField_rescale_le (hη1 q hq) x
      (hBt _ (hr₀C hq.1.1) _ (hmem q hq z hz) x))
  refine ⟨δ, hδ, fun p u ε s A hu hfl hint hA hp hε hs ↦ ?_⟩
  -- Far along the sequence the parameters `((pₙ, sₙ), εₙ)` lie in `C'`; the sequence is shifted
  -- by `N` to start there.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hp.eventually (closedBall_mem_nhds p₀ hr₀)).and
    (hs.eventually (ball_mem_nhds z₀ (by positivity : 0 < ρ / 4)))).and
    (hε.eventually (Ioc_mem_nhdsGT hη0)))
  set pp : ℕ → (P × (ℝ × ℝ)) × ℝ := fun k ↦ ((p (k + N), s (k + N)), ε (k + N))
  set u' : ℕ → ℝ × ℝ → M := fun k w ↦ u (k + N) (s (k + N) + ε (k + N) • w)
  have hpN (k : ℕ) := hN _ (Nat.le_add_left N k)
  -- The member of the family at `p_{k + N}`, read on its slice of `W`.
  have hk (k : ℕ) := rescale_floer_solution (U := (fun y ↦ (p (k + N), y)) ⁻¹' W) hω hρ hR
    (fun y hy ↦ hCW ⟨hr₀C (hpN k).1.1, hy⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
      fun y hy ↦ ⟨hy.1, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
      fun y hy ↦ ⟨hy.1, hy.2⟩)
    (fun z hz ↦ hJt _ (hr₀C (hpN k).1.1) z hz) (hpN k).1.2 (hpN k).2 (hu (k + N)) (hfl _)
    (hint _) (hA _)
  have hεk (k : ℕ) : 0 < ε (k + N) := (hpN k).2.1
  have hpC (k : ℕ) : pp k ∈ C' :=
    ⟨⟨(hpN k).1.1, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (hpN k).1.2⟩, Ioc_subset_Icc_self (hpN k).2⟩
  -- Compactness over the parameter window, whose limit parameter is `((p₀, z₀), 0)`.
  obtain ⟨φ₁, hφ₁, q₀, hq₀C, hq₀, Z, hZ, -, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h1 (Ω := ball 0 R) (p := pp) (u := u') (E₀ := A) isOpen_ball ball_subset_closedBall hpC
      (fun k ↦ (hk k).1.of_le (by norm_cast)) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2)
  have hplim : Tendsto pp atTop (𝓝 ((p₀, z₀), 0)) :=
    ((hp.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hs.comp (tendsto_add_atTop_nat N)))
      |>.prodMk_nhds ((tendsto_nhds_of_tendsto_nhdsWithin hε).comp (tendsto_add_atTop_nat N))
  obtain rfl : q₀ = ((p₀, z₀), 0) := tendsto_nhds_unique hq₀ (hplim.comp hφ₁.tendsto_atTop)
  -- The convergence holds in `C¹`, and the limit solves the equation of the limit data.
  have hS : IsOpen (ball (0 : ℝ × ℝ) R \ ↑Z) := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have he' : ContinuousOn e univ :=
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt).continuousOn
  obtain ⟨hvC1, hdconv, hveq, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := J') (Ks := Ks') (Kt := Kt') hS isCompact_univ hWo
      (fun q hq ↦ hCW' ⟨hq.1, ball_subset_closedBall hq.2.1⟩) (fun α _ ↦ hJ' α) hXs' hXt' he'
      he_inj.injOn
      (fun q hq z hz x ↦ hJt _ (hr₀C hq.1.1) _ (hmem q hq z (ball_subset_closedBall hz.1)) x)
      (fun n ↦ hpC (φ₁ n)) hq₀C hq₀ (fun n ↦ (hk (φ₁ n)).1.mono sdiff_subset)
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
      (J := J') (Ks := Ks') (Kt := Kt') (W := W') isCompact_univ
      (fun α _ ↦ (hXs' α).continuousOn) (fun α _ ↦ (hXt' α).continuousOn)
      he' he_inj.injOn isOpen_ball hZ hq₀
      (fun z _ ↦ hWo.mem_nhds (by
        simpa [W'] using hCW ⟨mem_of_mem_nhds hC, mem_closedBall_self hρ.le⟩))
      (fun n z hz x ↦ hJt _ (hr₀C (hpC _).1.1) _ (hmem _ (hpC _) z (ball_subset_closedBall hz)) x)
      (fun n ↦ (hk (φ₁ n)).1.mdifferentiableOn (by simp)) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ (hk (φ₁ n)).2.1) (fun n ↦ (hk (φ₁ n)).2.2.2.1) (fun n ↦ (hk (φ₁ n)).2.2.2.2) hconc
      hvC1 (mapsTo_univ _ _) hconv hdconv
  -- At `((p₀, z₀), 0)` the rescaled data are the unperturbed structure `J_{p₀}(z₀, ·)`.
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
  filter_upwards [hm z hz] with r hr
  exact hr.congr fun n ↦ ω.setIntegral_floerEnergyDensity_rescale_ball (hεk _) z r

end Parametric

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {U : Set (ℝ × ℝ)}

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

The threshold depends on the data and on `R`, not on the solutions, the centres or the scales.
This is the case of a one-point parameter space of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`. -/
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
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric
      (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p₀ := ()) he he_inj
      (isOpen_univ.prod hU) univ_mem hρ hR (prod_mono subset_rfl hρU)
      (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
      (fun _ _ ↦ hJt) hc (fun _ _ ↦ hJc) (fun _ _ ↦ hBs) (fun _ _ ↦ hBt)
  exact ⟨δ, hδ, fun u ε s A hu hfl hint hA hε hs ↦
    h (p := fun _ ↦ ()) hu hfl hint hA tendsto_const_nhds hε hs⟩

end IsNondegenerate

end Compactness

end TauCeti.SmoothTwoForm
