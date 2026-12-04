/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Bubbles at the bubbling points of PSS planes in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`. Gromov–Floer compactness for
smooth solutions `uₖ : ℂ → M` of `(du - X_K)^{0,1} = 0` whose capped end actions `aₖ` satisfy
`ε aₖ ≤ A` gives a subsequence converging in `C¹` off a finite set `Z` of bubbling points, to a PSS
plane `v` of finite energy, with a mass `m z ≥ δ` lost at each `z ∈ Z` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity`). This file proves that every
bubbling point carries a bubble: a smooth plane in `M`, holomorphic for the structure `J(z, ·)`
frozen at the bubbling point, whose area is at least a quantum `κ z > 0` fixed before the sequence
and at most the mass `m z`.

* **A bubble at every energy concentration point** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_pssPlanePerturbation`).
  Where energy at least `δ > 0` concentrates at a point `z₀` of the plane along smooth solutions,
  a subsequence rescaled at points `cₙ → z₀` by factors `εₙ → 0` converges, after applying an
  injective `C¹` map `e : M → F` such as the Whitney embedding, locally uniformly to a smooth plane
  `w`, holomorphic for `J(z₀, ·)`, of area at least `κ z₀` and at most the lower limit of the
  energies of the solutions over every disc about `z₀`.
* **Compactness with bubbles** (in the same namespace,
  `exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation`).
  In the compactness theorem with masses, every bubbling point `z ∈ Z` carries such a bubble along
  a further subsequence, and its area is at most the mass `m z`: the energies of the solutions
  over small discs about `z` converge to `m z` plus the energy of the limit on the punctured disc,
  which tends to `0` with the radius, so the lower limits bounding the area tend to `m z`
  (`TauCeti.le_ofReal_of_tendsto_setIntegral_ball`).

The plane is not compact, so the bubble at `z₀` comes from the concentration theorem for Floer
solutions on the open disc of radius one about `z₀`
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), whose closure is compact: there the
structures are uniformly tame with respect to `e` and the pushforwards through `e` of the
Hamiltonian vector fields of the two components of `K` are bounded (in the same namespace,
`exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le_pssPlanePerturbation`). The quantum
`κ z₀` comes from energy quantization for the frozen structure `J(z₀, ·)` on the compact manifold
`M`, so it is chosen before the sequence. The Hausdorff property of `M`, which the
rescaling theorem uses, follows from the injectivity of `e`.

The bubbles are planes. They extend to spheres of `M` by the removal of their singularity at
infinity (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`, in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`) under three conditions: `M` is closed,
the frozen structure is tamed by `ω` at every point of `M`, and it is uniformly tame with respect
to an injective differentiable map `e` on all of `M`. Iterating to sphere trees and the breaking of
Floer cylinders off the end are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates), Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **A bubble at every energy concentration point of PSS planes in a closed manifold.** Let `ω` be
a nondegenerate two-form on a closed manifold `M`, let `K` be the perturbation of a PSS plane `p`
given by a period-one `C²` Hamiltonian `H`, and let `J(z, x)` be structures on the tangent spaces
of `M`, tamed by `ω` and `C¹` read in the chart at every point of `M`, with every frozen structure
`J(z, ·)` a smooth almost complex structure. Let `e : M → F` be an injective `C¹` map into a normed
space, such as the Whitney embedding. There are quanta `κ z > 0` with the following property. Let
`uₙ` be smooth solutions of `(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, and suppose that
energy at least `δ > 0` concentrates at a point `z₀` of the plane: every disc about `z₀` eventually
carries energy at least `δ`. Then there are a subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0`
with `εₙ → 0`, and a smooth plane `w : ℝ × ℝ → M`, holomorphic for `J(z₀, ·)`, such that the
rescaled maps `y ↦ u_{φ n}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ z₀` and, for every `r > 0`, at most the lower limit of the
energies of the `u_{φ n}` over the disc of radius `r` about `z₀`. -/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, 0 < δ →
      (∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n)) →
      (∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u n)
          z).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r, ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y))
            atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hHs₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  -- The Hamiltonian vector fields of the two components of the perturbation are `C¹` in every
  -- chart, and continuous as sections of the tangent bundle.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) (U := univ)
    (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs w).contMDiffAt) α
  have hXc (w : ℂ) := hω.continuous_hamiltonianVectorField_pssPlanePerturbation (p := p) hH hHs₁ w
  have hU (z₀ : ℝ × ℝ) (α : M) :
      ball z₀ 1 ×ˢ (extChartAt I α).target ⊆ univ ×ˢ (extChartAt I α).target :=
    prod_mono (subset_univ _) subset_rfl
  -- On the disc of radius one about each point `z₀`, the concentration theorem gives quanta; the
  -- quantum of the bubbles at `z₀` is the one it assigns to `z₀`.
  choose c hc L hJc hL using fun z₀ : ℝ × ℝ ↦
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le_pssPlanePerturbation p hH hHs₁
      (isCompact_closedBall z₀ 1)
      (fun α ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun z _ x ↦ hJt z x) he
  have hbub (z₀ : ℝ × ℝ) :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
      (U := ball z₀ 1) (K := univ) isCompact_univ (fun x _ ↦ he.mdifferentiableAt one_ne_zero)
      he_inj.injOn (fun α _ ↦ (hJ α).mono (hU z₀ α)) (fun α _ ↦ (hX 1 α).mono (hU z₀ α))
      (fun α _ ↦ (hX Complex.I α).mono (hU z₀ α)) (fun z _ ↦ hJt z) (hc z₀)
      (fun z hz x _ ↦ hJc z₀ z (ball_subset_closedBall hz) x)
      (fun z hz x _ ↦ (hL z₀ z (ball_subset_closedBall hz) x).1)
      (fun z hz x _ ↦ (hL z₀ z (ball_subset_closedBall hz) x).2) fun z _ ↦ hJ₀ z
  choose κ hκ hbub using hbub
  refine ⟨fun z₀ ↦ κ z₀ z₀, fun z₀ ↦ hκ z₀ z₀, fun z₀ u δ hδ hu hfl hconc ↦ ?_⟩
  -- Energy concentrating at `z₀` concentrates on the discs about `z₀` inside the disc of radius
  -- one.
  have hconc' (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r ∩ ball z₀ 1,
      ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y := by
    have hball : ball z₀ r ∩ ball z₀ 1 = ball z₀ (min r 1) := by
      ext y
      simp only [mem_inter_iff, mem_ball, lt_min_iff]
    rw [hball]
    exact hconc _ (lt_min hr one_pos)
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub z₀ isOpen_ball subset_rfl (mem_ball_self one_pos) hδ (fun n ↦ (hu n).contMDiffOn)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity isOpen_ball
        ((hu n).of_le (by simp)).contMDiffOn (hXc 1).continuousOn (hXc Complex.I).continuousOn)
      (fun n y _ ↦ hfl n y) hconc'
  exact ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hhol, hκw, hwle⟩

/-- **Gromov–Floer compactness of PSS planes in a closed manifold, with a bubble at every bubbling
point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K` be the perturbation
of a PSS plane `p` with end sign `ε` given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`, and
let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C²` read in the chart at
every point of `M`, which far out on the end are structures `J_∞(t, x)` in the end coordinates,
`J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀` where `φ` is the end lift of the positive plane, and with
every frozen structure `J(z, ·)` a smooth almost complex structure. Let `e : M → F` be an injective
`C¹` map into a normed space, such as the Whitney embedding. There are a threshold `δ > 0` and
quanta `κ z > 0` with the following property. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have capped
actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then the subsequence `φ`, the bubbling
points `Z`, the limit `v` and the masses `m` of the compactness theorem with masses (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`) can be
chosen so that, besides its conclusions, every bubbling point `z ∈ Z` carries a bubble:
there are a further subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth
plane `w : ℝ × ℝ → M`, holomorphic for the frozen structure `J(z, ·)`, such that the rescaled maps
`y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) :=
  -- The name of the compactness theorem with masses fills a whole line.
  have hacc :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
      hω p hH hHs hB hJ hJt hJe he he_inj; by
  obtain ⟨δ, hδ, hacc⟩ := hacc
  obtain ⟨κ, hκ, hbub⟩ :=
    exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_pssPlanePerturbation hω p
      hH (hHs.of_le (by norm_num)) (fun α ↦ (hJ α).of_le one_le_two) hJt hJ₀ he he_inj
  refine ⟨δ, hδ, κ, hκ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmA⟩ :=
    hacc hu hfl ha hA
  -- The energy densities of the solutions are continuous, hence integrable on bounded sets.
  have hXc (w : ℂ) := hω.continuous_hamiltonianVectorField_pssPlanePerturbation (p := p) hH
    (hHs.of_le (by norm_num)) w
  have hρc (k : ℕ) := ω.continuousOn_floerEnergyDensity isOpen_univ
    (Ks := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I)
    ((hu k).of_le (by norm_cast)).contMDiffOn (hXc 1).continuousOn (hXc Complex.I).continuousOn
  refine ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmA,
    fun z hz ↦ ?_⟩
  -- Energy at least `δ` concentrates at `z` along `φ`, so `z` carries a bubble.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub hδ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (hconc z hz)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`, measured on the disc of radius one.
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff isOpen_univ Z.finite_toSet
      (mem_univ z)
  exact le_ofReal_of_tendsto_setIntegral_ball isOpen_ball (mem_ball_self one_pos) hr
    (hint_v.mono_set (hrZ.trans (compl_eq_univ_sdiff _).ge))
    (fun n ↦ (((hρc _).mono (subset_univ _)).integrableOn_compact
      (isCompact_closedBall z 1)).mono_set ball_subset_closedBall)
    (fun n y _ ↦ floerEnergyDensity_nonneg hω (hJt y _) (hfl _ y))
    ((hm z hz).mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

end TauCeti.SmoothTwoForm.IsNondegenerate
