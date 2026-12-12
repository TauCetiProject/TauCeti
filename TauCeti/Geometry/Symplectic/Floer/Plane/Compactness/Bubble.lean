/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Closed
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
* **Compactness with sphere bubbles** (in the same namespace,
  `exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_pssPlanePerturbation`).
  When `ω` is closed and `M` Hausdorff, each bubble extends to a smooth map `b` of the Riemann
  sphere, pseudoholomorphic for the frozen structure `J(z, ·)`, and the symplectic area `ω(B)` of
  its class `B = b_*[S²] ∈ π₂(M)` is the area of the bubble (in the namespace
  `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq`, in
  `TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere`). So every bubbling point `z` carries
  a pseudoholomorphic sphere whose class has area between the quantum `κ z` and the mass `m z`,
  so positive.

The bubble at `z₀` is the bubble at an energy concentration point for Floer data on the whole
plane (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Closed`), applied to the two components of `K` read
in real coordinates, which are `C²` when `H` is
(`TauCeti.Floer.PSSPlane.contMDiff_uncurry_perturbation`). The quantum `κ z₀` comes from energy
quantization for the frozen structure `J(z₀, ·)` on the compact manifold `M`, so it is chosen
before the sequence.

The frozen structure `J(z, ·)` is a smooth almost complex structure tamed by `ω`, hence uniformly
tame on the compact manifold `M`, which is what the removal of the singularity of the bubble at
infinity needs. Iterating to sphere trees and the breaking of Floer cylinders off the end are not
treated here.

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
open scoped Manifold TauCeti.ComplexManifold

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
            atTop :=
  -- The two components of the perturbation are data on the plane `ℝ × ℝ`.
  hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂
    (contMDiff_uncurry_perturbation (p := p) hH hHs 1)
    (contMDiff_uncurry_perturbation (p := p) hH hHs Complex.I) hJ hJt hJ₀ he he_inj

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

/-- **Gromov–Floer compactness of PSS planes in a closed manifold, with a pseudoholomorphic sphere
at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation`, with
`ω` moreover closed and `M` Hausdorff, its conclusions hold with spheres in place of planes: every
bubbling point `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for the
frozen structure `J(z, ·)`, to which the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge
locally uniformly through `e` on the plane, read in the real coordinates `y = (Re ζ, Im ζ)`, and
the symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum `κ z`
and the mass `m z` lost at `z`. In particular `B` has positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_pssPlanePerturbation
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (p : PSSPlane) (hH : Periodic H 1)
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
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ z) (m z) := by
  obtain ⟨δ, hδ, κ, hκ, hacc⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation hω p
      hH hHs hB hJ hJt hJe hJ₀ he he_inj
  refine ⟨δ, hδ, κ, hκ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmA, hbub⟩ :=
    hacc hu hfl ha hA
  refine ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmA,
    fun z hz ↦ ?_⟩
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwm⟩ := hbub z hz
  -- The bubble is holomorphic for the frozen structure `J(z, ·)`, a smooth structure tamed by `ω`.
  obtain ⟨J₀, hJJ₀⟩ := hJ₀ z
  obtain ⟨b, hbconv, hb, hbhol, hbS⟩ :=
    hω.exists_tendstoLocallyUniformly_sphereIntegral_mem_Icc_of_forall_eq hωc (hJt z) hJJ₀ he
      he_inj (hw.of_le (by simp)) hhol (hκ z) hκw hwm hwconv
  exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hbconv, hJJ₀, hb, hbhol, hbS⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
