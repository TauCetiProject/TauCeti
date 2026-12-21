/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
import TauCeti.Topology.MetricSpace.SeparatedBalls
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble at every bubbling point at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as
a closed symplectic manifold. Smooth solutions `uₖ` of bounded energy `E` for neck lengths `Lₖ`
which grow with the windows have a subsequence such that `uₖ` converges in `C¹` on an open window
`Ω` of a truncation `S_R` of the pair of pants off a finite set `Z`, and `uₖ ∘ ψ_{Lₖ}`, read through
the plumbing charts `ψ_{Lₖ}`, on an open window `Ω'` of the inserted plane off a finite set `Z'`,
to Floer solutions `v` and `v'` of the two pieces; every `z ∈ Z` carries a mass `m z ≥ δ`, the
energy lost there, with `∫_{Ω \ Z} ρ(v) + ∑ m z ≤ E`, and likewise every `z ∈ Z'` a mass `m' z` (in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, the energy theorems of the two pieces
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants` and
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`, applied
along one subsequence; for `R + ρ < Lₖ` the energies of both pieces and all the masses are together
at most `E`, by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_longNeck`).

This file proves that, when the frozen structures `J(z, ·)` and `J'(z, ·)` of the two pieces are
smooth almost complex structures over the windows, each bubbling point of either piece carries a
bubble, whose area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck`, in the same
namespace): along a further subsequence, the solutions on the pair of pants, rescaled at points
`cₙ → z` by factors `εₙ → 0`, converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for
`J(z, ·)`, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ z > 0`, fixed with the data before
the sequence, and the mass `m z`; on the inserted plane the same holds for the maps
`uₖ ∘ ψ_{Lₖ}`, the structure `J'(z, ·)`, a quantum `κ' z` and the mass `m' z`.

On each piece the solutions read on the window solve a Floer equation whose data do not depend on
`Lₖ` (`TauCeti.SmoothTwoForm.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation` and
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf`).
So the bubble at an energy concentration point, of area at most the mass lost there
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), applies on each compact window, where the
structures are uniformly tame and the Hamiltonian vector fields bounded, and the quantum at `z`
depends only on the frozen structure there.

When `ω` is closed and `M` Hausdorff, each bubble extends, by the removal of its singularity at
infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure, whose
class in `π₂(M)` has symplectic area between the quantum and the mass lost at its bubbling point
(`exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_capping_longNeck`, in the same
namespace, from
`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le` in
`TauCeti.SmoothTwoForm`).
Iterating the spheres to sphere trees and the Floer cylinders breaking off along the neck are not
treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- The bubbles on a compact window `D` of the pair-of-pants piece: quanta `κ z > 0`, fixed with
the data, such that every point `z` of an open `Ω ⊆ D` at which energy of the pair-of-pants datum
concentrates along solutions of the capping datum carries a bubble holomorphic for `J(z, ·)`, of
area between `κ z` and the mass `m` lost at `z`. -/
private theorem exists_pos_forall_exists_rescale_capping_pants (hω : ω.IsNondegenerate)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R : ℝ}
    {D : Set (ℝ × ℝ)} (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃δ m : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → z ∈ Ω → 0 < δ → (∀ k, R + 2 ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  have hDS : D ⊆ thricePuncturedSphereReal := fun z hz ↦ truncation_subset R (hDT hz)
  -- On `S` the pair-of-pants datum is `C²` in the charts, so the bubble at an energy
  -- concentration point applies on `D`, with quanta fixed by the frozen structures.
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (fun z (hz : z ∈ thricePuncturedSphereReal) x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x w).of_le (by norm_num)) α).mono
    (prod_mono hDS subset_rfl)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto
      (U := D) (K := univ) isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun α _ ↦ ((hJ α).of_le one_le_two).mono (prod_mono hDS subset_rfl))
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α) hJt hc (fun z hz x _ v ↦ hJc z hz x v)
      (fun z hz x _ ↦ hBs z hz x) (fun z hz x _ ↦ hBt z hz x) hJ₀
  refine ⟨κ, hκ, fun Ω L u Jk E₀ Z v z δ m hΩ hΩD hz hδ hLR hu hfl hJΩ _ hconc hint hm ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  -- On the truncation `S_R` the capping datum is the pair-of-pants datum of `Hb`, so each `uₖ`
  -- solves the Floer equation of the pair-of-pants datum on `Ω`, with energy at most `E` there.
  have hflΩ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :=
    hJΩ k z hz ▸ ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation
      (Ha := Pi.single inf (Hb q)) (Hb := Hb) (q := q) hq (by simp) (hLR k) (u k)
      (hDT (hΩD hz)) ▸ hfl k z (Or.inr (hΩS hz))
  have huΩ (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) Ω :=
    (hu k).mono fun y hy ↦ Or.inr (hΩS hy)
  -- The limit is integrable on a punctured disc about `z`, which avoids the other bubbling points.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD hz hδ hr₀ huΩ (fun _ ↦ mapsTo_univ _ _)
      (fun k ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((huΩ k).of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩD subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩD subset_rfl)))
      hflΩ hconc (hint.mono_set hr₀S) hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

/-- The bubbles on a compact window `D'` of the plane piece: quanta `κ z > 0`, fixed with the
data, such that every point `z` of an open `Ω' ⊆ D'` at which energy of the negative plane datum
concentrates along the maps `uₖ ∘ ψ_{Lₖ}`, for solutions `uₖ` of the capping datum, carries a
bubble holomorphic for `J'(z, ·)`, of area between `κ z` and the mass `m` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_capping_plane (hω : ω.IsNondegenerate)
    (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {ρ : ℝ}
    {U' D' : Set (ℝ × ℝ)} (hD'U' : D' ⊆ U')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hBt : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄
      ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃δ m : ℝ⦄,
      IsOpen Ω' → Ω' ⊆ D' → z ∈ Ω' → 0 < δ → (∀ k, 4 < L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u n ∘ realChart (q.plumbingMap (L n))) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
        (Ω' \ ↑Z') →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u n ∘ realChart (q.plumbingMap (L n))) y) atTop
        (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly
          (fun n y ↦ e (u (ψ n) (realChart (q.plumbingMap (L (ψ n))) (c' n + ε n • y))))
          (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J' z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- The plane datum is `C²` in the charts on the whole plane, including the pole, so the bubble at
  -- an energy concentration point applies on `D'`, with quanta fixed by the frozen structures.
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (U := univ) (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q)
      ((hHbs q).of_le (by norm_num)) w).contMDiffAt) α).mono (prod_mono (subset_univ D') subset_rfl)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto
      (U := D') (K := univ) isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun α _ ↦ ((hJ' α).of_le one_le_two).mono (prod_mono hD'U' subset_rfl))
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α) hJ't
      hc (fun w hw x _ v ↦ hJ'c w hw x v) (fun w hw x _ ↦ hBs w hw x)
      (fun w hw x _ ↦ hBt w hw x) hJ'₀
  refine ⟨κ, hκ, fun Ω' L u Jk E₀ Z' v' z δ m hΩ' hΩ'D hz hδ hL4 hLρ hu hfl hJΩ' _ hconc hint
    hm ↦ ?_⟩
  have hPo := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  -- The window `D'` lies outside the circle `s_∞ = -Lₖ/2`, and `ψₖ` carries it into the capped
  -- cylinder, where each `uₖ ∘ ψₖ` solves the Floer equation of the plane datum, with energy at
  -- most `E` over `Ω'`.
  have hwL (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw)
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith [hL4 k])
      (hwL k w hw)
  have hflΩ' (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ Ω') :=
    ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) (hwL k w (hΩ'D hw))
      (((hu k).contMDiffAt (hPo.mem_nhds (hψP k (hΩ'D hw)))).mdifferentiableAt (by norm_num))
      (hJΩ' k w hw ▸ hfl k _ (hψP k (hΩ'D hw)))
  have huΩ' (k : ℕ) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k ∘ realChart (q.plumbingMap (L k))) Ω' :=
    (hu k).comp (contDiff_realChart_plumbingMap q (L k)).contMDiff.contMDiffOn
      fun w hw ↦ hψP k (hΩ'D hw)
  -- The limit is integrable on a punctured disc about `z`, which avoids the other bubbling points.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ' Z'.finite_toSet hz
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ' hΩ'D hz hδ hr₀ huΩ' (fun _ ↦ mapsTo_univ _ _)
      (fun k ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ'
        ((huΩ' k).of_le (by simp))
        (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩ'D subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩ'D subset_rfl)))
      hflΩ' hconc (hint.mono_set hr₀S) hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

/-- **Gromov–Floer compactness at the long-neck end of a capping family in a closed manifold, with
a bubble at every bubbling point.** Under the hypotheses of the energy theorems for the limits on
the two pieces at this end
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants` and
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`), with a
compact window `D` of the truncation `S_R` of the pair of pants and a compact window `D'` of the
inserted plane, let moreover every frozen structure `J(z, ·)`, `z ∈ D`, and `J'(w, ·)`,
`w ∈ D'`, be a smooth almost complex structure. There are a threshold `δ > 0` and quanta `κ z > 0`
and `κ' z > 0` with the following property. Let `uₖ` be smooth maps on the capped cylinder solving
the Floer equation of the capping datum `K_{Lₖ}` there for structures `Jₖ`, with Floer energy at
most `E` and neck lengths `Lₖ > 4`, `Lₖ ≥ R + 2` and `Lₖ ≥ 2ρ`, and let `Ω ⊆ D` and `Ω' ⊆ D'` be
open, with `Jₖ = J` on `Ω` and `Jₖ ∘ ψ_{Lₖ} = J'` on `Ω'`. Then the subsequence `φ`, the bubbling
points `Z ⊆ Ω` and `Z' ⊆ Ω'`, the `C¹` limits `v` and `v'` and the masses `m` and `m'` of those
theorems, along one subsequence for both pieces, can be chosen so that, besides their conclusions:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen structure `J(z, ·)`,
  such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly
  through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z`;
* every `z ∈ Z'` carries a bubble in the same way for the maps `uₖ ∘ ψ_{Lₖ}` on the inserted plane,
  holomorphic for `J'(z, ·)`, with area between `κ' z` and the mass `m' z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∃ κ κ' : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ (∀ z, 0 < κ' z) ∧
      ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ), ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The pair-of-pants piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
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
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        -- The plane piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Ω' \ ↑Z',
          Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
            (𝓝 (v' z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E₀ ∧
        ∀ z ∈ Z', ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly
            (fun n y ↦ e (u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n)))) (c' n + ε n • y))))
            (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J' z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ' z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' z) := by
  -- The energy theorems of the two pieces, and the quanta of their bubbles.
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants hq
      hHb hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane hq
      hHb hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hB's hB't
  obtain ⟨κ, hκ, hbub⟩ := exists_pos_forall_exists_rescale_capping_pants hω hq hHb hHbs hDT hJ
    hJt hJ₀ he he_inj hc hJc hBs hBt
  obtain ⟨κ', hκ', hbub'⟩ := exists_pos_forall_exists_rescale_capping_plane hω hq hHb hHbs
    hD'U' hD'ρ hJ' hJ't hJ'₀ he he_inj hc hJ'c hB's hB't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, κ, κ', hκ, hκ', fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR
    hLρ hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  -- On the pair of pants.
  obtain ⟨φ, hφ, Z, v, m, hZΩ, hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h₁ hΩ hΩD hLR hu hfl hJΩ hE
  -- On the inserted plane, along the same subsequence.
  obtain ⟨φ', hφ', Z', v', m', hZΩ', hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm',
    hmE'⟩ := h₂ hΩ' hΩ'D (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (fun n ↦ hJΩ' (φ n)) fun n ↦ hE (φ n)
  have hmφ (z : ℝ × ℝ) (hz : z ∈ Z) := (hm z hz).mono fun _ hε ↦ hε.comp hφ'.tendsto_atTop
  -- Energy at least `δ₁` concentrates at every point of `Z`, and `δ₂` at every point of `Z'`,
  -- along `φ ∘ φ'`, so every bubbling point carries a bubble.
  exact ⟨φ ∘ φ', hφ.comp hφ', Z, Z', v, v', m, m', hZΩ, hZΩ', hv,
    hlim.comp_tendsto hφ'.tendsto_atTop, fun z hz ↦ (hpt z hz).comp hφ'.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hφ'.tendsto_atTop, hvfl, hint,
    fun z hz ↦ (min_le_left δ₁ δ₂).trans (hδm z hz), hmφ, hmE,
    fun z hz ↦ hbub (L := fun n ↦ L (φ (φ' n))) (u := fun n ↦ u (φ (φ' n)))
      (Jk := fun n ↦ Jk (φ (φ' n))) hΩ hΩD (hZΩ hz) hδ₁ (fun n ↦ hLR _) (fun n ↦ hu _)
      (fun n ↦ hfl _) (fun n ↦ hJΩ _) (fun n ↦ hE _)
      (fun ε hε ↦ hφ'.tendsto_atTop.eventually (hconc z hz ε hε)) hint (hmφ z hz),
    hv', hlim', hpt', hdconv', hvfl', hint', fun z hz ↦ (min_le_right δ₁ δ₂).trans (hδm' z hz),
    hm', hmE',
    fun z hz ↦ hbub' (L := fun n ↦ L (φ (φ' n))) (u := fun n ↦ u (φ (φ' n)))
      (Jk := fun n ↦ Jk (φ (φ' n))) hΩ' hΩ'D (hZΩ' hz) hδ₂ (fun n ↦ hL4 _) (fun n ↦ hLρ _)
      (fun n ↦ hu _) (fun n ↦ hfl _) (fun n ↦ hJΩ' _) (fun n ↦ hE _) (hconc' z hz) hint' (hm' z hz)⟩

/-- **Gromov–Floer compactness at the long-neck end of a capping family in a closed manifold, with
a pseudoholomorphic sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck`, and if moreover
`ω` is closed and `M` Hausdorff, the conclusions of that theorem hold with each bubble replaced by
a sphere:

* every `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for a smooth
  almost complex structure `J₀` equal to the frozen structure `J(z, ·)` of the pair of pants, to
  which the solutions rescaled at points `cₙ → z` by factors `εₙ → 0` converge locally uniformly
  through `e` on the plane, read in the real coordinates `y = (Re ζ, Im ζ)`; the symplectic area
  `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum `κ z` and the mass `m z`
  lost at `z`;
* every `z ∈ Z'` carries such a sphere for the maps `uₖ ∘ ψ_{Lₖ}` on the inserted plane,
  pseudoholomorphic for a smooth structure equal to `J'(z, ·)`, whose class has area between
  `κ' z` and `m' z`.

In particular every sphere bubbling off at this end has a class of positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_off_finset_capping_longNeck
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∃ κ κ' : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ (∀ z, 0 < κ' z) ∧
      ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ), ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The pair-of-pants piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ z) (m z)) ∧
        -- The plane piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Ω' \ ↑Z',
          Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
            (𝓝 (v' z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E₀ ∧
        ∀ z ∈ Z', ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M)
          (J₀ : SmoothAlmostComplexStructure I M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly
            (fun n y ↦ e (u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n)))) (c' n + ε n • y))))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          (∀ x v, J' z x v = J₀ x v) ∧ ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
              Icc (κ' z) (m' z) := by
  obtain ⟨δ, hδ, κ, κ', hκ, hκ', h⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck hω hq hHb hHbs
      hD hDT hU' hD' hD'U' hD'ρ hJ hJt hJ₀ hJ' hJ't hJ'₀ he he_inj hc hJc hJ'c hBs hBt hB's hB't
  refine ⟨δ, hδ, κ, κ', hκ, hκ', fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ hJΩ'
    hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z, Z', v, v', m, m', hZΩ, hZΩ', hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    hbub, hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', hmE', hbub'⟩ :=
    h hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ hJΩ' hE
  refine ⟨φ, hφ, Z, Z', v, v', m, m', hZΩ, hZΩ', hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    fun z hz ↦ ?_, hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', hmE', fun z hz ↦ ?_⟩
  -- Each bubble is holomorphic for a frozen structure, a smooth structure uniformly tamed by `ω`.
  · obtain ⟨J₀, hJJ₀⟩ := hJ₀ z (hΩD (hZΩ hz))
    obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hconv, hb⟩ :=
      hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
        (hJt z (hΩD (hZΩ hz))) hJJ₀ he he_inj hc (hJc z (hΩD (hZΩ hz))) (hκ z)
        (u := fun n ↦ u (φ n)) (k := (⊤ : ℕ∞)) (by simp) (hbub z hz)
    exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hconv, hJJ₀, hb⟩
  · obtain ⟨J₀, hJJ₀⟩ := hJ'₀ z (hΩ'D (hZΩ' hz))
    obtain ⟨ψ, c', ε, b, hψ, hε, hc', hε0, hconv, hb⟩ :=
      hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
        (hJ't z (hΩ'D (hZΩ' hz))) hJJ₀ he he_inj hc (hJ'c z (hΩ'D (hZΩ' hz))) (hκ' z)
        (u := fun n y ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) y)) (k := (⊤ : ℕ∞))
        (by simp) (hbub' z hz)
    exact ⟨ψ, c', ε, b, J₀, hψ, hε, hc', hε0, hconv, hJJ₀, hb⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
