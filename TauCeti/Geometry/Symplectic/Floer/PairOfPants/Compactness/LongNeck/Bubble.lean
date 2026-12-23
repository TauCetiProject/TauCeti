/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the
structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. As
`R → ∞` the necks of length `R - 1` along the three ends stretch, and in a closed manifold `M`
solutions of bounded symplectic area converge, along one subsequence, in `C¹` off finite sets of
bubbling points: on a window `Ω` of the truncation `S_T` of the pair of pants to a Floer solution
`v` of the pair-of-pants data, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
window `Ω'_q` of the cap of each PSS plane to a Floer solution `v'_q` of the data with no neck.
Every bubbling point carries a mass, and the energies of the four limits and all the masses
together are at most `A + 2 (B₀ + B₁ + B_∞)`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy`).

This file proves that, along that same subsequence, every bubbling point of each of the four
pieces carries a bubble
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`): along a further subsequence, the solutions of the piece,
rescaled at points `cₙ → z` by factors `εₙ → 0`, converge to a smooth plane `w : ℝ × ℝ → M`,
holomorphic for the capped structure frozen at `z` (of neck length `T` on the pair of pants, and
with no neck on the caps), whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ z > 0`, fixed with
the data and the windows before the sequence, and the mass lost at `z`.

The four pieces need one common subsequence, the one along which the masses are defined, so the
bubbles are taken at those masses, piece by piece, by the bubble at a mass point
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`, in the same
namespace). On each compact window the capped structures are uniformly tame and the Hamiltonian
vector fields of the data bounded, by the hypotheses of the energy theorem, and each frozen
structure is a smooth almost complex structure, a capped structure at a fixed point of the domain.

When `ω` is closed and `M` Hausdorff, each bubble extends, by the removal of its singularity at
infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen capped structure,
whose class in `π₂(M)` has symplectic area between the quantum and the mass lost at its bubbling
point (`exists_pos_forall_exists_sphereIntegral_mem_Icc_cappedComparison_longNeck`, in the same
namespace, from
`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le` in
`TauCeti.SmoothTwoForm`).

## Main results

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the conclusions of the energy theorem at the long-neck
  end, and a bubble at every bubbling point of the pair of pants and of the caps of the three PSS
  planes.
* `exists_pos_forall_exists_sphereIntegral_mem_Icc_cappedComparison_longNeck`, in the same
  namespace: for closed `ω`, a pseudoholomorphic sphere at every such bubbling point, whose class
  has area between the quantum and the mass.

The bubble trees at these bubbling points, found by iterating the rescaling, are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Bubble.Tree`. The cylindrical
ends of the PSS planes below their caps, the Floer cylinders that break off along the three necks
and the pole `∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold TauCeti.ComplexManifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- **Bubbles on the pair of pants at the long-neck end.** On a window `D₀` of the truncation
`S_T` on which the capped structures of neck length `T` are uniformly tame and the Hamiltonian
vector fields of the pair-of-pants perturbation bounded, there are quanta `κ z > 0` such that
energy concentrating at a point `z₀` of an open `Ω ⊆ D₀` along solutions of the comparison family
at parameters `Rₖ ≥ 2` with `T ≤ Rₖ + 1`, where `z₀` carries a mass `m`, produces a bubble at
`z₀` holomorphic for the capped structure of neck length `T` frozen at `z₀`, of area between
`κ z₀` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_pants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (T : ℝ)
    {D₀ : Set (ℝ × ℝ)} (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄
        ⦃δ m r : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → z₀ ∈ Ω → 0 < δ → 0 < r → (∀ k, 2 ≤ R k) →
      (∀ k, T ≤ R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
        (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z₀)).almostComplexStructureAt
            (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  have hD₀S : D₀ ⊆ thricePuncturedSphereReal :=
    hD₀T.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- On `S` the Hamiltonian vector fields of the pair-of-pants perturbation are `C²` in every chart.
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (fun z hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w).of_le
      (by norm_num)) α).mono (prod_mono hD₀S subset_rfl)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto (U := D₀)
      (J := fun z ↦
        (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt)
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun x _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T x).mono
        (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun x _ ↦ (hX 1 x).of_le one_le_two) (fun x _ ↦ (hX Complex.I x).of_le one_le_two)
      (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
      hc (fun z hz x _ v ↦ hJcT z hz x v) (fun z hz x _ ↦ hLsT z hz x)
      (fun z hz x _ ↦ hLtT z hz x) (fun z _ ↦
        ⟨_, (h₀.cappedAlmostComplex J hJ 1 T
          (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩)
  refine ⟨κ, hκ, fun z₀ Ω R u v δ m r hΩ hΩD hz₀ hδ hr hR2 hRT hu hfl hconc hv hm ↦ ?_⟩
  -- On `S_T` the solutions solve the Floer equation of the pair-of-pants data, whose energy
  -- densities are those of the comparison data there.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD hz₀ hδ hr (fun n ↦ (hu n).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hu n).contMDiffOn.of_le (by simp))
        (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩD subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩD subset_rfl)))
      (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
        h₀ (hR2 n) (hRT n) (hD₀T (hΩD hy)) (hfl n y))
      hconc hv hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, hhol, hκw, hwle⟩

/-- **Bubbles on the cap of a PSS plane at the long-neck end.** For an end `q` and a window `D` of
the plane on which the capped structures with no neck are uniformly tame and the Hamiltonian
vector fields of the datum with no neck bounded, there are quanta `κ z > 0` such that energy
concentrating at a point `z₀` of an open `Ω ⊆ D`, made of points that are the center of the end
`q` or have signed longitudinal coordinate at least `2` on it, along the translations
`uₖ ∘ χ_{q,k}` of solutions of the comparison family at parameters `Rₖ ≥ 2`, where `z₀` carries a
mass `m`, produces a bubble at `z₀` holomorphic for the capped structure with no neck frozen at
`z₀`, of area between `κ z₀` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_cap
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (q : Puncture)
    {D : Set (ℝ × ℝ)} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄
        ⦃δ m r : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      z₀ ∈ Ω → 0 < δ → 0 < r → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u n ∘ realChart (q.endShift (R n - 1))) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) v)
        (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u n ∘ realChart (q.endShift (R n - 1))) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly
          (fun n y ↦ e ((u (ψ n) ∘ realChart (q.endShift (R (ψ n) - 1))) (c' n + ε n • y)))
          (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z₀)).almostComplexStructureAt
            (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- The datum with no neck is smooth on the whole plane, so its Hamiltonian vector fields are
  -- `C²` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := (univ : Set (ℝ × ℝ)))
    (fun _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) α
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto (U := D)
      (J := fun z ↦
        (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt)
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun x _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0 x).mono
        (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun x _ ↦ ((hX 1 x).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun x _ ↦ ((hX Complex.I x).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
      hc (fun z hz x _ v ↦ hJc z hz x v) (fun z hz x _ ↦ hLs z hz x)
      (fun z hz x _ ↦ hLt z hz x) (fun z _ ↦
        ⟨_, (h₀.cappedAlmostComplex J hJ 1 0
          (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩)
  refine ⟨κ, hκ, fun z₀ Ω R u v δ m r hΩ hΩD hΩq hz₀ hδ hr hR2 hu hfl hconc hv hm ↦ ?_⟩
  have hHs1 (p : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p)) :=
    (hHs p).of_le (by norm_num)
  have hu' (n : ℕ) := (hu n).comp (q.contDiff_realChart_endShift (R n - 1)).contMDiff
  -- Beyond the neck the translated solutions solve the Floer equation of the datum with no neck,
  -- and their energy over `Ω` is the energy of the solutions over the translated window.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD hz₀ hδ hr (fun n ↦ (hu' n).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hu' n).contMDiffOn.of_le (by simp))
        (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl)))
      (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH
        hHs1 (hR2 n) (hΩq y hy) ((hu n).mdifferentiable (by simp) _) (hfl n _))
      hconc hv hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, hhol, hκw, hwle⟩

/-- **A bubble at every bubbling point at the long-neck end of the capped comparison family.**
Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, with a compact
window `D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q` of the plane for
the three PSS planes, there are a threshold `δ > 0`, quanta `κ z > 0` for the pair of pants and
quanta `κ'_q z > 0` for the cap of the PSS plane at each end `q` with the following property. Let
`uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the
Floer equation of the comparison family at parameters `Rₖ ≥ 2` with `T < Rₖ + 1`, with integrable
symplectic area density and area `∫ uₖ^* ω ≤ A`, and let `Ω ⊆ D₀` and
`Ω'_q ⊆ D_q` be open windows as in that theorem. Then there are a subsequence `φ`, finite sets
`Z ⊆ Ω` and `Z'_q ⊆ Ω'_q` of bubbling points, limits `v` and `v'_q` and masses `m` and `m'_q` for
which all the conclusions of that theorem hold, and moreover:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the capped structure of neck
  length `T` frozen at `z`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to
  `w` locally uniformly through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and
  the mass `m z`;
* for each end `q`, every `z ∈ Z'_q` carries a bubble in the same sense for the translated maps
  `u_{φ n} ∘ χ_{q, φ n}`, holomorphic for the capped structure with no neck frozen at `z`, of area
  between `κ'_q z` and the mass `m'_q z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∃ (κ : ℝ × ℝ → ℝ) (κ' : Puncture → ℝ × ℝ → ℝ), (∀ z, 0 < κ z) ∧
      (∀ q z, 0 < κ' q z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T < R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
            (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω' q \ ↑(Z' q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v' q y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        ∀ q, ∀ z ∈ Z' q, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M),
          StrictMono ψ ∧ (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e ((u (φ (ψ n)) ∘
            realChart (q.endShift (R (φ (ψ n)) - 1))) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ' q z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' q z) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  -- The quanta of the four pieces are fixed with the data and the windows.
  obtain ⟨κ, hκ, hbub⟩ := exists_pos_forall_exists_rescale_lintegral_eval₂_le_pants hω h₀ hJ hJp
    hJs hH hHs T hD₀T he he_inj hc hJcT hLsT hLtT
  choose κ' hκ' hbub' using fun q ↦ exists_pos_forall_exists_rescale_lintegral_eval₂_le_cap hω h₀
    hJ hJp hJs hH hHs q he he_inj hc (hJc q) (hLs q) (hLt q)
  refine ⟨δ, hδ, κ, κ', hκ, hκ',
    fun Ω Ω' R u A hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hcap,
    hsum⟩ := h0 hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea
  refine ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hcap,
    hsum, fun z hz ↦ ?_, fun q z hz ↦ ?_⟩
  -- Small punctured discs about a bubbling point avoid the other bubbling points of its piece, so
  -- the energy density of the limit is integrable there, and the bubble is taken at the mass.
  · obtain ⟨r, hr, -, hrZ⟩ :=
      exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZ hz)
    exact hbub hΩ hΩD (hZ hz) hδ hr (fun k ↦ hR2 (φ k)) (fun k ↦ (hRT (φ k)).le)
      (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k)) (hconc z hz)
      (hvint.mono_set hrZ) (hm z hz)
  · obtain ⟨hZ', hconc', -, -, -, -, -, hvint', -, hm'⟩ := hcap q
    obtain ⟨r, hr, -, hrZ⟩ := exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff
      (hΩ' q) (Z' q).finite_toSet (hZ' hz)
    exact hbub' q (hΩ' q) (hΩ'D q) (hΩ'q q) (hZ' hz) hδ hr (fun k ↦ hR2 (φ k))
      (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k)) (hconc' z hz)
      (hvint'.mono_set hrZ) (hm' z hz)

/-- **A pseudoholomorphic sphere at every bubbling point at the long-neck end of the capped
comparison family.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, and if moreover
`ω` is closed and `M` Hausdorff, the conclusions of that theorem hold with each bubble replaced by a
sphere:

* every `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for the capped
  structure of neck length `T` frozen at `z`, to which the solutions rescaled at points `cₙ → z` by
  factors `εₙ → 0` converge locally uniformly through `e` on the plane, read in the real
  coordinates `y = (Re ζ, Im ζ)`; the symplectic area `ω(B)` of its class `B = b_*[S²]` in
  `π₂(M, b ∞)` lies between the quantum `κ z` and the mass `m z` lost at `z`;
* for each end `q`, every `z ∈ Z'_q` carries such a sphere for the translated maps
  `u_{φ n} ∘ χ_{q, φ n}`, pseudoholomorphic for the capped structure with no neck frozen at `z`,
  whose class has area between `κ'_q z` and `m'_q z`.

In particular every sphere bubbling off at this end has a class of positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_cappedComparison_longNeck
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∃ (κ : ℝ × ℝ → ℝ) (κ' : Puncture → ℝ × ℝ → ℝ), (∀ z, 0 < κ z) ∧
      (∀ q z, 0 < κ' q z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T < R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
            (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω' q \ ↑(Z' q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v' q y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)) b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ z) (m z)) ∧
        ∀ q, ∀ z ∈ Z' q, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M),
          StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e ((u (φ (ψ n)) ∘
            realChart (q.endShift (R (φ (ψ n)) - 1))) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
              Icc (κ' q z) (m' q z) := by
  obtain ⟨δ, hδ, κ, κ', hκ, hκ', h⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  refine ⟨δ, hδ, κ, κ', hκ, hκ',
    fun Ω Ω' R u A hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hcap,
    hsum, hbub, hbub'⟩ := h hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea
  refine ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hcap,
    hsum, fun z hz ↦ ?_, fun q z hz ↦ ?_⟩
  -- Each bubble is holomorphic for a frozen capped structure, smooth and uniformly tamed by `ω`.
  · exact hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
      (fun x ↦ hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
      (h₀.cappedAlmostComplex J hJ 1 T _).almostComplexStructureAt_apply he he_inj hc
      (hJcT z (hΩD (hZ hz))) (hκ z) (u := fun n ↦ u (φ n)) (k := (⊤ : ℕ∞)) (by simp) (hbub z hz)
  · exact hω.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hωc
      (fun x ↦ hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
      (h₀.cappedAlmostComplex J hJ 1 0 _).almostComplexStructureAt_apply he he_inj hc
      (hJc q z (hΩ'D q ((hcap q).1 hz))) (hκ' q z)
      (u := fun n ↦ u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) (k := (⊤ : ℕ∞)) (by simp)
      (hbub' q z hz)

end TauCeti.SmoothTwoForm.IsNondegenerate
