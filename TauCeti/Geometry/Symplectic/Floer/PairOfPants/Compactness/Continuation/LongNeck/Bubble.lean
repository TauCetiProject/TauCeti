/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Shift
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point at the long-neck end of the pair-of-pants continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞`, in a closed manifold `M`, smooth solutions of bounded topological energy
converge, along one subsequence, in `C¹` off finite sets of bubbling points: on a window `Ω` of the
truncation `S_T` of the pair of pants to a Floer solution `v` of the pair-of-pants data of `G`,
and, read through the translations `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q
(L_k q - c)` which move the neck of `q` to a fixed position `c`, on a window `Ω'_q` of each neck to
a Floer solution `v'_q` of the data with every neck at `c`. Every bubbling point carries a mass,
and the energies of the four limits and all the masses together are at most
`A + ∑ q, (B_q + Δ_q)`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Energy`).

This file proves that, along that same subsequence, every bubbling point of each of the four
pieces carries a bubble
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.Compatible`): along a further subsequence, the solutions of the
piece, rescaled at points `cₙ → z` by factors `εₙ → 0`, converge to a smooth plane
`w : ℝ × ℝ → M`, holomorphic for the structure of the limit datum frozen at `z` (the pair-of-pants
structure of `J₁` on the pair of pants, and the structure of the family with every neck at `c` on
the necks), whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `ν z > 0`, fixed with the data and
the windows before the sequence, and the mass lost at `z`.

The four pieces need one common subsequence, the one along which the masses are defined, so the
bubbles are taken at those masses, piece by piece, by the bubble at a mass point
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). On each compact window the structures of the limit datum
are uniformly tame and its Hamiltonian vector fields bounded, by the hypotheses of the energy
theorem, and each frozen structure is a smooth almost complex structure, a structure of the
continuation family at a fixed point of the pair of pants. On the truncation `S_T`, where the
solutions solve the equation of the pair-of-pants data of `G` once every neck is at `T` or beyond,
that structure is the one of the family with every neck at `T`.

When `σ` is closed and `M` Hausdorff, each bubble extends, by the removal of its singularity at
infinity, to a smooth map of the Riemann sphere, pseudoholomorphic for the frozen structure, whose
class in `π₂(M)` has symplectic area between the quantum and the mass lost at its bubbling point
(`exists_pos_forall_exists_sphereIntegral_mem_Icc_pantsContinuation_longNeck`, in the same
namespace, from
`IsNondegenerate.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le` in
`TauCeti.SmoothTwoForm`).

## Main results

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck`, in the
  namespace `TauCeti.SmoothTwoForm.Compatible`: the conclusions of the energy theorem at the
  long-neck end, and a bubble at every bubbling point of the pair of pants and of the three necks.
* `exists_pos_forall_exists_sphereIntegral_mem_Icc_pantsContinuation_longNeck`, in the same
  namespace: for closed `σ`, a pseudoholomorphic sphere at every such bubbling point, whose class
  has area between the quantum and the mass.

The bubble trees at these bubbling points are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Bubble.Tree`. The
Floer cylinders of the inner Hamiltonians that break off between the truncation and the translated
windows are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold TauCeti.ComplexManifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- **Bubbles for the structures of the continuation family with fixed neck positions.** Let `U` be
a window of `S` on which the structures of the family with every neck at `c₀` are uniformly tame,
and let `K_s`, `K_t` be data whose Hamiltonian vector fields are `C¹` in every chart over `U` and
bounded. Then there are quanta `ν z > 0` such that energy concentrating at a point `z₀` of an open
`Ω ⊆ U` along smooth solutions of the Floer equation of `K_s`, `K_t` for those structures, where
`z₀` carries a mass `m`, produces a bubble at `z₀` holomorphic for the structure of the family
with every neck at `c₀` frozen at `z₀`, of area between `ν z₀` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_continuationAlmostComplex
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (c₀ : ℝ) {U : Set (ℝ × ℝ)} (hUS : U ⊆ thricePuncturedSphereReal) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hXs : ∀ α, ContDiffOn ℝ 1 (σ.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 1 (σ.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ z (hz : z ∈ U), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c₀)
        ⟨equivRealProdCLM.symm z, hUS hz⟩ x v))
    (hLs : ∀ z ∈ U, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (Ks z) x)‖ ≤ L')
    (hLt : ∀ z ∈ U, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (Kt z) x)‖ ≤ L') :
    ∃ ν : ℝ × ℝ → ℝ, (∀ z, 0 < ν z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ (hz₀ : z₀ ∈ thricePuncturedSphereReal) ⦃Ω : Set (ℝ × ℝ)⦄
        ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄ ⦃δ m r : ℝ⦄,
      IsOpen Ω → Ω ⊆ U → z₀ ∈ Ω → 0 < δ → 0 < r →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c₀)
            ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (u n y))
          (σ.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, σ.floerEnergyDensity Ks Kt (u n) y) →
      IntegrableOn (σ.floerEnergyDensity Ks Kt v) (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, σ.floerEnergyDensity Ks Kt (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, σ.floerEnergyDensity Ks Kt v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c₀)
            ⟨equivRealProdCLM.symm z₀, hz₀⟩).almostComplexStructureAt (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (ν z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  classical
  have hω := h₀.isNondegenerate
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- The structures of the family with every neck at `c₀`, extended by `J₀` off `S`.
  let Jf : ℝ × ℝ → SmoothAlmostComplexStructure I M := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c₀)
        ⟨equivRealProdCLM.symm z, hz⟩
    else J₀
  have hJf (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      Jf z = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c₀)
        ⟨equivRealProdCLM.symm z, hz⟩ :=
    dite_eq_left hz
  obtain ⟨ν, hν, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto (U := U)
      (J := fun z ↦ (Jf z).almostComplexStructureAt) isCompact_univ (fun x _ ↦ he x)
      he_inj.injOn
      (fun x _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_of_eq_pairOfPantsContinuationAlmostComplex
        J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s (fun _ ↦ c₀) hJf x).mono
          (prod_mono hUS subset_rfl)).of_le one_le_two)
      (fun x _ ↦ hXs x) (fun x _ ↦ hXt x)
      (fun z hz x ↦ hω.tames_iff.1 (by
        rw [hJf z (hUS hz)]
        exact h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) x)
      hκ (fun z hz x _ v ↦ by
        simpa only [hJf z (hUS hz), IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJc z hz x v)
      (fun z hz x _ ↦ hLs z hz x) (fun z hz x _ ↦ hLt z hz x)
      (fun z _ ↦ ⟨Jf z, (Jf z).almostComplexStructureAt_apply⟩)
  refine ⟨ν, hν, fun z₀ hz₀ Ω u v δ m r hΩ hΩU hz₀Ω hδ hr hu hfl hconc hv hm ↦ ?_⟩
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, -, hhol, hνw, hwle⟩ :=
    hbub hΩ hΩU hz₀Ω hδ hr hu (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ σ.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hu n).of_le (by simp)) (fun α ↦ (hXs α).continuousOn.mono (prod_mono hΩU subset_rfl))
        (fun α ↦ (hXt α).continuousOn.mono (prod_mono hΩU subset_rfl)))
      (fun n y hy ↦ by rw [hJf y (hUS (hΩU hy))]; exact hfl n y _ hy) hconc hv hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, fun y ↦ by rw [hhol y, hJf z₀ hz₀], hνw, hwle⟩

/-- **Bubbles on the pair of pants at the long-neck end.** On a window `D₀` of the truncation
`S_T` on which the pair-of-pants structures of `J₁` are uniformly tame and the Hamiltonian vector
fields of the pair-of-pants perturbation of `G` bounded, there are quanta `ν z > 0` such that
energy concentrating at a point `z₀` of an open `Ω ⊆ D₀` along solutions of the continuation
family for neck positions `Lₖ` with `T ≤ Lₖ q` on every end, where `z₀` carries a mass `m`,
produces a bubble at `z₀` holomorphic for the pair-of-pants structure of `J₁` frozen at `z₀`, of
area between `ν z₀` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_pants (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (T : ℝ) {D₀ : Set (ℝ × ℝ)} (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJcT : ∀ z (hz : z ∈ D₀), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
        preimage_truncation_subset_thricePuncturedSphereReal T (hD₀T hz)⟩ x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L') :
    ∃ ν : ℝ × ℝ → ℝ, (∀ z, 0 < ν z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ (hz₀ : z₀ ∈ thricePuncturedSphereReal) ⦃Ω : Set (ℝ × ℝ)⦄
        ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄ ⦃δ m r : ℝ⦄,
      IsOpen Ω → Ω ⊆ D₀ → z₀ ∈ Ω → 0 < δ → 0 < r → (∀ k q, T ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
        (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.pairOfPantsAlmostComplex J₁ hJ₁
            ⟨equivRealProdCLM.symm z₀, hz₀⟩).almostComplexStructureAt (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (ν z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have hD₀S : D₀ ⊆ thricePuncturedSphereReal :=
    hD₀T.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- On `S_T` the structures of the family with every neck at `T` or beyond are the pair-of-pants
  -- structures of `J₁`.
  have hJT {L₀ : Puncture → ℝ} (hL₀ : ∀ q, T ≤ L₀ q) {z : ℝ × ℝ} (hzD : z ∈ D₀)
      (hz : z ∈ thricePuncturedSphereReal) :
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀ ⟨equivRealProdCLM.symm z, hz⟩ =
        h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩ :=
    h₀.pairOfPantsContinuationAlmostComplex_eq_pairOfPantsAlmostComplex_of_forall_le J₁ J₂ hJ₁ hJ₂
      fun q ↦ ((mem_truncation.1 (hD₀T hzD)).2.2 q).trans (hL₀ q)
  -- On `S` the Hamiltonian vector fields of the pair-of-pants perturbation are `C¹` in every chart.
  have hX (w : ℂ) (α : M) :=
    ((h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG hGs
      w α).mono (prod_mono hD₀S subset_rfl)).of_le one_le_two
  obtain ⟨ν, hν, hbub⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_continuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂
      hJ₁p hJ₂p hJ₁s hJ₂s T hD₀S (hX 1) (hX Complex.I) he he_inj hκ
      (fun z hz x v ↦ by rw [hJT (fun _ ↦ le_rfl) hz]; exact hJcT z hz x v) hLsT hLtT
  refine ⟨ν, hν, fun z₀ hz₀ Ω L u v δ m r hΩ hΩD hz₀Ω hδ hr hLT hu hfl hconc hv hm ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hD₀S
  -- On `S_T` the solutions solve the Floer equation of the pair-of-pants data, whose energy
  -- densities are those of the continuation data there.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, hhol, hνw, hwle⟩ :=
    hbub hz₀ hΩ hΩD hz₀Ω hδ hr (fun n ↦ (hu n).mono hΩS)
      (fun n y hy hyΩ ↦ by
        have h := hfl n y hy
        rwa [hJT (hLT n) (hΩD hyΩ) hy, ← hJT (fun _ ↦ le_rfl) (hΩD hyΩ) hy,
          σ.perturbedMFDeriv_congr_perturbation _
            (Ks' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (Kt' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation (hLT n)
              (hD₀T (hΩD hyΩ)) 1)
            (pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation (hLT n)
              (hD₀T (hΩD hyΩ)) Complex.I)] at h)
      hconc hv hm
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hconv, hw, fun y ↦ ?_, hνw, hwle⟩
  rw [hhol y, hJT (fun _ ↦ le_rfl) (hΩD hz₀Ω) hz₀]

/-- **Bubbles on a neck at the long-neck end.** For an end `q`, a position `c` of the necks and a
window `D` of points whose signed longitudinal coordinate on `q` is at least `2`, on which the
structures of the family with every neck at `c` are uniformly tame and the Hamiltonian vector fields
of the datum with every neck at `c` bounded, there are quanta `ν z > 0` such that energy
concentrating at a point `z₀` of an open `Ω ⊆ D` along the translations `uₖ ∘ χ_{q,k}` of
solutions of the continuation family for neck positions `Lₖ` with `c ≤ Lₖ q`, where `z₀` carries
a mass `m`, produces a bubble at `z₀` holomorphic for the structure of the family with every neck
at `c` frozen at `z₀`, of area between `ν z₀` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_neck (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (q : Puncture) (c : ℝ)
    {D : Set (ℝ × ℝ)}
    (hDq : ∀ w ∈ D, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ w (hw : w ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        ⟨equivRealProdCLM.symm w,
          q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w hw))⟩
        x v))
    (hLs : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
    (hLt : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
        x)‖ ≤ L') :
    ∃ ν : ℝ × ℝ → ℝ, (∀ z, 0 < ν z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ (hz₀ : z₀ ∈ thricePuncturedSphereReal) ⦃Ω : Set (ℝ × ℝ)⦄
        ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄ ⦃δ m r : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → z₀ ∈ Ω → 0 < δ → 0 < r → (∀ k, c ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I)
        (u n ∘ realChart (q.endShift (L n q - c))) y) →
      IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I) v)
        (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (u n ∘ realChart (q.endShift (L n q - c))) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly
          (fun n y ↦ e ((u (ψ n) ∘ realChart (q.endShift (L (ψ n) q - c))) (c' n + ε n • y)))
          (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
            ⟨equivRealProdCLM.symm z₀, hz₀⟩).almostComplexStructureAt
            (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (ν z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have hDS : D ⊆ thricePuncturedSphereReal := fun w hw ↦
    q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w hw))
  have hGs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G r)) :=
    (hGs r).of_le (by norm_num)
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  -- On `S` the Hamiltonian vector fields of the datum with every neck at `c` are `C¹` in every
  -- chart.
  have hX (w : ℂ) (α : M) :=
    (IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsContinuationPerturbation
      h₀.isNondegenerate (n := 1) hG hH (fun r ↦ (hGs r).of_le (by norm_num))
      (fun r ↦ (hHs r).of_le (by norm_num)) (fun _ ↦ c) w α).mono (prod_mono hDS subset_rfl)
  obtain ⟨ν, hν, hbub⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_continuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂
      hJ₁p hJ₂p hJ₁s hJ₂s c hDS (hX 1) (hX Complex.I) he he_inj hκ hJc hLs hLt
  refine ⟨ν, hν, fun z₀ hz₀ Ω L u v δ m r hΩ hΩD hz₀Ω hδ hr hLc hu hfl hconc hv hm ↦ ?_⟩
  -- The translations `χₖ` carry `D` into `S`, and beyond the neck the translated solutions solve
  -- the Floer equation of the datum with every neck at `c`.
  have hχS (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :=
    q.realChart_endShift_mem_thricePuncturedSphereReal (sub_nonneg.2 (hLc k))
      (two_pos.trans_le (hDq w hw))
  refine hbub hz₀ hΩ hΩD hz₀Ω hδ hr
    (fun k ↦ (hu k).comp (q.contDiff_realChart_endShift _).contMDiff.contMDiffOn
      fun w hw ↦ hχS k (hΩD hw))
    (fun n y hy hyΩ ↦ ?_) hconc hv hm
  have h := hfl n _ (hχS n (hΩD hyΩ))
  rw [pairOfPantsContinuationAlmostComplex_realChart_endShift h₀ J₁ J₂ hJ₁ hJ₂ (hLc n)
    (hDq y (hΩD hyΩ)) hy] at h
  exact σ.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation hG hH
    hGs1 hHs1 (hLc n) (hDq y (hΩD hyΩ)) (((hu n).contMDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hχS n (hΩD hyΩ)))).mdifferentiableAt
        (by simp)) h

section LongNeckBubble

variable
  (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
  (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
  (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
  (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₁ q p.1).toEndomorphism p.2)))
  (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J₂ q p.1).toEndomorphism p.2)))
  (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
  (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
  {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
  (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (T c : ℝ) {D₀ : Set (ℝ × ℝ)}
  {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
  (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
  (hDq : ∀ q, ∀ w ∈ D q, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
  (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
  (hJcT : ∀ z (hz : z ∈ D₀), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
    σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
      preimage_truncation_subset_thricePuncturedSphereReal T (hD₀T hz)⟩ x v))
  (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
    (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
  (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
    (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L')
  (hJc : ∀ q, ∀ w (hw : w ∈ D q), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
    σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
      ⟨equivRealProdCLM.symm w,
        q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq q w hw))⟩
      x v))
  (hLs : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
    pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
  (hLt : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
    pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
      x)‖ ≤ L')

include h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj
  hκ hJcT hLsT hLtT hJc hLs hLt


/-- **A bubble at every bubbling point at the long-neck end of the pair-of-pants continuation
family.** Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck`, with a compact
window `D₀` of the truncation `S_T` of the pair of pants and, for a position `c` of the necks,
compact windows `D_q` of points whose signed longitudinal coordinate on the end `q` is at least
`2`, there are a threshold `δ > 0`, quanta `ν z > 0` for the pair of pants and quanta `ν'_q z > 0`
for the neck of each end `q` with the following property. Let `uₖ` be smooth solutions of the
continuation family for neck positions `Lₖ` with `T ≤ Lₖ q`, `c ≤ Lₖ q` and `T < Lₖ q - c + 2` on
every end, with topological energy at most `A`, and let `Ω ⊆ D₀` and `Ω'_q ⊆ D_q` be open. Then
there are a subsequence `φ`, finite sets `Z ⊆ Ω` and `Z'_q ⊆ Ω'_q` of bubbling points, limits `v`
and `v'_q` and masses `m` and `m'_q` for which all the conclusions of that theorem hold, and
moreover:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the pair-of-pants structure of
  `J₁` frozen at `z`, such that the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w`
  locally uniformly through `e`, and the area `∫ σ(∂ₛw, ∂ₜw)` of `w` lies between `ν z` and the
  mass `m z`;
* for each end `q`, every `z ∈ Z'_q` carries a bubble in the same sense for the translated maps
  `u_{φ n} ∘ χ_{q, φ n}`, holomorphic for the structure of the family with every neck at `c` frozen
  at `z`, of area between `ν'_q z` and the mass `m'_q z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck :
    ∃ δ > 0, ∃ (ν : ℝ × ℝ → ℝ) (ν' : Puncture → ℝ × ℝ → ℝ), (∀ z, 0 < ν z) ∧
      (∀ q z, 0 < ν' q z) ∧ ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ →
      (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) → (∀ k q, T ≤ L k q) → (∀ k q, c ≤ L k q) →
      (∀ k q, T < L k q - c + 2) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω \ ↑Z →
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
              ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω' q \ ↑(Z' q) →
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
                ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v' q y))
              (σ.perturbedMFDeriv
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x Complex.I)
                (v' q) y).toLinearMap) ∧
          IntegrableOn (σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z →
          ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.pairOfPantsAlmostComplex J₁ hJ₁
              ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (ν z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        ∀ q z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z' q →
          ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e ((u (φ (ψ n)) ∘
            realChart (q.endShift (L (φ (ψ n)) q - c))) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
              ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (ν' q z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ σ (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' q z) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj hκ hJcT hLsT
      hLtT hJc hLs hLt
  -- The quanta of the four pieces are fixed with the data and the windows.
  obtain ⟨ν, hν, hbub⟩ := exists_pos_forall_exists_rescale_lintegral_eval₂_le_pants (H := H) h₀ J₁
    J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hGs T hD₀T he he_inj hκ hJcT hLsT hLtT
  choose ν' hν' hbub' using fun q ↦ exists_pos_forall_exists_rescale_lintegral_eval₂_le_neck h₀
    J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs q c (hDq q) he he_inj hκ (hJc q)
    (hLs q) (hLt q)
  refine ⟨δ, hδ, ν, ν', hν, hν',
    fun Ω Ω' L u x A hΩ hΩD hΩ' hΩ'D hLT hLc hTc hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hneck,
    hsum⟩ := h0 hΩ hΩD hΩ' hΩ'D hLT hLc hTc hu hfl hx harea htop
  refine ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hneck,
    hsum, fun z hzS hz ↦ ?_, fun q z hzS hz ↦ ?_⟩
  -- Small punctured discs about a bubbling point avoid the other bubbling points of its piece, so
  -- the energy density of the limit is integrable there, and the bubble is taken at the mass.
  · obtain ⟨r, hr, -, hrZ⟩ :=
      exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZ hz)
    exact hbub hzS hΩ hΩD (hZ hz) hδ hr (fun k ↦ hLT (φ k)) (fun k ↦ hu (φ k))
      (fun k ↦ hfl (φ k)) (hconc z hz) (hvint.mono_set hrZ) (hm z hz)
  · obtain ⟨hZ', hconc', -, -, -, -, -, hvint', -, hm'⟩ := hneck q
    obtain ⟨r, hr, -, hrZ⟩ := exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff
      (hΩ' q) (Z' q).finite_toSet (hZ' hz)
    exact hbub' q hzS (hΩ' q) (hΩ'D q) (hZ' hz) hδ hr (fun k ↦ hLc (φ k) q) (fun k ↦ hu (φ k))
      (fun k ↦ hfl (φ k)) (hconc' z hz) (hvint'.mono_set hrZ) (hm' z hz)

/-- **A pseudoholomorphic sphere at every bubbling point at the long-neck end of the pair-of-pants
continuation family.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck`, and if moreover
`σ` is closed and `M` Hausdorff, the conclusions of that theorem hold with each bubble replaced by a
sphere:

* every `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for the
  pair-of-pants structure of `J₁` frozen at `z`, to which the solutions rescaled at points
  `cₙ → z` by factors `εₙ → 0` converge locally uniformly through `e` on the plane, read in the
  real coordinates `y = (Re ζ, Im ζ)`; the symplectic area `σ(B)` of its class `B = b_*[S²]` in
  `π₂(M, b ∞)` lies between the quantum `ν z` and the mass `m z` lost at `z`;
* for each end `q`, every `z ∈ Z'_q` carries such a sphere for the translated maps
  `u_{φ n} ∘ χ_{q, φ n}`, pseudoholomorphic for the structure of the family with every neck at `c`
  frozen at `z`, whose class has area between `ν'_q z` and `m'_q z`.

In particular every sphere bubbling off at this end has a class of positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_pantsContinuation_longNeck [T2Space M]
    (hσc : σ.IsClosed) :
    ∃ δ > 0, ∃ (ν : ℝ × ℝ → ℝ) (ν' : Puncture → ℝ × ℝ → ℝ), (∀ z, 0 < ν z) ∧
      (∀ q z, 0 < ν' q z) ∧ ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ →
      (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) → (∀ k q, T ≤ L k q) → (∀ k q, c ≤ L k q) →
      (∀ k q, T < L k q - c + 2) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω \ ↑Z →
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
              ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y (hy : y ∈ thricePuncturedSphereReal), y ∈ Ω' q \ ↑(Z' q) →
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
              ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
                ⟨equivRealProdCLM.symm y, hy⟩).almostComplexStructureAt (v' q y))
              (σ.perturbedMFDeriv
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                  (equivRealProdCLM.symm z) x Complex.I)
                (v' q) y).toLinearMap) ∧
          IntegrableOn (σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
                (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
              (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z →
          ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩) b ∧
          sphereIntegral σ.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (ν z) (m z)) ∧
        ∀ q z (hz : z ∈ thricePuncturedSphereReal), z ∈ Z' q →
          ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e ((u (φ (ψ n)) ∘
            realChart (q.endShift (L (φ (ψ n)) q - c))) (c' n + ε n • y)))
            (fun y ↦ e (b (equivRealProdCLM.symm y : ℂ))) atTop ∧
          ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
              ⟨equivRealProdCLM.symm z, hz⟩) b ∧
          sphereIntegral σ.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈
              Icc (ν' q z) (m' q z) := by
  have hσ := h₀.isNondegenerate
  obtain ⟨δ, hδ, ν, ν', hν, hν', h⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj hκ hJcT hLsT
      hLtT hJc hLs hLt
  refine ⟨δ, hδ, ν, ν', hν, hν',
    fun Ω Ω' L u x A hΩ hΩD hΩ' hΩ'D hLT hLc hTc hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hneck,
    hsum, hbub, hbub'⟩ := h hΩ hΩD hΩ' hΩ'D hLT hLc hTc hu hfl hx harea htop
  refine ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hneck,
    hsum, fun z hzS hz ↦ ?_, fun q z hzS hz ↦ ?_⟩
  -- Each bubble is holomorphic for a frozen structure of the family, smooth and uniformly tamed by
  -- `σ`.
  · exact hσ.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hσc
      (fun x ↦ hσ.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J₁ hJ₁ _) x)
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ _).almostComplexStructureAt_apply he he_inj hκ
      (fun x w ↦ by
        simpa only [IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
          hJcT z (hΩD (hZ hz)) x w)
      (hν z) (u := fun n ↦ u (φ n)) (k := (⊤ : ℕ∞)) (by simp) (hbub z hzS hz)
  · exact hσ.exists_rescale_sphereIntegral_mem_Icc_of_mul_norm_mvfderiv_sq_le hσc
      (fun x ↦ hσ.tames_iff.1
        (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c) _) x)
      (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        _).almostComplexStructureAt_apply he he_inj hκ
      (fun x w ↦ by
        simpa only [IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
          hJc q z (hΩ'D q ((hneck q).1 hz)) x w)
      (hν' q z) (u := fun n ↦ u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))
      (k := (⊤ : ℕ∞)) (by simp) (hbub' q z hzS hz)

end LongNeckBubble

end TauCeti.SmoothTwoForm.Compatible
