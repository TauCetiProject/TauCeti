/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Regularity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The energy of the limits at the long-neck end of the pair-of-pants continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data and a continuation
cylinder on each end. In a closed manifold `M`, solutions of topological energy at most `A`
converge in `C¹` off finitely many bubbling points, on a window `Ω` of the truncation `S_T` of the
pair of pants to a Floer solution `v` of the pair-of-pants data of `G`, and, read through the
translations `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L_k q - c)` which move
the neck of `q` to a fixed position `c`, on a window `Ω'_q` of each neck to a Floer solution `v'_q`
of the data with every neck at `c`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Regularity`).

This file proves that no energy is created at the long-neck end: along a further subsequence, the
four limits have finite energy, every bubbling point of each piece carries a mass at least the
bubbling threshold `δ`, and the energies of the four limits off their bubbling points and all the
masses together are at most `A + ∑ q, (B_q + Δ_q)`, the bound that the energy identity of the
family gives every solution of topological energy at most `A`, for `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.Compatible`). Finite energy is the hypothesis under which the
ends of the limits are analysed, and the joint bound is the energy bookkeeping of the broken
configuration.

The joint bound needs the four windows to be disjoint in the domain of each solution. They are once
`T < L_k q - c + 2` on every end: a point of `Ω'_q` has signed longitudinal coordinate at least `2`
on the end `q`, so its translate by `χ_{q,k}` has signed longitudinal coordinate at least
`L_k q - c + 2 > T` on it
(`TauCeti.ThricePuncturedSphere.Puncture.endSign_mul_re_endCoord_endShift`), hence lies outside
`S_T`, and has nonpositive signed longitudinal coordinate on every other end
(`TauCeti.ThricePuncturedSphere.pairwise_disjoint_elim_image_realChart_endShift`). The energy of
`u_k ∘ χ_{q,k}` over `Ω'_q` is the energy of `u_k` over `χ_{q,k}(Ω'_q)`
(`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift_pantsContinuation`), so the
energies of the four pieces together are at most the energy of `u_k` over `S`
(`setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le_pantsContinuation`), and the
energy accounting for finitely many sequences of densities with a joint bound
(`TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le`)
applies, in its `_of_concentration` form giving masses at least `δ` at the bubbling points.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le_pantsContinuation`: the
  energies of a solution over a window of `S_T` and over translated windows of the three necks are
  together at most its energy bound `A + ∑ q, (B_q + Δ_q)`.
* `exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck`: the limits
  at the long-neck end have finite energy, with masses at the bubbling points, and no energy is
  created by the four pieces together.

The parts of the ends between the truncation and the translated windows, where Floer cylinders of
the inner Hamiltonians break off, and the bubbles at the bubbling points are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points and Theorem 4.6.1, the convergence of the energy densities)
  and Section 10.9 (gluing and the limits of glued domains).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart realChart_injective)

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **The pieces of a solution at the long-neck end carry at most its energy.** Let `u` be a
solution of the Floer equation of the continuation family for neck positions `L` with `T ≤ L q`,
`c ≤ L q` and `T < L q - c + 2` on every end, as in
`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`, with topological energy
`∫_S u^*σ + ∑ q, ±∫₀¹ H_q(t, x_q t) dt` at most `A`. Let `Ω ⊆ S_T` be measurable, and for each end
`q` let `Ω'_q` be measurable, made of points with signed longitudinal coordinate at least `2` on
the end `q`. Then the energy of `u` over `Ω` for the pair-of-pants perturbation of the inner
Hamiltonians `G` and the energies over `Ω'_q` of the translated maps `u ∘ χ_q`, for
`χ_q = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)`, for the datum with every neck
at `c`, are together at most `A + ∑ q, (B_q + Δ_q)`. The windows `Ω` and `χ_q(Ω'_q)` are
disjoint: `χ_q(Ω'_q)` lies on the part `±s ≥ L q - c + 2 > T` of the end `q`. -/
theorem setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {T c : ℝ} {L : Puncture → ℝ}
    (hLT : ∀ q, T ≤ L q) (hLc : ∀ q, c ≤ L q) (hTL : ∀ q, T < L q - c + 2) {Ω : Set (ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {Ω' : Puncture → Set (ℝ × ℝ)} (hΩ' : ∀ q, MeasurableSet (Ω' q))
    (hΩ'q : ∀ q, ∀ w ∈ Ω' q, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hint : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    (∫ y in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u y) +
      ∑ q, ∫ y in Ω' q, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (L q - c))) y ≤ A + ∑ q, (B q + Δ q) := by
  -- The window `Ω` and the translated windows `χ_q(Ω'_q)` are disjoint measurable subsets of `S`.
  set U : Option Puncture → Set (ℝ × ℝ) := fun i ↦ i.elim Ω fun q ↦
    realChart (q.endShift (L q - c)) '' Ω' q
  have hUS (i : Option Puncture) : U i ⊆ thricePuncturedSphereReal := by
    rcases i with _ | q
    · exact hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
      exact q.endShift_ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (sub_nonneg.2 (hLc q))
        (two_pos.trans_le (hΩ'q q w hw))
  have hUm (i : Option Puncture) : MeasurableSet (U i) := by
    rcases i with _ | q
    · exact hΩ
    · exact (hΩ' q).image_of_continuousOn_injOn
        (q.contDiff_realChart_endShift (L q - c) (n := 0)).continuous.continuousOn
        (realChart_injective (q.endShift_injective _)).injOn
  have hUd := pairwise_disjoint_elim_image_realChart_endShift
    (fun q ↦ by linarith [hLc q]) hTL hΩT hΩ'q
  have hsplit := integral_iUnion_fintype hUm hUd fun i ↦ hint.mono_set (hUS i)
  rw [Fintype.sum_option] at hsplit
  -- On `Ω ⊆ S_T` the energy density is that of the continuation datum, and the energy of `u ∘ χ_q`
  -- over `Ω'_q` is the energy of `u` over its translated window.
  have hpants_eq : ∫ y in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u y =
      ∫ y in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) u y :=
    setIntegral_congr_fun hΩ fun y hy ↦
      (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation hLT u
        (hΩT hy)).symm
  have hneck_eq (q : Puncture) :
      ∫ y in Ω' q, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (L q - c))) y =
      ∫ y in U (some q), σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) u y :=
    (σ.integral_floerEnergyDensity_image_endShift_pantsContinuation hG hH hGs hHs (hLc q) (hΩ' q)
      (hΩ'q q) fun w hw ↦ (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
        (hUS (some q) ⟨w, hw, rfl⟩))).mdifferentiableAt one_ne_zero).symm
  rw [hpants_eq, Finset.sum_congr rfl fun q _ ↦ hneck_eq q]
  exact hsplit.symm.trans_le (setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le
    h₀ J₁ J₂ hJ₁ hJ₂ hG hH hGs hHs hGB hHB hΔ hu hx hint harea hfl htop (iUnion_subset hUS))

/-- **The pair-of-pants piece.** On an open window `Ω` of the truncation `S_T`, solutions of the
continuation family for neck positions at `T` or beyond have nonnegative and integrable energy
densities for the pair-of-pants perturbation of the inner Hamiltonians `G`, and these converge
locally uniformly off a finite set `Z` where the solutions converge in `C¹`. -/
private theorem floerEnergyDensity_nonneg_integrableOn_tendsto_pairOfPantsPiece
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (hG : ∀ q, Periodic (G q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {T : ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {L : ℕ → Puncture → ℝ} (hLT : ∀ k q, T ≤ L k q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
        Complex.I) (u k)) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hvC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z))
    (hv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (Ω \ ↑Z))
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    (∀ k, ∀ y ∈ Ω, 0 ≤ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) y) ∧
    (∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k)) Ω) ∧
    TendstoLocallyUniformlyOn (fun k ↦ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k))
      (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
      atTop (Ω \ ↑Z) := by
  have hω := h₀.isNondegenerate
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- On `S_T` the energy density of the continuation datum is that of the pair-of-pants datum.
  have heq (k : ℕ) {y : ℝ × ℝ} (hy : y ∈ Ω) :=
    σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G) (H := H)
      (hLT k) (u k) (hΩT hy)
  have hX (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG hGs w α).continuousOn
  refine ⟨fun k y hy ↦ (floerEnergyDensity_nonneg hω
      (hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
      (hfl k y (hΩS hy))).trans_eq (heq k hy),
    fun k ↦ ((hint k).mono_set hΩS).congr_fun (fun y hy ↦ heq k hy) hΩ.measurableSet, ?_⟩
  exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
    (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans hΩS)
    (fun n y hy ↦ (((hu n).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hΩS hy.1))).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt)
    (fun _ ↦ mapsTo_univ _ _) hvC (mapsTo_univ _ _) hv fun α _ ↦ hvd α

/-- **The neck piece.** On an open window `Ω'` of a compact set `D` of points whose signed
longitudinal coordinate on the end `q` is at least `2`, the solutions of the continuation family
for neck positions `L_k q ≥ c`, translated by `χ_k = TauCeti.ThricePuncturedSphere.Puncture.endShift
q (L_k q - c)`, have nonnegative and integrable energy densities for the datum with every neck at
`c`, and these converge locally uniformly off a finite set `Z'` where the translated solutions
converge in `C¹`. -/
private theorem floerEnergyDensity_nonneg_integrableOn_tendsto_neckPiece
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (q : Puncture) (c : ℝ)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDq : ∀ w ∈ D, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {Ω' : Set (ℝ × ℝ)}
    (hΩ' : IsOpen Ω') (hΩ'D : Ω' ⊆ D) {L : ℕ → Puncture → ℝ} (hLc : ∀ k, c ≤ L k q)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    {Z' : Finset (ℝ × ℝ)} {v' : ℝ × ℝ → M} (hvC' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z'))
    (hv' : TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u n ∘ realChart (q.endShift (L n q - c))))
      (e ∘ v') atTop (Ω' \ ↑Z'))
    (hvd' : ∀ α, TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u n ∘ realChart (q.endShift (L n q - c)))))
      (fderiv ℝ (extChartAt I α ∘ v')) atTop ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) :
    (∀ k, ∀ y ∈ Ω', 0 ≤ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
        Complex.I) (u k ∘ realChart (q.endShift (L k q - c))) y) ∧
    (∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
        Complex.I) (u k ∘ realChart (q.endShift (L k q - c)))) Ω') ∧
    TendstoLocallyUniformlyOn (fun k ↦ σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
        Complex.I) (u k ∘ realChart (q.endShift (L k q - c))))
      (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
          (equivRealProdCLM.symm z) x Complex.I) v')
      atTop (Ω' \ ↑Z') := by
  have hω := h₀.isNondegenerate
  have hS (w : ℝ × ℝ) (hw : w ∈ D) : w ∈ thricePuncturedSphereReal :=
    q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w hw))
  -- The translations `χ_k` carry `D` into `S`, where the solutions are differentiable.
  have hχS (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :
      realChart (q.endShift (L k q - c)) w ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart]
    exact q.endShift_ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (sub_nonneg.2 (hLc k))
      (two_pos.trans_le (hDq w hw))
  have hud (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u k) (realChart (q.endShift (L k q - c)) w) :=
    ((hu k).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds (hχS k hw))).mdifferentiableAt
      one_ne_zero
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0)
    (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsContinuationPerturbation (n := 0 + 1) hG hH hGs
      hHs (fun _ ↦ c) hz x w) α).continuousOn
  refine ⟨fun k y hy ↦ ?_, fun k ↦
    (integrableOn_floerEnergyDensity_comp_realChart_endShift_pantsContinuation hω hG hH hGs hHs c
      (sub_nonneg.2 (hLc k)) hD hDq (hu k)).mono_set hΩ'D, ?_⟩
  · -- The translated solution solves the Floer equation of the datum with every neck at `c`.
    have h := hfl k _ (hχS k (hΩ'D hy))
    rw [pairOfPantsContinuationAlmostComplex_realChart_endShift h₀ J₁ J₂ hJ₁ hJ₂ (hLc k)
      (hDq y (hΩ'D hy)) (hS y (hΩ'D hy))] at h
    exact floerEnergyDensity_nonneg hω
      (hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
      (σ.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation hG hH hGs
        hHs (hLc k) (hDq y (hΩ'D hy)) (hud k (hΩ'D hy)) h)
  · exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α)
      (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
      (hΩ'.sdiff Z'.finite_toSet.isClosed) (fun w hw ↦ hS w (hΩ'D hw.1))
      (fun n y hy ↦ ((hud n (hΩ'D hy.1)).comp y ((q.contDiff_realChart_endShift _
        (n := 1)).contMDiff.mdifferentiable one_ne_zero y)).mdifferentiableWithinAt)
      (fun _ ↦ mapsTo_univ _ _) hvC' (mapsTo_univ _ _) hv' fun α _ ↦ hvd' α

/-- **No energy is created at the long-neck end of the pair-of-pants continuation family.** Under
the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_longNeck`, with a
compact window `D₀` of the truncation `S_T` of the pair of pants and, for a position `c` of the
necks, compact windows `D_q` of points whose signed longitudinal coordinate on the end `q` is at
least `2`, there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of
the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q`, `c ≤ Lₖ q` and
`T < Lₖ q - c + 2` on every end, whose end loops converge pointwise to loops `xₖ q`, whose Floer
energy and symplectic area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Let `Ω ⊆ D₀` and `Ω'_q ⊆ D_q` be open.
Then along a single subsequence `φ`:

* the maps `u_{φ n}` converge in `C¹` on `Ω` off a finite set `Z` to a map `v`, which solves there
  the Floer equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation G` of
  the inner Hamiltonians, for the pair-of-pants structure of `J₁`; every disc about a point of `Z`
  eventually carries energy at least `δ`, the energy density of `v` is integrable on `Ω \ Z`, and
  every `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energy of `u_{φ n}` over `B_ε(z)`
  converges to `m z` plus the energy of `v` over the punctured disc;
* for each end `q`, the translated maps `u_{φ n} ∘ χ_{q, φ n}`, for the translations
  `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Lₖ q - c)`, converge in `C¹` on
  `Ω'_q` off a finite set `Z'_q` to a map `v'_q`, which solves there the Floer equation of the datum
  with every neck at `c`, for the structure of the family with every neck at `c`; with
  concentration of energy `δ` at the points of `Z'_q`, energy density of `v'_q` integrable on
  `Ω'_q \ Z'_q`, and masses `m'_q z ≥ δ` at the points of `Z'_q` in the same sense;
* the energies of `v` off `Z` and of the `v'_q` off `Z'_q`, together with all the masses, are at
  most `A + ∑ q, (B_q + Δ_q)`.

Convergence in `C¹` means: locally uniformly after applying `e`, pointwise in `M`, and with the
derivatives of the coordinate expressions in the chart at every `α ∈ M` converging locally
uniformly where the limit lies in the source of the chart. In particular `#Z * δ` and every
`#Z'_q * δ` are at most `A + ∑ q, (B_q + Δ_q)`. -/
theorem exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_pantsContinuation_longNeck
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
        x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄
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
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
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
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + ∑ q, (B q + Δ q) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_pantsContinuation_longNeck
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T c hD₀ hD₀T hD hDq he he_inj
      hκ hJcT hLsT hLtT hJc hLs hLt
  refine ⟨δ, hδ, fun Ω Ω' L u x A hΩ hΩD hΩ' hΩ'D hLT hLc hTL hu hfl hx hint harea htop ↦ ?_⟩
  -- `C¹` convergence on the pair of pants and on the three necks, along one subsequence `Φ`, with
  -- energy `δ` concentrating at the bubbling points.
  obtain ⟨Φ, Z, Z', v, v', hΦ, hZ, -, hconc, hvC, hv, hvp, hvd, hvfl, hneck⟩ :=
    h0 hΩ hΩD hΩ' hΩ'D hLT hLc hu hfl hx hint harea htop
  choose hZ' _hcard' hconc' hvC' hv' hvp' hvd' hvfl' using hneck
  have hGs1 (r : Puncture) := (hGs r).of_le (m := 1) (by norm_num)
  have hHs1 (r : Puncture) := (hHs r).of_le (m := 1) (by norm_num)
  have hu1 (k : ℕ) := (hu k).of_le (m := 1) (by norm_cast)
  -- Nonnegativity, integrability and convergence of the energy densities on each piece.
  obtain ⟨hPn, hPi, hPt⟩ := floerEnergyDensity_nonneg_integrableOn_tendsto_pairOfPantsPiece h₀ J₁
    J₂ hJ₁ hJ₂ hG hGs he he_inj hΩ (hΩD.trans hD₀T) (fun n ↦ hLT (Φ n)) (fun n ↦ hu1 (Φ n))
    (fun n ↦ hfl (Φ n)) (fun n ↦ hint (Φ n)) hvC hv hvd
  choose hCn hCi hCt using fun q ↦ floerEnergyDensity_nonneg_integrableOn_tendsto_neckPiece h₀ J₁
    J₂ hJ₁ hJ₂ hG hH hGs1 hHs1 q c (hD q) (hDq q) he he_inj (hΩ' q) (hΩ'D q)
    (fun n ↦ hLc (Φ n) q) (fun n ↦ hu1 (Φ n)) (fun n ↦ hfl (Φ n)) (hvC' q) (hv' q) (hvd' q)
  -- The energy accounting for the four pieces together, indexed by `Option Puncture`: `none` for
  -- the pair of pants and `some q` for the neck at `q`, read through the translation `χ_q`.
  let P (w : ℝ × ℝ → M) := σ.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) w
  let C (w : ℝ × ℝ → M) := σ.floerEnergyDensity
    (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
      Complex.I) w
  obtain ⟨ψ, M', hψ, hfint, hconcψ, hδM, hmass, hsum⟩ := (
  exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le_of_concentration
      (μ := volume) (E := A + ∑ q, (B q + Δ q)) (W := fun i : Option Puncture ↦ i.elim Ω Ω')
      (Z := fun i : Option Puncture ↦ i.elim Z Z')
      (e := fun (i : Option Puncture) n ↦
        i.elim (P (u (Φ n))) fun q ↦ C (u (Φ n) ∘ realChart (q.endShift (L (Φ n) q - c))))
      (f := fun i : Option Puncture ↦ i.elim (P v) fun q ↦ C (v' q))
      (by rintro (_ | q); exacts [hΩ, hΩ' q]) (by rintro (_ | q); exacts [hZ, hZ' q])
      (by rintro (_ | q); exacts [hPn, hCn q]) (by rintro (_ | q); exacts [hPi, hCi q])
      (fun n ↦ by
        rw [Fintype.sum_option]
        exact setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le_pantsContinuation
          h₀ J₁ J₂ hJ₁ hJ₂ hG hH hGs1 hHs1 hGB hHB hΔ (hLT _) (hLc _) (hTL _) hΩ.measurableSet
          (hΩD.trans hD₀T) (fun q ↦ (hΩ' q).measurableSet) (fun q w hw ↦ hDq q w (hΩ'D q hw))
          (hu1 _) (hx _) (hint _) (harea _) (hfl _) (htop _))
      (by rintro (_ | q); exacts [hPt, hCt q]) (by rintro (_ | q); exacts [hconc, hconc' q]))
  rw [Fintype.sum_option] at hsum
  have hψt := hψ.tendsto_atTop
  exact ⟨Φ ∘ ψ, Z, Z', v, v', M' none, fun q ↦ M' (some q), hΦ.comp hψ, hZ, hconcψ none, hvC,
    (hv.comp_tendsto hψt :), fun z hz ↦ (hvp z hz).comp hψt, fun α ↦ ((hvd α).comp_tendsto hψt :),
    hvfl, hfint none, hδM none, hmass none,
    fun q ↦ ⟨hZ' q, hconcψ (some q), hvC' q, ((hv' q).comp_tendsto hψt :),
      fun z hz ↦ (hvp' q z hz).comp hψt, fun α ↦ ((hvd' q α).comp_tendsto hψt :), hvfl' q,
      hfint (some q), hδM (some q), hmass (some q)⟩, hsum⟩

end TauCeti.SmoothTwoForm.Compatible
