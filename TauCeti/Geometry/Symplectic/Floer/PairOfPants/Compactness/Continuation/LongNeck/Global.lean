/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold

/-!
# The pair of pants at the long-neck end of the continuation family, on the whole domain

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with
necks at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. In a closed manifold `M`, compactness at this end is known on
one compact window of a truncation `S_T` of the pair of pants at a time
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`
in the namespace `TauCeti.SmoothTwoForm.Compatible`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`). This file
proves it on the whole pair of pants.

On the truncation `S_T`, once `T ≤ L_q` on every end, the datum `K_L` is the pair-of-pants
perturbation `TauCeti.Floer.pairOfPantsPerturbation G` and the structure `J_L` is the pair-of-pants
structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J₁ hJ₁`; neither depends
on `L`. So, as every `L_k q → ∞`, a solution `uₖ` of the family at `Lₖ` is a Floer pair of pants of
the inner data on the interior `Uₖ` of the truncation `S_{Tₖ}`, `Tₖ = min_q Lₖ q`, and the sets
`Uₖ` exhaust `S`: they eventually contain every compact subset of `S`
(`TauCeti.ThricePuncturedSphere.eventually_subset_interior_truncation`). If `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`, the energy identity of the family bounds the Floer energy of `uₖ` over `Uₖ` by
`A + ∑ q, (B_q + Δ_q)` for solutions of topological energy at most `A`
(`setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm.Compatible`). The compactness theorem for solutions on exhausting domains
in a closed manifold
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`)
then applies with the pair-of-pants data of `G` and `J₁` on `S`. Read in the charts of `M`, the
pair-of-pants structure is `C²` on `S`
(`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`),
and so are the Hamiltonian vector fields of the perturbation
(`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation` in the
namespace `TauCeti.SmoothTwoForm`).

For smooth solutions the `C¹` form of that compactness theorem,
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`, applies with the same exhaustion. The limit is then a `C¹` Floer pair of
pants of the inner data off the bubbling points: it solves the Floer equation of the pair-of-pants
perturbation of `G` for the pair-of-pants structure of `J₁` there, and the convergence holds in
`C¹`.

## Main results

* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck` in the
  namespace `TauCeti.SmoothTwoForm.Compatible`:
  as every neck position tends to infinity, a subsequence of the solutions converges on the whole
  pair of pants off a set of bubbling points meeting every compact subset of `S` in finitely many
  points. Every disc about a bubbling point eventually carries a fixed positive amount of the Floer
  energy of the solutions, and their energy densities are eventually uniformly bounded on every
  compact subset of `S` off the bubbling points.
* `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck` in the
  namespace `TauCeti.SmoothTwoForm.Compatible`: for smooth solutions, the limit is moreover a `C¹`
  Floer pair of pants of the inner data off the bubbling points, and the convergence holds in `C¹`.

The energy threshold of the window theorems depends on the window, so the set of bubbling points is
not shown to be finite here, and the energy of the limit is not computed. The continuation
cylinders on the necks, the Floer cylinders of the inner Hamiltonians that break off between the
pair of pants and the necks, and the bubbles at the bubbling points are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain, through an exhaustion by compact
  sets).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

variable {G H : Puncture → ℝ → M → ℝ}

/-- **A solution of the continuation family is a Floer pair of pants on the interior of a
truncation.** Let `T ≤ L_q` on every end. A `C¹` solution `u` of the continuation family at the
neck positions `L`, with integrable Floer energy and symplectic area densities and topological
energy at most `A`, solves on the interior `U` of the truncation `S_T` the Floer equation of the
pair-of-pants data of `G`, for any structures `J'` agreeing on `S` with the pair-of-pants structure
of `J₁`; its energy density for these data is that for the family on `U`, and it is integrable on
`U` with integral at most `A + ∑ q, (B_q + Δ_q)`. Over the part in `U` of a measurable set `s`, this
energy is at most the energy of the family over the part of `s` in `S`. -/
private theorem floer_pairOfPants_interior_truncation (h₀ : σ.Compatible J₀)
    {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ z (hz : z ∈ thricePuncturedSphereReal), J' z =
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {T : ℝ} {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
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
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation T),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
        (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) ∧
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation T),
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u z =
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I) u z) ∧
    IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u)
      (equivRealProdCLM.symm ⁻¹' interior (truncation T)) ∧
    (∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation T),
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u z ≤
          A + ∑ q, (B q + Δ q)) ∧
    ∀ s, MeasurableSet s → ∫ z in s ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T),
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u z ≤
      ∫ z in s ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u z := by
  have hUS : equivRealProdCLM.symm ⁻¹' interior (truncation T) ⊆ thricePuncturedSphereReal :=
    (preimage_mono interior_subset).trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  have hU : MeasurableSet (equivRealProdCLM.symm ⁻¹' interior (truncation T)) :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).measurableSet
  have hρ {z : ℝ × ℝ} (hz : z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation T)) :=
    (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G)
      (H := H) hL u (interior_subset hz)).symm
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ hρ hz,
    (hint.mono_set hUS).congr_fun (fun z hz ↦ (hρ hz).symm) hU, ?_, fun s hs ↦ ?_⟩
  · -- On `S_T` the structure and the datum of the family are those of the pair of pants.
    rw [hJ' z (hUS hz)]
    exact (h₀.isComplexLinearMap_perturbedMFDeriv_pantsContinuation_iff_of_mem_truncation J₁ J₂ hJ₁
      hJ₂ hL u (interior_subset hz) (hUS hz)).1 (hfl z (hUS hz))
  · -- The energy identity of the family bounds the energy over the interior of `S_T`.
    rw [setIntegral_congr_fun hU fun z hz ↦ hρ hz]
    exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂ hG
      hH hGs hHs hGB hHB hΔ hu hx hint harea hfl htop hUS
  · -- The energy density of the family is nonnegative, so its energy grows from `U` to `S`.
    have hω := h₀.isNondegenerate
    rw [setIntegral_congr_fun (hs.inter hU) fun z hz ↦ hρ hz.2]
    exact setIntegral_mono_set (hint.mono_set inter_subset_right)
      (ae_restrict_of_forall_mem (hs.inter isOpen_thricePuncturedSphereReal.measurableSet)
        fun y hy ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1
          (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _ _) _) (hfl y hy.2))
      (inter_subset_inter_right _ hUS).eventuallySubset

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The pair of pants at the long-neck end of the continuation family is exhausted by the
interiors of truncations.** Let `uₖ` be `C¹` solutions of the continuation family for neck
positions `Lₖ` with `Lₖ q → ∞` on every end, with integrable Floer energy and symplectic area
densities and topological energy at most `A`. Extend the pair-of-pants structure of `J₁` off `S` to
a structure `J'` on the plane chart. Then `J'` is `C²` on `S` in the charts of `M`, tamed by `σ`
there, and uniformly tame with respect to `e` over each compact subset of `S` on which the
pair-of-pants structure is. The interiors `Uₖ` of the truncations `S_{Tₖ}` at the shortest necks
`Tₖ = min_q Lₖ q` are open subsets of `S` which eventually contain every compact subset of `S`; on
`Uₖ` the solution `uₖ` solves the Floer equation of the pair-of-pants data of `G` for `J'`, its
energy density for these data is that for the family, and it is integrable on `Uₖ` with integral at
most `A + ∑ q, (B_q + Δ_q)`. Over the part in `Uₖ` of a measurable set, this energy is at most the
energy of the family over the part of the set in `S`. -/
private theorem exists_exhaustion_pantsContinuation_longNeck (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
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
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (hint : ∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
        Complex.I) (u k)) thricePuncturedSphereReal)
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J₁ hJ₁
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (h₀.isNondegenerate.symplecticFormAt x).Tames (J' z x)) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v (J' z x v)) ∧
      (∀ k, IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)))) ∧
      (∀ k, equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)) ⊆
        thricePuncturedSphereReal) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop,
        C ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r))) ∧
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u k z))
          (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) ∧
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z =
          σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z) ∧
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)))) ∧
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
            A + ∑ q, (B q + Δ q)) ∧
      ∀ k s, MeasurableSet s →
        ∫ z in s ∩ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
          σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
        ∫ z in s ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z := by
  classical
  have hω := h₀.isNondegenerate
  -- The pair-of-pants structure of `J₁`, extended off `S` by `J₀`.
  set J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
    else J₀.almostComplexStructureAt
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : J' z =
      (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt :=
    by simp only [J', hz, ↓reduceDIte]
  -- The interiors `Uₖ` of the truncations at the shortest necks `Tₖ = min_q Lₖ q` exhaust `S`.
  have : Nonempty Puncture := ⟨.zero⟩
  have hTL (k q) : ⨅ r, L k r ≤ L k q := ciInf_le (finite_range _).bddBelow q
  -- On `Uₖ` the solutions are Floer pairs of pants of the inner data, of energy bounded in `k`.
  have hfp (k : ℕ) := floer_pairOfPants_interior_truncation h₀ hJ₂ hJ' hG hH hGs hHs hGB hHB hΔ
    (hTL k) (hu k) (hfl k) (hx k) (hint k) (harea k) (htop k)
  refine ⟨J', hJ', h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ₁ hJ₁p hJ₁s hJ',
    fun z hz x ↦ ?_,
    fun C hC hCS ↦ (hJc C hC hCS).imp fun c ⟨hc, h⟩ ↦
      ⟨hc, fun z hz x v ↦ by rw [hJ' z (hCS hz)]; exact h z hz x v⟩,
    fun _ ↦ isOpen_interior.preimage equivRealProdCLM.symm.continuous,
    fun _ ↦ (preimage_mono interior_subset).trans
      (preimage_truncation_subset_thricePuncturedSphereReal _),
    fun C hC hCS ↦ (eventually_subset_interior_truncation (tendsto_atTop.2 fun R ↦
      (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop R).mono fun _ ↦ le_ciInf)
      (hC.image equivRealProdCLM.symm.continuous) (image_subset_iff.2 hCS)).mono
      fun _ ↦ image_subset_iff.1,
    fun k ↦ (hfp k).1, fun k ↦ (hfp k).2.1, fun k ↦ (hfp k).2.2.1, fun k ↦ (hfp k).2.2.2.1,
    fun k ↦ (hfp k).2.2.2.2⟩
  rw [hJ' z hz]
  exact hω.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J₁ hJ₁ _) x

omit [FiniteDimensional ℝ E] in
/-- **From the pair-of-pants data on the truncations to the continuation family.** Let `Uₖ` be sets
on which the energy densities of the pair-of-pants data of `G` and of the continuation family along
`uₖ` agree, eventually containing every compact subset of `S`, and over whose part in a measurable
set the energy for the pair-of-pants data is at most the energy of the family over the part of the
set in `S`. Energy concentration at the points of `Z` over the `U_{φ n}`, and eventual bounds on
compact subsets of `S \ Z`, for the pair-of-pants data give the same statements for the family, on
the discs in `S`. -/
private theorem concentration_and_bound_pantsContinuation
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {U : ℕ → Set (ℝ × ℝ)}
    (hUC : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop, C ⊆ U k)
    (hρ : ∀ k, ∀ z ∈ U k,
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z =
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z)
    (hmono : ∀ k s, MeasurableSet s →
      ∫ z in s ∩ U k,
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
      ∫ z in s ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Z : Set (ℝ × ℝ)}
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U (φ n),
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)
    (hbd : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤
          A') :
    (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) (u (φ n)) y) ∧
    ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) (u (φ n)) y ≤ A' := by
  refine ⟨fun z hz ↦ ?_, fun C hC hCZ ↦ ?_⟩
  · -- The energy of the pair-of-pants data over a disc in `Uₖ` is at most the energy of the
    -- family over the disc in `S`.
    obtain ⟨δ, hδ, h⟩ := hconc z hz
    exact ⟨δ, hδ, fun ε hε ↦ (h ε hε).mono fun n hn ↦ hn.trans (hmono _ _ measurableSet_ball)⟩
  · -- Eventually `C ⊆ U_{φ n}`, where the two energy densities agree.
    obtain ⟨A', hA'⟩ := hbd C hC hCZ
    exact ⟨A', ((hφ.tendsto_atTop.eventually (hUC C hC fun y hy ↦ (hCZ hy).1)).and hA').mono
      fun n ⟨hCU, hn⟩ y hy ↦ (hρ _ y (hCU hy)).symm.trans_le (hn y hy)⟩

variable [I.Boundaryless] [CompactSpace M]

/-- **Solutions of the continuation family in a closed manifold converge on the whole pair of
pants as the necks stretch.** Let `σ` be a two-form on a closed manifold `M` compatible with a
smooth almost complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be
tamed by `σ`, with `J₁ q` of period one in `t` and jointly `C²` on `ℝ × M`, and let `G_q`, `H_q` be
period-one Hamiltonians, `G_q` of class `C³` and `H_q` of class `C¹`, with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Let `e : M → F` be injective and differentiable, such as the Whitney embedding,
and over each compact subset of `S` let the pair-of-pants structure of `J₁` be uniformly tame with
respect to `e` and the pushforwards through `e` of the Hamiltonian vector fields of the two
components of the pair-of-pants perturbation of `G` be bounded. Let `uₖ` be `C³` maps from `S` to
`M` solving the Floer equation of the continuation family for neck positions `Lₖ`, for the
structures of the family, with `Lₖ q → ∞` on every end, whose end loops converge pointwise to loops
`xₖ q`, whose Floer energy and symplectic area densities are integrable over `S`, and whose
topological energy `∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then there are a
subsequence `φ`, a set `Z ⊆ S` of bubbling points meeting every compact subset of `S` in finitely
many points, and a map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least some
  `δ > 0` depending on the point;
* the Floer energy densities of the solutions are eventually uniformly bounded on every compact
  subset of `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (hint : ∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
        Complex.I) (u k)) thricePuncturedSphereReal)
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      ∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y)) := by
  obtain ⟨J', -, hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hρ, hsint, hsE, hmono⟩ :=
    exists_exhaustion_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ hJc hL
      (fun k ↦ (hu k).of_le (by norm_num)) hfl hx hint harea htop
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvc, hlim, hpt⟩ :=
    h₀.isNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs 1)
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs Complex.I)
      hJ't hJ'c hB hU hUS hUC (fun k ↦ (hu k).mono (hUS k)) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ := concentration_and_bound_pantsContinuation hUC hρ hmono hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvc, hlim, hpt⟩

/-- **At the long-neck end of the continuation family, the limit on the whole pair of pants is a
`C¹` Floer pair of pants.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck`, for smooth
solutions `uₖ`, the subsequence, the set `Z ⊆ S` of bubbling points and the limit `v` can be chosen
with all the conclusions of that theorem and moreover:

* `v` is `C¹` on `S \ Z`;
* the convergence holds in `C¹`: in the chart at every `α ∈ M`, the derivatives of the coordinate
  expressions of the solutions converge to that of `v` locally uniformly where `v` lies in the
  source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation G` of the inner Hamiltonians, for the pair-of-pants
  structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J₁ hJ₁` of the inner end
  structures. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (hint : ∀ k, IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
        Complex.I) (u k)) thricePuncturedSphereReal)
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
        (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap := by
  obtain ⟨J', hJ', hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hρ, hsint, hsE, hmono⟩ :=
    exists_exhaustion_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ hJc hL
      (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx hint harea htop
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, -, -⟩ :=
    h₀.isNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs 1)
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs Complex.I)
      hJ't hJ'c hB hU hUS hUC (fun k ↦ (hu k).mono (hUS k)) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ := concentration_and_bound_pantsContinuation hUC hρ hmono hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvC1, hlim, hpt, hdconv,
    fun y hy ↦ hJ' y hy.1 ▸ hvfl y hy⟩

end TauCeti.SmoothTwoForm.Compatible
