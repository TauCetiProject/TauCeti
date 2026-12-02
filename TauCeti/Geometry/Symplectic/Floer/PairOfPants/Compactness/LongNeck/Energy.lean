/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Regularity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The energy of the limits at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold `M`, solutions of bounded symplectic area
converge in `C¹` off finitely many bubbling points, on a window `Ω` of the truncation `S_T` of the
pair of pants to a Floer solution `v` of the pair-of-pants data, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
window `Ω'_q` of the cap of each PSS plane to a Floer solution `v'_q` of the data with no neck
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_longNeck`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Regularity`).

This file proves that no energy is created at the long-neck end: along a further subsequence, the
four limits have finite energy, every bubbling point of each piece carries a mass at least the
bubbling threshold `δ`, and the energies of the four limits off their bubbling points and all the
masses together are at most `A + 2 (B₀ + B₁ + B_∞)`, the bound that the energy identity of the
family gives every solution of symplectic area at most `A`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). Finite energy is the hypothesis under
which the punctures of the limits and their breaking along the necks are analysed, and the joint
bound is the energy bookkeeping of the broken configuration.

The joint bound needs the four windows to be disjoint in the domain of each solution. For
`T < Rₖ + 1` they are, up to the poles fixed by the translations: a point `w ≠ c_q` of `Ω'_q` has
signed longitudinal coordinate at least `2` on the end `q`, so `χ_{q,k}(w)` has signed longitudinal
coordinate at least `Rₖ + 1 > T` on it
(`TauCeti.ThricePuncturedSphere.Puncture.endSign_mul_re_endCoord_endShift`), hence lies outside
`S_T`, and has nonpositive signed longitudinal coordinate on every other end
(`TauCeti.ThricePuncturedSphere.Puncture.endSign_mul_re_endCoord_nonpos`). The energy of
`uₖ ∘ χ_{q,k}` over `Ω'_q` is the energy of `uₖ` over `χ_{q,k}(Ω'_q)`
(`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift`, and for integrability
`TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_image_endShift_iff`), and the energy
accounting for finitely many sequences of densities with a joint bound
(`TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le`)
applies, in its `_of_concentration` form giving masses at least `δ` at the bubbling points.

## Main results

* `exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: the limits at the long-neck end have finite
  energy, with masses at the bubbling points, and no energy is created by the four pieces
  together.

Every bubbling point of each piece carries a bubble of area at most its mass, by
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Bubble`. The cylindrical ends of
the PSS planes below their caps, the Floer cylinders that break off along the three necks and the
pole `∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points and Theorem 4.6.1, the convergence of the energy densities)
  and Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart realChart_injective
  det_fderiv_realChart_nonneg)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] in
/-- For `T < R + 1`, a window `Ω` of the truncation `S_T` and the windows `Ω'_q` beyond the necks,
translated along the ends by `R - 1` and with the poles removed, are pairwise disjoint: the
translated window of the end `q` lies on the part `±s ≥ R + 1 > 0` of that end. -/
private theorem pairwise_disjoint_elim_image_endShift {T R : ℝ} (hR : 0 < R + 1)
    (hRT : T < R + 1) {Ω : Set (ℝ × ℝ)} (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {Ω' : Puncture → Set (ℝ × ℝ)}
    (hΩ'q : ∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) :
    Pairwise (Disjoint on fun i : Option Puncture ↦ i.elim Ω fun q ↦
      realChart (q.endShift (R - 1)) '' (Ω' q \ {equivRealProdCLM q.endCenter})) := by
  have hbeyond (q : Puncture) {y : ℝ × ℝ}
      (hy : y ∈ realChart (q.endShift (R - 1)) '' (Ω' q \ {equivRealProdCLM q.endCenter})) :
      R + 1 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm y)).re := by
    obtain ⟨w, ⟨hw, hwc⟩, rfl⟩ := hy
    have hwc' : equivRealProdCLM.symm w ≠ q.endCenter := fun h ↦
      hwc (by rw [mem_singleton_iff, ← h, ContinuousLinearEquiv.apply_symm_apply])
    rw [equivRealProdCLM_symm_realChart, q.endSign_mul_re_endCoord_endShift (R - 1) hwc']
    linarith [(hΩ'q q w hw).resolve_left hwc']
  rintro (_ | q) (_ | q') hij
  · exact absurd rfl hij
  · refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    linarith [(mem_truncation.1 (hΩT hy)).2.2 q', hbeyond q' hy']
  · refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    linarith [(mem_truncation.1 (hΩT hy')).2.2 q, hbeyond q hy]
  · have hqq' : q ≠ q' := fun h ↦ hij (congrArg some h)
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    linarith [hbeyond q' hy', endSign_mul_re_endCoord_nonpos hqq'
      (show 0 < q.endSign * (q.endCoord (equivRealProdCLM.symm y)).re by
        linarith [hbeyond q hy])]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The pieces of a solution at the long-neck end carry at most its energy.** For `R ≥ 2` and
`T < R + 1`, let `u` be a solution of the Floer equation of the capped comparison family at `R`,
`C¹` with integrable energy density and curvature term, of symplectic area `∫ u^* ω ≤ A`. Let
`Ω ⊆ S_T` be measurable, and for each end `q` let `Ω'_q` be measurable, made of points that are the
center `c_q` of the end `q`, its pole for an input end, or have signed longitudinal coordinate at
least `2` on it. Then the energy of `u` over `Ω` for the pair-of-pants perturbation and the
energies over `Ω'_q` of the maps `u ∘ χ_q` translated by
`χ_q = TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)`, for the datum
`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck, are together at most
`A + 2 (B₀ + B₁ + B_∞)`. Off the poles, the windows `Ω` and `χ_q(Ω'_q)` are disjoint: `χ_q(Ω'_q)`
lies on the part `±s ≥ R + 1` of the end `q`. -/
theorem setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {T R A : ℝ} (hR : 2 ≤ R)
    (hRT : T < R + 1) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T) {Ω' : Puncture → Set (ℝ × ℝ)}
    (hΩ' : ∀ q, MeasurableSet (Ω' q))
    (hΩ'q : ∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hint : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u))
    (hcurv : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      z (u z))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∫ y in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u y) +
      ∑ q, ∫ y in Ω' q, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1))) y ≤ A + 2 * ∑ q, B q := by
  -- `Ω` and the translated windows off the poles are disjoint.
  set U : Option Puncture → Set (ℝ × ℝ) := fun i ↦ i.elim Ω fun q ↦
    realChart (q.endShift (R - 1)) '' (Ω' q \ {equivRealProdCLM q.endCenter})
  have hUm (i : Option Puncture) : MeasurableSet (U i) := by
    rcases i with _ | q
    · exact hΩ
    · exact ((hΩ' q).diff (measurableSet_singleton _)).image_of_continuousOn_injOn
        (q.contDiff_realChart_endShift (R - 1) (n := 0)).continuous.continuousOn
        (realChart_injective (q.endShift_injective _)).injOn
  have hUd := pairwise_disjoint_elim_image_endShift (by linarith) hRT hΩT hΩ'q
  have hsplit := integral_iUnion_fintype hUm hUd fun _ ↦ hint.integrableOn
  rw [Fintype.sum_option] at hsplit
  -- On `Ω` the energy density is that of the comparison datum, and the energy of `u ∘ χ_q` over
  -- `Ω'_q` is the energy of `u` over its translated window, the pole removed.
  have hpants_eq : ∫ y in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u y =
      ∫ y in Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u y :=
    setIntegral_congr_fun hΩ fun y hy ↦
      (ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation hR hRT.le (hΩT hy)
        u).symm
  have hcap_eq (q : Puncture) :
      ∫ y in Ω' q, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1))) y =
      ∫ y in realChart (q.endShift (R - 1)) '' (Ω' q \ {equivRealProdCLM q.endCenter}),
        ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u y := by
    rw [integral_floerEnergyDensity_image_endShift ω hH hHs hR
      ((hΩ' q).diff (measurableSet_singleton _)) (fun w hw ↦ hΩ'q q w hw.1)
      fun w _ ↦ hu.mdifferentiable one_ne_zero _]
    have : NullSingletonClass (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instNullSingletonClass_fst
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton _)).symm
  rw [hpants_eq, Finset.sum_congr rfl fun q _ ↦ hcap_eq q]
  exact hsplit.symm.trans_le (hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le
    hH hHs hB (by linarith) hu
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
    hfl hint hcurv harea _)

/-- The energy densities of maps converging in `C¹` on an open set `S ⊆ U` converge locally
uniformly there, for a perturbation whose components `z ↦ K_z(w)` are `C³` jointly on `U × M`:
`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo` in the closed
manifold `M`, with the Hamiltonian vector fields continuous in every chart. -/
private theorem tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
    (hω : ω.IsNondegenerate) {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → M → ℂ → ℝ}
    (hK : ∀ w, ∀ z ∈ U, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry fun z x ↦ K z x w) (z, x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hSU : S ⊆ U) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity (fun z x ↦ K z x 1) (fun z x ↦ K z x Complex.I) (u n))
      (ω.floerEnergyDensity (fun z x ↦ K z x 1) (fun z x ↦ K z x Complex.I) v) atTop S := by
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (fun z hz x ↦ (hK w z hz x).of_le (by norm_num)) α
  exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
    (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn hS hSU hu
    (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α

/-- **No energy is created at the long-neck end of the capped comparison family.** Under the
hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_longNeck`,
with a compact window `D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q`
of the plane for the three PSS planes, there is a threshold `δ > 0` with the following property.
Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving
the Floer equation of the comparison family at parameters `Rₖ ≥ 2` with `T < Rₖ + 1`, with
integrable energy density and curvature term, and symplectic area `∫ uₖ^* ω ≤ A`. Let `Ω ⊆ D₀`
be open, and for each end `q` let `Ω'_q ⊆ D_q` be open, made of points that are the center `c_q`
of the end `q`, its pole for an input end, or have signed longitudinal coordinate at least `2` on
it. Then along a single subsequence `φ`:

* the maps `u_{φ n}` converge in `C¹` on `Ω` off a finite set `Z` to a map `v`, which solves there
  the Floer equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation H`
  for the capped structure with neck length `T`; every disc about a point of `Z` eventually carries
  energy at least `δ`, the energy density of `v` is integrable on `Ω \ Z`, and every `z ∈ Z`
  carries a mass `m z ≥ δ`: for small `ε > 0` the energy of `u_{φ n}` over `B_ε(z)` converges to
  `m z` plus the energy of `v` over the punctured disc;
* for each end `q`, the translated maps `u_{φ n} ∘ χ_{q, φ n}`, for the translations
  `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)`, converge in `C¹` on
  `Ω'_q` off a finite set `Z'_q` to a map `v'_q`, which solves there the Floer equation of the
  datum `TauCeti.Floer.cappedPerturbation 1 0 H` with no neck, for the capped structure with no
  neck; with concentration of energy `δ` at the points of `Z'_q`, energy density of `v'_q`
  integrable on `Ω'_q \ Z'_q`, and masses `m'_q z ≥ δ` at the points of `Z'_q` in the same sense;
* the energies of `v` off `Z` and of the `v'_q` off `Z'_q`, together with all the masses, are at
  most `A + 2 (B₀ + B₁ + B_∞)`.

Convergence in `C¹` means: locally uniformly after applying `e`, pointwise in `M`, and with the
derivatives of the coordinate expressions in the chart at every `α ∈ M` converging locally
uniformly where the limit lies in the source of the chart. In particular `#Z * δ` and every
`#Z'_q * δ` are at most `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck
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
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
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
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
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
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_longNeck
      hω h₀ hJ hJp hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  refine ⟨δ, hδ, fun Ω Ω' R u A hΩ hΩT hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hint hcurv harea ↦ ?_⟩
  have hRT' (k : ℕ) : T ≤ R k + 1 := (hRT k).le
  -- `C¹` convergence on the pair of pants and on the caps of the three PSS planes, along one
  -- subsequence `Φ`, with energy `δ` concentrating at the bubbling points.
  obtain ⟨Φ, Z, Z', v, v', hΦ, hZ, -, hconc, hvC, hv, hvp, hvd, hvfl, hcap⟩ :=
    h0 hΩ hΩT hΩ' hΩ'D hΩ'q hR2 hRT' hu hfl hint hcurv harea
  choose hZ' _hcard' hconc' hvC' hv' hvp' hvd' hvfl' using hcap
  -- The energy densities of the solutions and of the limits on the four pieces, indexed by
  -- `Option Puncture`: `none` for the pair of pants and `some q` for the cap of the PSS plane at
  -- `q`, read through the translation `χ_q` by the neck length.
  let P (w : ℝ × ℝ → M) := ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) w
  let C (w : ℝ × ℝ → M) := ω.floerEnergyDensity
    (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) w
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  -- The energy accounting for the four pieces together. Its hypotheses are checked piece by
  -- piece: nonnegativity from the Floer equations, integrability and the joint bound from the
  -- energy of the solutions, and convergence from the `C¹` convergence.
  obtain ⟨ψ, M', hψ, hfint, hconcψ, hδM, hmass, hsum⟩ := (
  exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le_of_concentration
      (μ := volume) (E := A + 2 * ∑ q, B q) (W := fun i : Option Puncture ↦ i.elim Ω Ω')
      (Z := fun i : Option Puncture ↦ i.elim Z Z')
      (e := fun (i : Option Puncture) n ↦
        i.elim (P (u (Φ n))) fun q ↦ C (u (Φ n) ∘ realChart (q.endShift (R (Φ n) - 1))))
      (f := fun i : Option Puncture ↦ i.elim (P v) fun q ↦ C (v' q))
      (by rintro (_ | q); exacts [hΩ, hΩ' q]) (by rintro (_ | q); exacts [hZ, hZ' q])
      (by
        rintro (_ | q) n y hy
        · exact floerEnergyDensity_nonneg hω
            (h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) _)
            (ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀
              (hR2 _) (hRT' _) (hD₀T (hΩT hy)) (hfl _ y))
        · exact floerEnergyDensity_nonneg hω
            (h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) _)
            (ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH hHs1
              (hR2 _) (hΩ'q q y hy) ((hu _).mdifferentiable (by simp) _) (hfl _ _)))
      (by
        rintro (_ | q) n
        · exact (hint (Φ n)).integrableOn.congr_fun (fun y hy ↦
            ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 _) (hRT' _)
              (hD₀T (hΩT hy)) _) hΩ.measurableSet
        · exact (integrableOn_floerEnergyDensity_image_endShift_iff ω hH hHs1 (hR2 (Φ n))
            (hΩ' q).measurableSet (hΩ'q q)
            fun w _ ↦ (hu (Φ n)).mdifferentiable (by simp) _).1 (hint (Φ n)).integrableOn)
      (fun n ↦ by
        rw [Fintype.sum_option]
        exact setIntegral_floerEnergyDensity_add_sum_setIntegral_comp_endShift_le hω h₀ hJ hH hHs1
          hB (hR2 _) (hRT _) hΩ.measurableSet (hΩT.trans hD₀T) (fun q ↦ (hΩ' q).measurableSet)
          hΩ'q ((hu _).of_le (by norm_num)) (hfl _) (hint _) (hcurv _) (harea _))
      (by
        rintro (_ | q)
        · exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt hω
            (fun w z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w) he he_inj
            (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans (hΩT.trans (hD₀T.trans
              (preimage_truncation_subset_thricePuncturedSphereReal T))))
            (fun n ↦ ((hu (Φ n)).mdifferentiable (by simp)).mdifferentiableOn) hvC hv hvd
        · exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt hω (U := univ)
            (fun w _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) he
            he_inj ((hΩ' q).sdiff (Z' q).finite_toSet.isClosed) (subset_univ _)
            (fun n ↦ (((hu (Φ n)).comp (q.contDiff_realChart_endShift
              (R (Φ n) - 1)).contMDiff).mdifferentiable (by simp)).mdifferentiableOn)
            (hvC' q) (hv' q) (hvd' q))
      (by rintro (_ | q); exacts [hconc, hconc' q]))
  rw [Fintype.sum_option] at hsum
  have hψt := hψ.tendsto_atTop
  exact ⟨Φ ∘ ψ, Z, Z', v, v', M' none, fun q ↦ M' (some q), hΦ.comp hψ, hZ, hconcψ none, hvC,
    (hv.comp_tendsto hψt :), fun z hz ↦ (hvp z hz).comp hψt, fun α ↦ ((hvd α).comp_tendsto hψt :),
    hvfl, hfint none, hδM none, hmass none,
    fun q ↦ ⟨hZ' q, hconcψ (some q), hvC' q, ((hv' q).comp_tendsto hψt :),
      fun z hz ↦ (hvp' q z hz).comp hψt, fun α ↦ ((hvd' q α).comp_tendsto hψt :), hvfl' q,
      hfint (some q), hδM (some q), hmass (some q)⟩, hsum⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
