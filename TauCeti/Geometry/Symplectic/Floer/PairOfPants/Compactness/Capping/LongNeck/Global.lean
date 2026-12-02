/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness on the whole pieces at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane, read through the plumbing chart `ψ_L` of the end `q`.
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck` proves Gromov–Floer
compactness at this end in a closed manifold `M` on one compact window of each piece at a time,
with finitely many bubbling points in each window. This file proves it on the whole of both
pieces: on all of `S`, and on the whole plane `ℝ × ℝ`, its pole included.

The solutions `uₖ` have neck lengths `Lₖ → ∞` and Floer energy at most `E`. Put
`Rₖ = (Lₖ - 2) / 2`.

* **The pair of pants.** The interiors of the truncations `S_{Rₖ}` are open subsets of `S` which
  eventually contain every compact subset of `S`
  (`TauCeti.ThricePuncturedSphere.exists_subset_interior_truncation`). On `S_{Rₖ}` the capping
  datum is the pair-of-pants datum of the `H_q`
  (`TauCeti.SmoothTwoForm.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation`), and the energy
  of `uₖ` there is at most `E`
  (`integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le`).
* **The inserted plane.** The open discs `‖w‖ < 2 exp (2π Rₖ)` exhaust the plane. On the closed
  disc, which lies outside the circle `s_∞ = -Lₖ/2` of the end of the plane
  (`TauCeti.ThricePuncturedSphere.Puncture.endSign_mul_re_endCoord_inf_le`), `uₖ ∘ ψ_{Lₖ}` solves
  the Floer equation of the negative plane datum of `H_q`
  (`isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf` in the namespace
  `TauCeti.SmoothTwoForm`), with energy at most `E`
  (`integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le`).

On each piece the data no longer depend on `Lₖ`, so the compactness theorem for solutions on
exhausting domains in a closed manifold
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`) applies, first to the pair of pants and then, along the resulting
subsequence, to the plane. The bubbling sets meet every compact subset of the piece in finitely many
points; they are not shown to be finite, which needs an energy threshold uniform on the cylindrical
ends.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants`: a subsequence of the
  solutions of a capping family converges on the whole pair of pants `S` off a set `Z` meeting
  every compact subset of `S` in finitely many points.
* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_plane`: read through `ψ_{Lₖ}`,
  a subsequence converges on the whole plane off a set `Z'` meeting every compact set in finitely
  many points.
* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_longNeck`: both along a single
  subsequence.

The regularity and the energy of the limits, their asymptotic orbits, the bubbles at the points of
`Z` and `Z'` and the Floer cylinders that break off along the neck are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- **The plane piece on a disc.** Let `uₖ` be a `C³` solution of the Floer equation of the capping
datum `K_L`, `L > 4`, on the capped cylinder, with Floer energy at most `E`. On an open subset
`Ω'` of the disc `‖w‖ ≤ 2 exp (2πρ)` of the plane, `2ρ ≤ L`, on which `Jₖ ∘ ψ_L = J'`, the map
`u ∘ ψ_L` is a `C³` solution of the Floer equation of the negative plane datum of `Hb q` for `J'`,
with integrable energy density and energy at most `E` over `Ω'`. -/
private theorem floer_comp_plumbingMap_plane (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {L ρ : ℝ} (hL : 4 < L)
    (hLρ : 2 * ρ ≤ L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {Jk J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀)
    {Ω' : Set (ℝ × ℝ)} (hΩ' : IsOpen Ω')
    (hΩ'D : Ω' ⊆ equivRealProdCLM.symm ⁻¹' closedBall 0 (2 * Real.exp (2 * π * ρ)))
    (hJΩ' : ∀ w ∈ Ω', Jk (realChart (q.plumbingMap L) w) = J' w) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ realChart (q.plumbingMap L)) Ω' ∧
      (∀ w ∈ Ω', IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' w ((u ∘ realChart (q.plumbingMap L)) w))
        (ω.perturbedMFDeriv
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u ∘ realChart (q.plumbingMap L)) w).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L))) Ω' ∧
      ∫ w in Ω', ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w ≤ E₀ := by
  -- The disc lies outside the circle `s_∞ = -L/2`, so `ψ_L` carries it into the capped cylinder.
  have hwL (w : ℝ × ℝ) (hw : w ∈ equivRealProdCLM.symm ⁻¹' closedBall 0
      (2 * Real.exp (2 * π * ρ))) :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith) hLρ (mem_closedBall_zero_iff.1 hw)
  have hψP {w : ℝ × ℝ} (hw : w ∈ Ω') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith) (hwL w (hΩ'D hw))
  have hPo := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  have h := integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hω hq
    hHb (fun r ↦ (hHbs r).of_le (by norm_num)) hL
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    hΩ'.measurableSet hΩ'D hwL (hu.of_le (by norm_num)) hE
  refine ⟨hu.comp (contDiff_realChart_plumbingMap q L).contMDiff.contMDiffOn fun _ ↦ hψP,
    fun w hw ↦ ?_, h⟩
  -- `u ∘ ψ_L` solves the Floer equation of the plane datum.
  have h := hfl _ (hψP hw)
  rw [hJΩ' w hw] at h
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hL (hwL w (hΩ'D hw))
    ((hu.contMDiffAt (hPo.mem_nhds (hψP hw))).mdifferentiableAt (by norm_num)) h

/-- **The pair-of-pants piece on the whole of `S` at the long-neck end of a capping family, in a
closed manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be
period-one `C³` Hamiltonians, and let `K_L` be the capping datum obtained by plumbing the negative
plane with Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of the pair of pants with
Hamiltonians `Hb`, along a neck of length `L`. Let `J` be structures on the tangent spaces of `M`
over the pair of pants `S`, `C²` read in the chart at every point of `M` and tamed by `ω` over `S`.
Let `e : M → F` be injective and differentiable, such as the Whitney embedding, and over each
compact subset of `S` let `J` be uniformly tame with respect to `e` and the pushforwards through `e`
of the Hamiltonian vector fields of the components of the pair-of-pants datum of `Hb` be bounded.
Let `uₖ` be `C³` maps on the capped cylinder `ℂ ∖ {c_q'}` of the other input `q'` solving the Floer
equation of `K_{Lₖ}` there for structures `Jₖ`, with `Lₖ > 4`, `Lₖ → ∞` and Floer energy at most
`E`, and with `Jₖ = J` on the truncation `S_{(Lₖ - 2)/2}`. Then there are a subsequence `σ`, a set
`Z ⊆ S` meeting every compact subset of `S` in finitely many points, and a map `v`, continuous on
`S \ Z`, such that along `σ` the maps `uₖ` converge to `v` on `S \ Z`, locally uniformly after
applying `e` and pointwise in `M`. No condition is put on the images of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) :
    ∃ (σ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono σ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      ∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y)) := by
  have hR2 (k : ℕ) : (L k - 2) / 2 + 2 ≤ L k := by linarith [hL4 k]
  have hS (R : ℝ) : equivRealProdCLM.symm ⁻¹' truncation R ⊆ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal R
  -- The pair of pants is exhausted by the interiors `Uₖ` of the truncations `S_{(Lₖ - 2)/2}`.
  set U : ℕ → Set (ℝ × ℝ) := fun k ↦ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))
  have hU (k : ℕ) : IsOpen (U k) := isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hUT (k : ℕ) : U k ⊆ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2) :=
    preimage_mono interior_subset
  have hUC (C : Set (ℝ × ℝ)) (hC : IsCompact C) (hCS : C ⊆ thricePuncturedSphereReal) :
      ∀ᶠ k in atTop, C ⊆ U k := by
    obtain ⟨R₀, hR₀⟩ := exists_subset_interior_truncation
      (hC.image equivRealProdCLM.symm.continuous) (image_subset_iff.2 hCS)
    filter_upwards [hL.eventually_ge_atTop (2 * R₀ + 2)] with k hk
    exact (image_subset_iff.1 hR₀).trans
      (preimage_mono (interior_mono (truncation_mono (by linarith))))
  -- On `S_{(Lₖ - 2)/2}` the capping datum is the pair-of-pants datum, with energy at most `E`.
  have hb (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hω
    hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hR2 k)
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncation _)) subset_rfl
    (hU k).measurableSet (hUT k) ((hu k).of_le (by norm_num)) (hE k)
  obtain ⟨σ, Z, v, hσ, hZS, hZC, -, -, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hB hU (fun k ↦ (hUT k).trans (hS _)) hUC
      (fun k ↦ (hu k).mono fun z hz ↦ Or.inr (hS _ (hUT k hz)))
      (fun k z hz ↦ hJΩ k z (hUT k hz) ▸ ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation
        (Ha := Pi.single inf (Hb q)) (Hb := Hb) (q := q) hq (by simp) (hR2 k) (u k)
        (hUT k hz) ▸ hfl k z (Or.inr (hS _ (hUT k hz))))
      (fun k ↦ (hb k).1) fun k ↦ (hb k).2
  exact ⟨σ, Z, v, hσ, hZS, hZC, hvc, hlim, hpt⟩

/-- **The plane piece on the whole plane at the long-neck end of a capping family, in a closed
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be period-one
`C³` Hamiltonians, and let `K_L` be the capping datum obtained by plumbing the negative plane with
Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of the pair of pants with Hamiltonians `Hb`,
along a neck of length `L`, with plumbing chart `ψ_L` from the plane into the capped cylinder. Let
`J'` be structures on the tangent spaces of `M` over the whole plane, `C²` read in the chart at
every point of `M` and tamed by `ω`. Let `e : M → F` be injective and differentiable, such as the
Whitney embedding, and over each compact subset of the plane let `J'` be uniformly tame with
respect to `e` and the pushforwards through `e` of the Hamiltonian vector fields of the components
of the negative plane datum of `Hb q` be bounded. Let `uₖ` be `C³` maps on the capped cylinder
`ℂ ∖ {c_q'}` of the other input `q'` solving the Floer equation of `K_{Lₖ}` there for structures
`Jₖ`, with `Lₖ > 4`, `Lₖ → ∞` and Floer energy at most `E`, and with `Jₖ ∘ ψ_{Lₖ} = J'` on the
disc `‖w‖ ≤ 2 exp (2π (Lₖ - 2)/2)` of the plane. Then there are a subsequence `σ`, a set `Z'`
meeting every compact subset of the plane in finitely many points, and a map `v'`, continuous off
`Z'`, such that along `σ` the maps `uₖ ∘ ψ_{Lₖ}` converge to `v'` off `Z'`, locally uniformly after
applying `e` and pointwise in `M`. The pole `0` of the plane, where the capping fills in the
puncture `c_q`, is a point of the domain. No condition is put on the images of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_plane
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (univ ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJ'c : ∀ C, IsCompact C → ∃ c > 0, ∀ w ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hB' : ∀ C, IsCompact C → ∃ B, ∀ w ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ' : ∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) :
    ∃ (σ : ℕ → ℕ) (Z' : Set (ℝ × ℝ)) (v' : ℝ × ℝ → M), StrictMono σ ∧
      (∀ C, IsCompact C → (Z' ∩ C).Finite) ∧ ContinuousOn v' Z'ᶜ ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop Z'ᶜ ∧
      ∀ y ∉ Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
        (𝓝 (v' y)) := by
  -- The plane is exhausted by the open discs `U'ₖ` of radius `rₖ = 2 exp (2π (Lₖ - 2)/2)`.
  set r : ℕ → ℝ := fun k ↦ 2 * Real.exp (2 * π * ((L k - 2) / 2))
  set U' : ℕ → Set (ℝ × ℝ) := fun k ↦ equivRealProdCLM.symm ⁻¹' ball 0 (r k)
  have hU' (k : ℕ) : IsOpen (U' k) := isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hLr (k : ℕ) : L k + -2 ≤ r k := by
    nlinarith [Real.add_one_le_exp (2 * π * ((L k - 2) / 2)), Real.two_le_pi, hL4 k]
  have hrt : Tendsto r atTop atTop :=
    tendsto_atTop_mono hLr (tendsto_atTop_add_const_right _ (-2) hL)
  have hU'C (C : Set (ℝ × ℝ)) (hC : IsCompact C) : ∀ᶠ k in atTop, C ⊆ U' k := by
    obtain ⟨r₀, hr₀⟩ :=
      (hC.image equivRealProdCLM.symm.continuous).isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [hrt.eventually_gt_atTop r₀] with k hk w hw
    exact mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hr₀ (mem_image_of_mem _ hw))).trans_lt hk)
  -- On `U'ₖ` the maps `uₖ ∘ ψ_{Lₖ}` solve the Floer equation of the plane datum, with energy at
  -- most `E` there.
  have ha (k : ℕ) := floer_comp_plumbingMap_plane hω hq hHb hHbs (hL4 k)
    (by linarith [hL4 k] : 2 * ((L k - 2) / 2) ≤ L k) (hu k) (hfl k) (hE k) (hU' k)
    (preimage_mono ball_subset_closedBall)
    fun w hw ↦ hJΩ' k w (mem_closedBall_zero_iff.1 (ball_subset_closedBall hw))
  -- The plane datum is smooth on the whole plane, including the pole.
  have hK (v : ℂ) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) ((2 : ℕ∞) + 1)
      (uncurry fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x v) :=
    contMDiff_negativePlanePerturbation_apply (hHb q) (hHbs q) v
  obtain ⟨σ, Z', v', hσ, -, hZC', -, -, hvc', hlim', hpt'⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj isOpen_univ hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) fun _ _ _ ↦ (hK 1).contMDiffAt)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) fun _ _ _ ↦
        (hK Complex.I).contMDiffAt)
      (fun w _ x ↦ hJ't w x) (fun C hC _ ↦ hJ'c C hC) (fun C hC _ ↦ hB' C hC) hU'
      (fun _ ↦ subset_univ _) (fun C hC _ ↦ hU'C C hC) (fun k ↦ (ha k).1)
      (fun k ↦ (ha k).2.1) (fun k ↦ (ha k).2.2.1) fun k ↦ (ha k).2.2.2
  rw [← compl_eq_univ_sdiff] at hvc' hlim'
  exact ⟨σ, Z', v', hσ, fun C hC ↦ hZC' C hC (subset_univ C), hvc', hlim',
    fun y hy ↦ hpt' y ⟨mem_univ y, hy⟩⟩

/-- **Compactness on the whole pieces at the long-neck end of a capping family, in a closed
manifold.** Combine the settings of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants`, with structures `J` over
the pair of pants `S` agreeing with `Jₖ` on the truncation `S_{(Lₖ - 2)/2}`, and of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_plane`, with structures `J'`
over the plane agreeing with `Jₖ ∘ ψ_{Lₖ}` on the disc `‖w‖ ≤ 2 exp (2π (Lₖ - 2)/2)`. Then along a
single subsequence `σ` the maps `uₖ` converge on `S` off a set `Z ⊆ S` to a map `v`, and the maps
`uₖ ∘ ψ_{Lₖ}` converge on the whole plane off a set `Z'` to a map `v'`, locally uniformly after
applying `e` and pointwise in `M`, where `Z` and `Z'` meet every compact subset of their piece in
finitely many points and `v`, `v'` are continuous off them. As the necks stretch, the capping
family thus converges on the whole pair of pants and on the whole inserted plane, including its
pole. For the input `q = 1` this is the long-neck end of the right unit, and for `q = 0` that of
the left unit. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_longNeck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ w x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → ∃ c > 0, ∀ w ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB' : ∀ C, IsCompact C → ∃ B, ∀ w ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hJΩ' : ∀ k w, ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ((L k - 2) / 2)) →
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) :
    ∃ (σ : ℕ → ℕ) (Z Z' : Set (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ C, IsCompact C → (Z' ∩ C).Finite) ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      ContinuousOn v' Z'ᶜ ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop Z'ᶜ ∧
      ∀ y ∉ Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
        (𝓝 (v' y)) := by
  -- On the pair of pants.
  obtain ⟨σ, Z, v, hσ, hZS, hZC, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants hq hHb hHbs hJ hJt
      he he_inj hJc hB hL4 hL hu hfl hJΩ hE
  -- On the inserted plane, along the same subsequence.
  obtain ⟨σ', Z', v', hσ', hZC', hvc', hlim', hpt'⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_plane hq hHb hHbs hJ'
      hJ't he he_inj hJ'c hB' (fun n ↦ hL4 (σ n)) (hL.comp hσ.tendsto_atTop) (fun n ↦ hu (σ n))
      (fun n ↦ hfl (σ n)) (fun n ↦ hJΩ' (σ n)) fun n ↦ hE (σ n)
  exact ⟨σ ∘ σ', Z, Z', v, v', hσ.comp hσ', hZS, hZC, hZC', hvc,
    hlim.comp_tendsto hσ'.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hσ'.tendsto_atTop, hvc',
    hlim', hpt'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
