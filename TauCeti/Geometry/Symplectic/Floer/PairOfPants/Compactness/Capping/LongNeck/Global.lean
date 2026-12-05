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
  eventually contain every compact subset of `S` (`TauCeti.Floer.exhaustion_interior_truncation`).
  On `S_{Rₖ}` the capping datum is the pair-of-pants datum of the `H_q`
  (`isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation` in the
  namespace `TauCeti.SmoothTwoForm`), and the energy of `uₖ` there is at most `E`
  (`integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le`).
* **The inserted plane.** The open discs `‖w‖ < 2 exp (2π Rₖ)` exhaust the plane. On the closed
  disc, which lies outside the circle `s_∞ = -Lₖ/2` of the end of the plane
  (`TauCeti.ThricePuncturedSphere.Puncture.endSign_mul_re_endCoord_inf_le`), `uₖ ∘ ψ_{Lₖ}` solves
  the Floer equation of the negative plane datum of `H_q`
  (`contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap_single_inf` in the namespace
  `TauCeti.SmoothTwoForm`), with energy at most `E`
  (`integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le`).

On each piece the data no longer depend on `Lₖ`, so the compactness theorem for solutions on
exhausting domains in a closed manifold
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`) applies, first to the pair of pants and then, along the resulting
subsequence, to the plane. The proof follows the whole-piece theorem for plumbed four-punctured
spheres, `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Global`). The bubbling sets
meet every compact subset of the piece in finitely many points; they are not shown to be finite.
On the pair of pants, when the structures agree on the truncations with one structure that is
cylindrical on its three ends, a separate argument gives a subsequence converging off a finite set
of at most `E/δ` bubbling points, for a threshold `δ > 0`
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pairOfPants` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Finite`); on the
inserted plane no such finiteness is shown.

For smooth solutions the `C¹` form of that compactness theorem
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`) applies on each piece with the same exhaustions. The limits are then `C¹`
Floer solutions of the data of their piece off the bubbling sets, the convergence holds in `C¹`
there, and no energy is created: on each piece the energy of the limit off its bubbling set is at
most `E`, by Fatou's lemma along the exhausting domains. Finite energy is a hypothesis of the
theorems on the convergence of the ends to periodic orbits; they need a solution on the whole piece,
so they apply to the limits only once the bubbling points are removed.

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
* `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants`,
  `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_plane` and
  `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_longNeck`: for smooth
  solutions, the limits are moreover `C¹` Floer solutions of finite energy off the bubbling sets,
  and the convergence holds in `C¹`.

A joint bound on the energies of the two limits, their asymptotic orbits, the bubbles at the points
of `Z` and `Z'` and the Floer cylinders that break off along the neck are not treated here.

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
/-- The pair of pants at the long-neck end of a capping family is exhausted by the interiors `Uₖ` of
the truncations `S_{(Lₖ - 2)/2}`, on which the solutions are Floer pairs of pants for the structures
`J`, of energy at most `E₀`. -/
private theorem exists_exhaustion_capping_pants (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {L : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {E₀ : ℝ≥0} (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
    ∃ U : ℕ → Set (ℝ × ℝ), (∀ k, IsOpen (U k)) ∧ (∀ k, U k ⊆ thricePuncturedSphereReal) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop, C ⊆ U k) ∧
      (∀ k, ∀ z ∈ U k, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u k))
        (U k)) ∧
      ∀ k, ∫ z in U k, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
          E₀ := by
  have hR2 (k : ℕ) : (L k - 2) / 2 + 2 ≤ L k := by linarith [hL4 k]
  obtain ⟨hU, hUT, hUS, hUC, -⟩ := exhaustion_interior_truncation hL
  -- On `S_{(Lₖ - 2)/2}` the capping datum is the pair-of-pants datum, with energy at most `E₀`.
  have hb (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hω
    hq hHb hHbs (hR2 k)
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncation _)) subset_rfl
    (hU k).measurableSet (hUT k) (hu k) (hE k)
  exact ⟨_, hU, hUS, hUC,
    fun k ↦ isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation hq
      (hR2 k) (hfl k) (hUT k) fun z hz ↦ hJΩ k z (hUT k hz),
    fun k ↦ (hb k).1, fun k ↦ (hb k).2⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- The plane at the long-neck end of a capping family is exhausted by the open discs `U'ₖ` of
radius `2 exp (2π (Lₖ - 2)/2)`, which `ψ_{Lₖ}` maps into the capped cylinder and on which the maps
`uₖ ∘ ψ_{Lₖ}` solve the Floer equation of the negative plane datum of `Hb q` for the structures
`J'`, with energy at most `E₀`. -/
private theorem exists_exhaustion_capping_plane (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {L : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {E₀ : ℝ≥0} (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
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
    ∃ U' : ℕ → Set (ℝ × ℝ), (∀ k, IsOpen (U' k)) ∧
      (∀ C, IsCompact C → ∀ᶠ k in atTop, C ⊆ U' k) ∧
      (∀ k, MapsTo (realChart (q.plumbingMap (L k))) (U' k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) ∧
      (∀ k, ∀ w ∈ U' k, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' w ((u k ∘ realChart (q.plumbingMap (L k))) w))
        (ω.perturbedMFDeriv
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u k ∘ realChart (q.plumbingMap (L k))) w).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u k ∘ realChart (q.plumbingMap (L k)))) (U' k)) ∧
      ∀ k, ∫ w in U' k, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u k ∘ realChart (q.plumbingMap (L k))) w ≤ E₀ := by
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
  -- The closed disc of radius `rₖ` lies outside the circle `s_∞ = -Lₖ/2`.
  have hwL (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ equivRealProdCLM.symm ⁻¹' closedBall 0 (r k)) :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (by linarith [hL4 k])
      (mem_closedBall_zero_iff.1 hw)
  -- On `U'ₖ` the maps `uₖ ∘ ψ_{Lₖ}` solve the Floer equation of the plane datum, with energy at
  -- most `E₀` there.
  have hf (k : ℕ) := contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap_single_inf hq
    hHb hHbs (hL4 k) (hu k) (hfl k) (fun w hw ↦ hwL k w (preimage_mono ball_subset_closedBall hw))
    fun w hw ↦ hJΩ' k w (mem_closedBall_zero_iff.1 (ball_subset_closedBall hw))
  have ha (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le
    hω hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k)
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    (hU' k).measurableSet (preimage_mono ball_subset_closedBall) (hwL k)
    ((hu k).of_le (by norm_num)) (hE k)
  exact ⟨U', hU', hU'C, fun k w hw ↦ equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq
      (by linarith [hL4 k]) (hwL k w (preimage_mono ball_subset_closedBall hw)),
    fun k ↦ (hf k).2, fun k ↦ (ha k).1, fun k ↦ (ha k).2⟩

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
  obtain ⟨U, hU, hUS, hUC, hsfl, hsint, hsE⟩ := exists_exhaustion_capping_pants hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hL4 hL (fun k ↦ (hu k).of_le (by norm_num)) hfl hJΩ hE
  obtain ⟨σ, Z, v, hσ, hZS, hZC, -, -, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hB hU hUS hUC (fun k ↦ (hu k).mono fun z hz ↦ Or.inr (hUS k hz)) hsfl hsint hsE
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
  obtain ⟨U', hU', hU'C, hψ, hsfl, hsint, hsE⟩ :=
    exists_exhaustion_capping_plane hω hq hHb hHbs hL4 hL hu hfl hJΩ' hE
  obtain ⟨σ, Z', v', hσ, -, hZC', -, -, hvc', hlim', hpt'⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj isOpen_univ hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation (hHb q) (hHbs q) 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation (hHb q) (hHbs q)
        Complex.I)
      (fun w _ x ↦ hJ't w x) (fun C hC _ ↦ hJ'c C hC) (fun C hC _ ↦ hB' C hC) hU'
      (fun _ ↦ subset_univ _) (fun C hC _ ↦ hU'C C hC)
      (fun k ↦ (hu k).comp (contDiff_realChart_plumbingMap q (L k)).contMDiff.contMDiffOn (hψ k))
      hsfl hsint hsE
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

/-- **At the long-neck end of a capping family, the limit on the whole pair of pants is a `C¹`
Floer pair of pants of finite energy.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants`, for smooth solutions
`uₖ`, the subsequence `σ`, the set `Z ⊆ S` of bubbling points and the limit `v` can be chosen with
all the conclusions of that theorem and moreover:

* `v` is `C¹` on `S \ Z`, and the convergence holds in `C¹`: in the chart at every `α ∈ M`, the
  derivatives of the coordinate expressions of the solutions converge to that of `v` locally
  uniformly where `v` lies in the source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants datum of `Hb` for the structures
  `J`;
* `v` has finite energy for these data: its energy density is integrable on `S \ Z`, with energy
  there at most `E`. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants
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
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        (thricePuncturedSphereReal \ Z) ∧
      ∫ y in thricePuncturedSphereReal \ Z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤ E₀ := by
  obtain ⟨U, hU, hUS, hUC, hsfl, hsint, hsE⟩ := exists_exhaustion_capping_pants hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) hL4 hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ hE
  obtain ⟨σ, Z, v, hσ, hZS, hZC, -, -, hvC1, hlim, hpt, hdconv, hvfl, hen⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hHb hHbs Complex.I)
      hJt hJc hB hU hUS hUC (fun k ↦ (hu k).mono fun z hz ↦ Or.inr (hUS k hz)) hsfl hsint hsE
  exact ⟨σ, Z, v, hσ, hZS, hZC, hvC1, hlim, hpt, hdconv, hvfl, hen⟩

/-- **At the long-neck end of a capping family, the limit on the whole inserted plane is a `C¹`
Floer plane of finite energy.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_plane`, for smooth solutions
`uₖ`, the subsequence `σ`, the set `Z'` of bubbling points and the limit `v'` can be chosen with
all the conclusions of that theorem and moreover:

* `v'` is `C¹` off `Z'`, and the maps `uₖ ∘ ψ_{Lₖ}` converge to it in `C¹`: in the chart at every
  `α ∈ M`, the derivatives of their coordinate expressions converge to that of `v'` locally
  uniformly where `v'` lies in the source of the chart;
* `v'` solves off `Z'` the Floer equation of the negative plane datum of `Hb q` for the structures
  `J'`;
* `v'` has finite energy for these data: its energy density is integrable off `Z'`, with energy
  there at most `E`. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_plane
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
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      (∀ C, IsCompact C → (Z' ∩ C).Finite) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' Z'ᶜ ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop Z'ᶜ ∧
      (∀ y ∉ Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
        (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop (Z'ᶜ ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∉ Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
        (ω.perturbedMFDeriv
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
        Z'ᶜ ∧
      ∫ y in Z'ᶜ, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v' y ≤
          E₀ := by
  obtain ⟨U', hU', hU'C, hψ, hsfl, hsint, hsE⟩ := exists_exhaustion_capping_plane hω hq hHb hHbs
    hL4 hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ' hE
  obtain ⟨σ, Z', v', hσ, -, hZC', -, -, hvC1, hlim, hpt, hdconv, hvfl, hen⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj isOpen_univ hJ'
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation (hHb q) (hHbs q) 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation (hHb q) (hHbs q)
        Complex.I)
      (fun w _ x ↦ hJ't w x) (fun C hC _ ↦ hJ'c C hC) (fun C hC _ ↦ hB' C hC) hU'
      (fun _ ↦ subset_univ _) (fun C hC _ ↦ hU'C C hC)
      (fun k ↦ (hu k).comp (contDiff_realChart_plumbingMap q (L k)).contMDiff.contMDiffOn (hψ k))
      hsfl hsint hsE
  simp only [← compl_eq_univ_sdiff] at hvC1 hlim hdconv hen
  exact ⟨σ, Z', v', hσ, fun C hC ↦ hZC' C hC (subset_univ C), hvC1, hlim,
    fun y hy ↦ hpt y ⟨mem_univ y, hy⟩, hdconv, fun y hy ↦ hvfl y ⟨mem_univ y, hy⟩, hen⟩

/-- **At the long-neck end of a capping family, the limits on the whole pieces are `C¹` Floer
solutions of finite energy.** Combine the settings of
`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants` and
`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_plane`, for smooth solutions
`uₖ`. Then along a single subsequence `σ` the maps `uₖ` converge in `C¹` on `S` off a set `Z ⊆ S`
to a `C¹` Floer pair of pants `v` for the pair-of-pants datum of `Hb`, and the maps `uₖ ∘ ψ_{Lₖ}`
converge in `C¹` on the whole plane off a set `Z'` to a `C¹` Floer plane `v'` for the negative plane
datum of `Hb q`, where `Z` and `Z'` meet every compact subset of their piece in finitely many
points, and each limit has energy at most `E` off its bubbling points. Finite energy and the Floer
equation off the bubbling sets are hypotheses of the theorems on the convergence of the ends to
periodic orbits, which need a solution on the whole piece and so apply only once the points of `Z`
and `Z'` are removed. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_longNeck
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
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        (thricePuncturedSphereReal \ Z) ∧
      ∫ y in thricePuncturedSphereReal \ Z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y ≤ E₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' Z'ᶜ ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop Z'ᶜ ∧
      (∀ y ∉ Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
        (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop (Z'ᶜ ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∉ Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
        (ω.perturbedMFDeriv
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
        Z'ᶜ ∧
      ∫ y in Z'ᶜ, ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v' y ≤
          E₀ := by
  -- On the pair of pants.
  obtain ⟨σ, Z, v, hσ, hZS, hZC, hvC1, hlim, hpt, hdconv, hvfl, hen⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_pants hq hHb hHbs hJ hJt
      he he_inj hJc hB hL4 hL hu hfl hJΩ hE
  -- On the inserted plane, along the same subsequence.
  obtain ⟨σ', Z', v', hσ', hZC', hvC1', hlim', hpt', hdconv', hvfl', hen'⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_capping_plane hq hHb hHbs hJ'
      hJ't he he_inj hJ'c hB' (fun n ↦ hL4 (σ n)) (hL.comp hσ.tendsto_atTop) (fun n ↦ hu (σ n))
      (fun n ↦ hfl (σ n)) (fun n ↦ hJΩ' (σ n)) fun n ↦ hE (σ n)
  exact ⟨σ ∘ σ', Z, Z', v, v', hσ.comp hσ', hZS, hZC, hZC', hvC1,
    hlim.comp_tendsto hσ'.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hσ'.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hσ'.tendsto_atTop, hvfl, hen.1, hen.2, hvC1', hlim', hpt',
    hdconv', hvfl', hen'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
