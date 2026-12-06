/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Finitely many bubbling points on the pieces of plumbed four-punctured spheres

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product. In a closed manifold `M`, solutions of bounded energy
converge on the whole of both pieces off sets of bubbling points meeting every compact subset of
`S` in finitely many points
(`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), but the energy thresholds of that exhaustion argument
depend on the compact set, so it does not bound the number of bubbling points. This file shows that
both sets of bubbling points are finite, with at most `E / δ` points each for a threshold `δ > 0`
depending only on the data, for solutions of Floer energy at most `E`, when the structures on both
pieces are cylindrical on their three ends.

The theorem for Floer pairs of pants on exhausting truncations
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation`
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion`) asks for maps which are
`C³` on the whole pair of pants. A solution `uₖ` on `Σ_{Lₖ}` is not defined at `ψ_{Lₖ}(1)`, deep
in the end `q` of `S`, and `uₖ ∘ ψ_{Lₖ}` is not defined at the preimage of the other input of `S`,
far out on the end at `∞` of `S'`. The theorem is therefore applied to the clamped maps
`uₖ ∘ c_{Lₖ}` and `uₖ ∘ c'_{Lₖ}`, for the inner and outer clamps of the plumbed sphere
(`TauCeti.Floer.plumbedInnerClamp`, `TauCeti.Floer.plumbedOuterClamp`), which are `C³` on the whole
pair of pants and agree with `uₖ` and `uₖ ∘ ψ_{Lₖ}` near every point of the truncation
`S_{Lₖ/2 - 2}`. There the solutions solve the Floer equations of the two pairs of pants, with energy
at most `E` (`contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation`,
`contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap`), and these
truncations exhaust `S`. So every conclusion about the clamped maps is eventually one about the
solutions near each point of `S`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
  as the neck length tends to infinity, a subsequence of the solutions converges on the whole
  receiving pair of pants off a finite set `Z` of bubbling points with `#Z * δ ≤ E`, and read
  through the plumbing maps on the whole inserted pair of pants off a finite set `Z'` with
  `#Z' * δ ≤ E`.

The asymptotic orbits of the limits, the bubbles at the points of `Z` and `Z'` and the Floer
cylinders that break off along the neck are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- The truncation `S_{R - 1}` lies in the interior of the truncation `S_R`. -/
private theorem preimage_truncation_sub_one_subset (R : ℝ) :
    equivRealProdCLM.symm ⁻¹' truncation (R - 1) ⊆
      equivRealProdCLM.symm ⁻¹' interior (truncation R) := fun z hz ↦ by
  have h := mem_truncation.1 hz
  exact mem_interior_truncation ⟨h.1, h.2.1⟩ fun r ↦ (h.2.2 r).trans_lt (by linarith)

/-- **Floer pairs of pants on exhausting truncations, through maps agreeing with them near the
truncations.** The theorem for Floer pairs of pants on exhausting truncations, for maps `uₖ` which
need not be `C³` on the whole pair of pants `S` but agree near every point of the truncation
`S_{Tₖ}` with maps `u'ₖ` which are. The conclusions are those of that theorem, for the `uₖ`. -/
private theorem exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq
    (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃T : ℕ → ℝ⦄ ⦃u u' : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u' k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k), u' k =ᶠ[𝓝 z] u k) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
            z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' truncation (T k))) →
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' truncation (T k), ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
          E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation (T (φ n)), ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
      hH hHs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun T u u' E₀ hT hu' hagree hfl hint hle ↦ ?_⟩
  have hTm (k : ℕ) := (isCompact_preimage_truncation (T k)).isClosed.measurableSet
  -- On the truncations the energy densities of `u'ₖ` and of `uₖ` agree.
  have hρ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k)) :
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u' k) z =
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z :=
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hagree k z hz)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT hu'
    (fun k z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hagree k z hz)
      (hfl k z hz))
    (fun k ↦ (hint k).congr_fun (fun z hz ↦ (hρ k z hz).symm) (hTm k))
    (fun k ↦ (setIntegral_congr_fun (hTm k) (hρ k)).trans_le (hle k))
  -- Every point of `S` has a neighbourhood in a truncation `S_R`, which lies in `S_{T (φ n)}`
  -- for all large `n`; near its points `u' (φ n)` and `u (φ n)` then agree.
  have hloc (y : ℝ × ℝ) (hy : y ∈ thricePuncturedSphereReal) : ∃ W ∈ 𝓝 y, ∀ᶠ n in atTop,
      ∀ w ∈ W, u' (φ n) =ᶠ[𝓝 w] u (φ n) := by
    obtain ⟨R, hR⟩ := exists_subset_interior_truncation
      (isCompact_singleton (x := equivRealProdCLM.symm y))
      (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hy))
    refine ⟨equivRealProdCLM.symm ⁻¹' truncation R, mem_of_superset
      ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hR rfl))
      (preimage_mono interior_subset), ?_⟩
    filter_upwards [(hT.comp hφ.tendsto_atTop).eventually_ge_atTop R] with n hn w hw
    exact hagree _ w (preimage_mono (truncation_mono hn) hw)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, fun y hy ↦ ?_, hv, ?_, fun y hy ↦ ?_⟩
  · filter_upwards [hconc z hz ε hε] with n hn
    rwa [setIntegral_congr_fun (measurableSet_ball.inter (hTm _)) fun y hy ↦ hρ _ y hy.2] at hn
  · obtain ⟨N, hN, A', hA'⟩ := hbd y hy
    obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine ⟨N ∩ W, inter_mem hN hW, A', ?_⟩
    filter_upwards [hA', hWe] with n hn hnW w hw
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hnW w hw.2)]
    exact hn w hw.1
  · intro U hU y hy
    obtain ⟨t, ht, hte⟩ := hev U hU y hy
    obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine ⟨t ∩ W, inter_mem ht (mem_nhdsWithin_of_mem_nhds hW), ?_⟩
    filter_upwards [hte, hWe] with n hn hnW w hw
    simpa only [comp_apply, (hnW w hw.2).eq_of_nhds] using hn w hw.1
  · obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine (hpt y hy).congr' ?_
    filter_upwards [hWe] with n hn
    exact (hn y (mem_of_mem_nhds hW)).eq_of_nhds

/-- **The receiving piece of a plumbed four-punctured sphere, off finitely many bubbling points.**
The receiving-piece half of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
the solutions converge on the whole receiving pair of pants off a finite set `Z` of bubbling
points with `#Z * δ ≤ E`, at each of which the solutions eventually carry Floer energy at least
`δ` in every disc. -/
private theorem exists_pos_forall_subseq_off_finset_plumbedPerturbation_receiving
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq hω hHb
    hHbs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨hU, hUT, -, -, hLR⟩ := exhaustion_interior_truncation hL
  have hT : Tendsto (fun k ↦ (L k - 2) / 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos)
  have hTU (k : ℕ) := preimage_truncation_sub_one_subset ((L k - 2) / 2)
  have hTm (k : ℕ) := (isCompact_preimage_truncation ((L k - 2) / 2 - 1)).isClosed.measurableSet
  -- On the interior of the truncation `S_{(Lₖ - 2)/2}` the solutions are Floer pairs of pants of
  -- the receiving data, with energy at most `E₀`.
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have hflb (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))) :=
    hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz
  -- Near every point of the truncation `S_{Lₖ/2 - 2}` the clamped map is the solution.
  have hagree (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1)) :
      u k ∘ plumbedInnerClamp q (L k) =ᶠ[𝓝 z] u k := by
    have h := mem_preimage_truncation_iff.1 hz
    exact comp_plumbedInnerClamp_eventuallyEq hq (hL4 k) (u k) h.1 ((h.2 q).trans (by linarith))
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT
    (fun k ↦ contMDiffOn_comp_plumbedInnerClamp hq (hL4 k) (hu k)) hagree
    (fun k z hz ↦ hflb k z (hTU k hz)) (fun k ↦ (hb k).2.2.1.mono_set (hTU k))
    (fun k ↦ (setIntegral_mono_set (hb k).2.2.1
      (ae_restrict_of_forall_mem (hU k).measurableSet fun z hz ↦ floerEnergyDensity_nonneg hω
        (hJt z (preimage_truncation_subset_thricePuncturedSphereReal _ (hUT k hz)) (u k z))
        (hflb k z hz)) (.of_forall (hTU k))).trans (hb k).2.2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- On the truncation the energy densities of the plumbed and of the receiving data agree, so the
  -- energy of the receiving pair of pants over the part of a disc in the truncation is energy of
  -- the solutions over the disc.
  filter_upwards [hconc z hz ε hε] with n hn
  refine (ENNReal.ofReal_le_ofReal hn).trans
    (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans ?_)
  refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_ball.inter (hTm _))
    fun y hy ↦ ?_)) (lintegral_mono_set inter_subset_left)
  have h (x : M) := plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation hq hab
    (R := (L (φ n) - 2) / 2 - 1) (L := L (φ n)) (by linarith [hL4 (φ n)]) hy.2 x
  exact congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation (u (φ n))
    (funext fun x ↦ congrArg (· 1) (h x)) (funext fun x ↦ congrArg (· Complex.I) (h x))).symm

/-- **The inserted piece of a plumbed four-punctured sphere, off finitely many bubbling points.**
The inserted-piece half of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
the solutions read through the plumbing maps converge on the whole inserted pair of pants off a
finite set `Z'` of bubbling points with `#Z' * δ ≤ E`. -/
private theorem exists_pos_forall_subseq_off_finset_plumbedPerturbation_inserted
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq' : ∀ r t, ω.Tames (Jq' r t))
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (φ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) w ≤ A') ∧
        ContinuousOn v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) z)) atTop
            (𝓝 (v' z)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq hω hHa
    hHas hJ' hJ't hJq' hJqp' hJqs' hJend' he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ' hE ↦ ?_⟩
  obtain ⟨hU, hUT, -, -, hLR⟩ := exhaustion_interior_truncation hL
  have hT : Tendsto (fun k ↦ (L k - 2) / 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos)
  have hTU (k : ℕ) := preimage_truncation_sub_one_subset ((L k - 2) / 2)
  -- On the interior of the truncation `S_{(Lₖ - 2)/2}` the solutions read through the plumbing
  -- map are Floer pairs of pants of the inserted data, with energy at most `E₀`.
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have hfla (k : ℕ) (w : ℝ × ℝ)
      (hw : w ∈ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))) :=
    hJΩ' k w (hUT k hw) ▸ (ha k).2.1 w hw
  -- Near every point of the truncation `S_{Lₖ/2 - 2}` the clamped map is the solution read
  -- through the plumbing map.
  have hagree (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1)) :
      u k ∘ plumbedOuterClamp q (L k) =ᶠ[𝓝 z] u k ∘ realChart (q.plumbingMap (L k)) := by
    have h := mem_preimage_truncation_iff.1 hz
    exact comp_plumbedOuterClamp_eventuallyEq hq (hL4 k) (u k) h.1
      ((h.2 inf).trans (by linarith))
  exact hconv hT (fun k ↦ contMDiffOn_comp_plumbedOuterClamp hq (hL4 k) (hu k)) hagree
    (fun k z hz ↦ hfla k z (hTU k hz)) (fun k ↦ (ha k).2.2.1.mono_set (hTU k))
    (fun k ↦ (setIntegral_mono_set (ha k).2.2.1
      (ae_restrict_of_forall_mem (hU k).measurableSet fun z hz ↦ floerEnergyDensity_nonneg hω
        (hJ't z (preimage_truncation_subset_thricePuncturedSphereReal _ (hUT k hz)) _)
        (hfla k z hz)) (.of_forall (hTU k))).trans (ha k).2.2.2)

/-- **The two pieces of plumbed four-punctured spheres in a closed manifold, off finitely many
bubbling points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Ha`, `Hb` be
period-one `C³` Hamiltonians on `M` with `Hb q = Ha ∞`, `q ≠ ∞`, and let `J`, `J'` be structures on
the tangent spaces of `M` over the receiving and the inserted pair of pants `S`, `C²` read in the
chart at every point of `M` and tamed by `ω`, which beyond the height `2` of each end `r`, read in
its positive end chart `φ'_r`, are end structures `J_r(±t)` and `J'_r(±t)`: smooth almost complex
structures on `M` tamed by `ω`, of period one in `t` and jointly `C²` on `ℝ × M`. Let `e : M → F`
be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `uₖ` be `C³` solutions of the Floer equation of the
plumbed perturbation on the four-punctured spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, with `Lₖ > 4`
and `Lₖ → ∞`, for structures `Jₖ` which agree with `J` on the truncation `S_{(Lₖ - 2)/2}` and
with `J' ∘ ψ_{Lₖ}⁻¹` on its image under the plumbing map `ψ_{Lₖ}`, as the plumbed structure does,
and with Floer energy at most `E`. Then there are a subsequence `σ`, finite sets `Z, Z' ⊆ S` with
`#Z * δ ≤ E` and `#Z' * δ ≤ E`, and maps `v`, `v'`, continuous on `S \ Z` and `S \ Z'`, such that
along `σ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`,
  and every disc about a point of `Z'`, intersected with the truncation `S_{L_{σ n}/2 - 2}`,
  eventually carries energy at least `δ` of the maps `u_{σ n} ∘ ψ_{L_{σ n}}` for the inserted
  pair of pants, which is energy of the solutions over its image under `ψ_{L_{σ n}}`;
* the energy densities of the receiving and of the inserted pair of pants, of the solutions and
  of the solutions read through the plumbing maps, are eventually bounded near every point of
  `S \ Z` and of `S \ Z'` respectively;
* the solutions converge to `v` on `S \ Z`, and the solutions read through the plumbing maps
  converge to `v'` on `S \ Z'`, locally uniformly after applying `e` and pointwise in `M`.

No condition is put on the images of the solutions; the energy that escapes along the neck is not
seen by `v` and `v'`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (σ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (σ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) w ≤ A') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        ContinuousOn v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
            (𝓝 (v' y)) := by
  obtain ⟨δb, hδb, hrec⟩ := exists_pos_forall_subseq_off_finset_plumbedPerturbation_receiving hω
    hq hHb hHbs hab hJ hJt hJq hJqp hJqs hJend he he_inj
  obtain ⟨δa, hδa, hins⟩ := exists_pos_forall_subseq_off_finset_plumbedPerturbation_inserted hω
    hq hHa hHb hHas hHbs hab hJ' hJ't hJq' hJqp' hJqs' hJend' he he_inj
  refine ⟨min δb δa, lt_min hδb hδa, fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  -- The receiving piece first, then the inserted one along the subsequence it gives.
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ :=
    hrec hL4 hL hu hfl hJΩ hE
  obtain ⟨φ', Z', v', hφ', hZ', hcard', hconc', hbd', hv', hev', hpt'⟩ :=
    hins (L := L ∘ φ) (u := u ∘ φ) (Jk := Jk ∘ φ) (fun k ↦ hL4 _)
      (hL.comp hφ.tendsto_atTop) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hJΩ' _) fun k ↦ hE _
  have hφ't := hφ'.tendsto_atTop
  refine ⟨φ ∘ φ', Z, Z', v, v', hφ.comp hφ', hZ,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans hcard, hZ',
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans hcard',
    fun z hz ε hε ↦ (hφ't.eventually (hconc z hz ε hε)).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn,
    fun z hz ε hε ↦ (hconc' z hz ε hε).mono fun _ hn ↦ (min_le_right _ _).trans hn,
    fun y hy ↦ ?_, hbd', hv, TendstoLocallyUniformlyOn.comp_tendsto hev hφ't,
    fun y hy ↦ (hpt y hy).comp hφ't, hv', hev', hpt'⟩
  obtain ⟨N, hN, A', hA'⟩ := hbd y hy
  exact ⟨N, hN, A', hφ't.eventually hA'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
