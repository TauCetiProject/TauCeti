/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Finitely many bubbling points on the pair of pants at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. In a closed manifold `M`, the solutions converge on the whole pair of
pants off a set of bubbling points meeting every compact subset of `S` in finitely many points
(`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_capping_pants` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), but the energy thresholds of that exhaustion argument
depend on the compact set, so it does not bound the number of bubbling points. This file shows that
the set of bubbling points on the pair of pants is finite, with at most `E₀ / δ` points for a
threshold `δ > 0` depending only on the data, for solutions of Floer energy at most `E₀`, when the
structures are cylindrical on the three ends of `S`.

On the truncation `S_{(L - 2)/2}` the capping datum is the pair-of-pants datum of the `H_q`
(`TauCeti.Floer.plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation`), so the
solutions are Floer pairs of pants there
(`isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation` in the namespace
`TauCeti.SmoothTwoForm`), with energy at most `E₀`
(`integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The truncations exhaust `S` as `L → ∞`, and the theorem
for Floer pairs of pants on exhausting truncations
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion`) applies. On the truncation
the energy densities of the capping datum and of the pair of pants agree, so the energy
concentrating at a bubbling point is energy of the solutions of the capping family.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pairOfPants`: as
  the neck length tends to infinity, a subsequence of the solutions of a capping family converges
  on the whole pair of pants off a finite set `Z` of bubbling points with `#Z * δ ≤ E₀`.

The asymptotic orbits of the limit are derived in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.LimitOrbit`. The
bubbling points on the inserted plane, the bubbles at the points of `Z` and the Floer cylinders that
break off along the neck are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **The pair-of-pants piece at the long-neck end of a capping family, off finitely many bubbling
points.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be period-one `C³`
Hamiltonians, and let `K_L` be the capping datum obtained by plumbing the negative plane with
Hamiltonian `Hb q` into the input end `q ∈ {0, 1}` of the pair of pants with Hamiltonians `Hb`,
along a neck of length `L`. Let `J` be structures on the tangent spaces of `M` over the pair of
pants `S`, `C²` read in the chart at every point of `M` and tamed by `ω`, which beyond the height
`2` of each end `r`, read in its positive end chart `φ'_r`, are the end structures `J_r(±t)`:
smooth almost complex structures on `M` tamed by `ω`, of period one in `t` and jointly `C²` on
`ℝ × M`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney
embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps on the
capped cylinder `ℂ ∖ {c_q'}` of the other input `q'` solving the Floer equation of `K_{Lₖ}` there
for structures `Jₖ`, with `Lₖ > 4`, `Lₖ → ∞` and Floer energy at most `E₀`, and with `Jₖ = J` on
the truncation `S_{(Lₖ - 2)/2}`. Then there are a subsequence `φ`, a finite set `Z ⊆ S` with
`#Z * δ ≤ E₀` and a map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`;
* the energy densities of the pair-of-pants datum of `Hb`, which are those of the solutions on the
  truncation `S_{(L_{φ n} - 2)/2}`, are eventually bounded near every point of `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions; the energy that escapes along the neck and into
the inserted plane is not seen by `v`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_capping_pairOfPants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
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
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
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
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
      hHb hHbs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  have hR2 (k : ℕ) : (L k - 2) / 2 + 2 ≤ L k := by linarith [hL4 k]
  have hT : Tendsto (fun k ↦ (L k - 2) / 2) atTop atTop :=
    ((tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos).congr fun k ↦ by ring
  have hTm (k : ℕ) := (isCompact_preimage_truncation ((L k - 2) / 2)).isClosed.measurableSet
  -- On the truncation `S_{(Lₖ - 2)/2}` the solutions are Floer pairs of pants of energy at most
  -- `E₀`, and the energy densities of the capping datum and of the pair of pants agree there.
  have hb (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hω
    hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hR2 k)
    (isCompact_preimage_truncation _) subset_rfl (hTm k) subset_rfl
    ((hu k).of_le (by norm_num)) (hE k)
  have hdens (k : ℕ) (y : ℝ × ℝ)
      (hy : y ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2)) :
      ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) y =
      ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u k) y := by
    have h (x : M) := plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation
      (Ha := Pi.single inf (Hb q)) (Hb := Hb) hq (by simp) (hR2 k) hy x
    exact ω.floerEnergyDensity_congr_perturbation (u k) (funext fun x ↦ congrArg (· 1) (h x))
      (funext fun x ↦ congrArg (· Complex.I) (h x))
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT
    (fun k ↦ (hu k).mono fun z hz ↦ Or.inr hz)
    (fun k ↦ isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation hq
      (hR2 k) (hfl k) subset_rfl (hJΩ k))
    (fun k ↦ (hb k).1) (fun k ↦ (hb k).2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy of the pair of pants over the part of a disc in the truncation is energy of the
  -- capping family over the disc.
  filter_upwards [hconc z hz ε hε] with n hn
  refine (ENNReal.ofReal_le_ofReal hn).trans
    (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans ?_)
  refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_ball.inter (hTm _))
    fun y hy ↦ ?_)) (lintegral_mono_set inter_subset_left)
  rw [hdens _ y hy.2]

end TauCeti.SmoothTwoForm.IsNondegenerate
