/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Bubble

/-!
# Plumbed four-punctured spheres as the neck stretches, in a closed weakly exact manifold

Plumb the output end at `∞` of a pair of pants, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, `Hb q = Ha ∞`, along a neck of length `L`, as
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness`. As `L → ∞` these
four-punctured spheres break into the two pairs of pants: this is the broken-product end of the
families of four-punctured spheres behind the associativity of the pair-of-pants product. Let `ω`
be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over every
sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed symplectically
aspherical manifold.

In general, smooth solutions `uₖ` of the Floer equation of the plumbed perturbation on `Σ_{Lₖ}`, of
bounded energy, have a subsequence such that `uₖ` converges in `C¹` on an open `Ω` of a truncation
`S_R` of the receiving pair of pants off a finite set `Z`, and `uₖ ∘ ψ_{Lₖ}` on an open `Ω' ⊆ S_R`
of the inserted one off a finite set `Z'`, and every point of `Z` or `Z'` carries a bubble: a plane
holomorphic for the frozen structure of that piece at the bubbling point, whose area lies between a
positive quantum and the mass lost there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation`). In a
weakly exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` and `Z'`
are empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_plumbedPerturbation_of_isWeaklyExact`). Along a
  subsequence the solutions converge in `C¹` on compact subsets of `Ω` to a `C¹` Floer pair of pants
  `v` of the receiving piece, and their pullbacks by the plumbing maps converge in `C¹` on compact
  subsets of `Ω'` to a `C¹` Floer pair of pants `v'` of the inserted piece, and the energies of `v`
  over `Ω` and of `v'` over `Ω'` add up to at most the energy bound.

The Floer cylinders breaking off along the neck are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal ENNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **Compactness at the long-neck end of plumbed four-punctured spheres in a closed weakly exact
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact. Under
the hypotheses of the compactness theorem with bubbles
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation`), let
`uₖ` be smooth solutions of the Floer equation of the plumbed perturbation on the four-punctured
spheres `Σ_{Lₖ}`, with neck lengths `Lₖ > 4` and `Lₖ ≥ 2R + 2`, for structures `Jₖ(z, u)`, and with
Floer energy at most `E`, and let `Ω` and `Ω'` be open subsets of the truncation `S_R`, on which
`Jₖ = J` and `Jₖ ∘ ψ_{Lₖ} = J'` respectively. Then no bubbling occurs: there are a subsequence `σ`
and maps `v` and `v'` such that, along `σ`,

* `v` is `C¹` on `Ω`, and the solutions `u_{σ n}` converge to `v` on `Ω`, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation of the receiving pair of pants for `J` on `Ω`, with integrable
  energy density there;
* `v'` is `C¹` on `Ω'`, and the maps `u_{σ n} ∘ ψ_{L_{σ n}}` converge to `v'` on `Ω'` in the same
  ways;
* `v'` solves the Floer equation of the inserted pair of pants for `J'` on `Ω'`, with integrable
  energy density there;
* the energy of `v` over `Ω` and the energy of `v'` over `Ω'` add up to at most `E`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_plumbedPerturbation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (R : ℝ) {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J' z x))
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ'₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' z x v = J₀ x v)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hBa : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {Ω Ω' : Set (ℝ × ℝ)} {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hΩ : IsOpen Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    (hΩ' : IsOpen Ω') (hΩ'T : Ω' ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    (hL4 : ∀ k, 4 < L k) (hLR : ∀ k, 2 * R + 2 ≤ L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Ω, Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ E) :
    ∃ (σ : ℕ → ℕ) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      -- The receiving pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop Ω ∧
      (∀ y ∈ Ω, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v) Ω ∧
      -- The inserted pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' Ω' ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop Ω' ∧
      (∀ y ∈ Ω', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
        (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop (Ω' ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v') Ω' ∧
      -- The two pieces together.
      (∫ y in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∫ y in Ω', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v' y ≤
        E := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨_, -, κ, κ', hκ, hκ', hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation hq
      hHa hHb hHas hHbs hab R hJ hJ' hJt hJ't hJ₀ hJ'₀ he he_inj hc hJc hJ'c hBb hBa
  obtain ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', -, hv, hlim, hpt, hdconv, hvfl, hint, -, -, hbub,
    -, hv', hlim', hpt', hdconv', hvfl', hint', -, -, hbub', hmE⟩ :=
    hcomp hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE
  -- A bubbling point `z` of either piece would carry a bubble of area at least its quantum and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := hω.eq_empty_of_forall_exists_lintegral_eval₂_le_of_isWeaklyExact hωW
    (fun z hz ↦ hJt z (hΩT (hZΩ hz))) (fun z hz ↦ hJ₀ z (hΩT (hZΩ hz))) (fun z _ ↦ hκ z)
    fun z hz ↦ by
      obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
      exact ⟨w, hw.of_le (by simp), hwhol, hκw, (hwm.trans_lt ENNReal.ofReal_lt_top).ne⟩
  have hZ' : Z' = ∅ := hω.eq_empty_of_forall_exists_lintegral_eval₂_le_of_isWeaklyExact hωW
    (fun z hz ↦ hJ't z (hΩ'T (hZΩ' hz))) (fun z hz ↦ hJ'₀ z (hΩ'T (hZΩ' hz))) (fun z _ ↦ hκ' z)
    fun z hz ↦ by
      obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub' z hz
      exact ⟨w, hw.of_le (by simp), hwhol, hκw, (hwm.trans_lt ENNReal.ofReal_lt_top).ne⟩
  subst hZ hZ'
  simp only [Finset.coe_empty, sdiff_empty] at hv hlim hpt hdconv hvfl hint
  simp only [Finset.coe_empty, sdiff_empty] at hv' hlim' hpt' hdconv' hvfl' hint'
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hmE
  exact ⟨σ, v, v', hσ, hv, hlim, hpt, hdconv, hvfl, hint, hv', hlim', hpt', hdconv', hvfl', hint',
    hmE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
