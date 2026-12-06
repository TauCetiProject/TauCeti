/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Global
import TauCeti.Geometry.Symplectic.Floer.Rescaling.WeaklyExact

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

On the whole pieces, the `C¹` compactness theorem for solutions on the truncations exhausting them
gives limits off sets of bubbling points that are only known to meet each compact subset of `S`
in finitely many points, at each of which energy concentrates
(`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_plumbedPerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Global`). In a weakly exact
manifold energy concentrates nowhere: on a small disc about the point, eventually inside the
truncations, it would produce a bubble of positive area
(`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.WeaklyExact`). So these bubbling sets are empty too,
without any bound on their size.

* **Compactness without bubbling on the whole pieces**
  (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_plumbedPerturbation_of_isWeaklyExact`). Along a
  subsequence the solutions converge in `C¹` on compact subsets of the whole receiving pair of pants
  `S` to a `C¹` Floer pair of pants `v`, and their pullbacks by the plumbing maps on compact subsets
  of the whole inserted pair of pants to a `C¹` Floer pair of pants `v'`, with integrable energy
  densities, and the energies of `v` and `v'` over `S` add up to at most the energy bound.
* **The orbits at the ends**, the theorem
`exists_mem_periodicSolutions_tendstoUniformly_endChart_subseq_plumbedPerturbation_of_isWeaklyExact`
  below. For structures cylindrical on the ends of both pieces, these limits are finite-energy
  Floer pairs of pants on the whole of `S`, so each breaks off a `1`-periodic orbit at each of its
  three ends (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`).

So in a weakly exact manifold the limits at the broken-product end are two Floer pairs of pants,
with orbits at their ends, and Floer cylinders. The Floer cylinders breaking off along the neck
and along the free ends are not treated here.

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
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ z).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt z (hΩT (hZΩ hz))) (hJ₀ z (hΩT (hZΩ hz))) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  have hZ' : Z' = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub' z hz
    exact (hκ' z).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJ't z (hΩ'T (hZΩ' hz))) (hJ'₀ z (hΩ'T (hZΩ' hz))) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ hZ'
  simp only [Finset.coe_empty, sdiff_empty] at hv hlim hpt hdconv hvfl hint
  simp only [Finset.coe_empty, sdiff_empty] at hv' hlim' hpt' hdconv' hvfl' hint'
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hmE
  exact ⟨σ, v, v', hσ, hv, hlim, hpt, hdconv, hvfl, hint, hv', hlim', hpt', hdconv', hvfl', hint',
    hmE⟩

/-! ### The whole pieces -/

/-- A set `Z` of points of the pair of pants `S` at each of which energy concentrates, along smooth
Floer solutions `wₙ` of the pair-of-pants perturbation of `H` on open sets `Uₙ ⊆ S` exhausting
`S`, with energy at most `E₀` over `Uₙ`, is empty in a closed weakly exact manifold: on a small disc
about a point of `Z`, which lies in `Uₙ` for all large `n`, energy concentration is ruled out by
`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`. -/
private theorem eq_empty_of_concentration_of_isWeaklyExact (hω : ω.IsNondegenerate)
    (hωW : IsWeaklyExact ω.val) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {U : ℕ → Set (ℝ × ℝ)} {w : ℕ → ℝ × ℝ → M} {E₀ : ℝ≥0}
    (hU : ∀ n, IsOpen (U n)) (hUS : ∀ n, U n ⊆ thricePuncturedSphereReal)
    (hUC : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ n in atTop, C ⊆ U n)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (U n))
    (hfl : ∀ n, ∀ y ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n)) (U n))
    (hE : ∀ n, ∫ y in U n, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y ≤ E₀)
    {Z : Set (ℝ × ℝ)} (hZS : Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U n,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) :
    Z = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨δ, hδ, hzconc⟩ := hconc z hz
  -- A closed disc about `z` lies in `S`, and in `Uₙ` for all `n ≥ N`.
  obtain ⟨ρ, hρ, hρS⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_thricePuncturedSphereReal.mem_nhds (hZS hz))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hUC _ (isCompact_closedBall z ρ) hρS)
  have hballS : ball z ρ ⊆ thricePuncturedSphereReal := ball_subset_closedBall.trans hρS
  have hballU (n : ℕ) : ball z ρ ⊆ U (n + N) :=
    ball_subset_closedBall.trans (hN _ (Nat.le_add_left N n))
  have hsub (α : M) : ball z ρ ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target :=
    prod_mono hballS subset_rfl
  have hX (r : ℂ) (α : M) := ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation
    hH hHs r α).of_le one_le_two).mono (hsub α)
  -- The energy of `wₙ` over `Uₙ` is at most `E₀`.
  have hEn (n : ℕ) : ∫⁻ y in U n, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) ≤
        E₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) ((ae_restrict_iff' (hU n).measurableSet).2
      (Eventually.of_forall fun y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hUS n hy) _)
        (hfl n y hy))), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hE n)
  -- On that disc the solutions `w_{n + N}` see energy concentrating at `z`.
  refine hω.not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact hωW isOpen_ball
    (fun α ↦ ((hJ α).of_le one_le_two).mono (hsub α)) (hX 1) (hX Complex.I)
    (fun y hy ↦ hJt y (hballS hy)) (fun y hy ↦ hJ₀ y (hballS hy))
    (fun D hD hDb ↦ hJc D hD (hDb.trans hballS)) (fun D hD hDb ↦ hB D hD (hDb.trans hballS)) he
    he_inj (u := fun n ↦ w (n + N)) (E₀ := E₀) (fun n ↦ (hw _).mono (hballU n))
    (fun n y hy ↦ hfl _ y (hballU n hy)) (fun n ↦ (lintegral_mono_set (hballU n)).trans (hEn _))
    (mem_ball_self hρ) hδ
    fun r hr ↦ ?_
  have hball (n : ℕ) : ball z (min r ρ) ∩ U (n + N) = ball z r ∩ ball z ρ :=
    (inter_eq_left.2 ((ball_subset_ball (min_le_right r ρ)).trans (hballU n))).trans
      (ext fun _ ↦ mem_ball.trans lt_min_iff)
  filter_upwards [(tendsto_add_atTop_nat N).eventually (hzconc _ (lt_min hr hρ))] with n hn
  rwa [hball n] at hn

/-- **Compactness on the whole pieces of plumbed four-punctured spheres in a closed weakly exact
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact.
Under the hypotheses of the `C¹` compactness theorem on the whole pieces
(`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_plumbedPerturbation`), let moreover
every frozen structure `J(z, ·)` and `J'(z, ·)`, `z ∈ S`, be a smooth almost complex structure and
`e : M → F` be an injective `C¹` map. Let `uₖ` be smooth solutions of the Floer equation of the
plumbed perturbation on the four-punctured spheres `Σ_{Lₖ}`, with `Lₖ > 4` and `Lₖ → ∞`, for
structures `Jₖ` which agree with `J` on the truncation `S_{(Lₖ - 2)/2}` and with `J' ∘ ψ_{Lₖ}⁻¹`
on its image under the plumbing map `ψ_{Lₖ}`, and with Floer energy at most `E`. Then no bubbling
occurs on either piece: there are a subsequence `σ` and maps `v` and `v'` such that, along `σ`,

* `v` is `C¹` on the whole receiving pair of pants `S`, and the solutions `u_{σ n}` converge to
  `v` on `S`, locally uniformly after applying `e`, pointwise in `M`, and in `C¹` in every chart of
  `M`;
* `v` solves the Floer equation of the receiving pair of pants for `J` on `S`, with integrable
  energy density there;
* `v'` is `C¹` on the whole inserted pair of pants `S`, and the maps `u_{σ n} ∘ ψ_{L_{σ n}}`
  converge to `v'` on `S` in the same ways;
* `v'` solves the Floer equation of the inserted pair of pants for `J'` on `S`, with integrable
  energy density there;
* the energies of `v` and of `v'` over `S` add up to at most `E`.

The bubbling sets of the `C¹` theorem are characterized by energy concentration, which a weakly
exact manifold rules out (`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`). -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_plumbedPerturbation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ'₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' z x v = J₀ x v)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hBa : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ E) :
    ∃ (σ : ℕ → ℕ) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      -- The receiving pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop thricePuncturedSphereReal ∧
      (∀ y ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        thricePuncturedSphereReal ∧
      -- The inserted pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop thricePuncturedSphereReal ∧
      (∀ y ∈ thricePuncturedSphereReal,
        Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop
        (thricePuncturedSphereReal ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (v' y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
        thricePuncturedSphereReal ∧
      -- The two pieces together.
      (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v' y ≤
        E := by
  obtain ⟨σ, Z, Z', v, v', hσ, hZS, -, hZS', -, hconc, hconc', hv, hlim, hpt, hdconv, hvfl, hv',
    hlim', hpt', hdconv', hvfl', hint, hint', hsum⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_plumbedPerturbation hq hHa hHb
      hHas hHbs hab hJ hJ' hJt hJ't (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hJc hJ'c
      hBb hBa hL4 hL hu hfl hJΩ hJΩ' hE
  -- Along `σ`, the pieces are exhausted by the interiors `Uₙ` of the truncations
  -- `S_{(L_{σ n} - 2)/2}`, on which the solutions restrict to smooth Floer solutions of the two
  -- pairs of pants.
  obtain ⟨hU, hUT, hUS, hUC, hLR⟩ := exhaustion_interior_truncation hL
  have hσt := hσ.tendsto_atTop
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by norm_cast) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by norm_cast) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  -- The bubbling points of both pieces are points of energy concentration, so there are none.
  have hZ : Z = ∅ := eq_empty_of_concentration_of_isWeaklyExact hω hωW hHb hHbs hJ hJt hJ₀ he
    he_inj hJc hBb (fun n ↦ hU (σ n)) (fun n ↦ hUS (σ n))
    (fun C hC hCS ↦ hσt.eventually (hUC C hC hCS))
    (fun n ↦ (hb (σ n)).1) (fun n z hz ↦ hJΩ (σ n) z (hUT (σ n) hz) ▸ (hb (σ n)).2.1 z hz)
    (fun n ↦ (hb (σ n)).2.2.1) (fun n ↦ (hb (σ n)).2.2.2) hZS hconc
  have hZ' : Z' = ∅ := eq_empty_of_concentration_of_isWeaklyExact hω hωW hHa hHas hJ' hJ't hJ'₀
    he he_inj hJ'c hBa (fun n ↦ hU (σ n)) (fun n ↦ hUS (σ n))
    (fun C hC hCS ↦ hσt.eventually (hUC C hC hCS)) (fun n ↦ (ha (σ n)).1)
    (fun n w hw ↦ hJΩ' (σ n) w (hUT (σ n) hw) ▸ (ha (σ n)).2.1 w hw)
    (fun n ↦ (ha (σ n)).2.2.1) (fun n ↦ (ha (σ n)).2.2.2) hZS' hconc'
  subst hZ hZ'
  simp only [sdiff_empty] at hv hlim hpt hdconv hvfl hint hv' hlim' hpt' hdconv' hvfl' hint' hsum
  exact ⟨σ, v, v', hσ, hv, hlim, hpt, hdconv, hvfl, hint, hv', hlim', hpt', hdconv', hvfl', hint',
    hsum⟩

omit [I.Boundaryless] in
/-- A `C¹` Floer pair of pants `v` on the whole of `S`, for the pair-of-pants perturbation of `H`
and structures `J(z, x)` which are uniformly tame over compact subsets of `S` and cylindrical
beyond `T₀` on every end, with integrable energy density over `S`, breaks off a `1`-periodic orbit
of `H r` at the end `r`: this is the case of no exceptional points of
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`. -/
private theorem
    exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ}
    (hH : ∀ r, Periodic (H r) 1) (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {T₀ : ℝ} {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ r s t x, T₀ ≤ s → J (endChart r (r.endSign * s, t)) x = Jr r t x)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal)
    (hvfl : ∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (v y)) (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      thricePuncturedSphereReal) (r : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * R n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * R n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `max T₀ 2` of the end `r` the data are cylindrical.
  obtain ⟨c, hc, hJr⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc (hJe r)
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset
      (K := pairOfPantsPerturbation H) (T₀ := max T₀ 2) (Z := ∅) r
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm
        ((le_max_right T₀ 2).trans hw) x) (hH r) (hHs r) he isCompact_univ he_inj.injOn
      (fun x _ ↦ hde x) (by simpa using hv) (fun _ _ ↦ mem_univ _)
      (fun s t x hs ↦ hJe r s t x ((le_max_left T₀ 2).trans hs)) hc (fun t x _ v ↦ hJr t x v)
      (by simpa using hvfl) (by simpa using hint.lintegral_lt_top.ne)
  exact ⟨y, hy, h⟩

/-- **The limits on the whole pieces of plumbed four-punctured spheres in a closed weakly exact
manifold break off an orbit at each end.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_fderiv_subseq_plumbedPerturbation_of_isWeaklyExact`, let moreover
`F` be finite-dimensional and `e` have injective differential, and let the structures be
cylindrical on every end of both pieces: beyond a height `T₀` on the end `r`,
`J(φ_r(±s, t), x) = J_r(t, x)` on the receiving pair of pants and `J'(φ_r(±s, t), x) = J'_r(t, x)`
on the inserted one. Then the subsequence `σ` and the limits `v` and `v'` can be chosen with all the
conclusions of that theorem and moreover, at every end `r`, there are a `1`-periodic orbit `y` of
the Hamiltonian vector field of `Hb r` and heights `Rₙ → ∞` such that the loops
`t ↦ v(φ_r(±Rₙ, t))` converge to `y`, pointwise in `M` and uniformly after applying `e`, and
likewise for `v'` and an orbit of `Ha r`. At the end `q` of the receiving pair of pants and the end
`∞` of the inserted one these are the orbits at which the neck breaks; the Floer cylinders that may
break off along the neck between them are not treated here. -/
theorem
  exists_mem_periodicSolutions_tendstoUniformly_endChart_subseq_plumbedPerturbation_of_isWeaklyExact
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ'₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' z x v = J₀ x v)
    {T₀ : ℝ} {Jb Ja : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ r s t x, T₀ ≤ s → J (endChart r (r.endSign * s, t)) x = Jb r t x)
    (hJ'e : ∀ r s t x, T₀ ≤ s → J' (endChart r (r.endSign * s, t)) x = Ja r t x)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hBa : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
      Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ E) :
    ∃ (σ : ℕ → ℕ) (v v' : ℝ × ℝ → M), StrictMono σ ∧
      -- The receiving pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop thricePuncturedSphereReal ∧
      (∀ y ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        thricePuncturedSphereReal ∧
      -- The inserted pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
        (e ∘ v') atTop thricePuncturedSphereReal ∧
      (∀ y ∈ thricePuncturedSphereReal,
        Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop
        (thricePuncturedSphereReal ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ thricePuncturedSphereReal, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (v' y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
        thricePuncturedSphereReal ∧
      -- The two pieces together.
      (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v' y ≤
        E ∧
      -- The orbits at the ends of the two pieces.
      (∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
        ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
          TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * R n, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * R n, t))) atTop (𝓝 (y t))) ∧
      ∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
        ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
          TendstoUniformly (fun n t ↦ e (v' (endChart r (r.endSign * R n, t)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun n ↦ v' (endChart r (r.endSign * R n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨σ, v, v', hσ, hv, hlim, hpt, hdconv, hvfl, hint, hv', hlim', hpt', hdconv', hvfl', hint',
    hsum⟩ := exists_tendstoLocallyUniformlyOn_fderiv_subseq_plumbedPerturbation_of_isWeaklyExact hω
      hωW hq hHa hHb hHas hHbs hab hJ hJ' hJt hJ't hJ₀ hJ'₀ he he_inj hJc hJ'c hBb hBa hL4 hL hu hfl
      hJΩ hJΩ' hE
  refine ⟨σ, v, v', hσ, hv, hlim, hpt, hdconv, hvfl, hint, hv', hlim', hpt', hdconv', hvfl', hint',
    hsum, ?_, ?_⟩
  -- Each limit is a `C¹` Floer pair of pants of finite energy on the whole of `S`, with data
  -- cylindrical on its ends, so it breaks off an orbit at each end.
  · exact exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation hω
      hHb (fun r ↦ (hHbs r).of_le (by norm_num)) hJe he he_inj hde hJc hv hvfl hint
  · exact exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation hω
      hHa (fun r ↦ (hHas r).of_le (by norm_num)) hJ'e he he_inj hde hJ'c hv' hvfl' hint'

end TauCeti.SmoothTwoForm.IsNondegenerate
