/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Bubble

/-!
# The long-neck end of the capping families in a closed weakly exact manifold

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` along a neck of length `L` gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder. As
`L → ∞` the capped cylinder breaks into the pair of pants and the inserted plane.

In a closed manifold, smooth solutions of bounded Floer energy for neck lengths `Lₖ → ∞` have a
subsequence converging in `C¹` off finite sets `Z` and `Z'` of bubbling points, on a window of a
truncation of the pair of pants and, read through the plumbing charts `ψ_{Lₖ}`, on a window of the
inserted plane, and every bubbling point carries a bubble: a plane holomorphic for the frozen
structure there, whose area lies between a positive quantum and the mass lost there (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck`). When the
two-form is weakly exact (`TauCeti.IsWeaklyExact`), as the symplectic form of a closed
symplectically aspherical manifold is, such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` and `Z'`
are empty. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling at the long-neck end**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_capping_longNeck_of_isWeaklyExact`). Along one
  subsequence, the solutions converge in `C¹` on the whole window of the pair of pants to a Floer
  solution `v` of the pair-of-pants datum, and the solutions read through the plumbing charts
  converge in `C¹` on the whole window of the plane to a Floer solution `v'` of the negative plane
  datum; each limit has integrable energy density over its window and energy at most the energy
  bound.

The Floer cylinders that break off along the neck are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold NNReal Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **Compactness without bubbling at the long-neck end of a capping family in a closed weakly
exact manifold.** Let `ω` be a nondegenerate weakly exact two-form on a closed manifold `M`, under
the hypotheses of the compactness theorem with bubbles at this end,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck`: a compact window
`D` of the truncation `S_R` of the pair of pants and a compact window `D'` of the inserted plane,
on which the structures `J` and `J'` are uniformly tame, the Hamiltonian vector fields bounded, and
every frozen structure a smooth almost complex structure. Let `uₖ` be smooth maps on the capped
cylinder solving the Floer equation of the capping datum `K_{Lₖ}` for structures `Jₖ`, with Floer
energy at most `E₀` and neck lengths `Lₖ > 4`, `Lₖ ≥ R + 2` and `Lₖ ≥ 2ρ`, and let `Ω ⊆ D` and
`Ω' ⊆ D'` be open, with `Jₖ = J` on `Ω` and `Jₖ ∘ ψ_{Lₖ} = J'` on `Ω'`. Then no bubbling occurs:
there are a subsequence `φ` and maps `v`, `v'` such that, along `φ`,

* `v` is `C¹` on `Ω`, the solutions converge to `v` on `Ω` locally uniformly after applying `e`,
  pointwise, and in `C¹` in every chart of `M`, and `v` solves the Floer equation of the
  pair-of-pants datum for `J` on `Ω`, with integrable energy density and energy at most `E₀`;
* the same holds on `Ω'` for the maps `uₖ ∘ ψ_{Lₖ}`, the limit `v'`, the negative plane datum of
  `H_q` and the structures `J'`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_capping_longNeck_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hq : q ≠ inf)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B)
    {Ω Ω' : Set (ℝ × ℝ)} {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D) (hΩ' : IsOpen Ω') (hΩ'D : Ω' ⊆ D')
    (hL4 : ∀ k, 4 < L k) (hLR : ∀ k, R + 2 ≤ L k) (hLρ : ∀ k, 2 * ρ ≤ L k)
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
    (hJΩ : ∀ k, ∀ z ∈ Ω, Jk k z = J z)
    (hJΩ' : ∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v v' : ℝ × ℝ → M,
      -- The pair-of-pants piece.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop Ω ∧
      (∀ z ∈ Ω, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v) Ω ∧
      (∫ y in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) ≤ E₀ ∧
      -- The plane piece.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' Ω' ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop Ω' ∧
      (∀ z ∈ Ω', Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
        (𝓝 (v' z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
        (fderiv ℝ (extChartAt I α ∘ v')) atTop (Ω' ∩ v' ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
        (ω.perturbedMFDeriv
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
        Ω' ∧
      (∫ y in Ω', ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        v' y) ≤ E₀ := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨_, -, κ, κ', hκ, hκ', hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck hq hHb hHbs
      hD hDT hU' hD' hD'U' hD'ρ hJ hJt hJ₀ hJ' hJ't hJ'₀ he he_inj hc hJc hJ'c hBs hBt hB's hB't
  obtain ⟨φ, hφ, Z, Z', v, v', m, m', hZΩ, hZΩ', hv, hconv, hpt, hdconv, hvfl, hint, -, -, hvE,
    hbub, hv', hconv', hpt', hdconv', hvfl', hint', -, -, hvE', hbub'⟩ :=
    hcomp hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ hJΩ' hE
  -- A bubbling point `z` would carry a bubble of area at least a positive quantum and at most the
  -- mass lost at `z`, but a bubble of finite area has area zero in a weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hωW (hJt z (hΩD (hZΩ hz)))
      (hJ₀ z (hΩD (hZΩ hz))) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκw
    exact (hκ z).not_ge hκw
  have hZ' : Z' = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub' z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hωW (hJ't z (hΩ'D (hZΩ' hz)))
      (hJ'₀ z (hΩ'D (hZΩ' hz))) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκw
    exact (hκ' z).not_ge hκw
  subst hZ hZ'
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint hv' hconv' hpt'
  simp only [Finset.coe_empty, sdiff_empty] at hdconv' hvfl' hint'
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE hvE'
  exact ⟨φ, hφ, v, v', hv, hconv, hpt, hdconv, hvfl, hint, hvE, hv', hconv', hpt', hdconv', hvfl',
    hint', hvE'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
