/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange

/-!
# Floer cylinders breaking off along the input ends of the input-exchange family

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`. Beyond the height `2` of an input end `q ∈ {0, 1}`, every member of the family is the
cylindrical datum `H_q(t) dt` in the end coordinate of `q`, whatever `c`
(`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`). Solutions of the family with bounded
energy converge off finitely many bubbling points to a solution with an asymptotic orbit at each
end (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.LimitOrbit`). Energy may
also escape along an end, where a Floer cylinder breaks off. This file finds it along the input
ends, by the breaking along the ends of `S` for perturbations which are `H_q(t) dt` beyond a common
height (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`), read in the end
chart `φ_q` (`TauCeti.Floer.endChart`), which on an input end is the positive end chart.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_exchangePerturbation`:
  for solutions of the input-exchange family with parameters `0 ≤ cₖ ≤ 1` and energy at most `E₀`,
  and heights `Rₖ → ∞`, a subsequence of the translated readings `uₖ(φ_q(z + (Rₖ, 0)))` of an input
  end `q` converges in `C¹`, off the translates of a finite set `Z` with `#Z * δ ≤ E₀`, to a Floer
  cylinder of `H_q(t) dt` and `J_q(t)` of energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation`:
  when moreover the one-periodic orbits of `H_q` are nondegenerate, the limit cylinder runs between
  two orbits of `H_q`.

The output end of the input-exchange family, recentred at `cₖ`, is not treated here, nor are the
bubbles at the points of `Z` and the matching of the levels.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The translated input ends of solutions of the input-exchange family in a closed manifold
converge in `C¹` to a Floer cylinder of finite energy.** This is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`, read in the
end chart of the input end `q`, for the perturbations
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ`, `0 ≤ cₖ ≤ 1`, which beyond the height `2` of the
input end `q` are `H_q(t) dt` whatever `cₖ`: the threshold `δ` depends only on the end data, not on
the parameters `cₖ`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H q w.2)
          (fun w ↦ u (φ n) (endChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y ≤
          E₀ := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq),
    positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hq)] at h
  exact ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe ↦ h (T₀ := max T₀ 2)
    (K := fun k ↦ exchangePerturbation H (c k)) (fun k w x hw ↦
      exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
        ((le_max_right _ _).trans hw) x)
    fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)⟩

/-- **The translated input ends of solutions of the input-exchange family in a closed manifold
converge to a Floer cylinder between two orbits.** This is
`exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart`, read in the end
chart of the input end `q`, for the perturbations
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ`, `0 ≤ cₖ ≤ 1`, which beyond the height `2` of the
input end `q` are `H_q(t) dt` whatever `cₖ`: the threshold `δ` depends only on the end data, not on
the parameters `cₖ`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  have hH' := positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hq)
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj hde (by rwa [hH'])
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq), hH'] at h
  exact ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe ↦ h (T₀ := max T₀ 2)
    (K := fun k ↦ exchangePerturbation H (c k)) (fun k w x hw ↦
      exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
        ((le_max_right _ _).trans hw) x)
    fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
