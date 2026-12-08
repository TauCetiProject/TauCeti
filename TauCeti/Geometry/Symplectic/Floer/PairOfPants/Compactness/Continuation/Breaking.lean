/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking

/-!
# The pair-of-pants continuation family breaks off Floer cylinders along its ends

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts solutions `u` on `S = ℂ ∖ {0, 1}` of the Floer equation of the
perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with continuation
necks at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`. Over a
compact window of neck positions, bounded-energy sequences of such solutions converge off finitely
many bubbling points to a solution with an asymptotic orbit of the outer Hamiltonian at each end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LimitOrbit`). Energy may
also escape along an end, where a Floer cylinder breaks off. This file finds it, along each of the
three ends, for neck positions bounded above on that end. The long-neck end of the family, where
the neck positions go to infinity, is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Breaking`.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which
`s → ∞` along the end, both on the input ends `0` and `1` and on the output end `∞`. Beyond the
collar and the neck, where `s ≥ max 2 (L_q + 1)`, the datum `K_L` is the cylindrical datum
`H_q(t) dt` of the outer Hamiltonian, whatever the neck positions of the other ends
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`). So if the neck
positions `L_{k,q}` of the end `q` are all at most `Λ`, every member `K_{L_k}` is `H_q(t) dt`
beyond the single height `max 2 (Λ + 1)`. If moreover the structures are end structures `J'_q(t)`
in the positive end chart beyond the height `T₀`, the breaking along the ends of solutions on `S`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, applies beyond
`max T₀ (max 2 (Λ + 1))`: the readings `u ∘ φ'_q` are there Floer half-cylinders of the datum
`H'_q(t) dt` of the positive end (`TauCeti.Floer.positiveEndHamiltonian`, which is `H_q` on an
input end and the reversed Hamiltonian `-H_∞(-t)` on the output end) and of the structures
`J'_q(t)`, with energy at most that of `u`. The threshold `δ` depends only on the end data, not on
the inner Hamiltonians, the neck positions, the bound `Λ`, the height `T₀` or the structures over
the rest of `S`.

No condition is imposed on the inner Hamiltonians `G`, or on the neck positions of the other ends,
and the neck positions of the end `q` need not be bounded below: for `L_q ≤ 0` the datum on that
end is already the pair-of-pants datum of `H`.

## Main results

Both in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* The convergence of the translated ends,
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pantsContinuation`: for
  smooth solutions on `S` of the Floer equation of `K_{L_k}`, with neck positions `L_{k,q} ≤ Λ` on
  the end `q` and energy at most `E₀`, and heights `Rₖ → ∞`, a subsequence of the translated
  readings `uₖ(φ'_q(z + (Rₖ, 0)))` converges in `C¹`, off the translates `Z + (0, n)` of a finite
  set `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H'_q(t) dt` and `J'_q(t)`
  of energy at most `E₀`.
* The orbits at both ends of the limit cylinder,
  `exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pantsContinuation`: when
  moreover the one-periodic orbits of `H'_q` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.

These are the levels of the broken limits along the three ends. How they are joined to the limit
on `S` and to the end orbits of the solutions is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Matching`; the selection of
the heights of all levels with no loss of energy and the bubbles at the points of `Z` are not
treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}
  {G H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable [I.Boundaryless] [CompactSpace M]

/-- **The translated ends of the pair-of-pants continuation family converge in `C¹` to a Floer
cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let the
outer Hamiltonian `H_q` be of period one and `C³` for the end `q`, let `J'_q(t)` be end structures
on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`, and let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is
a threshold `δ > 0` with the following property. Let `L_k` be neck positions whose positions on the
end `q` are at most `Λ`, let `uₖ` be smooth maps on `S = ℂ ∖ {0, 1}` solving there the Floer
equation of the pair-of-pants perturbation `K_{L_k}` with continuation necks at `L_k` from any
inner Hamiltonians `G` to `H`, for structures `Jₖ` which beyond the height `T₀` are the end
structures `J'_q(t)` in the positive end chart `φ'_q`, with energy over `S` at most `E₀ ≥ 0`. Let
`Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)`
with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the translated ends
`vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))` and writing `G'` for the complement of the translates `Z + (0, n)`
of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H'_q(t) dt` of the positive end;
* `v` is `C¹` on `G'`, and the translated ends converge to `v` on `G'`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G'` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J'_q(t, v) (∂ₜv - X_{H'_q(t)}(v)) = 0` on `G'`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`.

On an input end `H'_q` is `H_q`; on the output end it is the reversed Hamiltonian `-H_∞(-t)`, and
reflected back, `w ↦ v(-w)` is a Floer cylinder of `H_∞`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`). -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pantsContinuation
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ Λ : ℝ⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ k, L k q ≤ Λ) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun T₀ Λ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond the height `max 2 (Λ + 1)`, past the collar and every neck of the end `q`, each member
  -- is `H_q(t) dt`; beyond `T₀` the structures are `J'_q`.
  exact h1 (T₀ := max T₀ (max 2 (Λ + 1)))
    (fun k w x hw ↦
      have hw' := (le_max_right T₀ _).trans hw
      pairOfPantsContinuationPerturbation_eq_smul_endAngularForm ((le_max_left _ _).trans hw')
        (by linarith [hL k, le_max_right 2 (Λ + 1)]) x)
    (fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)) hR hu hfl hE0 hE

/-- **The translated ends of the pair-of-pants continuation family converge to a Floer cylinder
between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pantsContinuation`, let
moreover `H_q` be `C⁴`, the end structures `J'_q(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
Hamiltonian `H'_q` of the positive end be nondegenerate. There is a threshold `δ > 0` with the
following property. Let `L_k` be neck positions whose positions on the end `q` are at most `Λ`, let
`uₖ` be smooth solutions on `S = ℂ ∖ {0, 1}` of the Floer equation of `K_{L_k}` for structures `Jₖ`,
equal to `J'_q(t)` beyond `T₀` in the positive end chart, with energy over `S` at most `E₀ ≥ 0`,
and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the translates
`Z + (0, n)` of `Z` and solving there the Floer equation of `H'_q(t) dt` and `J'_q(t)`, whose energy
density is integrable over the strip with integral at most `E₀`, such that the translated ends
`u_{φ n}(φ'_q(z + (R_{φ n}, 0)))` converge to `v` off the translates of `Z`, locally uniformly after
applying `e`, and the loops of `v` converge uniformly after applying `e`, and pointwise in `M`, to a
one-periodic orbit `x₋` of `H'_q` as `s → -∞` and to a one-periodic orbit `x₊` of `H'_q` as
`s → ∞`. On the output end these are orbits of the reversed Hamiltonian `-H_∞(-t)`, which run
backwards are orbits of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). -/
theorem exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pantsContinuation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
          0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ Λ : ℝ⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ k, L k q ≤ Λ) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J'_q(t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ Λ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond the height `max 2 (Λ + 1)`, past the collar and every neck of the end `q`, each member
  -- is `H_q(t) dt`; beyond `T₀` the structures are `J'_q`.
  exact h1 (T₀ := max T₀ (max 2 (Λ + 1)))
    (fun k w x hw ↦
      have hw' := (le_max_right T₀ _).trans hw
      pairOfPantsContinuationPerturbation_eq_smul_endAngularForm ((le_max_left _ _).trans hw')
        (by linarith [hL k, le_max_right 2 (Λ + 1)]) x)
    (fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)) hR hu hfl hE0 hE

end TauCeti.SmoothTwoForm.IsNondegenerate
