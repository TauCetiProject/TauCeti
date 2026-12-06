/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds

/-!
# Floer cylinders breaking off along a cylindrical end

Let `K` be a Floer datum on a domain of `ℂ` which, on the end `q` of the thrice-punctured sphere,
is the cylindrical datum `H_q(t) dt` beyond a height `a`, and let the structures be end
structures `J'_q(t)` beyond `a` in the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`).
Let `uₖ` be smooth solutions on an open set `U` containing the whole image of `φ'_q`, with energy
at most `E₀`. Their readings `uₖ ∘ φ'_q` are Floer half-cylinders of the datum `H'_q(t) dt` of the
positive end (`TauCeti.Floer.positiveEndHamiltonian`) beyond `a`, with energy at most `E₀`
(`contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The breaking of Floer half-cylinders,
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, therefore applies to the readings, with a
threshold `δ` that depends only on the end data, not on the data `K` or the height `a`.

This applies to every family of Floer data on the pair of pants and its capped domains whose
members agree with `H_q(t) dt` beyond a uniform height on the end `q`, whenever the whole end lies
in the domain of the solutions. For an analytic closed manifold `M` it suffices that the part
`s > a` of the end lies in the domain: the readings are then half-cylinders beyond `a`
(`contMDiffOn_and_floer_and_setIntegral_le_positiveEndChart`), as for the pair of pants
`S = ℂ ∖ {0, 1}` itself, which contains only the part `s > 0` of each end.

## Main results

Both in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart`: for
  heights `Rₖ → ∞`, a subsequence of the translated readings `uₖ(φ'_q(z + (Rₖ, 0)))` converges in
  `C¹`, off the translates `Z + (0, n)` of a finite set `Z` of the strip with `#Z * δ ≤ E₀`, to a
  `C¹` Floer cylinder of `H'_q(t) dt` and `J'_q(t)` of energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart`: when
  moreover the one-periodic orbits of `H'_q` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart_of_lt`
  and `exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart_of_lt`:
  the same conclusions for an analytic `M` when the domain contains the end only beyond `a`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section WholeEnd

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **The translated ends of Floer solutions in a closed manifold converge in `C¹` to a Floer
cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q`
be a Hamiltonian of period one and `C³` for the end `q`, let `J'_q(t)` be end structures on the
tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`, and let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `Kₖ` be data equal to `H_q(t) dt` beyond the
height `a` of the end `q`, let `U` be an open set containing the whole image of the positive end
chart `φ'_q`, and let `uₖ` be smooth maps on `U` solving the Floer equation of `Kₖ` there for
structures `Jₖ`, which beyond `a` are the end structures `J'_q(t)` in the positive end chart, with
energy over `U` at most `E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a
finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t`
such that, along `φ`, for the translated ends `vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))` and writing `G` for
the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H'_q(t) dt` of the positive end;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J'_q(t, v) (∂ₜv - X_{H'_q(t)}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ, positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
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
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  have h (k : ℕ) := contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart hω
    (hKH k) hH (hHs.of_le (by norm_num)) (hJe k) hJqt hU hUq (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (sub_one_lt _) (fun k ↦ (h k).1.contMDiffOn)
    (fun k s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

/-- **The translated ends of Floer solutions in a closed manifold converge to a Floer cylinder
between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart`, let
moreover `H_q` be `C⁴`, the end structures `J'_q(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
Hamiltonian `H'_q` of the positive end be nondegenerate. There is a threshold `δ > 0` with the
following property. Let `Kₖ` be data equal to `H_q(t) dt` beyond the height `a` of the end `q`,
let `U` be an open set containing the whole image of the positive end chart `φ'_q`, let `uₖ` be
smooth solutions on `U` of the Floer equation of `Kₖ` for structures `Jₖ`, equal to `J'_q(t)`
beyond `a` in the positive end chart, with energy over `U` at most `E₀ ≥ 0`, and let `Rₖ → ∞` be
heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and
solving there the Floer equation of `H'_q(t) dt` and `J'_q(t)`, whose energy density is integrable
over the strip with integral at most `E₀`, such that the translated ends
`u_{φ n}(φ'_q(z + (R_{φ n}, 0)))` converge to `v` off the translates of `Z`, locally uniformly
after applying `e`, and the loops of `v` converge uniformly after applying `e`, and pointwise in
`M`, to a one-periodic orbit `x₋` of `H'_q` as `s → -∞` and to a one-periodic orbit `x₊` of `H'_q`
as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart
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
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ, positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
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
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  have h (k : ℕ) := contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart hω
    (hKH k) hH (hHs.of_le (by norm_num)) (hJe k) hJqt hU hUq (hu k) (hfl k) hE0 (hE k)
  exact h1 hR (sub_one_lt _) (fun k ↦ (h k).1.contMDiffOn)
    (fun k s t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun k ↦ (h k).2.1) (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

end WholeEnd

/-! ### Ends lying in the domain beyond a height

The domain of the solutions need only contain the part of the end beyond the height `a`. The
readings are then half-cylinders beyond `a`, by
`contMDiffOn_and_floer_and_setIntegral_le_positiveEndChart`, which is stated for an analytic
manifold `M`. -/

section BeyondHeight

variable [IsManifold I ⊤ M] {ω : SmoothTwoForm I M}

/-- **The translated ends of Floer solutions defined beyond a height converge in `C¹` to a Floer
cylinder of finite energy.** The conclusion of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart`, for an
analytic closed manifold `M`, holds when the open set `U` contains only the part `s > a` of the
image of the positive end chart `φ'_q`, beyond the height `a` from which the data `Kₖ` are
`H_q(t) dt` and the structures `Jₖ` are the end structures `J'_q(t)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart_of_lt
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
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
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  choose hu' hper hfl' hint hle using fun k ↦
    hω.contMDiffOn_and_floer_and_setIntegral_le_positiveEndChart (hKH k) hH
      (hHs.of_le (by norm_num)) hU hUq (by simp) (hu k) (hJe k) hJqt (hfl k) hE0 (hE k)
      (lt_add_one a)
  exact h1 hR (lt_add_one a) hu' hper hfl' hint hle

/-- **The translated ends of Floer solutions defined beyond a height converge to a Floer cylinder
between two orbits.** The conclusion of
`exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart`, for an
analytic closed manifold `M`, holds when the open set `U` contains only the part `s > a` of the
image of the positive end chart `φ'_q`, beyond the height `a` from which the data `Kₖ` are
`H_q(t) dt` and the structures `Jₖ` are the end structures `J'_q(t)`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart_of_lt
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
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, a ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, a ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      IsOpen U → (∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) → Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) U) →
      (∀ k, ∀ z ∈ U,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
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
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun a K U u J R E₀ hKH hJe hU hUq hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `a`.
  choose hu' hper hfl' hint hle using fun k ↦
    hω.contMDiffOn_and_floer_and_setIntegral_le_positiveEndChart (hKH k) hH
      (hHs.of_le (by norm_num)) hU hUq (by simp) (hu k) (hJe k) hJqt (hfl k) hE0 (hE k)
      (lt_add_one a)
  exact h1 hR (lt_add_one a) hu' hper hfl' hint hle

end BeyondHeight

end TauCeti.SmoothTwoForm.IsNondegenerate
