/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds

/-!
# Pairs of pants with core perturbations break off Floer cylinders along their ends

The pair-of-pants product counts solutions `u` on `S = ℂ ∖ {0, 1}` of the Floer equation
`(du - X_{K + δ})^{0,1} = 0`, where `K = TauCeti.Floer.pairOfPantsPerturbation H` is the
pair-of-pants perturbation of the end Hamiltonians `H_q`, and `δ = δ_s ds + δ_t dt` is a core
perturbation, used for transversality, supported in a set `D` on which the signed longitudinal
coordinate of the end `q` is at most `1`; for `δ = 0` these are the Floer pairs of pants
themselves. Bounded-energy sequences of such solutions converge off finitely many bubbling points
to a solution with an asymptotic orbit at each end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.LimitOrbit`). Energy may
also escape along an end, where a Floer cylinder breaks off. This file finds it, along each of the
three ends.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which
`s → ∞` along the end, both on the input ends `0` and `1` and on the output end `∞`. Beyond the
height `2` of the end the datum `K + δ` is the cylindrical datum `H_q(t) dt`
(`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`), and the part `s > 0` of the
end lies in `S` (`TauCeti.Floer.positiveEndChart_mem_thricePuncturedSphereReal`). So if beyond
the height `T₀` the structures are end structures `J'_q(t)` in the positive end chart, the reading
`u ∘ φ'_q` is, beyond `max T₀ 2`, a Floer half-cylinder of the datum `H'_q(t) dt` of the positive
end (`TauCeti.Floer.positiveEndHamiltonian`, which is `H_q` on an input end and the reversed
Hamiltonian `-H_∞(-t)` on the output end) and of the structures `J'_q(t)`, with energy at most
that of `u`. The breaking of Floer half-cylinders,
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, therefore applies to the readings, with
a threshold `δ` that depends only on the end data, not on the core perturbations, the height `T₀`
or the structures over the core.

The whole image of `φ'_q` does not lie in `S`: for some `s < 0` the positive end chart of every
end reaches an input puncture other than its own centre. So the breaking along an end where the
data are cylindrical on a domain containing the whole end,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, does not apply here;
the readings are half-cylinders only beyond a height.

## Main results

Both in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* The convergence of the translated ends,
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add`:
  for smooth solutions on `S` of the Floer equation of `K + δₖ`, with core perturbations `δₖ`
  supported in a common set `D` of the core of the end `q` and energy at most `E₀`, and heights
  `Rₖ → ∞`, a subsequence of the translated readings `uₖ(φ'_q(z + (Rₖ, 0)))` converges in `C¹`,
  off the translates `Z + (0, n)` of a finite set `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹`
  Floer cylinder of `H'_q(t) dt` and `J'_q(t)` of energy at most `E₀`.
* The orbits at both ends of the limit cylinder,
  `exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pairOfPantsPerturbation_add`:
  when moreover the one-periodic orbits of `H'_q` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.

These are the first levels of the broken limits along the three ends. That consecutive levels
meet is `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection of the
heights of all levels with no loss of energy and the bubbles at the points of `Z` are not treated
here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The end `q` of a pair of pants with a core perturbation is a Floer half-cylinder.** Let
`δ = δ_s ds + δ_t dt` vanish off a set `D` on which the signed longitudinal coordinate of the end
`q` is at most `1`, and let `u` be a `Cⁿ` solution, `n ≥ 1`, of the Floer equation of
`K + δ` and `J(z, x)` on `S = ℂ ∖ {0, 1}`, of energy at most `E₀ ≥ 0` there, where `J` is the end
structure `J'_q(t, x)`, tamed by `ω`, beyond `T₀` in the positive end chart. Then the reading
`u ∘ φ'_q` is `Cⁿ` on `s > max T₀ 2` and of period one in `t`, and it solves the Floer equation of
`H'_q(t) dt` and `J'_q(t)` on `s ≥ max T₀ 2 + 1`, with integrable energy density over the
half-strip `[max T₀ 2 + 1, ∞) × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_setIntegral_le_positiveEndChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H q))) {δs δt : ℝ × ℝ → M → ℝ}
    {D : Set (ℝ × ℝ)} (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
          u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x)
      u z) ≤ ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (positiveEndChart q z)) (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (positiveEndChart q (s, t + 1)) = u (positiveEndChart q (s, t))) ∧
      (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (u (positiveEndChart q z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (positiveEndChart q z)) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q z))) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q z)) z ≤ E₀ := by
  -- The perturbed datum as a one-form on `ℂ`, whose `ds` and `dt` components are those of
  -- `K + δ`; beyond the height `2` of the end `q` it is `H_q(t) dt`.
  obtain ⟨K, hK1, hKI, hKH⟩ : ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      ((fun z x ↦ K (equivRealProdCLM.symm z) x 1) =
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs z x) ∧
      ((fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt z x) ∧
      ∀ w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K w x = H q (q.endCoord w).im x • q.endAngularForm w :=
    ⟨fun w x ↦ pairOfPantsPerturbation H w x +
        (δs (equivRealProdCLM w) x • reCLM + δt (equivRealProdCLM w) x • imCLM),
      by funext z x; simp, by funext z x; simp,
      fun _ x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm hcore hs ht hw x⟩
  rw [← hK1, ← hKI] at hfl hE
  -- Read through the identity `w ↦ 0 + 1 w` and the positive end chart, the end `q` is a
  -- half-cylinder beyond `max T₀ 2`, where `K + δ` is `H_q(t) dt` and `J` is `J'_q`.
  have hend := hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart
    (K := K) (q := q) (c := 0) (a := 1) one_ne_zero (T := max T₀ 2)
    (fun w x hw ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [zero_add, one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        one_mul, hKH w x ((le_max_right T₀ 2).trans hw)])
    hH hHs isOpen_thricePuncturedSphereReal
    (fun ζ hζ ↦ by
      rw [realChart_zero_add_one_mul]
      exact positiveEndChart_mem_thricePuncturedSphereReal
        ((lt_max_of_lt_right two_pos).trans hζ))
    hn hu (Jq := Jq)
    (fun s t x hs' ↦ by
      rw [realChart_zero_add_one_mul]
      exact hJe s t x ((le_max_left T₀ 2).trans hs'))
    hJt hfl hE0 hE (b := max T₀ 2 + 1) (lt_add_one _)
  have hcomp : (u ∘ realChart fun w ↦ 0 + 1 * w) ∘ positiveEndChart q =
      fun z ↦ u (positiveEndChart q z) :=
    funext fun z ↦ by simp only [comp_apply, realChart_zero_add_one_mul]
  rw [hcomp] at hend
  exact hend

variable [I.Boundaryless] [CompactSpace M]

/-- **The translated ends of pairs of pants with core perturbations converge in `C¹` to a Floer
cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let
`H_q` be a Hamiltonian of period one and `C³` for the end `q`, let `J'_q(t)` be end structures on
the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`, and let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is
a threshold `δ > 0` with the following property. Let `δₖ = δ_{s,k} ds + δ_{t,k} dt` be core
perturbations vanishing off a set `D` on which the signed longitudinal coordinate of the end `q`
is at most `1`, let `uₖ` be smooth maps on `S = ℂ ∖ {0, 1}` solving there the Floer equation of
`K + δₖ`, for the pair-of-pants perturbation `K` of the Hamiltonians `H`, and structures `Jₖ`,
which beyond the height `T₀` are the end structures `J'_q(t)` in the positive end chart `φ'_q`,
with energy over `S` at most `E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Then there are a subsequence `φ`,
a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t`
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
* the energy density of `v` is integrable over the strip, with integral at most `E₀`.

On an input end `H'_q` is `H_q`; on the output end it is the reversed Hamiltonian `-H_∞(-t)`, and
reflected back, `w ↦ v(-w)` is a Floer cylinder of `H_∞`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`). -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃D : Set (ℝ × ℝ)⦄ ⦃δs δt : ℕ → ℝ × ℝ → M → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1) →
      (∀ k, ∀ z ∉ D, δs k z = 0) → (∀ k, ∀ z ∉ D, δt k z = 0) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt k z x) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt k z x)
        (u k) z) ≤ ENNReal.ofReal E₀) →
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
  refine ⟨δ, hδ, fun T₀ D δs δt u J R E₀ hcore hs ht hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2`.
  have h (k : ℕ) := floer_and_setIntegral_le_positiveEndChart_pairOfPantsPerturbation_add hω hH
    (hHs.of_le (by norm_num)) hcore (hs k) (ht k) (hJe k) hJqt (by simp) (hu k) (hfl k) hE0
    (hE k)
  exact h1 hR (lt_add_one (max T₀ 2)) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1)
    (fun k ↦ (h k).2.2.1) (fun k ↦ (h k).2.2.2.1) fun k ↦ (h k).2.2.2.2

/-- **The translated ends of pairs of pants with core perturbations converge to a Floer cylinder
between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_positiveEndChart_pairOfPantsPerturbation_add`,
let moreover `H_q` be `C⁴`, the end structures `J'_q(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
Hamiltonian `H'_q` of the positive end be nondegenerate. There is a threshold `δ > 0` with the
following property. Let `δₖ` be core perturbations vanishing off a set `D` on which the signed
longitudinal coordinate of the end `q` is at most `1`, let `uₖ` be smooth solutions on
`S = ℂ ∖ {0, 1}` of the Floer equation of `K + δₖ` for structures `Jₖ`, equal to `J'_q(t)` beyond
`T₀` in the positive end chart, with energy over `S` at most `E₀ ≥ 0`, and let `Rₖ → ∞` be heights.
Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`,
and a map `v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and solving there
the Floer equation of `H'_q(t) dt` and `J'_q(t)`, whose energy density is integrable over the
strip with integral at most `E₀`, such that the translated ends `u_{φ n}(φ'_q(z + (R_{φ n}, 0)))`
converge to `v` off the translates of `Z`, locally uniformly after applying `e`, and the loops of
`v` converge uniformly after applying `e`, and pointwise in `M`, to a one-periodic orbit `x₋` of
`H'_q` as `s → -∞` and to a one-periodic orbit `x₊` of `H'_q` as `s → ∞`. On the output end these
are orbits of the reversed Hamiltonian `-H_∞(-t)`, which run backwards are orbits of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_positiveEndChart_pairOfPantsPerturbation_add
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
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃D : Set (ℝ × ℝ)⦄ ⦃δs δt : ℕ → ℝ × ℝ → M → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, (∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1) →
      (∀ k, ∀ z ∉ D, δs k z = 0) → (∀ k, ∀ z ∉ D, δt k z = 0) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt k z x) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt k z x)
        (u k) z) ≤ ENNReal.ofReal E₀) →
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
  refine ⟨δ, hδ, fun T₀ D δs δt u J R E₀ hcore hs ht hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2`.
  have h (k : ℕ) := floer_and_setIntegral_le_positiveEndChart_pairOfPantsPerturbation_add hω hH
    (hHs.of_le (by norm_num)) hcore (hs k) (ht k) (hJe k) hJqt (by simp) (hu k) (hfl k) hE0
    (hE k)
  exact h1 hR (lt_add_one (max T₀ 2)) (fun k ↦ (h k).1) (fun k ↦ (h k).2.1)
    (fun k ↦ (h k).2.2.1) (fun k ↦ (h k).2.2.2.1) fun k ↦ (h k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
