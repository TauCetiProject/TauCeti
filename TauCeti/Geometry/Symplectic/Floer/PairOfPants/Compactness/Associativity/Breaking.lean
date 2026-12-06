/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Topology.Separation.Basic

/-!
# Solutions of the associativity family break off Floer cylinders along their ends

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, of scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. In a closed manifold `M`, a sequence `uₖ` of solutions for parameters `τₖ` of bounded energy
converges off finitely many bubbling points to a solution of the limit datum, which breaks off a
periodic orbit at each of its four ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit`). Energy
may also escape along the ends, where Floer cylinders break off. This file finds them.

* **The input ends.** For `L > 2` the family is `H_i(t) dt` beyond the height `2` of the input end
  `i`, read through its end lift `z ↦ c τ i + a τ i φ₀(z)`
  (`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_of_two_le`), and the input discs of
  radius `‖a τ i‖ / 2` about the punctures are pairwise disjoint, so the part `s > 0` of every
  input end avoids the punctures. Read through the end lift, each `uₖ` is therefore a Floer
  half-cylinder of `H_i(t) dt` and of the end structures `J_i(t)` beyond the height `max T₀ 2`,
  with energy at most that of `uₖ`
  (`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). The end lift moves with `τₖ`, but in its coordinates
  the half-cylinder and its data do not. Read at heights `Rₖ → ∞`, the translated ends
  `uₖ(c τₖ i + a τₖ i φ₀(z + Rₖ))` converge, off the translates `Z + (0, n)` of a finite set `Z`,
  to a Floer cylinder of `H_i` and `J_i(t)` of energy at most the energy bound
  (`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_realChart_associativity`),
  which runs between two orbits of `H_i` when they are nondegenerate
  (`exists_pos_forall_exists_mem_periodicSolutions_off_translates_realChart_associativity`).
* **The output end.** The family is `Hout(t) dt` beyond the height `2` of the output end, read
  through `φ_∞` (`TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two`),
  and the punctures lie in the disc of radius `2 e^{2π}`, which the part `s > 1` of the output end
  avoids. Read in the positive end chart `ζ ↦ φ_∞(-ζ)` of the output end, in which it is a positive
  end, each `uₖ` is a Floer half-cylinder of the reversed Hamiltonian `-Hout(-t)` and of the
  structures `J_∞(-t)`. The translated ends `uₖ(φ_∞(-(z + (Rₖ, 0))))` converge to a Floer cylinder
  of `-Hout(-t)` and `J_∞(-t)`
  (`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_associativity`),
  which runs between two orbits of `-Hout(-t)` when they are nondegenerate
  (`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_associativity`).

All results are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, and are instances of the
breaking of Floer half-cylinders, `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`. The
energy bound is the Floer energy of the solutions over the sphere minus the punctures, which the
energy identity of the family bounds by their topological energy
(`IsNondegenerate.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le` in the namespace
`TauCeti.SmoothTwoForm`).
Only the end Hamiltonian and the end structures need to be regular; nothing is assumed of the
structures between the ends beyond the Floer equation.

These are the first levels of the broken limits along the four ends. That consecutive levels meet
is `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection of the heights
of all levels with no loss of energy, the bubbles at the points of `Z`, and the long-neck ends
`L → ∞` of the family are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I ⊤ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- **An input end of a solution of the associativity family is a Floer half-cylinder.** Let
`L > 2`, `τ ∈ ℝ`, and let `u` be a `Cⁿ` solution, `n ≥ 1`, of the Floer equation for `K_τ` and
`J(z, x)` on the plane minus the punctures of `τ`, of energy at most `E ≥ 0` there, where `J` is
the structure `J_i(t, x)`, tamed by `ω`, beyond `T₀` on the input end `i`. Then
`v(z) = u(c τ i + a τ i φ₀(z))` is `Cⁿ` on `s > max T₀ 2` and of period one in `t`, and it solves
the Floer equation for `H_i(t) dt` and `J_i(t)` on `s ≥ max T₀ 2 + 1`, with integrable energy
density over the half-strip `[max T₀ 2 + 1, ∞) × [0, 1)` and energy at most `E` there. -/
private theorem floer_and_setIntegral_le_realChart_associativityPerturbation
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H i))) (hL : 2 < L) {τ : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
          Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z))
        (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t + 1)) =
        u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t))) ∧
      (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jin z.2 (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2)
          (fun z ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z))
          z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
        (fun z ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z)))
        (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
        (fun z ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z))
        z ≤ E₀ := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Read through `w ↦ c τ i + a τ i w` and the positive end chart of `0`, the input end `i` is
  -- the end lift of `i`, and the end Hamiltonian is `H_i`.
  have hcomp : ((u ∘ realChart fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) ∘ positiveEndChart .zero) =
      fun z ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z) :=
    funext fun z ↦ by simp only [comp_apply, realChart_add_mul_positiveEndChart_zero]
  have hend := hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart
    (H := fun _ ↦ H i) (q := .zero) (ha i) (T := max T₀ 2)
    (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
      (fun z x v hz ↦ associativityPerturbation_cylindricalEndLift_of_two_le hL τ hH
        ((le_max_right T₀ 2).trans (by simpa using hz)) x v)
      (fun hw0 ↦ by
        rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
        linarith [le_max_right T₀ 2]) hw x)
    hH hHs ((isOpen_forall_ne equivRealProdCLM.symm.continuous))
    (fun ζ hζ ↦ by
      rw [realChart_add_mul_positiveEndChart_zero]
      exact ThricePuncturedSphere.equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne
        hsep (ha i) (by linarith [le_max_right T₀ 2]))
    hn hu (Jq := Jin)
    (fun s t x hs ↦ by
      rw [realChart_add_mul_positiveEndChart_zero]
      exact hJe s t x ((le_max_left T₀ 2).trans hs)) hJt hfl hE0 hE (b := max T₀ 2 + 1)
    (lt_add_one _)
  rwa [hcomp, positiveEndHamiltonian_of_endSign_eq_one _ Puncture.endSign_zero] at hend

/-- **The translated input ends of solutions of the associativity family converge in `C¹` to a
Floer cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`, let `L > 2`, let `H_i` be a period-one `C³` Hamiltonian, and let `J_τ(z, x)` be
structures which, for every parameter `τ ∈ C`, are equal to `J_i(t, x)` beyond `T₀` on the input
end `i` read through its end lift `z ↦ c τ i + a τ i φ₀(z)`, for end structures `J_i(t)` of period
one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map
into a normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `τₖ ∈ C` be parameters, `uₖ` smooth solutions of the Floer equation for `K_{τₖ}` and
`J_{τₖ}` on the plane minus the punctures of `τₖ`, with energy at most `E₀ ≥ 0` there, and
`Rₖ → ∞` heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the translated input
ends `vₖ(z) = uₖ(c τₖ i + a τₖ i φ₀(z + (Rₖ, 0)))` and writing `G` for the complement of the
translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H_i(t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_i(t, v) (∂ₜv - X_{H_i}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_realChart_associativity
    [I.Boundaryless] [CompactSpace M] (hω : ω.IsNondegenerate) {i : Fin 3}
    (hH : Periodic (H i) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i)))
    (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦ u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (realChart (fun z ↦
              associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                  zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hHs hH hJin hJt hJper he he_inj
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Read through the end lift, every `uₖ` is a Floer half-cylinder of `H_i` and `J_i` beyond
  -- `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_realChart_associativityPerturbation hω hH
    (hHs.of_le (by norm_num)) hL (J := J (τ k)) (hJe (τ k) (hτC k)) hJt (by simp) (hu k)
    (hfl k) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

/-- **The translated input ends of solutions of the associativity family converge to a Floer
cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_realChart_associativity`, let
moreover `H_i` be `C⁴`, the end structures `J_i(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of `H_i`
be nondegenerate. There is a threshold `δ > 0` with the following property. Let `τₖ ∈ C` be
parameters, `uₖ` smooth solutions of the Floer equation for `K_{τₖ}` and `J_{τₖ}` on the plane
minus the punctures of `τₖ`, with energy at most `E₀ ≥ 0` there, and `Rₖ → ∞` heights. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v`
of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and solving there the Floer
equation for `H_i(t) dt` and `J_i(t)`, whose energy density is integrable over the strip with
integral at most `E₀`, such that the translated input ends
`u_{φ n}(c τ_{φ n} i + a τ_{φ n} i φ₀(z + (R_{φ n}, 0)))` converge to `v` off the translates of
`Z`, locally uniformly after applying `e`, and the loops of `v` converge uniformly after applying
`e`, and pointwise in `M`, to a one-periodic orbit `x₋` of `H_i` as `s → -∞` and to a one-periodic
orbit `x₊` of `H_i` as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_realChart_associativity
    [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i))) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    (hJin : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (realChart (fun z ↦
            associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) (τ (φ n)) i *
                zero.cylindricalEndLift z) (w + (R (φ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hHs hH hJin hJt hJper he he_inj hde hnd
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Read through the end lift, every `uₖ` is a Floer half-cylinder of `H_i` and `J_i` beyond
  -- `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_realChart_associativityPerturbation hω hH
    (hHs.of_le (by norm_num)) hL (J := J (τ k)) (hJe (τ k) (hτC k)) hJt (by simp) (hu k)
    (hfl k) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

/-- **The output end of a solution of the associativity family is a Floer half-cylinder.** Let
`L > 2`, `τ ∈ ℝ`, and let `u` be a `Cⁿ` solution, `n ≥ 1`, of the Floer equation for `K_τ` and
`J(z, x)` on the plane minus the punctures of `τ`, of energy at most `E ≥ 0` there, where `J` is
the structure `J_∞(t, x)`, tamed by `ω`, beyond `T₀` on the output end, read through
`(s, t) ↦ φ_∞(-s, t)`. Then `v(z) = u(φ_∞(-z))` is `Cⁿ` on `s > max T₀ 2` and of period one in
`t`, and it solves the Floer equation for the reversed Hamiltonian `-Hout(-t)` and the structures
`J_∞(-t)` on `s ≥ max T₀ 2 + 1`, with integrable energy density over the half-strip
`[max T₀ 2 + 1, ∞) × [0, 1)` and energy at most `E` there. -/
private theorem floer_and_setIntegral_le_endChart_associativityPerturbation
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Hout)) (hL : 2 < L) {τ : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
          Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (endChart .inf (-z))) (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (endChart .inf (-(s, t + 1))) = u (endChart .inf (-(s, t)))) ∧
      (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jout (-z.2) (u (endChart .inf (-z))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
          (fun z ↦ u (endChart .inf (-z))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
        (fun z ↦ u (endChart .inf (-z)))) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -Hout (-w.2) x) (fun z ↦ u (endChart .inf (-z))) z ≤ E₀ := by
  obtain ⟨-, -, hcn⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Read through the identity and the positive end chart `ζ ↦ φ_∞(-ζ)` of `∞`, the end
  -- Hamiltonian is the reversed Hamiltonian `-Hout(-t)`.
  have hcomp : ((u ∘ realChart fun w ↦ 0 + 1 * w) ∘ positiveEndChart .inf) =
      fun z ↦ u (endChart .inf (-z)) :=
    funext fun z ↦ by
      simp only [comp_apply, TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
        Puncture.endSign_inf, neg_one_smul]
  have hend := hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart
    (H := fun _ ↦ Hout) (q := .inf) (c := 0) (a := 1) one_ne_zero (T := max T₀ 2)
    (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
      (fun z x v hz ↦ by
        simpa using associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two
          (H := H) (G := G) (G' := G') hL τ hHout
          (by simp only [Puncture.endSign_inf] at hz; linarith [le_max_right T₀ 2]) x v)
      (fun hw0 ↦ by
        rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
        linarith [le_max_right T₀ 2]) hw x)
    hHout hHouts (isOpen_forall_ne equivRealProdCLM.symm.continuous)
    (fun ζ hζ j hj ↦ by
      rw [TauCeti.Complex.realChart_zero_add_one_mul] at hj
      have hne : equivRealProdCLM.symm (positiveEndChart .inf ζ) ≠ 0 := by
        rw [positiveEndChart_apply, ← Puncture.endCenter_inf]
        exact equivRealProdCLM_symm_endChart_ne_endCenter _ _
      have hlt := (lt_fst_positiveEndCoord_inf_iff (r := max T₀ 2) hne).1
        (by rwa [fst_positiveEndCoord_positiveEndChart])
      rw [hj] at hlt
      have hexp : Real.exp (2 * π) ≤ Real.exp (2 * π * max T₀ 2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, le_max_right T₀ 2])
      linarith [hcn j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)])
    hn hu (Jq := fun t ↦ Jout (-t))
    (fun s t x hs ↦ by
      rw [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_mk, Puncture.endSign_inf,
        neg_one_mul, neg_one_mul]
      exact hJe s (-t) x ((le_max_left T₀ 2).trans hs)) (fun t x ↦ hJt (-t) x) hfl hE0 hE
    (b := max T₀ 2 + 1) (lt_add_one _)
  rw [hcomp, positiveEndHamiltonian_of_endSign_eq_neg_one _ Puncture.endSign_inf] at hend
  exact hend

/-- **The translated output ends of solutions of the associativity family converge in `C¹` to a
Floer cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`, let `L > 2`, let `Hout` be a period-one `C³` Hamiltonian, and let `J_τ(z, x)` be
structures which, for every parameter `τ ∈ C`, are equal to `J_∞(t, x)` beyond `T₀` on the output
end read through `(s, t) ↦ φ_∞(-s, t)`, for end structures `J_∞(t)` of period one in `t`, tamed by
`ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map into a normed space,
such as the Whitney embedding. There is a threshold `δ > 0` with the following property. Let
`τₖ ∈ C` be parameters, `uₖ` smooth solutions of the Floer equation for `K_{τₖ}` and `J_{τₖ}` on
the plane minus the punctures of `τₖ`, with energy at most `E₀ ≥ 0` there, and `Rₖ → ∞` heights.
Read the output end in the positive end chart `ζ ↦ φ_∞(-ζ)`, in which it is a positive end, through
the translates `vₖ(z) = uₖ(φ_∞(-(z + (Rₖ, 0))))`. Then there are a subsequence `φ`, a finite set
`Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that,
along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the reversed datum
  `-Hout(-t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for the reversed Hamiltonian `-Hout(-t)` and the structures
  `J_∞(-t)` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`.

Reflected back, `w ↦ v(-w)` is a Floer cylinder of `Hout` and `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`). -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_associativity
    [I.Boundaryless] [CompactSpace M] (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
          (fun w ↦ u (φ n) (endChart .inf (-(w + (R (φ n), 0))))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart .inf (-(z + (R (φ n), 0))))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    (H := fun t x ↦ -Hout (-t) x) (J := fun t ↦ Jout (-t))
    (hHouts.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg
    (hHout.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJout α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJt _ x) hJper.comp_neg he he_inj
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞`, every `uₖ` is a Floer half-cylinder of `-Hout(-t)` and
  -- `J_∞(-t)` beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_associativityPerturbation hω hHout
    (hHouts.of_le (by norm_num)) hL (J := J (τ k)) (hJe (τ k) (hτC k)) hJt (by simp) (hu k)
    (hfl k) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

/-- **The translated output ends of solutions of the associativity family converge to a Floer
cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_associativity`, let
moreover `Hout` be `C⁴`, the end structures `J_∞(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
reversed Hamiltonian `-Hout(-t)` be nondegenerate. There is a threshold `δ > 0` with the following
property. Let `τₖ ∈ C` be parameters, `uₖ` smooth solutions of the Floer equation for `K_{τₖ}` and
`J_{τₖ}` on the plane minus the punctures of `τₖ`, with energy at most `E₀ ≥ 0` there, and
`Rₖ → ∞` heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and
solving there the Floer equation for `-Hout(-t)` and `J_∞(-t)`, whose energy density is
integrable over the strip with integral at most `E₀`, such that the translated output ends
`u_{φ n}(φ_∞(-(z + (R_{φ n}, 0))))` converge to `v` off the translates of `Z`, locally uniformly
after applying `e`, and the loops of `v` converge uniformly after applying `e`, and pointwise in
`M`, to a one-periodic orbit `x₋` of `-Hout(-t)` as `s → -∞` and to a one-periodic orbit `x₊` of
`-Hout(-t)` as `s → ∞`. Run backwards, these are orbits of `Hout`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_associativity
    [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hL : 2 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, τ k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (endChart .inf (-(w + (R (φ n), 0))))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    (H := fun t x ↦ -Hout (-t) x) (J := fun t ↦ Jout (-t))
    (hHouts.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
    (hHout.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJout α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJt _ x) hJper.comp_neg he he_inj hde hnd
  refine ⟨δ, hδ, fun τ u R E₀ hR hτC hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞`, every `uₖ` is a Floer half-cylinder of `-Hout(-t)` and
  -- `J_∞(-t)` beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_associativityPerturbation hω hHout
    (hHouts.of_le (by norm_num)) hL (J := J (τ k)) (hJe (τ k) (hτC k)) hJt (by simp) (hu k)
    (hfl k) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
