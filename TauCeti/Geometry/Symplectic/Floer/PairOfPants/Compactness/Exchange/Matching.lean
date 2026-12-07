/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.OutputBreaking
import TauCeti.Algebra.Ring.Periodic

/-!
# Matching the levels along the output end of the input-exchange family with its end orbits

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, whose output end is the end of `∞` recentred at the parameter `c`. Along a sequence
`uₖ` of solutions of `K_{cₖ}`, read the output end through its end chart moved by `cₖ`,
`(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, in which `s → ∞` along the end. At heights `Rₖ → ∞` of this end,
Gromov–Floer compactness gives a level `g`, the limit of the readings
`uₖ(φ_∞(-(s + Rₖ), -t) + (cₖ, 0))`, a Floer cylinder of the reversed Hamiltonian `-H_∞(-t)` and the
structures `J_∞(-t)`
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_exchange`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). For the limit configuration to be a broken
solution, the levels must be joined at orbits. This file proves the matching conditions along the
recentred output end, in the same namespace, assuming that every one-periodic orbit of
`-H_∞(-t)` is nondegenerate. Here `v` is the limit of the readings `uₖ(φ_∞(-s, -t) + (cₖ, 0))`
themselves, the output end of the limit solution read in its moved end chart.

* **The first level starts at the end orbit of the limit.** If no energy is lost along the neck
  between the heights `ρ` and `Rₖ - ρ` of the output end, and the loops of `v` converge to an orbit
  `x` as `s → ∞`, then the loops of `g` converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_exchange`); conversely, if the
  loops of `g` converge to `x` as `s → -∞`, then so do the loops of `v` as `s → ∞`
  (`tendstoUniformlyOn_endChart_inf_exchange_of_tendstoUniformlyOn_atBot`).
* **The last level ends at the end orbit of the solutions.** If the output ends of all `uₖ`
  converge to the same orbit `x`, and no energy is lost beyond the heights `Rₖ`, then the loops of
  `g` converge to `x` as `s → ∞`
  (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_exchange`).
* **Without breaking the limit keeps the end orbit.** If the output ends of all `uₖ` converge to
  the same orbit `x`, and no energy is lost along the whole output end, then the loops of `v`
  converge to `x` (`tendstoUniformlyOn_endChart_inf_exchange_of_forall_tendstoUniformlyOn`).

The orbits are those of `-H_∞(-t)`, read in the positive end chart `ζ ↦ φ_∞(-ζ)` of the output
end; run backwards, they are the orbits of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). Convergence is
uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F`, and the convergence of
the readings to `v` and to `g` is only assumed pointwise at heights far enough out, as for the
limits of Gromov–Floer compactness off their finitely many bubbling points.

These are the matching conditions along ends read through affine maps
(`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart` and its
companions), applied to the translations `w ↦ cₖ + 1 w`, along which the output end of `K_{cₖ}` is
the cylindrical end `H_∞(t) dt` beyond the height `2`
(`exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and the compactness
  of its moduli spaces up to breaking at the ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer
open TauCeti.Complex (realChart_ofReal_add_one_mul)

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The first level along the output end of the input-exchange family starts at the end orbit of
the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_∞` be `C³` and of
period one, with every one-periodic orbit of the reversed Hamiltonian `-H_∞(-t)` nondegenerate, and
let `J_∞(t)` be structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the
charts of `M`. Let `e : M → F` be an injective `C¹` map with injective differential into a
finite-dimensional normed space.

Let `uₖ` be `C³` solutions on `S = ℂ ∖ {0, 1}` of the Floer equation of
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ` for structures `Jₖ`, with `0 ≤ cₖ ≤ 1`, equal to
`J_∞(t)` beyond the height `T₀` of the output end read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`. Let
`Rₖ → ∞`, and suppose that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ`
of the readings `wₖ(z) = uₖ(φ_∞(-z) + (cₖ, 0))` for the datum `-H_∞(-t) dt`. Let
`e(wₖ(s, t)) → e(v(s, t))` for all large `s`, and `e(wₖ(s + Rₖ, t)) → e(g(s, t))` for all `s`
close enough to `-∞`, for `t ∈ [0, 1]`. If the loops of `v` converge uniformly to `e ∘ x` as
`s → ∞`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_exchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Beyond `max T₀ 2` the output end, read through `w ↦ cₖ + 1 w` in its positive end chart
  -- `ζ ↦ φ_∞(-ζ)`, carries the end data `-H_∞(-t) dt` and `J_∞(-t)`.
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1) (K := fun k ↦ exchangePerturbation H (c k))
    (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl hR
    ?_ ?_ ?_ hvx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_def, realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul, positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hv
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hg

/-- **The limit along the output end of the input-exchange family ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_exchange`, if the loops of the level
`g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` of the readings
`uₖ(φ_∞(-s, -t) + (cₖ, 0))` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_inf_exchange_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1) (K := fun k ↦ exchangePerturbation H (c k))
    (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl
    hR ?_ ?_ ?_ hgx
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [comp_def, realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul, positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hv
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hg

/-- **The last level along the output end of the input-exchange family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_exchange`, let the loops
`t ↦ uₖ(φ_∞(-s, -t) + (cₖ, 0))` of the output end of every `uₖ` converge uniformly to `e ∘ x` as
`s → ∞`. Let `Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`: for every
`δ > 0` there is `ρ` such that the energy of the readings `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))` for the datum
`-H_∞(-t) dt` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ_∞(-(s + Rₖ), -t) + (cₖ, 0))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_inf_exchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s + R k, t)) + (c k, 0)))) atTop
        (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1) (K := fun k ↦ exchangePerturbation H (c k))
    (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl
    ?_ hR ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hux
  · simpa only [comp_def, realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul, positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hg

/-- **Without breaking along the output end of the input-exchange family, the limit keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_inf_exchange`, let the loops
`t ↦ uₖ(φ_∞(-s, -t) + (cₖ, 0))` of the output end of every `uₖ` converge uniformly to `e ∘ x` as
`s → ∞`. Suppose that no energy is lost along the output end: for every `δ > 0` there is `ρ` such
that the energy of the readings `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))` for the datum `-H_∞(-t) dt` over
`(ρ, ∞) × [0, 1]` is eventually less than `δ`. If `e(uₖ(φ_∞(-s, -t) + (cₖ, 0))) → e(v(s, t))` for
all large `s` and `t ∈ [0, 1]`, then the loops of `v` converge uniformly to `e ∘ x` as
`s → ∞`. -/
theorem tendstoUniformlyOn_endChart_inf_exchange_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {T₀ : ℝ} {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u k (endChart inf (-z) + (c k, 0))) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart inf (-(s, t)) + (c k, 0)))) atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := inf) (Jq := fun t ↦ Jq (-t)) hω hH hHs
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
    (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1) (K := fun k ↦ exchangePerturbation H (c k))
    (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl
    ?_ ?_ ?_
  -- Read in the original coordinates, the readings are `z ↦ uₖ(φ_∞(-z) + (cₖ, 0))`.
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hux
  · simpa only [comp_def, realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul, positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hE
  · simpa only [realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
      neg_one_smul] using hv

end TauCeti.SmoothTwoForm.IsNondegenerate
