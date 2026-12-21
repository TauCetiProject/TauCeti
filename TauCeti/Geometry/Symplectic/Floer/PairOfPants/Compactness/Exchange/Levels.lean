/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.OutputBreaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The chains of levels breaking off along the ends of the input-exchange family

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, whose input ends are the ends at `0` and `1` of `S` and whose output end is the end at
`∞` recentred at `c`. Solutions `uₖ` of the family with parameters `cₖ` and bounded energy lose
energy along an end when a chain of Floer cylinders breaks off there. The first broken level along
each end is found in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Breaking` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.OutputBreaking`. This file
selects the heights of all levels along an end, with no loss of energy between them, and shows
that along a subsequence the translated ends converge to the whole chain, joined at orbits, from
the end orbit of any limit to the common end orbit of the solutions, sphere bubbles being allowed.
The chain is found along a subsequence `φ` and persists along `φ ∘ ψ` for every further
subsequence `ψ`, at the heights `σ i (ψ n)`, so one subsequence carries the chains along all three
ends at once.

* **The output end.** Read the output end through its end chart moved by `cₖ`,
  `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, in which `s → ∞` along the end. Beyond the height `2`, every
  member of the family read through the translation `w ↦ cₖ + 1 w` is `H_∞(t) dt` on the output end
  (`exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem`). So
  the chain of levels along ends read through affine maps
  (`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`) applies
  in the positive end chart `ζ ↦ φ_∞(-ζ)` of the output end, whose end data are the reversed
  Hamiltonian `-H_∞(-t)` and the structures `J_∞(-t)`
  (`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange`).
* **The input ends.** Beyond the height `2` of an input end `q`, every member of the family is
  `H_q(t) dt` in the end chart `φ_q`, whatever `cₖ`
  (`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`), so the chain of levels along an end
  of the pair of pants (`exists_pos_forall_exists_strictMono_levels_positiveEndChart`) applies,
  and the chain it finds along a subsequence persists along every further subsequence
  (`exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange`).
* **All three ends.** Extracting along the input end at `0`, then along the input end at `1`, then
  along the output end, one subsequence `φ` carries along `φ ∘ ψ`, for every further subsequence
  `ψ`, the chains along all three ends, each with the constants of its end
  (`exists_pos_forall_exists_strictMono_forall_levels_exchange`).

In each case the constants `δ`, `ℓ` and `κ` depend only on the end data, not on the parameters
`cₖ`, on the solutions or on the height beyond which the structures are cylindrical. The levels
along the output end are Floer cylinders of `-H_∞(-t) dt` and `J_∞(-t)` between orbits of
`-H_∞(-t)`; reflected back, `w ↦ v(-w)` is a Floer cylinder of `H_∞` and `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and the orbits of
`-H_∞(-t)`, run backwards, are those of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

**Bubble trees on the levels.** When the end structures are smooth almost complex structures,
every bubbling point `z = (s, t)` of every level carries a mass, the limit of the energies of the
translated ends over small discs about `z` minus that of the level, and a bubble tree of that mass
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the end structure frozen at `z`, along the same
subsequence as the chain and every further subsequence of it. The ends read in their charts are
Floer half-cylinders of the end data beyond the height `max T₀ 2 + 1`, so this is the chain of
levels with bubble trees of breaking half-cylinders
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`) on an input end, and
its reading through affine maps
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul`) on the
recentred output end, whose frozen structures are `J_∞(-t)`
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_exchange`,
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_inf_exchange`); the
three ends are again extracted one after the other
(`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange`).

The comparison of the chains with the limit on `S` of the solutions, whose end orbits start the
chains, is in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.BrokenLimit`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange`: the chain of levels
  along the recentred output end.
* `exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange`: the chain of levels along
  an input end.
* `exists_pos_forall_exists_strictMono_forall_levels_exchange`: the chains of levels along all
  three ends, along one subsequence.
* `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_inf_exchange`,
  `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_exchange` and
  `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange`: the same, with a
  mass and a bubble tree at every bubbling point of every level.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

/-! ### The output end -/

section Output

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions of the input-exchange family converge to a chain of levels along the recentred
output end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_∞` be `C⁴` and of
period one, with every one-periodic orbit of the reversed Hamiltonian `-H_∞(-t)` nondegenerate, let
`J_∞(t)` be structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C³` in the
charts of `M`, and let `e : M → F` be an injective `C¹` map with injective differential into a
finite-dimensional normed space. Then there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property.

Let `uₖ` be smooth solutions on `S = ℂ ∖ {0, 1}` of the Floer equation of
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ` for structures `Jₖ`, with `0 ≤ cₖ ≤ 1`, equal to
`J_∞(t)` beyond the height `T₀` of the output end read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, with
energy over `S` at most `E₀ ≥ 0`, and let every `e(uₖ(φ_∞(-s, 0) + (cₖ, 0)))` converge to
`e(x₁(0))` as `s → ∞`, for a one-periodic orbit `x₁` of `-H_∞(-t)`. Write
`Uₖ(ζ) = uₖ(φ_∞(-ζ) + (cₖ, 0))` for the recentred output ends. Then there is a subsequence `φ`
such that along `φ ∘ ψ`, for every further subsequence `ψ` (written `φ` below), there are heights
`σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `max T₀ 2 + 1`;
* every window `(σ i n, σ i n + ℓ)` of `U_(φ n)` carries energy at least `δ` for the datum
  `-H_∞(-t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ max T₀ 2 + 1 + D` and `s`
  more than `D` from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `-H_∞(-t)`, finite sets `Z i` of the
strip `ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing
`G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `-H_∞(-t) dt` and `J_∞(-t)`;
* the translated ends `z ↦ U_(φ n)(z + (σ i n, 0))` converge to `v i` on `G i`, locally uniformly
  after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence `χ`,
  if `e(U_(φ (χ n))(s, 0))` converges to `e(g(s, 0))` for all large `s`, and `e(g(s, 0))` converges
  to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `-H_∞(-t)`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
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
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the output end read through the translations `w ↦ cₖ + 1 w`, in its
  -- positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (q := inf) (Jq := fun t ↦ Jq (-t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ c u J E₀ hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_∞(t) dt` on the recentred output end, the structures are
  -- those of the end, and the recentred output end lies in `S`.
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ exchangePerturbation H (c k)) (U := fun _ ↦ thricePuncturedSphereReal)
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hx₁)
    (by simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux₁)
  simp only [Function.comp_def, realChart_ofReal_add_one_mul_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] at h'
  exact h'

/-- **Solutions of the input-exchange family converge to a chain of levels along the recentred
output end, with a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange`, with moreover every end
structure `J_∞(t)` a smooth almost complex structure, there are `δ > 0`, `ℓ > 0` and `κ > 0` such
that the chain of levels of that theorem, found along a subsequence `φ` and persisting along
`φ ∘ ψ` for every further subsequence `ψ`, carries masses `μ i` at the bubbling points of its
levels: writing `Z i` for the bubbling points of the level `v i` and
`wₙ(z) = u_(φ (ψ n))(φ_∞(-(z + (σ i n, 0))) + (c_(φ (ψ n)), 0))` for the translated recentred
output ends,

* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of `wₙ` over
  `B_ε(z)` for the datum `-H_∞(-t) dt` converge to `μ i z` plus the energy of `v i` over the
  punctured disc, and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wₙ`, for the smooth
  structure `J_∞(-t)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`).
-/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_inf_exchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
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
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (fun w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                  y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ -H inf (-w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq (-z.2) x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels with its trees along the output end read through the translations
  -- `w ↦ cₖ + 1 w`, in its positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-H_∞(-t)` and
  -- `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
      (q := inf) (Jq := fun t ↦ Jq (-t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg (fun t ↦ hJq₀ (-t)) he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ c u J E₀ hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_∞(t) dt` on the recentred output end, the structures are
  -- those of the end, and the recentred output end lies in `S`.
  have hk (k : ℕ) :=
    exchangePerturbation_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_inf_mem (H := H)
      (hc₀ k) (hc₁ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun k ↦ (c k : ℂ)) (a := fun _ ↦ 1)
    (K := fun k ↦ exchangePerturbation H (c k)) (U := fun _ ↦ thricePuncturedSphereReal)
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_thricePuncturedSphereReal) (fun k ↦ (hk k).2.2) hu hfl hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] using hx₁)
    (by simpa only [realChart_ofReal_add_one_mul_positiveEndChart_inf] using hux₁)
  simp only [Function.comp_def, realChart_ofReal_add_one_mul_positiveEndChart_inf,
    positiveEndHamiltonian_of_endSign_eq_neg_one H endSign_inf] at h'
  exact h'

end Output

/-! ### The input ends -/

section Input

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions of the input-exchange family converge to a chain of levels along an input end.**
This is `exists_pos_forall_exists_strictMono_levels_positiveEndChart`, read in the end chart
`φ_q` of the input end `q`, for the perturbations
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ`, `0 ≤ cₖ ≤ 1`, which beyond the height `2` of the
input end `q` are `H_q(t) dt` whatever `cₖ`. Let `H_q` be `C⁴` and of period one, with every
one-periodic orbit of `H_q` nondegenerate, let `J_q(t)` be structures of period one, tamed by `ω`
and `C³` in the charts of `M`, and let `e` be an injective `C¹` map with injective differential into
a finite-dimensional normed space. There are `δ > 0`, `ℓ > 0` and `κ > 0`, depending only on these
end data, with the following property. Let `uₖ` be smooth solutions on `S` of the Floer equation of
`K_{cₖ}` for structures `Jₖ` equal to `J_q(t)` beyond the height `T₀` of `φ_q`, with energy over `S`
at most `E₀ ≥ 0`, whose loops at `t = 0` converge along the end, after applying `e`, to a
one-periodic orbit `x₁` of `H_q`. Then along a subsequence the ends `uₖ ∘ φ_q`, translated to
heights `σ i n` above `max T₀ 2 + 1` drifting apart and escaping along the end, converge to a chain
of levels `v i` between orbits `γ 0, …, γ m = x₁` of `H_q`. Every window `(σ i n, σ i n + ℓ)`
carries energy at least `δ` for the datum `H_q(t) dt`, and, for some `D`, every window `(s, s + ℓ)`
far out along the end and more than `D` from every height carries energy less than `δ`, so no energy
is lost between the heights. There are finite bubbling sets `Z i` of the strip `ℝ × [0, 1)` with
`#(Z i) * κ ≤ E₀`; off the translates `Z i + (0, n)`, the level `v i` is `C¹` and solves the Floer
equation of `H_q(t) dt` and `J_q(t)`, and the translated ends converge to it locally uniformly after
applying `e`. Each level has energy at most `E₀` and runs from `γ i` to `γ (i + 1)`, and the chain
starts at the end orbit of every limit `v` of the solutions along the end. The chain is found along
a subsequence `φ` and persists along `φ ∘ ψ` for every further subsequence `ψ`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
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
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
            (u (φ (ψ n)) ∘ endChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart q (s, 0)))) atTop
              (𝓝 (e (v (endChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
            Tendsto (fun s ↦ e (v (endChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  have hpos := endSign_eq_one hq
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_positiveEndChart (q := q) hH hHs hJq hJqt
      hJqp he he_inj hde (by simpa only [positiveEndHamiltonian_of_endSign_eq_one H hpos] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ c u J E₀ hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_q(t) dt` on the input end `q`, whatever `cₖ`, and the
  -- structures are those of the end.
  have h' := h (T₀ := max T₀ 2) (K := fun k ↦ exchangePerturbation H (c k))
    (fun k w x hw ↦ exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
      ((le_max_right _ _).trans hw) x)
    (fun k s t x hs ↦ by
      rw [positiveEndChart_of_endSign_eq_one hpos]
      exact hJe k s t x ((le_max_left _ _).trans hs))
    hu hfl hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one H hpos] using hx₁)
    (by simpa only [positiveEndChart_of_endSign_eq_one hpos] using hux₁)
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  simp only [positiveEndChart_of_endSign_eq_one hpos,
    positiveEndHamiltonian_of_endSign_eq_one H hpos, max_assoc, max_self] at h'
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlev, hbase⟩ := h'
  -- The chain persists along every further subsequence `ψ`, at the heights `σ i (ψ n)`.
  refine ⟨φ, hφ, fun ψ hψ ↦ ⟨m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun D hD n s ↦ hD (ψ n) s,
    γ, Z, v, hγm, hγ, fun i ↦ ?_, fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩⟩
  obtain ⟨hZ, hcard, hv, hper, hconv, hrest⟩ := hlev i
  exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hψ.tendsto_atTop, hrest⟩

/-- **Solutions of the input-exchange family converge to a chain of levels along an input end, with
a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange`, with moreover every end
structure `J_q(t)` a smooth almost complex structure, there are `δ > 0`, `ℓ > 0` and `κ > 0` such
that the chain of levels of that theorem, found along a subsequence `φ` and persisting along
`φ ∘ ψ` for every further subsequence `ψ`, carries masses `μ i` at the bubbling points of its
levels: writing `Z i` for the bubbling points of the level `v i` and
`wₙ(z) = u_(φ (ψ n))(φ_q(z + (σ i n, 0)))` for the translated ends,

* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of `wₙ` over
  `B_ε(z)` for the datum `H_q(t) dt` converge to `μ i z` plus the energy of `v i` over the
  punctured disc, and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wₙ`, for the smooth
  structure `J_q(t)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`).
-/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_exchange
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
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
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
            (u (φ (ψ n)) ∘ endChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                  (fun w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jq z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H q w.2) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
                (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart q (s, 0)))) atTop
              (𝓝 (e (v (endChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
            Tendsto (fun s ↦ e (v (endChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  have hpos := endSign_eq_one hq
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`, so the ends
  -- read in `φ_q` are Floer half-cylinders of `H_q(t) dt` and `J_q(t)`, whose chains of levels
  -- carry masses and trees.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi hHs hH hJq hJqp
      hJq₀ he he_inj hde hJqt hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ c u J E₀ hc₀ hc₁ hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_q(t) dt` on the input end `q`, whatever `cₖ`, and the
  -- structures are those of the end; so beyond `max T₀ 2 + 1` the readings `uₖ ∘ φ_q` are Floer
  -- half-cylinders, smooth for `s > 0`, with energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω
    (T₀ := max T₀ 2) (fun w x hw ↦ exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
      ((le_max_right _ _).trans hw) x) hH (hHs.of_le (by norm_num)) hJqt
    (fun s t x hs ↦ by
      rw [positiveEndChart_of_endSign_eq_one hpos]
      exact hJe k s t x ((le_max_left _ _).trans hs)) (hu k) (hfl k) hE0 (hE k)
  rw [positiveEndChart_of_endSign_eq_one hpos,
    positiveEndHamiltonian_of_endSign_eq_one H hpos, max_assoc, max_self] at hk
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hlevi, hbase⟩ :=
    hlev (u := fun k ↦ u k ∘ endChart q) (by positivity) (fun k ↦ (hk k).1)
      (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2) hx₁ hux₁
  -- The chain, its masses and its trees persist along every further subsequence `ψ`, at the
  -- heights `σ i (ψ n)`.
  refine ⟨φ, hφ, fun ψ hψ ↦ ⟨m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), hlight.imp fun D hD n s ↦ hD (ψ n) s,
    γ, Z, v, μ, hγm, hγ, fun i ↦ ?_,
    fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) (g := g ∘ endChart q) hg hx hgx⟩⟩
  obtain ⟨hZ, hcard, hv, hper, hconv, hfloer, hint, hκμ, hμ, hμE, htree, hbot, hbot', htop,
    htop'⟩ := hlevi i
  exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hψ.tendsto_atTop, hfloer, hint, hκμ,
    fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop, hμE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hψ⟩,
    hbot, hbot', htop, htop'⟩

end Input

/-! ### The three ends along one subsequence -/

section Assembly

/-- Constants for the three ends from constants for each end: positive constants `δ, ℓ, κ` with a
property `P q` at each input end `q` and with a property `Q` at the output end give one positive
triple of functions of the end with these properties. -/
private theorem exists_pos_forall_ne_inf_and_of_exists_pos {P : Puncture → ℝ → ℝ → ℝ → Prop}
    {Q : ℝ → ℝ → ℝ → Prop} (hP : ∀ q ≠ inf, ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, P q δ ℓ κ)
    (hQ : ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, Q δ ℓ κ) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      (∀ q ≠ inf, P q (δ q) (ℓ q) (κ q)) ∧ Q (δ inf) (ℓ inf) (κ inf) := by
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, κ₀, hκ₀, h₀⟩ := hP zero (by decide)
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, h₁⟩ := hP one (by decide)
  obtain ⟨δ₂, hδ₂, ℓ₂, hℓ₂, κ₂, hκ₂, h₂⟩ := hQ
  refine ⟨fun | zero => δ₀ | one => δ₁ | inf => δ₂, fun | zero => ℓ₀ | one => ℓ₁ | inf => ℓ₂,
    fun | zero => κ₀ | one => κ₁ | inf => κ₂, fun q ↦ ?_, fun q hq ↦ ?_, h₂⟩ <;> cases q
  exacts [⟨hδ₀, hℓ₀, hκ₀⟩, ⟨hδ₁, hℓ₁, hκ₁⟩, ⟨hδ₂, hℓ₂, hκ₂⟩, h₀, h₁, absurd rfl hq]

/-- One subsequence for the three ends from a subsequence for each end: if along every
reindexing `θ` of a sequence there is a subsequence `φ` along which, after every further
subsequence `ψ`, a property `A q` holds at each input end `q` and likewise a property `B` at the
output end, then one subsequence `φ` serves all three ends. The property `A q (φ, ψ)` is to depend
on `φ ∘ ψ` only, as `hA` records. -/
private theorem exists_strictMono_forall_ne_inf_and_of_forall_exists_strictMono
    {A : Puncture → (ℕ → ℕ) → (ℕ → ℕ) → Prop} {B : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hA : ∀ q φ ψ χ, A q φ (ψ ∘ χ) → A q (φ ∘ ψ) χ)
    (hAe : ∀ q ≠ inf, ∀ θ : ℕ → ℕ,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → A q (θ ∘ φ) ψ)
    (hBe : ∀ θ : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → B (θ ∘ φ) ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ q ≠ inf, ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → A q φ ψ) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → B φ ψ := by
  -- Extract along the input end at `0`, then along the input end at `1`, then along the output
  -- end.
  obtain ⟨φ₀, hφ₀, h₀⟩ := hAe zero (by decide) id
  obtain ⟨φ₁, hφ₁, h₁⟩ := hAe one (by decide) φ₀
  obtain ⟨φ₂, hφ₂, h₂⟩ := hBe (φ₀ ∘ φ₁)
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂, hφ₀.comp (hφ₁.comp hφ₂), fun q hq ψ hψ ↦ ?_, h₂⟩
  cases q
  · exact hA zero φ₀ (φ₁ ∘ φ₂) ψ (h₀ (hφ₁.comp (hφ₂.comp hψ)))
  · exact hA one (φ₀ ∘ φ₁) φ₂ ψ (h₁ (hφ₂.comp hψ))
  · exact absurd rfl hq

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions of the input-exchange family converge to chains of levels along all three ends
at once.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let the Hamiltonians `H_q`
be `C⁴` and of period one, with every one-periodic orbit of `H_q` nondegenerate for the input ends
`q ≠ ∞` and every one-periodic orbit of the reversed Hamiltonian `-H_∞(-t)` nondegenerate, let the
end structures `J_q(t)` be of period one, tamed by `ω` and `C³` in the charts of `M`, and let
`e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional normed
space. Then there are constants `δ_q, ℓ_q, κ_q > 0` for the three ends `q`, depending only on the
end data, with the following property.

Let `uₖ` be smooth solutions on `S = ℂ ∖ {0, 1}` of the Floer equation of
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ` for structures `Jₖ`, with `0 ≤ cₖ ≤ 1` and
energy over `S` at most `E₀ ≥ 0`, which beyond the height `T₀` are `J_q(t)` in the end chart `φ_q`
of each input end `q` and `J_∞(t)` in the recentred chart `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)` of the
output end. Let their ends converge at `t = 0`, after applying `e`, to one-periodic orbits: to an
orbit `x_q` of `H_q` along each input end `q`, and to an orbit `x_∞` of `-H_∞(-t)` along the
recentred output end. Then there is one subsequence `φ` such that along `φ ∘ ψ`, for every further
subsequence `ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange` at the two input ends and of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange` at the output end hold
with the constants of each end: along each end the solutions break into a chain of levels, which
off finitely many bubbling points (at most `E₀ / κ_q` per level) are `C¹` solutions of the Floer
equation of the end data and limits of the translated ends, between one-periodic orbits ending at
`x_q`, at heights above `max T₀ 2 + 1` drifting apart and escaping along the end, with no energy
lost between the heights, each chain starting at the end orbit of any limit along that end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_exchange (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ q α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) (hJqp : ∀ q, Periodic (Jq q) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q ≠ inf, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq q t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq inf t x) →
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
      ∀ ⦃x : Puncture → ℝ → M⦄,
      (∀ q ≠ inf, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      x inf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, ∀ q ≠ inf, Tendsto (fun s ↦ e (u k (endChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x inf 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ q ≠ inf, ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
            (u (φ (ψ n)) ∘ endChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x q ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart q (s, 0)))) atTop
              (𝓝 (e (v (endChart q (s, 0)))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
            Tendsto (fun s ↦ e (v (endChart q (s, 0)))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal (δ inf)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x inf ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ inf ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  obtain ⟨δ, ℓ, κ, hpos, hin, hinf⟩ := exists_pos_forall_ne_inf_and_of_exists_pos
    (fun q hq ↦ hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_exchange hq (hH q)
      (hHs q) (hJq q) (hJqt q) (hJqp q) he he_inj hde (hnd q hq))
    (hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_inf_exchange (hH inf)
      (hHs inf) (hJq inf) (hJqt inf) (hJqp inf) he he_inj hde hndinf)
  refine ⟨δ, ℓ, κ, hpos, fun T₀ c u J E₀ hc₀ hc₁ hJe hJeinf hu hfl hE0 hE x hx hxinf hux huxinf ↦
    exists_strictMono_forall_ne_inf_and_of_forall_exists_strictMono (fun _ _ _ _ ↦ id)
      (fun q hq θ ↦ ?_) fun θ ↦ ?_⟩
  -- Extract along each end from the solutions reindexed by `θ`; each chain persists along
  -- every further subsequence.
  · exact hin q hq (c := fun k ↦ c (θ k)) (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k))
      (fun k ↦ hc₀ (θ k)) (fun k ↦ hc₁ (θ k)) (fun k ↦ hJe (θ k) q hq) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx q hq) fun k ↦ hux (θ k) q hq
  · exact hinf (c := fun k ↦ c (θ k)) (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k))
      (fun k ↦ hc₀ (θ k)) (fun k ↦ hc₁ (θ k)) (fun k ↦ hJeinf (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) hxinf fun k ↦ huxinf (θ k)

/-- **Solutions of the input-exchange family converge to chains of levels along all three ends
at once, with a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_exchange`, with moreover every end structure
`J_q(t)` a smooth almost complex structure, there are constants `δ_q, ℓ_q, κ_q > 0` for the three
ends `q`, depending only on the end data, and one subsequence `φ` such that along `φ ∘ ψ`, for
every further subsequence `ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_exchange` at the two
input ends and of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_inf_exchange` at the
output end hold with the constants of each end: along each end the solutions break into a chain of
levels as in `exists_pos_forall_exists_strictMono_forall_levels_exchange`, every bubbling point
`z` of every level carries a mass `μ i z ≥ κ_q`, the energy of the level and of the masses at its
bubbling points together is at most `E₀`, and every such `z = (s, t)` carries a bubble tree of mass
`μ i z` along the translated ends, for the smooth structure frozen at `z` (`J_q(t)` on an input
end, `J_∞(-t)` on the recentred output end), with a mass gap `η > 0`
(`TauCeti.SmoothTwoForm.IsBubbleTree`). -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ q α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) (hJqp : ∀ q, Periodic (Jq q) 1)
    (hJq₀ : ∀ q t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q ≠ inf, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq q t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq inf t x) →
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
      ∀ ⦃x : Puncture → ℝ → M⦄,
      (∀ q ≠ inf, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      x inf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
      (∀ k, ∀ q ≠ inf, Tendsto (fun s ↦ e (u k (endChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart inf (-(s, 0)) + (c k, 0)))) atTop
        (𝓝 (e (x inf 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ q ≠ inf, ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
            (u (φ (ψ n)) ∘ endChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (u (φ (ψ n)) ∘ endChart q) z) < ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x q ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ q ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
                  (fun w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2)
              (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq q z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H q w.2) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
                (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart q (s, 0)))) atTop
              (𝓝 (e (v (endChart q (s, 0)))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 →
            Tendsto (fun s ↦ e (v (endChart q (s, 0)))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ inf) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ inf) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ inf) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart inf (-ζ) + (c (φ (ψ n)), 0))) z) <
            ENNReal.ofReal (δ inf)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x inf ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ inf ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ (ψ n)) (endChart inf (-(z + (σ i n, 0))) + (c (φ (ψ n)), 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ inf ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                  (fun w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                  y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ -H inf (-w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq inf (-z.2) x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -H inf (-w.2) x) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart inf (-(w + (σ i n, 0))) + (c (φ (ψ n)), 0)))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦
              e (u (φ (ψ (χ n))) (endChart inf (-(s, 0)) + (c (φ (ψ (χ n))), 0)))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  obtain ⟨δ, ℓ, κ, hpos, hin, hinf⟩ := exists_pos_forall_ne_inf_and_of_exists_pos
    (fun q hq ↦
      hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_exchange hq
        (hH q) (hHs q) (hJq q) (hJqt q) (hJqp q) (hJq₀ q) he he_inj hde (hnd q hq))
    (hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_inf_exchange
      (hH inf) (hHs inf) (hJq inf) (hJqt inf) (hJqp inf) (hJq₀ inf) he he_inj hde hndinf)
  refine ⟨δ, ℓ, κ, hpos, fun T₀ c u J E₀ hc₀ hc₁ hJe hJeinf hu hfl hE0 hE x hx hxinf hux huxinf ↦
    exists_strictMono_forall_ne_inf_and_of_forall_exists_strictMono (fun _ _ _ _ ↦ id)
      (fun q hq θ ↦ ?_) fun θ ↦ ?_⟩
  -- Extract along each end from the solutions reindexed by `θ`; each chain, with its masses and
  -- trees, persists along every further subsequence.
  · exact hin q hq (c := fun k ↦ c (θ k)) (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k))
      (fun k ↦ hc₀ (θ k)) (fun k ↦ hc₁ (θ k)) (fun k ↦ hJe (θ k) q hq) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx q hq) fun k ↦ hux (θ k) q hq
  · exact hinf (c := fun k ↦ c (θ k)) (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k))
      (fun k ↦ hc₀ (θ k)) (fun k ↦ hc₁ (θ k)) (fun k ↦ hJeinf (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) hxinf fun k ↦ huxinf (θ k)

end Assembly

end TauCeti.SmoothTwoForm.IsNondegenerate
