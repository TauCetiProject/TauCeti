/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.End.Pullback
import TauCeti.Order.Filter.AtTopBot.Cluster

/-!
# The total energy of a broken solution of the associativity family

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
moving input ends. Solutions `uₙ` of the family in a closed manifold `M`, for parameters `τₙ → τ₀`,
converge along a subsequence to a broken configuration: a solution `v` for `K_{τ₀}`, a chain of
Floer cylinders along each of the four ends, and a tree of spheres at each of finitely many bubbling
points of these pieces
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_associativityPerturbation` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). That theorem bounds the energy of every single
piece with its bubbles by the energies of the `uₙ`. This file bounds the energy of all pieces
together, and concludes that there are no bubbles unless a definite amount of energy is lost
(`setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_associativityPerturbation`).

So the exclusion of sphere bubbles in the associativity family reduces to a comparison of the
energies of `v` and of the levels with the energies of the `uₙ`. In a monotone manifold such a
comparison can be made in terms of the indices of the pieces.

This is the case of three input ends, with centers `TauCeti.Floer.associativityCenter` and scales
`TauCeti.Floer.associativityScale`, of
`setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_movingEnds`. For `L > 4` the family
is cylindrical beyond the height `2` of every end: it is `H_i(t) dt` on the input end `i`, and on
the output end, read through `(s, t) ↦ φ_∞(-s, -t)`, it is `-Hout(-t) dt`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

/-- **No bubbles without loss of energy, in the associativity family.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `H i`, `Hout`, `G` and `G'` be `C³` Hamiltonians of period
one, and let `L > 4`. Let the structures `J_τ(z, x)` be `C²` in the charts of `M` over an open set
`W` containing all pairs of a parameter `τ ∈ C` and a point `z` off the punctures of `τ`, tamed by
`ω` at these pairs, and equal to `J_i(t)` and `J_∞(t)` beyond the height `T₀` of the input end `i`
and of the output end. Let `uₙ` be smooth solutions of the Floer equations of `K_{τₙ}` and
`J_{τₙ}`, of integrable energy density, for parameters `τₙ → τ₀` in `C`, and let `e : M → F` be an
injective `C¹` map. Suppose that

* `uₙ → v` pointwise off the punctures of `τ₀` and a finite set `Z`, with `v` of finite energy, and
  the points `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ`
  over `B_ε(z)` converge to `m z` plus the energy of `v`;
* along every input end `i` there are finitely many heights `σ i j n → ∞`, which drift apart, and
  maps `w i j` of period one in `t` and finite energy over a period, to which the ends of the `uₙ`,
  translated by the heights, converge pointwise off the translates of a finite set
  `Zq i j ⊆ ℝ × [0, 1)`, whose points `z` carry masses `μ i j z` in the same sense;
* along the output end, read through `ζ ↦ φ_∞(-ζ)`, there are in the same way heights `σ' j n`, maps
  `w' j`, finite sets `Zq' j` and masses `μ' j z`;
* every mass is at least `ε > 0`, and infinitely many of the `uₙ` have energy at most `A`.

Then the energies of `v` and of all levels and all masses add up to at most `A`. If moreover the
energies of `v` and of the levels alone add up to more than `A - ε`, then there are no bubbling
points: `Z`, all the `Zq i j` and all the `Zq' j` are empty. -/
theorem setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) (hL : 4 < L) {C : Set ℝ}
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
      (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ C, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ),
      ∀ x, (hω.symplecticFormAt x).Tames (J τ z x))
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {τ : ℕ → ℝ} {τ₀ : ℝ} (hτC : ∀ n, τ n ∈ C) (hτ₀ : τ₀ ∈ C) (hτ : Tendsto τ atTop (𝓝 τ₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n))))
    (hfl : ∀ n, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n)),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ n) z (u n z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
            Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
          Complex.I) (u n))
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n))))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : ↑Z ⊆ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀))
    (hlim : ∀ y ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀) \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
          Complex.I) v)
      (movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀)))
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩
          movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n)),
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
            Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
          Complex.I) v y)))
    -- The levels along the input ends.
    {k : Fin 3 → ℕ} {σ : ∀ i, Fin (k i) → ℕ → ℝ}
    (hσd : ∀ i j j', j < j' → Tendsto (fun n ↦ σ i j' n - σ i j n) atTop atTop)
    (hσ : ∀ i j, Tendsto (σ i j) atTop atTop) {Zq : ∀ i, Fin (k i) → Finset (ℝ × ℝ)}
    {w : ∀ i, Fin (k i) → ℝ × ℝ → M} {μ : ∀ i, Fin (k i) → ℝ × ℝ → ℝ}
    (hZq : ∀ i j, (Zq i j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hwper : ∀ i j s t, w i j (s, t + 1) = w i j (s, t))
    (hwlim : ∀ i j, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i j},
      Tendsto (fun n ↦ e (u n (movingEndChart
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n))
        (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ n)) (some i) (y + (σ i j n, 0)))))
        atTop (𝓝 (e (w i j y))))
    (hintw : ∀ i j, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H i z.2) (w i j))
      (univ ×ˢ Ico 0 1))
    (hμ : ∀ i j, ∀ z ∈ Zq i j, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H i z.2) (fun z ↦ u n (movingEndChart
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n))
          (associativityScale (Real.exp (-(2 * π * L)) / 4) (τ n)) (some i) (z + (σ i j n, 0)))) y)
        atTop (𝓝 (μ i j z + ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H i z.2) (w i j) y)))
    -- The levels along the output end.
    {k' : ℕ} {σ' : Fin k' → ℕ → ℝ}
    (hσd' : ∀ j j', j < j' → Tendsto (fun n ↦ σ' j' n - σ' j n) atTop atTop)
    (hσ' : ∀ j, Tendsto (σ' j) atTop atTop) {Zq' : Fin k' → Finset (ℝ × ℝ)}
    {w' : Fin k' → ℝ × ℝ → M} {μ' : Fin k' → ℝ × ℝ → ℝ}
    (hZq' : ∀ j, (Zq' j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hwper' : ∀ j s t, w' j (s, t + 1) = w' j (s, t))
    (hwlim' : ∀ j, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq' j},
      Tendsto (fun n ↦ e (u n (endChart .inf (-(y + (σ' j n, 0)))))) atTop (𝓝 (e (w' j y))))
    (hintw' : ∀ j, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z x ↦ -Hout (-z.2) x) (w' j)) (univ ×ˢ Ico 0 1))
    (hμ' : ∀ j, ∀ z ∈ Zq' j, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z x ↦ -Hout (-z.2) x)
          (fun z ↦ u n (endChart .inf (-(z + (σ' j n, 0))))) y) atTop
      (𝓝 (μ' j z + ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z x ↦ -Hout (-z.2) x) (w' j) y)))
    -- The bounds of the masses and of the energies.
    {ε : ℝ} (hε : 0 < ε) (hεm : ∀ z ∈ Z, ε ≤ m z) (hεμ : ∀ i j, ∀ z ∈ Zq i j, ε ≤ μ i j z)
    (hεμ' : ∀ j, ∀ z ∈ Zq' j, ε ≤ μ' j z) {A : ℝ}
    (hA : ∃ᶠ n in atTop,
      ∫ y in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ n)),
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ n) (equivRealProdCLM.symm z) x
            Complex.I) (u n) y ≤ A) :
    (∫ y in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀),
        ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y) + ∑ z ∈ Z, m z +
        (∑ i, ∑ j, ((∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H i z.2) (w i j) y) + ∑ z ∈ Zq i j, μ i j z) +
        ∑ j, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z x ↦ -Hout (-z.2) x) (w' j) y) + ∑ z ∈ Zq' j, μ' j z)) ≤ A ∧
      (A - ε < (∫ y in movingEndsDomain (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀),
          ω.floerEnergyDensity
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
              Complex.I) v y) +
          (∑ i, ∑ j, (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H i z.2) (w i j) y) +
          ∑ j, ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun z x ↦ -Hout (-z.2) x) (w' j) y) →
        Z = ∅ ∧ (∀ i j, Zq i j = ∅) ∧ ∀ j, Zq' j = ∅) := by
  have hW' := hW.inter (isOpen_setOf_forall_ne_associativityCenter (Real.exp (-(2 * π * L)) / 4))
  have hX := hω.contDiffOn_hamiltonianVectorFieldInChartAt_associativityPerturbation (n := 2)
    hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL
  have hends (τ : ℝ) :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hout (z : ℝ × ℝ) : positiveEndChart .inf z = endChart .inf (-z) := positiveEndChart_inf _ _
  -- All levels are indexed together, those at the output end by `Fin k'`.
  have key := hω.setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_movingEnds
    (contDiff_associativityCenter (n := 0) _).continuous.continuousOn
    (contDiff_associativityScale (n := 0) _).continuous.continuousOn
    (fun τ _ ↦ (hends τ).1) (fun τ _ ↦ (hends τ).2.1) (fun τ _ ↦ (hends τ).2.2) hW'
    (fun τ hτ z hz ↦ ⟨hCW τ hτ z hz, hz⟩)
    (fun α ↦ (hJ α).mono (prod_mono_left inter_subset_left))
    (fun α ↦ (hX 1 α).mono (prod_mono_left inter_subset_right))
    (fun α ↦ (hX Complex.I α).mono (prod_mono_left inter_subset_right)) hJt
    (H := fun r ↦ r.elim (fun t y ↦ -Hout (-t) y) H) (T₀ := max T₀ 2)
    (fun τ _ r ζ hζ v ↦ perturbationPullback_movingEndChart
      (fun i _ y w hw ↦ associativityPerturbation_cylindricalEndLift_of_two_le (by linarith) τ
        (hH i) ((le_max_right T₀ 2).trans hw) y w)
      (fun _ y w hw ↦ associativityPerturbation_cylindricalEndLift_inf_of_le_neg_two (by linarith) τ
        hHout (by linarith [le_max_right T₀ 2]) y w) r hζ v)
    (periodic_elim_neg_comp_neg hH hHout) (contMDiff_uncurry_elim_neg_comp_neg hHs hHouts)
    (Jq := fun r ↦ r.elim (fun t ↦ Jout (-t)) Jin)
    (fun τ hτ r s t x hs ↦ by
      cases r with
      | none =>
        rw [movingEndChart_none, positiveEndChart_inf]
        exact hJe' τ hτ s (-t) x ((le_max_left _ _).trans hs)
      | some i => exact hJe τ hτ i s t x ((le_max_left _ _).trans hs))
    he he_inj hτC hτ₀ hτ hu hfl hint hZ hlim hintv hm
    (κ := (Σ i, Fin (k i)) ⊕ Fin k') (q := Sum.elim (fun j ↦ some j.1) fun _ ↦ none)
    (σ := Sum.elim (fun j ↦ σ j.1 j.2) σ') (Sum.rec (fun j ↦ hσ j.1 j.2) hσ')
    (by
      rintro (i | i) (j | j) hij hq
      · exact tendsto_abs_sub_atTop_of_sigma_ne hσd (by simpa using hij) (by simpa using hq)
      · simp at hq
      · simp at hq
      · exact tendsto_abs_sub_atTop_of_ne hσd' (by simpa using hij))
    (Zq := Sum.elim (fun j ↦ Zq j.1 j.2) Zq') (Sum.rec (fun j ↦ hZq j.1 j.2) hZq')
    (w := Sum.elim (fun j ↦ w j.1 j.2) w') (μ := Sum.elim (fun j ↦ μ j.1 j.2) μ')
    (Sum.rec (fun j ↦ hwper j.1 j.2) hwper')
    (Sum.rec (fun j ↦ hwlim j.1 j.2) (by simpa [hout] using hwlim'))
    (Sum.rec (fun j ↦ hintw j.1 j.2) hintw')
    (Sum.rec (fun j ↦ hμ j.1 j.2) (by simpa [hout] using hμ'))
    hε hεm (Sum.rec (fun j ↦ hεμ j.1 j.2) hεμ') hA
  simpa only [Fintype.sum_sum_type, Fintype.sum_sigma, Sum.forall, Sigma.forall, Sum.elim_inl,
    Sum.elim_inr, Option.elim_some, Option.elim_none] using key

end TauCeti.SmoothTwoForm.IsNondegenerate
