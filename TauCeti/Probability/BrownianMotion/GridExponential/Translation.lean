/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.GridExponential.Basic
import TauCeti.Data.Fin.PartialProd
import TauCeti.MeasureTheory.Constructions.Pi.PartialProd
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Translated Brownian motion on a finite grid

Let `B` be a real pre-Brownian motion, `τ 0 ≤ ⋯ ≤ τ n` a finite grid of dates, and `h` a
deterministic function with `h (τ 0) = 0`. Adding `h` changes the law of the values of `B` along the
grid by the density

`D = exp (∑ i < n, (u i * (B (τ (i + 1)) - B (τ i)) - (u i)² * (τ (i + 1) - τ i) / 2))`,

where `u i = (h (τ (i + 1)) - h (τ i)) / (τ (i + 1) - τ i)` is the slope of `h` on the `i`-th
interval. This is `TauCeti.Probability.gridExponential` with the heights `u`. So for a measurable
function `F` of the values along the grid, `E[F(B + h)] = E[D F(B)]`.

The identity is a calculation with finitely many independent Gaussian increments. It needs neither
continuous paths nor any regularity of `h`. Dates may repeat, and the first date need not be `0`.
On a whole time interval `[0, T]`, a density exists only for functions `h` with a square integrable
derivative; see `TauCeti/Probability/BrownianMotion/CameronMartin.lean`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.map_increments_add_eq_map_withDensity_gridExponential`: the
  density for the increments, when each is moved by a height times the length of its interval.
* `ProbabilityTheory.IsPreBrownianReal.map_add_sum_eq_map_withDensity_gridExponential`: the density
  for the values, when they are moved by the sums of these products.
* `ProbabilityTheory.IsPreBrownianReal.map_add_eq_map_withDensity_gridExponential`: the density for
  the values of `B + h`.
* `ProbabilityTheory.IsPreBrownianReal.lintegral_comp_grid_add`,
  `ProbabilityTheory.IsPreBrownianReal.integrable_comp_grid_add_iff` and
  `ProbabilityTheory.IsPreBrownianReal.integral_comp_grid_add`: expectations of functions of the
  values of `B + h`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Section 1.4
  (the Cameron–Martin theorem).
-/

public section

open MeasureTheory Real Set TauCeti.MeasureTheory TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0} {n : ℕ}

/-- The values of a pre-Brownian motion at finitely many dates form an a.e. measurable vector. -/
private theorem aemeasurable_grid (hB : IsPreBrownianReal B P) (τ : ℕ → ℝ≥0) (n : ℕ) :
    AEMeasurable (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω) P :=
  AEMeasurable.of_eval fun j ↦ hB.aemeasurable (τ j)

/-- The likelihood of deterministic heights is a.e. measurable. -/
private theorem aemeasurable_gridExponential_const (hB : IsPreBrownianReal B P) (τ : ℕ → ℝ≥0)
    (θ : ℕ → ℝ) (n : ℕ) : AEMeasurable (gridExponential τ (fun i _ ↦ θ i) B n) P :=
  aemeasurable_gridExponential (fun _ _ ↦ aemeasurable_const) fun j _ ↦ hB.aemeasurable (τ j)

/-- **Translated Brownian increments.** Move each increment `B (τ (i + 1)) - B (τ i)` along a
nondecreasing grid by `θ i * (τ (i + 1) - τ i)`, for deterministic heights `θ i`. The law of the
moved increments is the law of the original ones under the measure with density
`gridExponential τ θ B n`. -/
theorem map_increments_add_eq_map_withDensity_gridExponential (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) (θ : ℕ → ℝ) :
    P.map (fun ω (i : Fin n) ↦
        B (τ (i + 1)) ω - B (τ i) ω + θ i * ((τ (i + 1) : ℝ) - τ i)) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (gridExponential τ (fun i _ ↦ θ i) B n ω)).map
        fun ω (i : Fin n) ↦ B (τ (i + 1)) ω - B (τ i) ω := by
  have hmono : Monotone fun i : Fin (n + 1) ↦ τ i := fun i j hij ↦
    hτ (mem_Iic.2 i.is_le) (mem_Iic.2 j.is_le) hij
  have hle (i : Fin n) : τ i ≤ τ (i + 1) := hmono (Fin.castSucc_le_succ i)
  let X : Ω → Fin n → ℝ := fun ω i ↦ B (τ (i + 1)) ω - B (τ i) ω
  let v : Fin n → ℝ≥0 := fun i ↦ τ (i + 1) - τ i
  let g : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (exp (∑ i : Fin n, (θ i * x i - (0 * θ i + v i * θ i ^ 2 / 2))))
  have hX : HasLaw X (Measure.pi fun i ↦ gaussianReal 0 (v i)) P := hB.hasLaw_increments hmono
  have hg : Measurable g := by fun_prop
  -- The likelihood is the exponential weight of the product Gaussian law, at the increments.
  have hdens (ω : Ω) : ENNReal.ofReal (gridExponential τ (fun i _ ↦ θ i) B n ω) = g (X ω) := by
    simp only [g, gridExponential_def]
    rw [← Fin.sum_univ_eq_sum_range fun i ↦ θ i * (B (τ (i + 1)) ω - B (τ i) ω) -
      θ i ^ 2 * ((τ (i + 1) : ℝ) - τ i) / 2]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [X, v, NNReal.coe_sub (hle i)]
    ring
  have hshift : (fun ω (i : Fin n) ↦
      B (τ (i + 1)) ω - B (τ i) ω + θ i * ((τ (i + 1) : ℝ) - τ i)) =
      (· + fun i ↦ (v i : ℝ) * θ i) ∘ X := by
    ext ω i
    simp only [X, v, Function.comp_apply, Pi.add_apply, NNReal.coe_sub (hle i), mul_comm]
  simp_rw [hdens]
  rw [hshift, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable, hX.map_eq,
    pi_gaussianReal_map_add_const, ← withDensity_exp_sum_mul_sub_pi_gaussianReal, ← hX.map_eq]
  exact (Measure.map_withDensity_comp hX.aemeasurable hg.aemeasurable).symm

/-- **Brownian values with piecewise constant drift.** Add to the value `B (τ j)` along a
nondecreasing grid the sum `∑ i < j, θ i * (τ (i + 1) - τ i)`, for deterministic heights `θ i`. The
law of the resulting vector is the law of the values of `B` under the measure with density
`gridExponential τ θ B n`. -/
theorem map_add_sum_eq_map_withDensity_gridExponential (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) (θ : ℕ → ℝ) :
    P.map (fun ω (j : Fin (n + 1)) ↦
        B (τ j) ω + ∑ i ∈ Finset.range j, θ i * ((τ (i + 1) : ℝ) - τ i)) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (gridExponential τ (fun i _ ↦ θ i) B n ω)).map
        fun ω (j : Fin (n + 1)) ↦ B (τ j) ω := by
  -- Prepend the date `0` with height `0`. Then the values are partial sums of the increments.
  obtain ⟨t, ht0, hts⟩ : ∃ t : ℕ → ℝ≥0, t 0 = 0 ∧ ∀ k, t (k + 1) = τ k :=
    ⟨fun k ↦ Nat.casesOn k 0 τ, rfl, fun _ ↦ rfl⟩
  obtain ⟨s, hs0, hss⟩ : ∃ s : ℕ → ℝ, s 0 = 0 ∧ ∀ k, s (k + 1) = θ k :=
    ⟨fun k ↦ Nat.casesOn k 0 θ, rfl, fun _ ↦ rfl⟩
  have ht : MonotoneOn t (Iic (n + 1)) := by
    rintro (_ | i) hi (_ | j) hj hij
    · exact le_rfl
    · simp [ht0]
    · lia
    · simpa only [hts] using hτ (mem_Iic.2 (Nat.le_of_succ_le_succ hi))
        (mem_Iic.2 (Nat.le_of_succ_le_succ hj)) (Nat.le_of_succ_le_succ hij)
  have hdens : gridExponential t (fun i _ ↦ s i) B (n + 1) =
      gridExponential τ (fun i _ ↦ θ i) B n := by
    funext ω
    rw [gridExponential_def, gridExponential_def, Finset.sum_range_succ']
    simp [hs0, hts, hss]
  let S : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x j ↦ Fin.partialSum x j.succ
  have hS : Measurable S := by fun_prop
  have hSval (u : ℕ → ℝ) (j : Fin (n + 1)) : S (fun i ↦ u i) j = ∑ i ∈ Finset.range (j + 1), u i :=
    Fin.partialSum_eq_sum_range u j.succ
  have hB' := hB.aemeasurable
  have h₁ : (fun ω (j : Fin (n + 1)) ↦
      B (τ j) ω + ∑ i ∈ Finset.range j, θ i * ((τ (i + 1) : ℝ) - τ i)) =ᵐ[P]
      S ∘ fun ω (i : Fin (n + 1)) ↦
        B (t (i + 1)) ω - B (t i) ω + s i * ((t (i + 1) : ℝ) - t i) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    funext j
    rw [Function.comp_apply,
      hSval fun i ↦ B (t (i + 1)) ω - B (t i) ω + s i * ((t (i + 1) : ℝ) - t i),
      Finset.sum_add_distrib, Finset.sum_range_sub fun i ↦ B (t i) ω, Finset.sum_range_succ']
    simp [ht0, hs0, hts, hss, hω]
  have h₂ : (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω) =ᵐ[P]
      S ∘ fun ω (i : Fin (n + 1)) ↦ B (t (i + 1)) ω - B (t i) ω := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    funext j
    rw [Function.comp_apply, hSval fun i ↦ B (t (i + 1)) ω - B (t i) ω,
      Finset.sum_range_sub fun i ↦ B (t i) ω]
    simp [ht0, hts, hω]
  have hac := withDensity_absolutelyContinuous P fun ω ↦
    ENNReal.ofReal (gridExponential τ (fun i _ ↦ θ i) B n ω)
  -- Both laws are images under `S`; compare the laws of the increments.
  rw [Measure.map_congr h₁, Measure.map_congr (hac.ae_eq h₂),
    ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable (by fun_prop),
    hB.map_increments_add_eq_map_withDensity_gridExponential ht s, hdens,
    AEMeasurable.map_map_of_aemeasurable hS.aemeasurable
      (AEMeasurable.mono_ac (by fun_prop) hac)]

/-- **Finite-grid Cameron–Martin formula.** Let `τ 0 ≤ ⋯ ≤ τ n` be a grid and `h` a deterministic
function with `h (τ 0) = 0`. The law of the values of `B + h` along the grid is the law of the
values of `B` under the measure with density `gridExponential τ u B n`, where `u i` is the slope of
`h` between `τ i` and `τ (i + 1)`. -/
theorem map_add_eq_map_withDensity_gridExponential (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) {h : ℝ≥0 → ℝ} (h0 : h (τ 0) = 0) :
    P.map (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω + h (τ j)) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (gridExponential τ
        (fun i _ ↦ (h (τ (i + 1)) - h (τ i)) / ((τ (i + 1) : ℝ) - τ i)) B n ω)).map
        fun ω (j : Fin (n + 1)) ↦ B (τ j) ω := by
  rw [← hB.map_add_sum_eq_map_withDensity_gridExponential hτ]
  congr with ω j
  have hsum : ∑ i ∈ Finset.range j, (h (τ (i + 1)) - h (τ i)) / ((τ (i + 1) : ℝ) - τ i) *
      ((τ (i + 1) : ℝ) - τ i) = ∑ i ∈ Finset.range j, (h (τ (i + 1)) - h (τ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ div_mul_cancel_of_imp fun hi0 ↦ ?_
    rw [NNReal.coe_injective (sub_eq_zero.1 hi0), sub_self]
  rw [hsum, Finset.sum_range_sub fun i ↦ h (τ i), h0, sub_zero]

/-- The law of the values of `B + h` along a grid is absolutely continuous with respect to the law
of the values of `B`. -/
private theorem map_add_absolutelyContinuous (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) {h : ℝ≥0 → ℝ} (h0 : h (τ 0) = 0) :
    P.map (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω + h (τ j)) ≪
      P.map fun ω (j : Fin (n + 1)) ↦ B (τ j) ω :=
  hB.map_add_eq_map_withDensity_gridExponential hτ h0 ▸
    (withDensity_absolutelyContinuous P _).map_of_aemeasurable (hB.aemeasurable_grid τ n)

/-- Let `F` be an a.e. measurable function, with values in `[0, ∞]`, of the values along a
nondecreasing grid, and `h` a deterministic function with `h (τ 0) = 0`. The expectation of `F` at
`B + h` is the expectation of the density `gridExponential τ u B n` times `F` at `B`, where `u i` is
the slope of `h` between `τ i` and `τ (i + 1)`. -/
theorem lintegral_comp_grid_add (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) {h : ℝ≥0 → ℝ} (h0 : h (τ 0) = 0)
    {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hF : AEMeasurable F (P.map fun ω (j : Fin (n + 1)) ↦ B (τ j) ω)) :
    ∫⁻ ω, F (fun j ↦ B (τ j) ω + h (τ j)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (gridExponential τ
        (fun i _ ↦ (h (τ (i + 1)) - h (τ i)) / ((τ (i + 1) : ℝ) - τ i)) B n ω) *
        F (fun j ↦ B (τ j) ω) ∂P := by
  have hobs := hB.aemeasurable_grid τ n
  have hadd : AEMeasurable (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω + h (τ j)) P := hobs.add_const _
  have hmap := hB.map_add_eq_map_withDensity_gridExponential hτ h0
  have hF' := hF.mono_ac (hB.map_add_absolutelyContinuous hτ h0)
  refine (lintegral_map' hF' hadd).symm.trans ?_
  rw [hmap] at hF' ⊢
  rw [lintegral_map' hF' (hobs.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (hB.aemeasurable_gridExponential_const τ _ n).ennreal_ofReal (hF.comp_aemeasurable hobs)

/-- Let `F` be an a.e. strongly measurable function, with values in a normed space, of the values
along a nondecreasing grid, and `h` a deterministic function with `h (τ 0) = 0`. Then `F` at `B + h`
is integrable if and only if the density `gridExponential τ u B n` times `F` at `B` is integrable,
where `u i` is the slope of `h` between `τ i` and `τ (i + 1)`. -/
theorem integrable_comp_grid_add_iff (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) {h : ℝ≥0 → ℝ} (h0 : h (τ 0) = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (Fin (n + 1) → ℝ) → E}
    (hF : AEStronglyMeasurable F (P.map fun ω (j : Fin (n + 1)) ↦ B (τ j) ω)) :
    Integrable (fun ω ↦ F fun j ↦ B (τ j) ω + h (τ j)) P ↔
      Integrable (fun ω ↦ gridExponential τ
        (fun i _ ↦ (h (τ (i + 1)) - h (τ i)) / ((τ (i + 1) : ℝ) - τ i)) B n ω •
        F fun j ↦ B (τ j) ω) P := by
  have hobs := hB.aemeasurable_grid τ n
  have hadd : AEMeasurable (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω + h (τ j)) P := hobs.add_const _
  have hmap := hB.map_add_eq_map_withDensity_gridExponential hτ h0
  have hF' := hF.mono_ac (hB.map_add_absolutelyContinuous hτ h0)
  rw [← integrable_withDensity_ofReal_iff (hB.aemeasurable_gridExponential_const τ _ n)
    (.of_forall fun ω ↦ (gridExponential_pos _ _ _ _ ω).le)]
  refine (integrable_map_measure hF' hadd).symm.trans ?_
  rw [hmap] at hF' ⊢
  exact integrable_map_measure hF' (hobs.mono_ac (withDensity_absolutelyContinuous _ _))

/-- **Expectations of translated Brownian values.** Let `F` be an a.e. strongly measurable function,
with values in a normed space, of the values along a nondecreasing grid, and `h` a deterministic
function with `h (τ 0) = 0`. The expectation of `F` at `B + h` is the expectation of the density
`gridExponential τ u B n` times `F` at `B`, where `u i` is the slope of `h` between `τ i` and
`τ (i + 1)`. If one side is not integrable, neither is the other, and both integrals are `0` by
convention. -/
theorem integral_comp_grid_add (hB : IsPreBrownianReal B P)
    (hτ : MonotoneOn τ (Iic n)) {h : ℝ≥0 → ℝ} (h0 : h (τ 0) = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : (Fin (n + 1) → ℝ) → E}
    (hF : AEStronglyMeasurable F (P.map fun ω (j : Fin (n + 1)) ↦ B (τ j) ω)) :
    ∫ ω, F (fun j ↦ B (τ j) ω + h (τ j)) ∂P =
      ∫ ω, gridExponential τ (fun i _ ↦ (h (τ (i + 1)) - h (τ i)) / ((τ (i + 1) : ℝ) - τ i)) B n ω •
        F (fun j ↦ B (τ j) ω) ∂P := by
  have hobs := hB.aemeasurable_grid τ n
  have hadd : AEMeasurable (fun ω (j : Fin (n + 1)) ↦ B (τ j) ω + h (τ j)) P := hobs.add_const _
  have hmap := hB.map_add_eq_map_withDensity_gridExponential hτ h0
  have hF' := hF.mono_ac (hB.map_add_absolutelyContinuous hτ h0)
  rw [← integral_withDensity_ofReal (hB.aemeasurable_gridExponential_const τ _ n)
    (.of_forall fun ω ↦ (gridExponential_pos _ _ _ _ ω).le) fun ω ↦ F fun j ↦ B (τ j) ω]
  refine (integral_map hadd hF').symm.trans ?_
  rw [hmap] at hF' ⊢
  exact integral_map (hobs.mono_ac (withDensity_absolutelyContinuous _ _)) hF'

end ProbabilityTheory.IsPreBrownianReal
