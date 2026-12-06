/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Densities of finite point processes and the Georgii–Nguyen–Zessin formula

A random finite configuration `X : Ω → Finset S` has density `f` against the Poisson reference
law `poissonConfigLaw μ W` when its law is `f · poissonConfigLaw μ W`. For a hereditary density
the Papangelou intensity `λ* = papangelou f` describes the law through the
**Georgii–Nguyen–Zessin formula**
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E[g(ξ, X) λ*(X, ξ)] dμ(ξ)`.
Its special case `f = 1` is the Mecke equation of the Poisson reference law, proved first by
splitting one coordinate off a tuple of independent points.

## Main definitions

* `TauCeti.HasConfigDensity P X μ W f`: `X` is measurable and its law under `P` is
  `f · poissonConfigLaw μ W`.

## Main statements

* `TauCeti.measurable_papangelou`: the Papangelou intensity of a measurable density is
  measurable in the configuration.
* `TauCeti.lintegral_sum_erase_poissonConfigLaw`: the Mecke equation of the Poisson reference
  law on a window without atoms.
* `TauCeti.gnz_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula.

## References

* J. Møller and R. P. Waagepetersen, *Modern statistics for spatial point processes*,
  Scandinavian Journal of Statistics 34 (2007), (31), p. 657.
* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in Stochastic Geometry,
  Lecture Notes in Mathematics 2237, Springer, 2019, Proposition 5.4, p. 192.

The proofs are adapted from B. Braams, `lean-MSSS`
(https://github.com/bjbraams/lean-MSSS).
-/

public section

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration
open TauCeti.Probability

namespace TauCeti

variable {S : Type*}

/-- The Poisson weight of `n + 1` points times `n + 1` is the Poisson weight of `n` points. -/
private theorem div_factorial_succ_mul (c : ℝ≥0∞) (n : ℕ) :
    c / ((n + 1).factorial : ℝ≥0∞) * (n + 1 : ℝ≥0∞) = c / n.factorial := by
  rw [← ENNReal.mul_div_right_comm, mul_comm c, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)]

section Mecke

variable [MeasurableSpace S] [DecidableEq S] [MeasurableEq S]

/-- Over `n + 1` independent points without atoms, the sum of `g` over the points and the
remaining configurations has `n + 1` equal contributions, one for each coordinate. -/
private theorem lintegral_pi_sum_erase {ν : Measure S} [SigmaFinite ν] [NullSingletonClass ν]
    {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) (n : ℕ) :
    ∫⁻ x, ∑ ξ ∈ toConfig x, g ξ ((toConfig x).erase ξ) ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      (n + 1 : ℝ≥0∞) * ∫⁻ a, ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ ν) ∂ν := by
  have ha (i : Fin (n + 1)) : Measurable
      (fun x : Fin (n + 1) → S ↦ g (x i) (toConfig fun j ↦ x (i.succAbove j))) :=
    (hg n).comp (MeasurableEquiv.piFinSuccAbove (fun _ ↦ S) i).measurable
  have hcoord (i : Fin (n + 1)) :
      ∫⁻ x, g (x i) (toConfig fun j ↦ x (i.succAbove j)) ∂Measure.pi (fun _ ↦ ν) =
        ∫⁻ a, ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ ν) ∂ν :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) i).lintegral_comp
      (hg n)).trans (lintegral_prod _ (hg n).aemeasurable)
  calc _ = ∫⁻ x : Fin (n + 1) → S, ∑ i, g (x i) (toConfig fun j ↦ x (i.succAbove j))
        ∂Measure.pi (fun _ ↦ ν) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Probability.ae_injective_pi fun _ : Fin (n + 1) ↦ ν] with x hx
        nth_rw 1 [toConfig_def]
        rw [Finset.sum_image fun _ _ _ _ he ↦ hx he]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [toConfig_erase_of_injective hx i]
    _ = _ := by
        rw [lintegral_finsetSum _ fun i _ ↦ ha i]
        simp_rw [hcoord]
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

/-- **The Mecke equation** of the Poisson reference law on a window without atoms:
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E g(ξ, X) dμ(ξ)`, for `g` measurable on every tuple space.
For `μ W = ∞` both sides are `0`. -/
theorem lintegral_sum_erase_poissonConfigLaw (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂poissonConfigLaw μ W =
      ∫⁻ ξ in W, ∫⁻ x, g ξ x ∂poissonConfigLaw μ W ∂μ := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hgξ (ξ : S) : Measurable (g ξ) := (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
    (hg n).comp (measurable_const.prodMk measurable_id)
  have hterm (n : ℕ) : Measurable fun a ↦ (ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial *
      ∫⁻ x, g a (toConfig x) ∂Measure.pi (fun _ : Fin n ↦ μ.restrict W) :=
    measurable_const.mul (hg n).lintegral_prod_right'
  rw [lintegral_poissonConfigLaw μ W (measurable_sum_erase_of_measurable_comp_toConfig hg)]
  simp_rw [lintegral_poissonConfigLaw μ W (hgξ _)]
  rw [lintegral_tsum fun n ↦ (hterm n).aemeasurable, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [toConfig_eq_empty, sum_empty, lintegral_zero, mul_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_pi_sum_erase hg, ← mul_assoc, div_factorial_succ_mul,
    lintegral_const_mul _ (hg n).lintegral_prod_right']

end Mecke

section Density

variable [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]

/-- A random configuration `X` **has density** `f` against the Poisson reference law
`poissonConfigLaw μ W`: `X` is measurable and its law under `P` is `f · poissonConfigLaw μ W`. -/
def HasConfigDensity (P : Measure Ω) (X : Ω → Finset S) (μ : Measure S) (W : Set S)
    (f : Finset S → ℝ≥0) : Prop :=
  Measurable X ∧ P.map X = (poissonConfigLaw μ W).withDensity fun x => (f x : ℝ≥0∞)

/-- Unfolding lemma for `HasConfigDensity`. -/
theorem hasConfigDensity_iff {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S} {W : Set S}
    {f : Finset S → ℝ≥0} :
    HasConfigDensity P X μ W f ↔
      Measurable X ∧ P.map X = (poissonConfigLaw μ W).withDensity fun x => (f x : ℝ≥0∞) :=
  Iff.rfl

/-- The expectation of a function of a random configuration with density `f` is the Poisson
expectation of the function weighted by `f`. -/
theorem HasConfigDensity.lintegral_comp {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S}
    {W : Set S} {f : Finset S → ℝ≥0} (hX : HasConfigDensity P X μ W f) (hf : Measurable f)
    {F : Finset S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω) ∂P = ∫⁻ x, f x * F x ∂poissonConfigLaw μ W := by
  rw [← lintegral_map hF hX.1, hX.2,
    lintegral_withDensity_eq_lintegral_mul _ hf.coe_nnreal_ennreal hF]
  simp only [Pi.mul_apply]

variable [DecidableEq S]

/-- The Papangelou intensity `x ↦ λ*(x, ξ) = f(x ∪ {ξ}) / f(x)` of a measurable density is
measurable in the configuration. -/
theorem measurable_papangelou {f : Finset S → ℝ≥0} (hf : Measurable f) (ξ : S) :
    Measurable fun x : Finset S ↦ papangelou f x ξ := by
  simp_rw [papangelou_def]
  exact (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
    ((measurable_insert_toConfig hf n).comp (measurable_const.prodMk measurable_id)).div
      (hf.comp (measurable_toConfig n))

variable [MeasurableEq S]

/-- **The Georgii–Nguyen–Zessin formula.** If the random configuration `X` has a measurable
hereditary density `f` against the Poisson reference law on a window `W` without atoms,
then for every measurable `g ≥ 0`,
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E[g(ξ, X) λ*(X, ξ)] dμ(ξ)`, with `λ* = papangelou f`. -/
theorem gnz_of_hasConfigDensity {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S} {W : Set S}
    [NullSingletonClass (μ.restrict W)] {f : Finset S → ℝ≥0}
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P =
      ∫⁻ ξ in W, ∫⁻ ω, g ξ (X ω) * papangelou f (X ω) ξ ∂P ∂μ := by
  -- the test function weighted by the density of the configuration with the point added
  set g' : S → Finset S → ℝ≥0∞ := fun ξ y ↦ (f (insert ξ y) : ℝ≥0∞) * g ξ y with hg'
  have hg'n (n : ℕ) : Measurable fun z : S × (Fin n → S) ↦ g' z.1 (toConfig z.2) :=
    (measurable_insert_toConfig hf.coe_nnreal_ennreal n).mul (hg.comp_toConfig_snd n)
  have he (x : Finset S) :
      (f x : ℝ≥0∞) * ∑ ξ ∈ x, g ξ (x.erase ξ) = ∑ ξ ∈ x, g' ξ (x.erase ξ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ hξ ↦ by simp only [hg', Finset.insert_erase hξ]
  rw [hX.lintegral_comp hf (measurable_sum_erase hg)]
  simp_rw [he]
  rw [lintegral_sum_erase_poissonConfigLaw μ hg'n]
  refine lintegral_congr fun ξ ↦ ?_
  rw [hX.lintegral_comp hf (F := fun x ↦ g ξ x * papangelou f x ξ)
    (hg.of_uncurry_left.mul (measurable_papangelou hf ξ).coe_nnreal_ennreal)]
  refine lintegral_congr fun x ↦ ?_
  simp only [hg', ← hher.papangelou_mul x ξ, ENNReal.coe_mul]
  ring

end Density

end TauCeti
