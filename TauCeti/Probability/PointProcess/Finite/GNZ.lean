/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Data.ENNReal.Factorial
import TauCeti.Probability.Independence.InfinitePi

/-!
# Densities of finite point processes and the Georgii–Nguyen–Zessin formula

A random finite configuration `X : Ω → Finset S` has density `f` against the Poisson reference
law `poissonConfigLaw μ W` when its law is `f · poissonConfigLaw μ W`. For a hereditary density
the Papangelou intensity `λ* = papangelou f` describes the law through the
**Georgii–Nguyen–Zessin formula**
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_W E[g(ξ, X) λ*(X, ξ)] dμ(ξ)`.
Its special case `f = 1` is the Mecke equation of the Poisson reference law, proved first by
splitting one coordinate off a tuple of independent points. A hereditary density is determined,
up to its total mass, by its Papangelou intensity, so the intensity determines the law.

## Main definitions

* `TauCeti.HasConfigDensity P X μ W f`: `X` is measurable and its law under `P` is
  `f · poissonConfigLaw μ W`.

## Main statements

* `TauCeti.ae_forall_mem_poissonConfigLaw`: a property of `μ|W`-almost every point holds at
  every point of almost every configuration of the Poisson reference law.
* `TauCeti.measurable_papangelou`: the Papangelou intensity of a measurable density is
  measurable in the configuration.
* `TauCeti.lintegral_sum_erase_poissonConfigLaw`: the Mecke equation of the Poisson reference
  law on a window without atoms.
* `TauCeti.gnz_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula.
* `TauCeti.ae_eq_of_papangelou_ae_eq`: hereditary densities of the same finite mass with
  almost everywhere equal Papangelou intensities agree almost everywhere.
* `TauCeti.map_eq_of_papangelou_ae_eq`: the Papangelou intensity of a hereditary density
  determines the law.

## References

* J. Møller and R. P. Waagepetersen, *Modern statistics for spatial point processes*,
  Scandinavian Journal of Statistics 34 (2007), (31), p. 657.
* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in Stochastic Geometry,
  Lecture Notes in Mathematics 2237, Springer, 2019, Proposition 5.4, p. 192.
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, Chapman & Hall/CRC, 2019, Section 4.2,
  the corollary before Theorem 4.3, p. 109.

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

section AE

variable [MeasurableSpace S]

/-- If a property holds at `μ|W`-almost every point, then almost every configuration of the
Poisson reference law has the property at each of its points. -/
theorem ae_forall_mem_poissonConfigLaw (μ : Measure S) (W : Set S) {p : S → Prop}
    (hp : ∀ᵐ ξ ∂μ.restrict W, p ξ) : ∀ᵐ x ∂poissonConfigLaw μ W, ∀ ξ ∈ x, p ξ := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  obtain ⟨N, hpN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hpre (n : ℕ) :
      toConfig ⁻¹' {x : Finset S | ∃ ξ ∈ x, ξ ∈ N} = ⋃ i : Fin n, eval i ⁻¹' N := by
    ext y
    simp
  have hm : MeasurableSet {x : Finset S | ∃ ξ ∈ x, ξ ∈ N} :=
    measurableSet_configMeasurableSpace_iff.2 fun n ↦ by
      rw [hpre n]
      exact MeasurableSet.iUnion fun i ↦ measurable_pi_apply i hNm
  refine measure_mono_null (fun x hx ↦ ?_) ((poissonConfigLaw_apply μ W hm).trans ?_)
  · obtain ⟨ξ, hξ, h⟩ := not_forall₂.1 hx
    exact ⟨ξ, hξ, hpN h⟩
  · refine tsum_eq_zero_iff.2 fun n ↦ mul_eq_zero_of_right _ ?_
    rw [hpre n]
    exact measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ hN0

end AE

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
  rw [lintegral_pi_sum_erase hg, ← mul_assoc, ENNReal.div_factorial_succ_mul,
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

/-- The density of a random configuration under a probability measure has total mass `1` against
the Poisson reference law. -/
theorem HasConfigDensity.lintegral_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Finset S} {μ : Measure S} {W : Set S} {f : Finset S → ℝ≥0}
    (hX : HasConfigDensity P X μ W f) : ∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hX.2,
    Measure.map_apply hX.1 MeasurableSet.univ, Set.preimage_univ, measure_univ]

variable [DecidableEq S]

/-- **The Papangelou intensity determines the density.** Two hereditary densities against the
Poisson reference law with the same finite total mass, whose Papangelou intensities agree at
`μ|W`-almost every point `ξ` for every configuration not containing `ξ`, agree almost
everywhere. -/
theorem ae_eq_of_papangelou_ae_eq {μ : Measure S} {W : Set S} {f f' : Finset S → ℝ≥0}
    (hf : IsHereditary f) (hf' : IsHereditary f')
    (hmass : ∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W =
      ∫⁻ x, (f' x : ℝ≥0∞) ∂poissonConfigLaw μ W)
    (htop : ∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W ≠ ∞)
    (h : ∀ᵐ ξ ∂μ.restrict W, ∀ x : Finset S, ξ ∉ x → papangelou f x ξ = papangelou f' x ξ) :
    f =ᵐ[poissonConfigLaw μ W] f' := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW, Filter.EventuallyEq]
  -- a hereditary density of mass zero vanishes, since the empty configuration has positive mass
  have hzero {g : Finset S → ℝ≥0} (hg : IsHereditary g)
      (hI : ∫⁻ x, (g x : ℝ≥0∞) ∂poissonConfigLaw μ W = 0) (x : Finset S) : g x = 0 := by
    refine hg.eq_zero_of_subset (Finset.empty_subset x) ?_
    have hle : (g ∅ : ℝ≥0∞) * ENNReal.expNeg (μ W) ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂poissonConfigLaw μ W := by
      rw [← poissonConfigLaw_singleton_empty μ W,
        ← lintegral_indicator_const measurableSet_singleton_empty]
      exact lintegral_mono (Set.indicator_le fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy])
    simpa [hW] using hle.trans_eq hI
  rcases eq_or_ne (∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W) 0 with h0 | h0
  · exact .of_forall fun x ↦ by rw [hzero hf h0 x, hzero hf' (hmass ▸ h0) x]
  have hprop : ∀ᵐ x ∂poissonConfigLaw μ W, f x * f' ∅ = f' x * f ∅ :=
    (ae_forall_mem_poissonConfigLaw μ W h).mono fun x hx ↦
      hf.mul_apply_empty_eq_of_papangelou_eq hf' fun ξ hξ y _ hξy ↦ hx ξ hξ y hξy
  have hint : (∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W) * f' ∅ =
      (∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W) * f ∅ := by
    nth_rw 2 [hmass]
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top,
      ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    exact lintegral_congr_ae (hprop.mono fun x hx ↦ by simp only [← ENNReal.coe_mul, hx])
  have hempty : f' ∅ = f ∅ := by exact_mod_cast (ENNReal.mul_right_inj h0 htop).1 hint
  have hne : f' ∅ ≠ 0 := by
    rw [hempty]
    refine fun he ↦ h0 ?_
    simp [hf.eq_zero_of_subset (Finset.empty_subset _) he]
  filter_upwards [hprop] with x hx
  rw [← hempty] at hx
  exact mul_right_cancel₀ hne hx

/-- **The Papangelou intensity determines the law** (van Lieshout (2019), the corollary before
Theorem 4.3, p. 109). Two random configurations with hereditary densities against the Poisson
reference law, whose Papangelou intensities agree at `μ|W`-almost every point `ξ` for every
configuration not containing `ξ`, have the same law. -/
theorem map_eq_of_papangelou_ae_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → Finset S}
    {X' : Ω' → Finset S} {μ : Measure S} {W : Set S} {f f' : Finset S → ℝ≥0}
    (hX : HasConfigDensity P X μ W f) (hf : IsHereditary f)
    (hX' : HasConfigDensity P' X' μ W f') (hf' : IsHereditary f')
    (h : ∀ᵐ ξ ∂μ.restrict W, ∀ x : Finset S, ξ ∉ x → papangelou f x ξ = papangelou f' x ξ) :
    P.map X = P'.map X' := by
  rw [hX.2, hX'.2]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_eq_of_papangelou_ae_eq hf hf' (hX.lintegral_eq_one.trans
    hX'.lintegral_eq_one.symm) (hX.lintegral_eq_one.symm ▸ ENNReal.one_ne_top) h] with x hx
  rw [hx]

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
