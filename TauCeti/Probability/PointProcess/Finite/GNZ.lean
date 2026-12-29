/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.PointProcess.Finite.ConfigurationBorel

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Data.ENNReal.Factorial
import TauCeti.MeasureTheory.Integral.Pi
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

Conversely, in a space with measurable diagonal the formula determines a measure on finite
configurations from its mass at the empty configuration: if two measures `Q` and `Q'` satisfy it
with the same intensity, for all test functions measurable on every tuple space, and
`Q{∅} = Q'{∅}`, then `Q = Q'`. Indeed the formula with a test function
of `X ∪ {ξ}` expresses the part of the measure on the configurations with `n + 1` points through
the part on those with `n` points.

## Main definitions

* `TauCeti.HasConfigDensity P X μ W f`: `X` is measurable and its law under `P` is
  `f · poissonConfigLaw μ W`.

## Main statements

* `TauCeti.measurable_papangelou`: the Papangelou intensity of a measurable density is
  measurable in the configuration.
* `TauCeti.lintegral_sum_erase_poissonConfigLaw`: the Mecke equation of the Poisson reference
  law on a window without atoms.
* `TauCeti.lintegral_sum_erase_withDensity_poissonConfigLaw`: the Georgii–Nguyen–Zessin formula
  for `f · poissonConfigLaw μ W` on a window `W` where `μ` has no atoms, with intensity `l`
  satisfying `l x ξ * f x = f (x ∪ {ξ})` for `ξ ∉ x`.
* `TauCeti.map_eq_configLaw_iff_gnz`: on a countably separated space, the formula characterises
  the normalised configuration law for a weight positive at the empty configuration on a finite
  atomless window. The intensity `l` must be measurable on every tuple space and satisfy
  `l x ξ * h x = h (insert ξ x)` for `ξ ∉ x` and weight `h`.
* `TauCeti.eq_of_gnz`: measures satisfying the same formula agree if their masses at `∅` agree.
* `TauCeti.gnz_smul`: finite scaling preserves the formula.
* `TauCeti.gnz_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula.
* `TauCeti.lintegral_sum_filter_erase_eq_of_hasConfigDensity`: the Georgii–Nguyen–Zessin formula
  on `A ⊆ W`, in the form `E ∑_{ξ ∈ X ∩ A} g(X ∖ {ξ}, ξ) = E ∫_A g(X, ξ) λ*(X, ξ) dμ(ξ)`.
* `TauCeti.gnz_integrable_and_integral_eq`: the real-valued formula on `A ⊆ W`, with integrability
  of both sides, for a test function `ψ` with `E ∑_{ξ ∈ X ∩ A} |ψ(X ∖ {ξ}, ξ)| < ∞`.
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
      (fun x : Fin (n + 1) → S ↦ g (x i) (toConfig (i.removeNth x))) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply] using
        (hg n).comp (MeasurableEquiv.piFinSuccAbove (fun _ ↦ S) i).measurable
  calc _ = ∫⁻ x : Fin (n + 1) → S, ∑ i, g (x i) (toConfig (i.removeNth x))
        ∂Measure.pi (fun _ ↦ ν) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Probability.ae_injective_pi fun _ : Fin (n + 1) ↦ ν] with x hx
        nth_rw 1 [toConfig_def]
        rw [Finset.sum_image fun _ _ _ _ he ↦ hx he]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [toConfig_erase_of_injective hx i, ← funext (Fin.removeNth_apply i x)]
    _ = _ := by
        rw [lintegral_finsetSum _ fun i _ ↦ ha i,
          sum_lintegral_eval_removeNth ν fun z ↦ g z.1 (toConfig z.2),
          lintegral_prod _ (hg n).aemeasurable]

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

/-- **The Georgii–Nguyen–Zessin formula for a density.** Let `f` be a density against the Poisson
reference law on a window `W` without atoms, and let the intensity `l` satisfy
`l x ξ * f x = f (x ∪ {ξ})` at every configuration `x` and every point `ξ ∉ x`. Then the measure
`f · poissonConfigLaw μ W` satisfies
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) = ∫_W ∫ g(ξ, x) l(x, ξ) dμ(ξ)`, for `g` and `l` measurable on every
tuple space. -/
theorem lintegral_sum_erase_withDensity_poissonConfigLaw (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] {f : Finset S → ℝ≥0∞} {l : Finset S → S → ℝ≥0∞}
    (hl : ∀ n, Measurable fun z : S × (Fin n → S) ↦ l (toConfig z.2) z.1)
    (hlf : ∀ x ξ, ξ ∉ x → l x ξ * f x = f (insert ξ x)) {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂(poissonConfigLaw μ W).withDensity f =
      ∫⁻ ξ in W, ∫⁻ x, g ξ x * l x ξ ∂(poissonConfigLaw μ W).withDensity f ∂μ := by
  have hf : Measurable f := measurable_of_forall_notMem_mul_eq hl hlf
  have hlg (ξ : S) : Measurable fun x ↦ g ξ x * l x ξ :=
    (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
      ((hg n).mul (hl n)).comp (measurable_const.prodMk measurable_id)
  -- the test function weighted by the density of the configuration with the point added
  have he (x : Finset S) : f x * ∑ ξ ∈ x, g ξ (x.erase ξ) =
      ∑ ξ ∈ x, f (x.erase ξ) * (g ξ (x.erase ξ) * l (x.erase ξ) ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    nth_rw 1 [← Finset.insert_erase hξ]
    rw [← hlf _ _ (Finset.notMem_erase ξ x)]
    ring
  rw [lintegral_withDensity_eq_lintegral_mul _ hf
    (measurable_sum_erase_of_measurable_comp_toConfig hg)]
  simp_rw [lintegral_withDensity_eq_lintegral_mul _ hf (hlg _), Pi.mul_apply, he]
  exact lintegral_sum_erase_poissonConfigLaw μ (g := fun ξ x ↦ f x * (g ξ x * l x ξ)) fun n ↦
    ((hf.comp (measurable_toConfig n)).comp measurable_snd).mul ((hg n).mul (hl n))

end Mecke

section Uniqueness

variable [MeasurableSpace S] [DecidableEq S] [MeasurableEq S]

/-- For a measure that satisfies the Georgii–Nguyen–Zessin formula, the mass of the configurations
with `n + 1` points in a set `E` is an integral against the part of the measure on the
configurations with `n` points. -/
private theorem succ_mul_apply_inter_card_of_gnz {Q : Measure (Finset S)} {ν : Measure S}
    {l : Finset S → S → ℝ≥0∞}
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q ∂ν)
    {E : Set (Finset S)} (hE : MeasurableSet E) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * Q (E ∩ {x | x.card = n + 1}) =
      ∫⁻ ξ, ∫⁻ x, E.indicator 1 (insert ξ x) * l x ξ ∂Q.restrict {x | x.card = n} ∂ν := by
  have hcard (m : ℕ) : MeasurableSet {x : Finset S | x.card = m} :=
    measurable_card (measurableSet_singleton m)
  have hFE : Measurable (E.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hE
  -- the test function `1_E(x ∪ {ξ})` on the configurations with `n` points
  let g : S → Finset S → ℝ≥0∞ := fun ξ ↦
    {x | x.card = n}.indicator fun x ↦ E.indicator 1 (insert ξ x)
  have hg (m : ℕ) : Measurable fun z : S × (Fin m → S) ↦ g z.1 (toConfig z.2) := by
    simp only [g, Set.indicator_apply (s := {x : Finset S | x.card = n})]
    exact Measurable.ite ((hcard n).preimage ((measurable_toConfig m).comp measurable_snd))
      (measurable_insert_toConfig hFE m) measurable_const
  have hsum (x : Finset S) : ∑ ξ ∈ x, g ξ (x.erase ξ) =
      (n + 1 : ℝ≥0∞) * (E ∩ {x | x.card = n + 1}).indicator 1 x := by
    have hterm : ∀ ξ ∈ x, g ξ (x.erase ξ) = (E ∩ {x | x.card = n + 1}).indicator 1 x := by
      intro ξ hξ
      have hc := Finset.card_erase_add_one hξ
      by_cases hx : x.card = n + 1
      · have hn : (x.erase ξ).card = n := by omega
        by_cases hxE : x ∈ E <;> simp [g, hn, Finset.insert_erase hξ, hxE, hx]
      · have hn : (x.erase ξ).card ≠ n := by omega
        simp [g, hn, hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hx : x.card = n + 1 <;> simp [hx]
  have hgl (ξ : S) (x : Finset S) : g ξ x * l x ξ =
      {x | x.card = n}.indicator (fun x ↦ E.indicator 1 (insert ξ x) * l x ξ) x :=
    (Set.indicator_mul_left {x | x.card = n} (fun x ↦ E.indicator 1 (insert ξ x))
      fun x ↦ l x ξ).symm
  have h := hQ g hg
  simp_rw [hsum, hgl, lintegral_indicator (hcard n)] at h
  rw [lintegral_const_mul _ (measurable_one.indicator (hE.inter (hcard _))),
    lintegral_indicator_one (hE.inter (hcard _))] at h
  exact h

/-- Two measures satisfying the same GNZ formula agree if they give the same mass to the
empty configuration. -/
theorem eq_of_gnz {Q Q' : Measure (Finset S)} {ν : Measure S}
    {l : Finset S → S → ℝ≥0∞}
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q ∂ν)
    (hQ' : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q' = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q' ∂ν)
    (hempty : Q {∅} = Q' {∅}) : Q = Q' := by
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun n : ℕ ↦ {x : Finset S | x.card = n})
    (Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨x.card, rfl⟩)).2 fun n ↦ ?_
  induction n with
  | zero =>
    simp only [Finset.card_eq_zero, Set.ofPred_eq_eq_singleton, Measure.restrict_singleton,
      hempty]
  | succ n ih =>
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    have h := succ_mul_apply_inter_card_of_gnz hQ hE n
    rw [ih, ← succ_mul_apply_inter_card_of_gnz hQ' hE n] at h
    exact (ENNReal.mul_right_inj (by simp) (by finiteness)).1 h

omit [MeasurableEq S] in
/-- The GNZ identity is preserved by finite scaling, even without measurability of the
outer integrand. -/
theorem gnz_smul {Q : Measure (Finset S)} {ν : Measure S}
    {l : Finset S → S → ℝ≥0∞}
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q ∂ν)
    {a : ℝ≥0∞} (ha : a ≠ ∞) (g : S → Finset S → ℝ≥0∞)
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂(a • Q) = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂(a • Q) ∂ν := by
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ ha, hQ g hg]

end Uniqueness

section Normalisation

variable [MeasurableSpace S] [DecidableEq S] {μ : Measure S} {W : Set S}
  [NullSingletonClass (μ.restrict W)] {h : Finset S → ℝ≥0} {l : Finset S → S → ℝ≥0∞}

/-- In a space with measurable diagonal, suppose `μ` has no atoms on `W`. The GNZ formula holds
for `configLaw μ W h` when `l x ξ * h x = h (insert ξ x)` for `ξ ∉ x` and both the intensity `l`
and the test function `g` are measurable on every tuple space. The normalising constant may be
zero or infinite. -/
theorem lintegral_sum_erase_configLaw [MeasurableEq S] (μ : Measure S)
    [NullSingletonClass (μ.restrict W)]
    (hl : ∀ n, Measurable fun z : S × (Fin n → S) ↦ l (toConfig z.2) z.1)
    (hlh : ∀ x ξ, ξ ∉ x → l x ξ * h x = h (insert ξ x)) {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂configLaw μ W h =
      ∫⁻ ξ in W, ∫⁻ x, g ξ x * l x ξ ∂configLaw μ W h ∂μ := by
  rw [configLaw_def]
  refine lintegral_sum_erase_withDensity_poissonConfigLaw μ hl ?_ hg
  intro x ξ hξ
  rw [← mul_div_assoc, hlh x ξ hξ]

/-- On a finite atomless window, a probability measure satisfying the GNZ formula for an
intensity compatible with a weight positive at `∅` is the corresponding configuration law. -/
theorem eq_configLaw_of_gnz [MeasurableEq S] (hW : μ W ≠ ∞) (h0 : h ∅ ≠ 0)
    (hl : ∀ n, Measurable fun z : S × (Fin n → S) ↦ l (toConfig z.2) z.1)
    (hlh : ∀ x ξ, ξ ∉ x → l x ξ * h x = h (insert ξ x))
    {Q : Measure (Finset S)} [IsProbabilityMeasure Q]
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun p : S × (Fin n → S) ↦ g p.1 (toConfig p.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q =
          ∫⁻ ξ in W, ∫⁻ x, g ξ x * l x ξ ∂Q ∂μ) :
    Q = configLaw μ W h := by
  have hf := measurable_of_forall_notMem_mul_eq (f := fun x ↦ (h x : ℝ≥0∞)) hl hlh
  set R := (poissonConfigLaw μ W).withDensity fun x ↦ (h x : ℝ≥0∞) with hR
  have hRempty : R {∅} = h ∅ * ENNReal.expNeg (μ W) := by
    rw [hR, withDensity_apply_singleton hf, poissonConfigLaw_singleton_empty]
  have hR0 : R {∅} ≠ 0 := by simp [hRempty, hW, h0]
  have hRtop : R {∅} ≠ ∞ := by
    rw [hRempty]
    finiteness
  have heq : Q = (Q {∅} / R {∅}) • R := by
    refine eq_of_gnz hQ (gnz_smul
      (fun _ hg ↦ lintegral_sum_erase_withDensity_poissonConfigLaw μ
        (f := fun x ↦ (h x : ℝ≥0∞)) hl hlh hg)
      (ENNReal.div_ne_top (measure_ne_top _ _) hR0)) ?_
    rw [smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hR0 hRtop]
  -- Total mass one identifies the factor as the reciprocal of the normalising constant.
  have hmass : Q {∅} / R {∅} * (∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hR, ← smul_eq_mul,
      ← smul_apply, ← heq, measure_univ]
  rw [configLaw_eq_smul (right_ne_zero_of_mul_eq_one hmass),
    ← ENNReal.eq_inv_of_mul_eq_one_left hmass]
  exact heq

/-- On a countably separated space, the GNZ formula for measurable tests characterises the
law of a random configuration on a finite atomless window when the weight `h` is positive at `∅`.
The intensity `l` must be measurable on every tuple space and satisfy the insertion identity
`l x ξ * h x = h (insert ξ x)` for `ξ ∉ x`. -/
theorem map_eq_configLaw_iff_gnz [MeasurableSpace.CountablySeparated S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Finset S}
    (hX : AEMeasurable X P) (hW : μ W ≠ ∞) (h0 : h ∅ ≠ 0)
    (hl : ∀ n, Measurable fun z : S × (Fin n → S) ↦ l (toConfig z.2) z.1)
    (hlh : ∀ x ξ, ξ ∉ x → l x ξ * h x = h (insert ξ x)) :
    P.map X = configLaw μ W h ↔
      ∀ g : S → Finset S → ℝ≥0∞, Measurable (uncurry g) →
        ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P =
          ∫⁻ ξ in W, ∫⁻ ω, g ξ (X ω) * l (X ω) ξ ∂P ∂μ := by
  have hmeas := (measurable_uncurry_iff_comp_toConfig (g := fun ξ x ↦ l x ξ)).2 hl
  -- both sides of the formula are integrals against the law of `X`
  have lhs {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) :
      ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P = ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂P.map X :=
    (lintegral_map' (measurable_sum_erase hg).aemeasurable hX).symm
  have rhs {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) (ξ : S) :
      ∫⁻ ω, g ξ (X ω) * l (X ω) ξ ∂P =
        ∫⁻ x, g ξ x * l x ξ ∂P.map X :=
    (lintegral_map' (hg.of_uncurry_left.mul
      hmeas.of_uncurry_left).aemeasurable hX).symm
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [lhs hg, rhs hg, h]
    exact lintegral_sum_erase_configLaw μ hl hlh hg.comp_toConfig_snd
  · have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    refine eq_configLaw_of_gnz hW h0 hl hlh fun g hg ↦ ?_
    have hg' := measurable_uncurry_iff_comp_toConfig.2 hg
    simpa only [lhs hg', rhs hg'] using h g hg'

end Normalisation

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

/-- A random configuration with a density against the Poisson reference law on a window of
infinite measure lives on the zero measure, since that reference law is zero. -/
theorem HasConfigDensity.eq_zero_of_measure_eq_top {P : Measure Ω} {X : Ω → Finset S}
    {μ : Measure S} {W : Set S} {f : Finset S → ℝ≥0} (hX : HasConfigDensity P X μ W f)
    (hW : μ W = ∞) : P = 0 := by
  apply (Measure.map_eq_zero_iff hX.1.aemeasurable).mp
  simp [hX.2, poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]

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
    simpa [hW] using
      (apply_empty_mul_expNeg_le_lintegral_poissonConfigLaw μ W fun x ↦ (g x : ℝ≥0∞)).trans_eq hI
  rcases eq_or_ne (∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W) 0 with h0 | h0
  · exact .of_forall fun x ↦ by rw [hzero hf h0 x, hzero hf' (hmass ▸ h0) x]
  have hprop : ∀ᵐ x ∂poissonConfigLaw μ W, f x * f' ∅ = f' x * f ∅ :=
    (ae_forall_mem_poissonConfigLaw μ W h).mono fun x hx ↦
      hf.mul_apply_empty_eq_of_papangelou_eq hf' fun ξ hξ y _ hξy ↦ hx ξ hξ y hξy
  have hint : (∫⁻ x, (f x : ℝ≥0∞) ∂poissonConfigLaw μ W) * f' ∅ =
      (∫⁻ x, (f' x : ℝ≥0∞) ∂poissonConfigLaw μ W) * f ∅ := by
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top,
      ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    exact lintegral_congr_ae (hprop.mono fun x hx ↦ by simp only [← ENNReal.coe_mul, hx])
  have hempty : f' ∅ = f ∅ := by
    rw [← hmass] at hint
    exact_mod_cast (ENNReal.mul_right_inj h0 htop).1 hint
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

/-- The Papangelou intensity of a measurable density is measurable in the point. -/
theorem measurable_papangelou_point {f : Finset S → ℝ≥0} (hf : Measurable f) (y : Finset S) :
    Measurable fun ξ ↦ papangelou f y ξ := by
  simp_rw [papangelou_def]
  exact (measurable_apply_insert hf y).div_const _

/-- On each tuple space the Papangelou intensity is jointly measurable in point and tuple. -/
theorem measurable_papangelou_toConfig {f : Finset S → ℝ≥0} (hf : Measurable f) (n : ℕ) :
    Measurable fun z : S × (Fin n → S) ↦ papangelou f (toConfig z.2) z.1 := by
  simp_rw [papangelou_def]
  exact (measurable_insert_toConfig hf n).div
    ((hf.comp (measurable_toConfig n)).comp measurable_snd)

/-- On every tuple space, `g(x, ξ) λ*(x, ξ)` is measurable in the point and the tuple. -/
private theorem measurable_mul_papangelou_toConfig {f : Finset S → ℝ≥0} (hf : Measurable f)
    {g : Finset S → S → ℝ≥0∞} (hg : Measurable fun z : S × Finset S ↦ g z.2 z.1) (n : ℕ) :
    Measurable fun z : S × (Fin n → S) ↦
      g (toConfig z.2) z.1 * ((papangelou f (toConfig z.2) z.1 : ℝ≥0) : ℝ≥0∞) :=
  (Measurable.comp_toConfig_snd (g := fun ξ y ↦ g y ξ) hg n).mul
    (measurable_papangelou_toConfig hf n).coe_nnreal_ennreal

/-- The integral of a measurable test function against the Papangelou intensity is measurable
in the configuration. -/
private theorem measurable_lintegral_mul_papangelou {ν : Measure S} [SFinite ν]
    {f : Finset S → ℝ≥0} (hf : Measurable f) {g : Finset S → S → ℝ≥0∞}
    (hg : Measurable fun z : S × Finset S ↦ g z.2 z.1) :
    Measurable fun y ↦ ∫⁻ ξ, g y ξ * papangelou f y ξ ∂ν :=
  (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
    (measurable_mul_papangelou_toConfig hf hg n).lintegral_prod_left'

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
  have hG (ξ : S) : Measurable fun x ↦ g ξ x * papangelou f x ξ :=
    hg.of_uncurry_left.mul (measurable_papangelou hf ξ).coe_nnreal_ennreal
  rw [← lintegral_map (measurable_sum_erase hg) hX.1]
  simp_rw [← lintegral_map (hG _) hX.1, hX.2]
  refine lintegral_sum_erase_withDensity_poissonConfigLaw μ
    (f := fun x ↦ (f x : ℝ≥0∞))
    (l := fun x ξ ↦ (papangelou f x ξ : ℝ≥0)) (fun n ↦ ?_) (fun x ξ _ ↦ ?_) hg.comp_toConfig_snd
  · exact (measurable_papangelou_toConfig hf n).coe_nnreal_ennreal
  · rw [← ENNReal.coe_mul, hher.papangelou_mul]

/-- **The Georgii–Nguyen–Zessin formula on a subwindow.** If `X` has a measurable hereditary
density `f` against the Poisson reference law on a window `W` on which `μ` has no atoms, and
`A ⊆ W` is measurable, then for every measurable `g ≥ 0`,
`E ∑_{ξ ∈ X ∩ A} g(X ∖ {ξ}, ξ) = E ∫_A g(X, ξ) λ*(X, ξ) dμ(ξ)`, with `λ* = papangelou f`. -/
theorem lintegral_sum_filter_erase_eq_of_hasConfigDensity {P : Measure Ω}
    {X : Ω → Finset S} {μ : Measure S} {W A : Set S} [NullSingletonClass (μ.restrict W)]
    [DecidablePred (· ∈ A)] {f : Finset S → ℝ≥0} (hAm : MeasurableSet A)
    (hAW : A ⊆ W) (hf : Measurable f) (hX : HasConfigDensity P X μ W f)
    (hher : IsHereditary f) {g : Finset S → S → ℝ≥0∞}
    (hg : Measurable fun z : S × Finset S ↦ g z.2 z.1) :
    ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), g ((X ω).erase ξ) ξ ∂P =
      ∫⁻ ω, ∫⁻ ξ in A, g (X ω) ξ * papangelou f (X ω) ξ ∂μ ∂P := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [hX.eq_zero_of_measure_eq_top hW]
  have : IsFiniteMeasure (μ.restrict A) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hW (measure_mono hAW))
  -- the test function of the Georgii–Nguyen–Zessin formula, cut off outside `A`
  set G : S → Finset S → ℝ≥0∞ := fun ξ y ↦ if ξ ∈ A then g y ξ else 0 with hG
  have hGm : Measurable (uncurry G) := Measurable.ite (hAm.preimage measurable_fst) hg
    measurable_const
  have hgξ (ξ : S) : Measurable fun y ↦ g y ξ * papangelou f y ξ :=
    (hg.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_papangelou hf ξ).coe_nnreal_ennreal
  have hJ := measurable_lintegral_mul_papangelou (ν := μ.restrict A) hf hg
  have hK (n : ℕ) : Measurable fun z : S × (Fin n → S) ↦
      (f (toConfig z.2) : ℝ≥0∞) * (g (toConfig z.2) z.1 * papangelou f (toConfig z.2) z.1) :=
    ((hf.comp (measurable_toConfig n)).comp measurable_snd).coe_nnreal_ennreal.mul
      (measurable_mul_papangelou_toConfig hf hg n)
  calc ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), g ((X ω).erase ξ) ξ ∂P
      = ∫⁻ ξ in W, ∫⁻ ω, G ξ (X ω) * papangelou f (X ω) ξ ∂P ∂μ := by
        simp_rw [Finset.sum_filter]
        exact gnz_of_hasConfigDensity hf hX hher hGm
    _ = ∫⁻ ξ in A, ∫⁻ ω, g (X ω) ξ * papangelou f (X ω) ξ ∂P ∂μ := by
        rw [← Set.inter_eq_left.2 hAW, ← Measure.restrict_restrict hAm, ← lintegral_indicator hAm]
        refine lintegral_congr fun ξ ↦ ?_
        by_cases hξ : ξ ∈ A <;> simp [hG, hξ]
    _ = ∫⁻ ξ in A, ∫⁻ y, f y * (g y ξ * papangelou f y ξ) ∂poissonConfigLaw μ W ∂μ :=
        lintegral_congr fun ξ ↦ hX.lintegral_comp hf (hgξ ξ)
    _ = ∫⁻ y, ∫⁻ ξ in A, f y * (g y ξ * papangelou f y ξ) ∂μ ∂poissonConfigLaw μ W :=
        (lintegral_lintegral_swap_poissonConfigLaw μ W hK).symm
    _ = ∫⁻ ω, ∫⁻ ξ in A, g (X ω) ξ * papangelou f (X ω) ξ ∂μ ∂P := by
        rw [hX.lintegral_comp hf hJ]
        exact lintegral_congr fun y ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top

variable {P : Measure Ω} {X : Ω → Finset S} {μ : Measure S} {W A : Set S}
  [NullSingletonClass (μ.restrict W)] [DecidablePred (· ∈ A)] {f : Finset S → ℝ≥0}

/-- The case of a nonnegative test function of `TauCeti.gnz_integrable_and_integral_eq`: the
real-valued Georgii–Nguyen–Zessin formula on a measurable subwindow `A ⊆ W`. For a nonnegative
test function with finite expected sum, the sum and the Papangelou integral are integrable and have
equal expectations. The integrand on `A` is integrable almost surely. -/
private theorem gnz_integrable_and_integral_eq_of_nonneg (hAm : MeasurableSet A) (hAW : A ⊆ W)
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {φ : Finset S → S → ℝ≥0} (hφ : Measurable fun z : S × Finset S ↦ φ z.2 z.1)
    (hint : ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) ∂P ≠ ∞) :
    Integrable (fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ)) P ∧
      Integrable (fun ω ↦ ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun ξ ↦ (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ) A μ) ∧
      ∫ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ) ∂P =
        ∫ ω, ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ ∂P := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · simp [hX.eq_zero_of_measure_eq_top hW]
  have : IsFiniteMeasure (μ.restrict A) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hW (measure_mono hAW))
  have hXm : Measurable X := (hasConfigDensity_iff.1 hX).1
  have hg : Measurable fun z : S × Finset S ↦ (φ z.2 z.1 : ℝ≥0∞) := hφ.coe_nnreal_ennreal
  have hL := lintegral_sum_filter_erase_eq_of_hasConfigDensity hAm hAW hf hX hher
    (g := fun y ξ ↦ (φ y ξ : ℝ≥0∞)) hg
  rw [hL] at hint
  have hU : Measurable fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) := by
    simp_rw [Finset.sum_filter]
    exact (measurable_sum_erase (g := fun ξ y ↦ if ξ ∈ A then (φ y ξ : ℝ≥0∞) else 0)
      (Measurable.ite (hAm.preimage measurable_fst) hg measurable_const)).comp hXm
  have hJ : Measurable fun ω ↦ ∫⁻ ξ in A, (φ (X ω) ξ : ℝ≥0∞) * papangelou f (X ω) ξ ∂μ :=
    (measurable_lintegral_mul_papangelou (ν := μ.restrict A) hf
      (g := fun y ξ ↦ (φ y ξ : ℝ≥0∞)) hg).comp hXm
  have hm (ω : Ω) : AEMeasurable (fun ξ ↦ (φ (X ω) ξ : ℝ≥0∞) * papangelou f (X ω) ξ)
      (μ.restrict A) :=
    ((hg.comp (measurable_id.prodMk measurable_const)).mul
      (measurable_papangelou_point hf (X ω)).coe_nnreal_ennreal).aemeasurable
  -- the real integrands are the real parts of the extended ones
  have he (y : Finset S) (ξ : S) : ((φ y ξ : ℝ≥0∞) * papangelou f y ξ).toReal =
      (φ y ξ : ℝ) * papangelou f y ξ := by
    simp
  have hu (ω : Ω) : ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ) =
      (∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.coe_ne_top]
    simp
  have hv (ω : Ω) : ∫ ξ in A, (φ (X ω) ξ : ℝ) * papangelou f (X ω) ξ ∂μ =
      (∫⁻ ξ in A, (φ (X ω) ξ : ℝ≥0∞) * papangelou f (X ω) ξ ∂μ).toReal := by
    simp_rw [← he]
    exact integral_toReal (hm ω) (.of_forall fun _ ↦ by finiteness)
  simp_rw [hu, hv]
  refine ⟨integrable_toReal_of_lintegral_ne_top hU.aemeasurable (hL ▸ hint),
    integrable_toReal_of_lintegral_ne_top hJ.aemeasurable hint, ?_, ?_⟩
  · filter_upwards [ae_lt_top hJ hint] with ω hω
    simp_rw [← he]
    exact integrable_toReal_of_lintegral_ne_top (hm ω) hω.ne
  · rw [integral_toReal hU.aemeasurable (ae_lt_top hU (hL ▸ hint)),
      integral_toReal hJ.aemeasurable (ae_lt_top hJ hint), hL]

/-- The signed Georgii–Nguyen–Zessin formula on a measurable subwindow. A finite expected
sum of absolute values gives integrability of both sides, almost sure integrability on the
subwindow and equality of expectations. -/
theorem gnz_integrable_and_integral_eq (hAm : MeasurableSet A) (hAW : A ⊆ W)
    (hf : Measurable f) (hX : HasConfigDensity P X μ W f) (hher : IsHereditary f)
    {ψ : Finset S → S → ℝ} (hψ : Measurable fun z : S × Finset S ↦ ψ z.2 z.1)
    (hint : ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), ‖ψ ((X ω).erase ξ) ξ‖ₑ ∂P ≠ ∞) :
    Integrable (fun ω ↦ ∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ) P ∧
      Integrable (fun ω ↦ ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ) P ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun ξ ↦ ψ (X ω) ξ * papangelou f (X ω) ξ) A μ) ∧
      ∫ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ ∂P =
        ∫ ω, ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ ∂P := by
  -- split `ψ` into its positive and negative parts, each with finite expected sum
  have hfin {φ : Finset S → S → ℝ≥0} (h : ∀ y ξ, (φ y ξ : ℝ≥0∞) ≤ ‖ψ y ξ‖ₑ) :
      ∫⁻ ω, ∑ ξ ∈ (X ω).filter (· ∈ A), (φ ((X ω).erase ξ) ξ : ℝ≥0∞) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hint (lintegral_mono fun _ ↦ Finset.sum_le_sum fun _ _ ↦ h _ _)
  obtain ⟨hup, hvp, haep, heqp⟩ := gnz_integrable_and_integral_eq_of_nonneg hAm hAW hf hX hher
    (φ := fun y ξ ↦ (ψ y ξ).toNNReal) hψ.real_toNNReal (hfin fun y ξ ↦ by
      rw [ENNReal.ofNNReal_toNNReal (ψ y ξ)]
      exact Real.ofReal_le_eNorm _)
  obtain ⟨hun, hvn, haen, heqn⟩ := gnz_integrable_and_integral_eq_of_nonneg hAm hAW hf hX hher
    (φ := fun y ξ ↦ (-ψ y ξ).toNNReal) hψ.neg.real_toNNReal (hfin fun y ξ ↦ by
      rw [ENNReal.ofNNReal_toNNReal (-ψ y ξ)]
      exact (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
  have hd (r : ℝ) : (r.toNNReal : ℝ) - ((-r).toNNReal : ℝ) = r := by
    rw [Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  have hs (ω : Ω) : ∑ ξ ∈ (X ω).filter (· ∈ A), ψ ((X ω).erase ξ) ξ =
      ∑ ξ ∈ (X ω).filter (· ∈ A), ((ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) -
        ∑ ξ ∈ (X ω).filter (· ∈ A), ((-ψ ((X ω).erase ξ) ξ).toNNReal : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hd]
  have hi : (fun ω ↦ ∫ ξ in A, ψ (X ω) ξ * papangelou f (X ω) ξ ∂μ) =ᵐ[P] fun ω ↦
      (∫ ξ in A, ((ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ) -
        ∫ ξ in A, ((-ψ (X ω) ξ).toNNReal : ℝ) * papangelou f (X ω) ξ ∂μ := by
    filter_upwards [haep, haen] with ω hp hn
    rw [← integral_sub hp hn]
    simp_rw [← sub_mul, hd]
  simp_rw [hs]
  refine ⟨hup.sub hun, (hvp.sub hvn).congr hi.symm, ?_, ?_⟩
  · filter_upwards [haep, haen] with ω hp hn
    simpa only [Pi.sub_def, ← sub_mul, hd] using hp.sub hn
  · rw [integral_congr_ae hi, integral_sub hup hun, integral_sub hvp hvn, heqp, heqn]

end Density

end TauCeti
