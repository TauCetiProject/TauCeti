/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw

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

Conversely, in a space with measurable diagonal the formula determines a measure on finite
configurations from its mass at the empty configuration: if two measures `Q` and `Q'` satisfy it
with the same intensity, for all test functions measurable on every tuple space, and
`a Q{∅} = b Q'{∅}` for some `a, b ≥ 0`, then `a Q = b Q'`. Indeed the formula with a test function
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
* `TauCeti.measurable_of_forall_notMem_mul_eq`: a density is measurable when its intensity is.
* `TauCeti.lintegral_sum_erase_withDensity_poissonConfigLaw`: the Georgii–Nguyen–Zessin formula
  for a measure `f · poissonConfigLaw μ W` and an intensity `l` with `l x ξ * f x = f (x ∪ {ξ})`
  for `ξ ∉ x`.
* `TauCeti.smul_eq_smul_of_gnz`: measures on finite configurations that satisfy the formula with
  the same intensity and have proportional masses at `∅`, with ratio `b / a`, satisfy
  `a Q = b Q'`.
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

/-- A function `f` on finite configurations with `l x ξ * f x = f (x ∪ {ξ})` for `ξ ∉ x` is
measurable as soon as the intensity `l` is measurable on every tuple space: the values of `f` are
built up from `f ∅` one point at a time. -/
theorem measurable_of_forall_notMem_mul_eq {f : Finset S → ℝ≥0∞} {l : Finset S → S → ℝ≥0∞}
    (hl : ∀ n, Measurable fun z : S × (Fin n → S) ↦ l (toConfig z.2) z.1)
    (hlf : ∀ x ξ, ξ ∉ x → l x ξ * f x = f (insert ξ x)) : Measurable f := by
  refine (measurable_iff_measurable_comp_toConfig _).2 fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have htail : Measurable fun x : Fin (n + 1) → S ↦ (Fin.tail x : Fin n → S) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    have hmem : MeasurableSet {x : Fin (n + 1) → S | x 0 ∈ toConfig (Fin.tail x)} := by
      simp only [mem_toConfig, Fin.tail]
      exact measurableSet_setOfPred.2 <| Measurable.exists fun i ↦
        (measurable_pi_apply i.succ).eq (measurable_pi_apply 0)
    have h (x : Fin (n + 1) → S) : f (toConfig x) =
        if x 0 ∈ toConfig (Fin.tail x) then f (toConfig (Fin.tail x))
        else l (toConfig (Fin.tail x)) (x 0) * f (toConfig (Fin.tail x)) := by
      conv_lhs => rw [← Fin.cons_self_tail x, toConfig_cons]
      split_ifs with hx
      · rw [Finset.insert_eq_of_mem hx]
      · exact (hlf _ _ hx).symm
    simp_rw [h]
    exact Measurable.ite hmem (ih.comp htail)
      (((hl n).comp ((measurable_pi_apply 0).prodMk htail)).mul (ih.comp htail))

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
private theorem succ_mul_smul_apply_inter_card_of_gnz {Q : Measure (Finset S)} {ν : Measure S}
    {l : Finset S → S → ℝ≥0∞}
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q ∂ν)
    (a : ℝ≥0) {E : Set (Finset S)} (hE : MeasurableSet E) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * (a • Q) (E ∩ {x | x.card = n + 1}) =
      ∫⁻ ξ, ∫⁻ x, E.indicator 1 (insert ξ x) * l x ξ ∂(a • Q).restrict {x | x.card = n} ∂ν := by
  have hcard (m : ℕ) : MeasurableSet {x : Finset S | x.card = m} :=
    measurable_card (measurableSet_singleton m)
  have hFE : Measurable (E.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hE
  -- the test function `1_E(x ∪ {ξ})` on the configurations with `n` points
  let g : S → Finset S → ℝ≥0∞ := fun ξ ↦
    {x | x.card = n}.indicator fun x ↦ E.indicator 1 (insert ξ x)
  have hg (m : ℕ) : Measurable fun z : S × (Fin m → S) ↦ g z.1 (toConfig z.2) :=
    Measurable.ite ((hcard n).preimage ((measurable_toConfig m).comp measurable_snd))
      (measurable_insert_toConfig hFE m) measurable_const
  have hsum (x : Finset S) : ∑ ξ ∈ x, g ξ (x.erase ξ) =
      (n + 1 : ℝ≥0∞) * (E ∩ {x | x.card = n + 1}).indicator 1 x := by
    have hterm : ∀ ξ ∈ x, g ξ (x.erase ξ) = (E ∩ {x | x.card = n + 1}).indicator 1 x := by
      intro ξ hξ
      have hc := Finset.card_erase_add_one hξ
      by_cases hx : x.card = n + 1
      · have hn : (x.erase ξ).card = n := by omega
        have hgx : g ξ (x.erase ξ) = E.indicator 1 x := by
          simpa only [Finset.insert_erase hξ] using
            Set.indicator_of_mem (s := {x | x.card = n}) hn fun x ↦
              E.indicator (1 : Finset S → ℝ≥0∞) (insert ξ x)
        rw [hgx]
        by_cases hxE : x ∈ E <;> simp [hxE, hx]
      · have hn : (x.erase ξ).card ≠ n := by omega
        simp [g, hn, hx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hx : x.card = n + 1
    · simp [hx]
    · simp [hx]
  have hgl (ξ : S) (x : Finset S) : g ξ x * l x ξ =
      {x | x.card = n}.indicator (fun x ↦ E.indicator 1 (insert ξ x) * l x ξ) x :=
    (Set.indicator_mul_left {x | x.card = n} (fun x ↦ E.indicator 1 (insert ξ x))
      fun x ↦ l x ξ).symm
  have h := hQ g hg
  simp_rw [hsum, hgl, lintegral_indicator (hcard n)] at h
  rw [lintegral_const_mul _ (measurable_one.indicator (hE.inter (hcard _))),
    lintegral_indicator_one (hE.inter (hcard _))] at h
  rw [Measure.coe_nnreal_smul_apply, mul_left_comm, h,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  simp_rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- **The Georgii–Nguyen–Zessin formula determines a measure up to a factor.** Let `Q` and `Q'` be
measures on finite configurations that satisfy
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) = ∫ ∫ g(ξ, x) l(x, ξ) dν(ξ)` for the same measure `ν` and the same
intensity `l`, for all test functions `g` that are measurable on every tuple space. If
`a Q{∅} = b Q'{∅}`, then `a Q = b Q'`. -/
theorem smul_eq_smul_of_gnz {Q Q' : Measure (Finset S)} {ν : Measure S}
    {l : Finset S → S → ℝ≥0∞}
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q ∂ν)
    (hQ' : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun z : S × (Fin n → S) ↦ g z.1 (toConfig z.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q' = ∫⁻ ξ, ∫⁻ x, g ξ x * l x ξ ∂Q' ∂ν)
    {a b : ℝ≥0} (hab : a * Q {∅} = b * Q' {∅}) : a • Q = b • Q' := by
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun n : ℕ ↦ {x : Finset S | x.card = n})
    (Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨x.card, rfl⟩)).2 fun n ↦ ?_
  induction n with
  | zero =>
    simp only [Finset.card_eq_zero, Set.ofPred_eq_eq_singleton, Measure.restrict_singleton]
    simp only [Measure.coe_nnreal_smul_apply, hab]
  | succ n ih =>
    ext E hE
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
    have h := succ_mul_smul_apply_inter_card_of_gnz hQ a hE n
    rw [ih, ← succ_mul_smul_apply_inter_card_of_gnz hQ' b hE n] at h
    exact (ENNReal.mul_right_inj (by simp) (by finiteness)).1 h

end Uniqueness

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
  · simp_rw [papangelou_def]
    exact ((measurable_insert_toConfig hf n).div
      ((hf.comp (measurable_toConfig n)).comp measurable_snd)).coe_nnreal_ennreal
  · rw [← ENNReal.coe_mul, hher.papangelou_mul]

end Density

end TauCeti
