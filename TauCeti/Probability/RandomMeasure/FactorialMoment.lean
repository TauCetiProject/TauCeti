/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.MeasureTheory.Measure.FactorialMeasure
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.BooleanPartition
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Finite
import TauCeti.MeasureTheory.Measure.PointMeasure.Factorial

/-!
# Factorial moment measures and product densities

For a random measure `N : Ω → Measure X` on a measure space `(Ω, P)`, the `n`th **factorial moment
measure** `αₙ` (`MeasureTheory.Measure.factorialMomentMeasure`) is the mixture `P.bind` of the
`n`th factorial powers `(N ω).factorialMeasure n`, which on a measurable set `C ⊆ Xⁿ` evaluates to
`𝔼 N⁽ⁿ⁾(C)` whenever the factorial powers depend almost everywhere measurably on `ω`. For an
almost everywhere measurable, almost everywhere s-finite random measure `N`, its first-order
factorial moment measure agrees with the intensity measure carried to one-entry tuples; when `N` is
almost everywhere s-finite and its `n`th factorial powers depend almost everywhere measurably on
`ω`, restricting `N` to a measurable window `W` restricts `αₙ` to `Wⁿ`.

A measurable function `ρ : (Fin n → X) → ℝ≥0∞` is an `n`th **product density** (correlation
function) of `N` with respect to a reference measure `μ`
(`MeasureTheory.Measure.IsProductDensity`) when `αₙ = μⁿ.withDensity ρ`. Such densities are the
input to second-order Campbell formulas and to variance and edge-correction calculations for
spatial point patterns. For a binomial process of `k` independent points with common probability
law `Q`, `αₙ` is `k.descFactorial n • Qⁿ`, giving the constant product density
`k.descFactorial n`.

For a point process `N : Ω → TauCeti.PointMeasure S` on a σ-compact standard Borel R₁ space with
measurable open sets, the factorial powers are automatically measurable, so `αₙ` evaluates on
products of disjoint measurable windows of almost surely finite mass to the expected factorial
count moment `𝔼 ∏ⱼ N(Bⱼ)^{(nⱼ)}`. When a measurable density `ρ` has finite integral over the boxes
`Wₖⁿ` of an increasing sequence of measurable sets `Wₖ` covering the space, it is an `n`th product
density if and only if these expected factorial count moments equal `∫_{∏ᵢ B_{c i}} ρ dμⁿ` on all
finite families of pairwise disjoint relatively compact measurable windows.

## Main definitions

* `MeasureTheory.Measure.factorialMomentMeasure P N n`: the `n`th factorial moment measure
  `P.bind (fun ω ↦ (N ω).factorialMeasure n)`.
* `MeasureTheory.Measure.IsProductDensity P N μ n ρ`: `ρ` is measurable and
  `P.factorialMomentMeasure N n = (Measure.pi fun _ : Fin n ↦ μ).withDensity ρ`.

## Main results

* `MeasureTheory.Measure.factorialMomentMeasure_one`: for almost everywhere measurable, almost
  everywhere s-finite `N`, the first factorial moment measure is the intensity pushed forward to
  one-entry tuples.
* `MeasureTheory.Measure.factorialMomentMeasure_restrict`: for almost everywhere s-finite `N` with
  almost everywhere measurable `n`th factorial powers, restricting `N` to a measurable window `W`
  restricts its `n`th factorial moment measure to `Wⁿ`.
* `MeasureTheory.Measure.factorialMomentMeasure_sum_dirac_pi` and
  `MeasureTheory.Measure.isProductDensity_sum_dirac_pi`: the `n`th factorial moment measure and
  product density of a finite binomial process of independent points with common law `Q`.
* `MeasureTheory.Measure.IsProductDensity.lintegral_factorialMeasure`: when `ω ↦ (N ω)⁽ⁿ⁾` is
  almost everywhere measurable, integrating a function almost everywhere measurable for `αₙ` against
  `N⁽ⁿ⁾` in expectation equals integrating against `ρ dμⁿ`.
* `MeasureTheory.Measure.IsProductDensity.ae_eq`: uniqueness of product densities almost
  everywhere with respect to `μⁿ` when `μ` is σ-finite.
* `MeasureTheory.Measure.factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment`: on
  products of disjoint measurable windows with almost surely finite mass, `αₙ` is the expected
  factorial count moment.
* `MeasureTheory.Measure.IsProductDensity.lintegral_factorialCountMoment`: under a product density,
  the expected factorial count moment on disjoint relatively compact measurable windows is the
  integral of the density over the corresponding box.
* `MeasureTheory.Measure.isProductDensity_iff_factorialCountMoment`: characterization of product
  densities with finite integrals over the boxes of an increasing measurable covering, by expected
  factorial count moments on disjoint relatively compact measurable windows.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Definition 4.9, p. 34.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §§4.3.2–4.3.3, pp. 121–122.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

section FactorialMoment

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N N' : Ω → Measure X}

/-- The `n`th **factorial moment measure** `αₙ` of a random measure `N` on `(Ω, P)`: the mixture
`P.bind (fun ω ↦ (N ω).factorialMeasure n)`, giving a measurable set `C ⊆ Xⁿ` the mean value
`𝔼 N⁽ⁿ⁾(C)` when the factorial powers are almost everywhere measurable. -/
def factorialMomentMeasure (P : Measure Ω) (N : Ω → Measure X) (n : ℕ) : Measure (Fin n → X) :=
  P.bind fun ω ↦ (N ω).factorialMeasure n

theorem factorialMomentMeasure_def (P : Measure Ω) (N : Ω → Measure X) (n : ℕ) :
    P.factorialMomentMeasure N n = P.bind fun ω ↦ (N ω).factorialMeasure n :=
  (rfl)

/-- Almost everywhere equal random measures have the same factorial moment measures. -/
theorem factorialMomentMeasure_congr (h : N =ᵐ[P] N') (n : ℕ) :
    P.factorialMomentMeasure N n = P.factorialMomentMeasure N' n :=
  bind_congr_right (h.mono fun _ hω ↦ by simp only [hω])

/-- The factorial moment measures of the zero sample-space measure vanish. -/
@[simp]
theorem factorialMomentMeasure_zero_measure (N : Ω → Measure X) (n : ℕ) :
    (0 : Measure Ω).factorialMomentMeasure N n = 0 :=
  bind_zero_left _

/-- The zeroth factorial moment measure is the point mass at the empty tuple, scaled by `P univ`. -/
@[simp]
theorem factorialMomentMeasure_zero (P : Measure Ω) (N : Ω → Measure X) :
    P.factorialMomentMeasure N 0 = P univ • dirac finZeroElim := by
  simp only [factorialMomentMeasure_def, factorialMeasure_zero, bind_const]

/-- For an almost everywhere measurable, almost everywhere s-finite random measure, the first
factorial moment measure is the intensity measure pushed forward to one-entry tuples. -/
@[simp]
theorem factorialMomentMeasure_one (hN : AEMeasurable N P) (hs : ∀ᵐ ω ∂P, SFinite (N ω)) :
    P.factorialMomentMeasure N 1 = (P.intensity N).map fun x _ ↦ x := by
  rw [factorialMomentMeasure_def, intensity_def,
    Measure.map_bind hN (g := fun (x : X) (_ : Fin 1) ↦ x)
      (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable]
  exact bind_congr_right (hs.mono fun ω _ ↦ factorialMeasure_one (N ω))

/-- When the `n`th factorial power `ω ↦ (N ω)⁽ⁿ⁾` is almost everywhere measurable, the `n`th
factorial moment measure of a measurable set `C` evaluates to `𝔼 N⁽ⁿ⁾(C)`. -/
theorem factorialMomentMeasure_apply {n : ℕ}
    (hN : AEMeasurable (fun ω ↦ (N ω).factorialMeasure n) P)
    {C : Set (Fin n → X)} (hC : MeasurableSet C) :
    P.factorialMomentMeasure N n C = ∫⁻ ω, (N ω).factorialMeasure n C ∂P :=
  bind_apply hC hN

/-- When the `n`th factorial power `ω ↦ (N ω)⁽ⁿ⁾` is almost everywhere measurable, integrating a
function `f` almost everywhere measurable for `P.factorialMomentMeasure N n` against the `n`th
factorial moment measure equals `𝔼 ∫ f dN⁽ⁿ⁾`. -/
theorem lintegral_factorialMomentMeasure {n : ℕ}
    (hN : AEMeasurable (fun ω ↦ (N ω).factorialMeasure n) P)
    {f : (Fin n → X) → ℝ≥0∞} (hf : AEMeasurable f (P.factorialMomentMeasure N n)) :
    ∫⁻ x, f x ∂P.factorialMomentMeasure N n = ∫⁻ ω, ∫⁻ x, f x ∂(N ω).factorialMeasure n ∂P :=
  lintegral_bind hN hf

/-- **Restriction.** For an almost everywhere s-finite random measure with almost everywhere
measurable `n`th factorial power, restricting `N` to a measurable window `W` restricts the `n`th
factorial moment measure to the box `Wⁿ`. -/
theorem factorialMomentMeasure_restrict {n : ℕ}
    (hN : AEMeasurable (fun ω ↦ (N ω).factorialMeasure n) P)
    (hs : ∀ᵐ ω ∂P, SFinite (N ω)) {W : Set X} (hW : MeasurableSet W) :
    P.factorialMomentMeasure (fun ω ↦ (N ω).restrict W) n =
      (P.factorialMomentMeasure N n).restrict (univ.pi fun _ ↦ W) := by
  have hWn : MeasurableSet (univ.pi fun _ : Fin n ↦ W) := .univ_pi fun _ ↦ hW
  have hNr : AEMeasurable (fun ω ↦ ((N ω).restrict W).factorialMeasure n) P :=
    ((measurable_restrict hWn).comp_aemeasurable hN).congr
      (hs.mono fun ω _ ↦ (factorialMeasure_restrict (N ω) hW n).symm)
  ext C hC
  rw [factorialMomentMeasure_apply hNr hC, restrict_apply hC,
    factorialMomentMeasure_apply hN (hC.inter hWn)]
  refine lintegral_congr_ae (hs.mono fun ω _ ↦ ?_)
  dsimp only
  rw [factorialMeasure_restrict (N ω) hW n, restrict_apply hC]

/-- **Factorial moment measure of a binomial process.** For `card ι` independent points with common
probability law `Q`, the `n`th factorial moment measure is `(card ι).descFactorial n • Qⁿ`, which
vanishes for `n > card ι`. -/
@[simp]
theorem factorialMomentMeasure_sum_dirac_pi {ι : Type*} [Fintype ι] (Q : Measure X)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (Measure.pi fun _ : ι ↦ Q).factorialMomentMeasure (fun x ↦ ∑ i, dirac (x i)) n =
      (Fintype.card ι).descFactorial n • Measure.pi fun _ : Fin n ↦ Q := by
  have hσ (σ : Fin n ↪ ι) :
      MeasurePreserving (fun x : ι → X ↦ x ∘ σ)
        (Measure.pi fun _ : ι ↦ Q) (Measure.pi fun _ : Fin n ↦ Q) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ Q) σ
  have hm : Measurable fun x : ι → X ↦ ∑ σ : Fin n ↪ ι, dirac (x ∘ σ) :=
    Finset.measurable_sum _ fun σ _ ↦ measurable_dirac.comp (hσ σ).measurable
  ext C hC
  rw [factorialMomentMeasure_def]
  simp_rw [factorialMeasure_sum_dirac]
  rw [bind_apply hC hm.aemeasurable, smul_apply, nsmul_eq_mul]
  have hterm (σ : Fin n ↪ ι) :
      ∫⁻ x, dirac (x ∘ σ) C ∂(Measure.pi fun _ : ι ↦ Q) = (Measure.pi fun _ : Fin n ↦ Q) C := by
    rw [(hσ σ).lintegral_comp (f := fun y ↦ dirac y C) ((measurable_coe hC).comp measurable_dirac)]
    simp [dirac_apply' _ hC, lintegral_indicator_one hC]
  calc
    ∫⁻ x, (∑ σ : Fin n ↪ ι, dirac (x ∘ σ)) C ∂(Measure.pi fun _ : ι ↦ Q)
        = ∫⁻ x, ∑ σ : Fin n ↪ ι, dirac (x ∘ σ) C ∂(Measure.pi fun _ : ι ↦ Q) := by
          simp_rw [_root_.sum_apply]
    _ = ∑ σ : Fin n ↪ ι, ∫⁻ x, dirac (x ∘ σ) C ∂(Measure.pi fun _ : ι ↦ Q) :=
          lintegral_finsetSum _ fun σ _ ↦
            (measurable_coe hC).comp (measurable_dirac.comp (hσ σ).measurable)
    _ = ∑ _σ : Fin n ↪ ι, (Measure.pi fun _ : Fin n ↦ Q) C :=
          Finset.sum_congr rfl fun σ _ ↦ hterm σ
    _ = ((Fintype.card ι).descFactorial n : ℝ≥0∞) * (Measure.pi fun _ : Fin n ↦ Q) C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
            nsmul_eq_mul]

end FactorialMoment

section ProductDensity

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {μ : Measure X} {n : ℕ} {ρ ρ' : (Fin n → X) → ℝ≥0∞}

/-- `ρ` is an `n`th **product density** (correlation function) of the random measure `N` with
respect to `μ`: `ρ` is measurable and `P.factorialMomentMeasure N n = μⁿ.withDensity ρ`. -/
def IsProductDensity (P : Measure Ω) (N : Ω → Measure X) (μ : Measure X) (n : ℕ)
    (ρ : (Fin n → X) → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ P.factorialMomentMeasure N n = (Measure.pi fun _ : Fin n ↦ μ).withDensity ρ

theorem isProductDensity_def (P : Measure Ω) (N : Ω → Measure X) (μ : Measure X) (n : ℕ)
    (ρ : (Fin n → X) → ℝ≥0∞) :
    P.IsProductDensity N μ n ρ ↔
      Measurable ρ ∧ P.factorialMomentMeasure N n = (Measure.pi fun _ : Fin n ↦ μ).withDensity ρ :=
  Iff.rfl

theorem IsProductDensity.measurable (h : P.IsProductDensity N μ n ρ) : Measurable ρ := h.1

theorem IsProductDensity.factorialMomentMeasure_eq (h : P.IsProductDensity N μ n ρ) :
    P.factorialMomentMeasure N n = (Measure.pi fun _ : Fin n ↦ μ).withDensity ρ := h.2

/-- Under a product density `ρ`, the `n`th factorial moment measure of a measurable set `C` is
`∫_C ρ dμⁿ`. -/
theorem IsProductDensity.factorialMomentMeasure_apply (h : P.IsProductDensity N μ n ρ)
    {C : Set (Fin n → X)} (hC : MeasurableSet C) :
    P.factorialMomentMeasure N n C = ∫⁻ x in C, ρ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [h.factorialMomentMeasure_eq, withDensity_apply _ hC]

/-- **Higher-order Campbell formula.** Under an `n`th product density `ρ` and almost everywhere
measurability of the `n`th factorial power `ω ↦ (N ω)⁽ⁿ⁾`, `𝔼 ∫ f dN⁽ⁿ⁾ = ∫ f ρ dμⁿ` for every
`f : (Fin n → X) → ℝ≥0∞` that is almost everywhere measurable with respect to
`P.factorialMomentMeasure N n`. -/
theorem IsProductDensity.lintegral_factorialMeasure (h : P.IsProductDensity N μ n ρ)
    (hN : AEMeasurable (fun ω ↦ (N ω).factorialMeasure n) P)
    {f : (Fin n → X) → ℝ≥0∞} (hf : AEMeasurable f (P.factorialMomentMeasure N n)) :
    ∫⁻ ω, ∫⁻ x, f x ∂(N ω).factorialMeasure n ∂P =
      ∫⁻ x, f x * ρ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [← lintegral_factorialMomentMeasure hN hf, h.factorialMomentMeasure_eq,
    lintegral_withDensity_eq_lintegral_mul₀' h.measurable.aemeasurable
      (h.factorialMomentMeasure_eq ▸ hf)]
  simp_rw [Pi.mul_apply, mul_comm]

/-- Modifying a product density on a `μⁿ`-null set yields another product density, provided it
remains measurable. -/
theorem IsProductDensity.congr_ae (h : P.IsProductDensity N μ n ρ) (hρ' : Measurable ρ')
    (heq : ρ =ᵐ[Measure.pi fun _ : Fin n ↦ μ] ρ') : P.IsProductDensity N μ n ρ' :=
  ⟨hρ', h.factorialMomentMeasure_eq.trans (withDensity_congr_ae heq)⟩

/-- With respect to a σ-finite reference measure `μ`, any two `n`th product densities agree
`μⁿ`-almost everywhere. -/
theorem IsProductDensity.ae_eq [SigmaFinite μ] (h : P.IsProductDensity N μ n ρ)
    (h' : P.IsProductDensity N μ n ρ') :
    ρ =ᵐ[Measure.pi fun _ : Fin n ↦ μ] ρ' :=
  (withDensity_eq_iff_of_sigmaFinite h.measurable.aemeasurable h'.measurable.aemeasurable).1
    (h.factorialMomentMeasure_eq.symm.trans h'.factorialMomentMeasure_eq)

/-- A binomial process of `card ι` independent points with common probability law `Q` has the
constant `n`th product density `(card ι).descFactorial n` with respect to `Q`. -/
theorem isProductDensity_sum_dirac_pi {ι : Type*} [Fintype ι] (Q : Measure X)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (Measure.pi fun _ : ι ↦ Q).IsProductDensity (fun x ↦ ∑ i, dirac (x i)) Q n
      fun _ ↦ ((Fintype.card ι).descFactorial n : ℝ≥0∞) := by
  refine ⟨measurable_const, ?_⟩
  rw [factorialMomentMeasure_sum_dirac_pi, withDensity_const, Nat.cast_smul_eq_nsmul]

end ProductDensity

section PointProcess

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [StandardBorelSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]

/-- On a product of pairwise disjoint measurable windows of almost surely finite mass, the `n`th
factorial moment measure of an almost everywhere measurable point process equals the expected
factorial count moment. -/
theorem factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment {P : Measure Ω}
    {N : Ω → TauCeti.PointMeasure S} (hN : AEMeasurable N P)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : κ → Set S}
    (hB : ∀ j, MeasurableSet (B j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, (N ω : Measure S) (B j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint B)) {n : ℕ} (c : Fin n → κ) :
    P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) n (univ.pi fun i ↦ B (c i)) =
      ∫⁻ ω, (N ω).factorialCountMoment B c ∂P := by
  have hm : AEMeasurable (fun ω ↦ (N ω : Measure S).factorialMeasure n) P :=
    (TauCeti.PointMeasure.measurable_factorialMeasure n).comp_aemeasurable hN
  rw [factorialMomentMeasure_apply hm (.univ_pi fun i ↦ hB (c i))]
  refine lintegral_congr_ae ((ae_all_iff.2 hfin).mono fun ω hω ↦ ?_)
  exact TauCeti.PointMeasure.factorialMeasure_pi_eq_factorialCountMoment (N ω) hB hω hd c

/-- **Factorial count moments under a product density.** If `ρ` is an `n`th product density of an
almost everywhere measurable point process `N` with respect to `μ`, then for pairwise disjoint
measurable windows `B j` with compact closure the expected factorial count moment is
`∫_{∏ᵢ B (c i)} ρ dμⁿ`. -/
theorem IsProductDensity.lintegral_factorialCountMoment {P : Measure Ω}
    {N : Ω → TauCeti.PointMeasure S} {μ : Measure S} {n : ℕ} {ρ : (Fin n → S) → ℝ≥0∞}
    (h : P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ n ρ) (hN : AEMeasurable N P)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j))
    (hBc : ∀ j, IsCompact (closure (B j))) (hd : Pairwise (Function.onFun Disjoint B))
    (c : Fin n → κ) :
    ∫⁻ ω, (N ω).factorialCountMoment B c ∂P =
      ∫⁻ x in univ.pi (fun i ↦ B (c i)), ρ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  -- Counts of windows with compact closure are finite.
  have hfin (j) : ∀ᵐ ω ∂P, (N ω : Measure S) (B j) ≠ ∞ :=
    .of_forall fun ω ↦ ((measure_mono subset_closure).trans_lt (hBc j).measure_lt_top).ne
  rw [← factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN hB hfin hd c,
    h.factorialMomentMeasure_apply (.univ_pi fun i ↦ hB (c i))]

/-- **Window characterization of product densities.** Let `W k` be an increasing sequence of
measurable sets covering `S`. A measurable function `ρ : (Fin n → S) → ℝ≥0∞`
with finite integral over every box `(W k)ⁿ` is an `n`th product density of an almost everywhere
measurable point process `N` with respect to `μ` if and only if, for every finite family of pairwise
disjoint relatively compact measurable windows `B j`, the expected factorial count moment equals
`∫_{∏ᵢ B (c i)} ρ dμⁿ`. For a density with finite integral over every compact box, take
`W k = closure (compactCovering S k)`. -/
theorem isProductDensity_iff_factorialCountMoment {P : Measure Ω}
    {N : Ω → TauCeti.PointMeasure S} (hN : AEMeasurable N P) (μ : Measure S) (n : ℕ)
    {ρ : (Fin n → S) → ℝ≥0∞} (hρ : Measurable ρ) {W : ℕ → Set S}
    (hWm : ∀ k, MeasurableSet (W k)) (hWmono : Monotone W) (hWU : ⋃ k, W k = univ)
    (hWfin : ∀ k, ∫⁻ x in univ.pi (fun _ ↦ W k), ρ x ∂(Measure.pi fun _ : Fin n ↦ μ) < ∞) :
    P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ n ρ ↔
      ∀ (m : ℕ) (B : Fin m → Set S) (c : Fin n → Fin m),
        (∀ j, MeasurableSet (B j) ∧ IsCompact (closure (B j))) →
        Pairwise (Function.onFun Disjoint B) →
          ∫⁻ ω, (N ω).factorialCountMoment B c ∂P =
            ∫⁻ x in univ.pi (fun i ↦ B (c i)), ρ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hfin_of_compact {m : ℕ} {B : Fin m → Set S} (hBc : ∀ j, IsCompact (closure (B j)))
      (j : Fin m) : ∀ᵐ ω ∂P, (N ω : Measure S) (B j) ≠ ∞ :=
    .of_forall fun ω ↦ ((measure_mono subset_closure).trans_lt (hBc j).measure_lt_top).ne
  refine ⟨fun h m B c hB hd ↦
    h.lintegral_factorialCountMoment hN (fun j ↦ (hB j).1) (fun j ↦ (hB j).2) hd c, fun h ↦ ?_⟩
  refine ⟨hρ, ?_⟩
  set α := P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) n
  set ν := (Measure.pi fun _ : Fin n ↦ μ).withDensity ρ
  -- Cut the windows down to the closures of a compact covering, so that they are bounded.
  set V : ℕ → Set S := fun k ↦ W k ∩ closure (compactCovering S k)
  have hCmono : Monotone fun k ↦ closure (compactCovering S k) :=
    (monotone_closure S).comp (compactCovering_subset S)
  have hVboxU : ⋃ k, univ.pi (fun _ : Fin n ↦ V k) = univ := by
    rw [iUnion_univ_pi_of_monotone fun _ ↦ hWmono.inter hCmono,
      iUnion_inter_of_monotone hWmono hCmono, hWU, iUnion_closure_compactCovering, inter_univ,
      Set.pi_univ]
  refine (ext_iff_of_iUnion_eq_univ hVboxU).2 fun k ↦ ?_
  have hVm : MeasurableSet (V k) := (hWm k).inter isClosed_closure.measurableSet
  have : IsFiniteMeasure (ν.restrict (univ.pi fun _ : Fin n ↦ V k)) := by
    refine isFiniteMeasure_restrict.2
      ((measure_mono (Set.pi_mono fun _ _ ↦ inter_subset_left)).trans_lt ?_).ne
    rw [withDensity_apply _ (.univ_pi fun _ ↦ hWm k)]
    exact hWfin k
  refine (ext_pi (μ := ν.restrict (univ.pi fun _ : Fin n ↦ V k))
      (ν := α.restrict (univ.pi fun _ : Fin n ↦ V k)) fun A hA ↦ ?_).symm
  symm
  refine apply_univ_pi_eq_of_disjoint hA fun m B c hB hd ↦ ?_
  have hBm (j : Fin m) : MeasurableSet (B j ∩ V k) := (hB j).inter hVm
  have hBc (j : Fin m) : IsCompact (closure (B j ∩ V k)) :=
    (isCompact_compactCovering S k).closure.closure_of_subset
      (inter_subset_right.trans inter_subset_right)
  have hBd : Pairwise (Function.onFun Disjoint fun j ↦ B j ∩ V k) :=
    hd.mono fun _ _ hdj ↦ hdj.mono inter_subset_left inter_subset_left
  rw [restrict_apply (.univ_pi fun i ↦ hB (c i)), restrict_apply (.univ_pi fun i ↦ hB (c i)),
    ← pi_inter_distrib,
    factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN hBm
      (hfin_of_compact hBc) hBd c,
    h m (fun j ↦ B j ∩ V k) c (fun j ↦ ⟨hBm j, hBc j⟩) hBd,
    withDensity_apply _ (.univ_pi fun i ↦ hBm (c i))]

open TauCeti

variable {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → PointMeasure S} {W : Set S}

/-- A finite second factorial moment on a measurable window implies finite intensity there. -/
theorem _root_.AEMeasurable.intensity_ne_top_of_factorialMomentMeasure_ne_top
    (hN : AEMeasurable N P) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞ := by
  -- Exhaust the window by relatively compact pieces so the natural counts are exact.
  let B (k : ℕ) := W ∩ closure (compactCovering S k)
  have hB : Monotone B := fun _ _ h ↦ inter_subset_inter_right _ <|
    closure_mono (compactCovering_subset S h)
  have hU : ⋃ k, B k = W := by simp [B, ← inter_iUnion, iUnion_closure_compactCovering]
  rw [← hU, hB.measure_iUnion]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top P univ, hfin₂⟩) ?_
  refine iSup_le fun k ↦ ?_
  have hK : IsCompact (closure (B k)) :=
    (isCompact_compactCovering S k).closure.closure_of_subset inter_subset_right
  have hm : MeasurableSet (B k) := hW.inter isClosed_closure.measurableSet
  have hf (ω : Ω) : (N ω : Measure S) (B k) ≠ ∞ :=
    measure_ne_top_of_subset subset_closure hK.measure_ne_top
  have he := factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN
    (B := fun _ : Unit ↦ B k) (fun _ ↦ hm) (fun _ ↦ .of_forall hf)
    Subsingleton.pairwise (fun _ : Fin 2 ↦ ())
  simp only [PointMeasure.factorialCountMoment_const, Fintype.card_fin] at he
  refine le_trans ?_ (add_le_add_right (measure_mono
    (Set.pi_mono fun _ _ ↦ show B k ⊆ W from inter_subset_left)) (P univ))
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [he, intensity_apply hN' hm]
  have hone : P univ = ∫⁻ _ : Ω, 1 ∂P := by simp
  rw [hone, ← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω ↦ ?_
  rw [← PointMeasure.coe_count, ← (N ω).natCast_toNat_count hK]
  suffices ∀ n : ℕ, n ≤ 1 + n.descFactorial 2 by exact_mod_cast this ((N ω).count (B k)).toNat
  intro n
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.sq_eq_descFactorial_two_add (n + 1)]

/-- With finite second factorial moment on a measurable window, its real mass is square
integrable and its second moment equals the second factorial moment plus the intensity. -/
private theorem memLp_two_toReal_and_integral_sq (hN : AEMeasurable N P)
    (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    MemLp (fun ω ↦ ((N ω : Measure S) W).toReal) 2 P ∧
      (∫ ω, ((N ω : Measure S) W).toReal ^ 2 ∂P) =
        (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W)).toReal +
        (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal := by
  have hfin := hN.intensity_ne_top_of_factorialMomentMeasure_ne_top hW hfin₂
  set D : Ω → ℝ≥0∞ := fun ω ↦ (((N ω).count W).toNat.descFactorial 2 : ℝ≥0∞) with hD
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  have hNWfin : ∀ᵐ ω ∂P, (N ω : Measure S) W ≠ ∞ :=
    (Measure.ae_forall_measure_lt_top_of_bind hN' (s := fun _ : Unit ↦ W)
      (fun _ ↦ by rw [← intensity_def]; exact hfin.lt_top)).mono fun _ h ↦ (h ()).ne
  -- The second factorial moment measure of the box `W × W` is `𝔼 N(W)(N(W) - 1)`.
  have hDint : ∫⁻ ω, D ω ∂P =
      P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) := by
    have := Measure.factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN
      (B := fun _ : Unit ↦ W) (fun _ ↦ hW) (fun _ ↦ hNWfin) (Subsingleton.pairwise)
      (fun _ : Fin 2 ↦ ())
    simpa only [PointMeasure.factorialCountMoment_const, Fintype.card_fin] using this.symm
  have hDm : AEMeasurable D P :=
    (PointMeasure.measurable_comp_toNat_count hW
      fun k ↦ (k.descFactorial 2 : ℝ≥0∞)).comp_aemeasurable hN
  have hXint := hN'.integrable_toReal_of_intensity_ne_top hW hfin
  have hDreal := integrable_toReal_of_lintegral_ne_top hDm (hDint ▸ hfin₂)
  -- Pointwise, `N(W)² = N(W)(N(W) - 1) + N(W)`.
  have hsq (ω : Ω) : ((N ω : Measure S) W).toReal ^ 2 =
      (D ω).toReal + ((N ω : Measure S) W).toReal := by
    rw [← PointMeasure.natCast_toNat_count_eq_toReal, hD, ENNReal.toReal_natCast]
    exact_mod_cast Nat.sq_eq_descFactorial_two_add ((N ω).count W).toNat
  have hmem : MemLp (fun ω ↦ ((N ω : Measure S) W).toReal) 2 P := by
    refine (memLp_two_iff_integrable_sq hXint.aestronglyMeasurable).2 ?_
    simp only [hsq]
    exact hDreal.add hXint
  refine ⟨hmem, ?_⟩
  simp only [hsq]
  rw [integral_add hDreal hXint, integral_toReal hDm (.of_forall fun _ ↦ ENNReal.natCast_lt_top _),
    hDint, ← hN'.toReal_intensity_apply hW hfin]

/-- Finite second factorial moment on a window gives square integrability of its real count. -/
theorem _root_.AEMeasurable.memLp_two_toReal_of_factorialMomentMeasure_ne_top
    (hN : AEMeasurable N P)
    (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    MemLp (fun ω ↦ ((N ω : Measure S) W).toReal) 2 P :=
  (memLp_two_toReal_and_integral_sq hN hW hfin₂).1

/-- The second moment of the real count equals the second factorial moment plus the intensity. -/
theorem _root_.AEMeasurable.integral_toReal_sq_eq_factorialMomentMeasure_add_intensity
    (hN : AEMeasurable N P)
    (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    (∫ ω, ((N ω : Measure S) W).toReal ^ 2 ∂P) =
      (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W)).toReal +
      (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal :=
  (memLp_two_toReal_and_integral_sq hN hW hfin₂).2

end PointProcess

/-! ### Pairs of distinct points -/

section Pairs

open ProbabilityTheory ProbabilityTheory.Kernel TauCeti

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
variable (ν : Measure S) [SigmaFinite ν]

omit [TopologicalSpace S] in
private theorem isIntegerValued_truncKernel {μ : Measure S} (hμ : μ.IsIntegerValued) :
    (truncKernel ν μ).IsIntegerValued := by
  by_cases h : μ ∈ windowFinite ν
  · rwa [truncKernel_apply h]
  · rw [truncKernel_apply_of_notMem h]
    exact Measure.isIntegerValued_zero

/-- The second factorial power of a point measure that is finite on the sets `spanningSets ν n`, and
`0` for the other point measures. -/
private noncomputable def truncPairs (ξ : PointMeasure S) : Measure (Fin 2 → S) :=
  (truncKernel ν ξ).factorialMeasure 2

/-- The product of a truncated point measure with itself is the sum of its second factorial power
and its image on the diagonal. -/
private theorem truncPairs_add (ξ : PointMeasure S) {C : Set (Fin 2 → S)} (hC : MeasurableSet C) :
    truncPairs ν ξ C + truncKernel ν ξ ((fun x _ ↦ x) ⁻¹' C) =
      (truncKernel ν ξ).prod (truncKernel ν ξ) (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) := by
  rw [← Measure.map_apply (by fun_prop) hC, truncPairs, ← add_apply,
    (isIntegerValued_truncKernel ν ξ.isIntegerValued).factorialMeasure_two_add_map,
    ← (measurePreserving_finTwoArrow _).symm.measure_preimage_equiv]

/-- On a set of finite mass the second factorial power is a difference of measurable functions. -/
private theorem measurable_truncPairs : Measurable (truncPairs ν) := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  let B (n : ℕ) : Set (Fin 2 → S) := univ.pi fun _ ↦ spanningSets ν n
  have hB (n : ℕ) : MeasurableSet (B n) := .univ_pi fun _ ↦ measurableSet_spanningSets ν n
  have hBmono : Monotone B := fun _ _ h ↦ Set.pi_mono fun _ _ ↦ monotone_spanningSets ν h
  have hBU : ⋃ n, C ∩ B n = C := by
    rw [← inter_iUnion, iUnion_univ_pi_of_monotone fun _ ↦ monotone_spanningSets ν,
      iUnion_spanningSets, Set.pi_univ, inter_univ]
  have hsup (ξ : PointMeasure S) : truncPairs ν ξ C = ⨆ n, truncPairs ν ξ (C ∩ B n) := by
    rw [← Monotone.measure_iUnion fun _ _ h ↦ inter_subset_inter_right C (hBmono h), hBU]
  simp_rw [hsup]
  refine .iSup fun n ↦ ?_
  have hCn := hC.inter (hB n)
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' (C ∩ B n)) :=
    measurableSet_preimage (by fun_prop) hCn
  have hfin (ξ : PointMeasure S) : truncKernel ν ξ ((fun x _ ↦ x) ⁻¹' (C ∩ B n)) ≠ ∞ :=
    ((measure_mono (s := (fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' (C ∩ B n))
      fun x hx ↦ hx.2 0 trivial).trans_lt (truncKernel_apply_lt_top _ n)).ne
  simp_rw [fun ξ ↦ ENNReal.eq_sub_of_add_eq (hfin ξ) (truncPairs_add ν ξ hCn),
    ← Kernel.prod_apply]
  exact ((((truncKernel ν) ×ₖ (truncKernel ν)).measurable_coe
    (MeasurableEquiv.finTwoArrow.symm.measurable hCn)).sub
      ((truncKernel ν).measurable_coe hdiag)).comp PointMeasure.measurable_toMeasure

variable {ν}

variable {α : Type*} [MeasurableSpace α] {Q : Measure α} {Z : α → PointMeasure S}

/-- A point process with σ-finite intensity has an almost everywhere measurable second
factorial power, even without standard Borel assumptions on the state space. -/
theorem aemeasurable_factorialMeasure_two (hZ : AEMeasurable Z Q)
    (h : Q.intensity (fun a ↦ (Z a : Measure S)) = ν) :
    AEMeasurable (fun a ↦ (Z a : Measure S).factorialMeasure 2) Q := by
  have hZm : AEMeasurable (fun a ↦ (Z a : Measure S)) Q :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hZ
  have hw := ae_mem_windowFinite hZm
    ((intensity_def _ _).symm.trans h)
  exact ((measurable_truncPairs ν).comp_aemeasurable hZ).congr
    (hw.mono fun a ha ↦ by simp only [Function.comp_apply, truncPairs, truncKernel_apply ha])

/-- The second moment measure of a family of point measures of intensity `ν` is the sum of the
second factorial moment measure and the image of `ν` on the diagonal. -/
theorem factorialMomentMeasure_two_add_intensity (hZ : AEMeasurable Z Q)
    (h : Q.intensity (fun a ↦ (Z a : Measure S)) = ν)
    {C : Set (Fin 2 → S)} (hC : MeasurableSet C) :
    Q.factorialMomentMeasure (fun a ↦ (Z a : Measure S)) 2 C + ν ((fun x _ ↦ x) ⁻¹' C) =
      ∫⁻ a, (Z a : Measure S).prod (Z a)
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) ∂Q := by
  have hZm : AEMeasurable (fun a ↦ (Z a : Measure S)) Q :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hZ
  have hw := ae_mem_windowFinite hZm ((intensity_def _ _).symm.trans h)
  have hp := aemeasurable_factorialMeasure_two hZ h
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' C) :=
    measurableSet_preimage (by fun_prop) hC
  rw [factorialMomentMeasure_def, Measure.bind_apply hC hp]
  conv_lhs => rhs; rw [← h, intensity_def, Measure.bind_apply hdiag hZm]
  have hpC : AEMeasurable (fun a ↦ (Z a : Measure S).factorialMeasure 2 C) Q :=
    (Measure.measurable_coe hC).comp_aemeasurable hp
  rw [← lintegral_add_left' hpC]
  exact lintegral_congr_ae (hw.mono fun a ha ↦ by
    simpa only [truncPairs, truncKernel_apply ha] using truncPairs_add ν (Z a) hC)

end Pairs

end MeasureTheory.Measure
