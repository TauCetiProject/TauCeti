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
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.FactorialMeasure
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

For `n = 2` no topology is needed. If `N` is almost everywhere measurable and almost surely
integer-valued and finite on each set of a common countable measurable cover, its second
factorial power is almost everywhere measurable. On a finite source measure space, for almost
surely s-finite samples with almost everywhere measurable second factorial power, finiteness
of the second factorial moment on a measurable box `A × A` implies square integrability of the
real mass of `A`. For almost surely σ-finite samples the intensity on `A` is also finite,
and if the samples are almost surely integer-valued the second moment is `α₂(A × A) + Λ(A)`.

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
* `AEMeasurable.factorialMeasure_two` gives almost everywhere measurability
  of the second factorial power under the cover assumptions above.
  `AEMeasurable.factorialMeasure_two_of_sigmaFinite_bind` obtains this
  cover from a σ-finite mixture.
* `MeasureTheory.Measure.factorialMomentMeasure_two_add_intensity` recovers the second moment
  measure by adding the diagonal image of the intensity to the second factorial moment measure.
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
  -- Cut the windows down to the closures of a compact covering, so that they are bounded.
  have hCmono : Monotone fun k ↦ closure (compactCovering S k) :=
    (monotone_closure S).comp (compactCovering_subset S)
  refine ⟨hρ, (ext_of_univ_pi_of_disjoint (W := fun k ↦ W k ∩ closure (compactCovering S k))
    (fun k ↦ (hWm k).inter isClosed_closure.measurableSet) (hWmono.inter hCmono)
    (by rw [iUnion_inter_of_monotone hWmono hCmono, hWU, iUnion_closure_compactCovering,
      inter_univ])
    (fun k ↦ ((measure_mono (Set.pi_mono fun _ _ ↦ inter_subset_left)).trans_lt
      (by rw [withDensity_apply _ (.univ_pi fun _ ↦ hWm k)]; exact hWfin k)).ne)
    fun k m B c hBm hBW hBd ↦ ?_).symm⟩
  have hBc (j : Fin m) : IsCompact (closure (B j)) :=
    (isCompact_compactCovering S k).closure.closure_of_subset ((hBW j).trans inter_subset_right)
  symm
  rw [factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN hBm
      (hfin_of_compact hBc) hBd c,
    h m B c (fun j ↦ ⟨hBm j, hBc j⟩) hBd,
    withDensity_apply _ (.univ_pi fun i ↦ hBm (c i))]

end PointProcess

/-! ### Pairs of distinct points -/

section Pairs

open ProbabilityTheory ProbabilityTheory.Kernel TauCeti

variable {S : Type*} [MeasurableSpace S]
variable {W : ℕ → Set S}

variable {α : Type*} [MeasurableSpace α] {Q : Measure α} {Z : α → Measure S}

/-- An almost everywhere measurable random measure with integer values almost surely and
almost surely finite mass on each set of a countable measurable cover has an almost everywhere
measurable second factorial power. -/
theorem _root_.AEMeasurable.factorialMeasure_two (hZ : AEMeasurable Z Q)
    (hi : ∀ᵐ a ∂Q, (Z a).IsIntegerValued) (hm : ∀ n, MeasurableSet (W n))
    (hu : ⋃ n, W n = univ) (hw : ∀ᵐ a ∂Q, ∀ n, Z a (W n) < ∞) :
    AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q := by
  let D := {μ : Measure S | μ.IsIntegerValued ∧ ∀ n, μ (W n) < ∞}
  obtain ⟨Y, hY, hae⟩ := hZ.exists_measurable_subtype (s := D) (hi.and hw)
    ⟨0, isIntegerValued_zero, by simp⟩
  let κ : Kernel D S := ⟨Subtype.val, measurable_subtypeVal⟩
  have hp := κ.measurable_factorialMeasure_two (fun μ ↦ μ.property.1) hm hu
    (fun μ ↦ μ.property.2)
  exact (hp.comp hY).aemeasurable.congr (hae.symm.mono fun a ha ↦
    congrArg (fun μ : Measure S ↦ μ.factorialMeasure 2) ha)

/-- The second factorial power of an a.e. measurable, almost surely integer-valued family
with σ-finite mixture is almost everywhere measurable. -/
theorem _root_.AEMeasurable.factorialMeasure_two_of_sigmaFinite_bind [SigmaFinite (Q.bind Z)]
    (hZ : AEMeasurable Z Q) (hi : ∀ᵐ a ∂Q, (Z a).IsIntegerValued) :
    AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q :=
  hZ.factorialMeasure_two hi (measurableSet_spanningSets (Q.bind Z))
    (iUnion_spanningSets _) (ae_forall_measure_lt_top_of_bind hZ (measure_spanningSets_lt_top _))

/-- For an almost everywhere measurable random measure that is almost surely σ-finite
and integer-valued and has almost everywhere measurable second factorial power, the second moment
measure equals the second factorial moment measure plus the diagonal image of the intensity. -/
theorem factorialMomentMeasure_two_add_intensity (hZ : AEMeasurable Z Q)
    (hi : ∀ᵐ a ∂Q, (Z a).IsIntegerValued) (hσ : ∀ᵐ a ∂Q, SigmaFinite (Z a))
    (hp : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q)
    {C : Set (Fin 2 → S)} (hC : MeasurableSet C) :
    Q.factorialMomentMeasure Z 2 C + Q.intensity Z ((fun x _ ↦ x) ⁻¹' C) =
      ∫⁻ a, (Z a).prod (Z a)
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) ∂Q := by
  have hdiag : MeasurableSet ((fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' C) :=
    measurableSet_preimage (by fun_prop) hC
  rw [factorialMomentMeasure_def, Measure.bind_apply hC hp]
  conv_lhs => rhs; rw [intensity_def, Measure.bind_apply hdiag hZ]
  have hpC : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2 C) Q :=
    (Measure.measurable_coe hC).comp_aemeasurable hp
  rw [← lintegral_add_left' hpC]
  refine lintegral_congr_ae ?_
  filter_upwards [hσ, hi] with a ha hai
  exact hai.factorialMeasure_two_add_preimage hC

variable [IsFiniteMeasure Q] {A : Set S}

private theorem lintegral_ne_top_of_le_factorialMeasure_two
    (hp : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q) (hA : MeasurableSet A)
    (hfin₂ : Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A) ≠ ∞)
    {c d : ℝ≥0∞} (hc : c ≠ ∞) (hd : d ≠ ∞) {f : α → ℝ≥0∞}
    (hf : ∀ᵐ a ∂Q, f a ≤ c + d * (Z a).factorialMeasure 2 (univ.pi fun _ ↦ A)) :
    (∫⁻ a, f a ∂Q) ≠ ∞ := by
  have hbox : MeasurableSet (univ.pi fun _ : Fin 2 ↦ A) := .univ_pi fun _ ↦ hA
  rw [factorialMomentMeasure_def, bind_apply hbox hp] at hfin₂
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hf)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ hd]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc (measure_ne_top _ _), ENNReal.mul_ne_top hd hfin₂⟩

/-- On a finite measure space, let `Z` be a.e. measurable with almost surely σ-finite samples
and a.e. measurable second factorial power. A finite second factorial moment on the square of
a measurable window implies finite intensity there. -/
theorem _root_.AEMeasurable.intensity_ne_top_of_factorialMomentMeasure_ne_top
    (hZ : AEMeasurable Z Q)
    (hσ : ∀ᵐ a ∂Q, SigmaFinite (Z a)) (hp : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q)
    (hA : MeasurableSet A)
    (hfin₂ : Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A) ≠ ∞) :
    Q.intensity Z A ≠ ∞ := by
  rw [intensity_apply hZ hA]
  refine lintegral_ne_top_of_le_factorialMeasure_two hp hA hfin₂
    (c := 2) (d := 1) (by simp) (by simp) ?_
  filter_upwards [hσ] with a ha
  rw [one_mul]
  -- Cancel the diagonal mass only on finite pieces of the window.
  let B n := A ∩ spanningSets (Z a) n
  have hB : Monotone B := fun _ _ h ↦ inter_subset_inter_right _ (monotone_spanningSets _ h)
  have hU : ⋃ n, B n = A := by simp [B, ← inter_iUnion]
  conv_lhs => rw [← hU, hB.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rcases le_total (Z a (B n)) 2 with h | h
  · exact h.trans le_self_add
  refine le_add_left (le_trans ?_ (measure_mono
    (Set.pi_mono fun _ _ ↦ show B n ⊆ A from inter_subset_left)))
  have hf := ((measure_mono (show B n ⊆ spanningSets (Z a) n from inter_subset_right)).trans_lt
    (measure_spanningSets_lt_top (Z a) n)).ne
  exact le_factorialMeasure_two_of_two_le h hf

/-- On a finite measure space, let `Z` be a.e. measurable with almost surely s-finite samples
and a.e. measurable second factorial power. A finite second factorial moment on the square of
a measurable window gives square integrability of its real mass. -/
theorem _root_.AEMeasurable.memLp_two_toReal_of_factorialMomentMeasure_ne_top
    (hZ : AEMeasurable Z Q)
    (hσ : ∀ᵐ a ∂Q, SFinite (Z a)) (hp : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q)
    (hA : MeasurableSet A)
    (hfin₂ : Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A) ≠ ∞) :
    MemLp (fun a ↦ (Z a A).toReal) 2 Q := by
  have hm : AEMeasurable (fun a ↦ (Z a A).toReal) Q :=
    ((Measure.measurable_coe hA).comp_aemeasurable hZ).ennreal_toReal
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  apply (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ ↦ sq_nonneg _)).1
  refine lintegral_ne_top_of_le_factorialMeasure_two hp hA hfin₂
    (c := 2 ^ 2) (d := 2) (by simp) (by simp) ?_
  filter_upwards [hσ] with a ha
  by_cases hf : Z a A = ∞
  · simp [hf]
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  rcases le_total (Z a A) 2 with h | h
  · exact (pow_le_pow_left₀ zero_le h 2).trans le_self_add
  have hs := (Z a).sq_le_factorialMeasure_two_add A
  refine le_add_left (hs.trans ?_)
  rw [two_mul]
  exact add_le_add le_rfl (le_factorialMeasure_two_of_two_le h hf)

/-- On a finite measure space, let `Z` be a.e. measurable with almost surely σ-finite,
integer-valued samples and a.e. measurable second factorial power. If the second factorial
moment on the square of a measurable window is finite, the second moment of its real mass
equals that factorial moment plus the intensity. -/
theorem _root_.AEMeasurable.integral_toReal_sq_eq_factorialMomentMeasure_add_intensity
    (hZ : AEMeasurable Z Q) (hi : ∀ᵐ a ∂Q, (Z a).IsIntegerValued)
    (hσ : ∀ᵐ a ∂Q, SigmaFinite (Z a)) (hp : AEMeasurable (fun a ↦ (Z a).factorialMeasure 2) Q)
    (hA : MeasurableSet A)
    (hfin₂ : Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A) ≠ ∞) :
    (∫ a, (Z a A).toReal ^ 2 ∂Q) =
      (Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A)).toReal +
      (Q.intensity Z A).toReal := by
  have hfin := hZ.intensity_ne_top_of_factorialMomentMeasure_ne_top hσ hp hA hfin₂
  have hbox : MeasurableSet (univ.pi fun _ : Fin 2 ↦ A) := .univ_pi fun _ ↦ hA
  have hd : (fun (x : S) (_ : Fin 2) ↦ x) ⁻¹' (univ.pi fun _ ↦ A) = A := by ext; simp
  have he := factorialMomentMeasure_two_add_intensity hZ hi hσ hp hbox
  rw [hd] at he
  have hs : (∫⁻ a, Z a A ^ 2 ∂Q) =
      Q.factorialMomentMeasure Z 2 (univ.pi fun _ ↦ A) + Q.intensity Z A := by
    rw [he]
    refine lintegral_congr_ae ?_
    filter_upwards [hσ] with a ha
    rw [(measurePreserving_finTwoArrow (Z a)).symm.measure_preimage_equiv, pi_pi,
      Fin.prod_univ_two, sq]
  have hmA : AEMeasurable (fun a ↦ Z a A ^ 2) Q :=
    ((Measure.measurable_coe hA).comp_aemeasurable hZ).pow_const _
  have hf : (∫⁻ a, Z a A ^ 2 ∂Q) ≠ ∞ := hs ▸ ENNReal.add_ne_top.mpr ⟨hfin₂, hfin⟩
  simp_rw [← ENNReal.toReal_pow]
  rw [integral_toReal hmA (ae_lt_top' hmA hf), hs, ENNReal.toReal_add hfin₂ hfin]

end Pairs

end MeasureTheory.Measure
