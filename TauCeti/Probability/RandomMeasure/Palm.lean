/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Measure.FiniteOnPartitionCode
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import TauCeti.Probability.Kernel.Sub

/-!
# Intensity, Campbell measure and Palm kernels of a random measure

A random measure on `X` is a map `N : Ω → Measure X` on a measure space `(Ω, P)`. Its
**intensity** is the mixture `B ↦ 𝔼 N(B)` and its **Campbell measure** is the measure on
`X × Measure X` with `C(B × L) = 𝔼[N(B) 1{N ∈ L}]`. A **Palm kernel** is a Markov kernel `κ` with
`C = intensity ⊗ κ`; a **reduced Palm kernel** satisfies the Campbell–Little–Mecke formula for
`N - δ_x` in place of `N`.

The Campbell measure is defined as a `Measure.bind`, which is the junk value `0` unless
`ω ↦ (N ω).map (x ↦ (x, N ω))` is almost everywhere measurable. When the intensity is σ-finite,
almost every `N ω` is finite on each piece of a fixed countable measurable partition, and there
this map is measurable (`MeasureTheory.Measure.aemeasurable_map_prodMk`).

## Main definitions

* `MeasureTheory.Measure.intensity P N`: the intensity measure `P.bind N`.
* `MeasureTheory.Measure.campbellMeasure P N`: the Campbell measure.
* `MeasureTheory.Measure.IsPalmKernel P N κ`, `MeasureTheory.Measure.IsReducedPalmKernel P N κ`.

## Main results

* `MeasureTheory.Measure.lintegral_intensity`: Campbell's formula
  `∫ f d(intensity) = 𝔼 ∫ f dN`.
* `MeasureTheory.Measure.campbellMeasure_prod`: for σ-finite intensity, the Campbell measure of a
  rectangle is `𝔼[N(B) 1{N ∈ L}]` and its first marginal is the intensity.
* `MeasureTheory.Measure.IsPalmKernel.lintegral`: the Campbell–Little–Mecke formula
  `𝔼 ∫ g(x, N) N(dx) = ∫∫ g(x, μ) κ(x, dμ) intensity(dx)`.
* `MeasureTheory.Measure.exists_isPalmKernel`, `MeasureTheory.Measure.exists_isReducedPalmKernel`:
  existence on a standard Borel space for σ-finite intensity.
* `MeasureTheory.Measure.IsPalmKernel.ae_eq`, `MeasureTheory.Measure.IsReducedPalmKernel.ae_eq`:
  uniqueness up to intensity-null sets.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, 2024, Lemma 3.1.1, Theorem 3.1.9 and Definition 3.1.13.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Proposition 13.1.IV.

The existence and uniqueness proofs are adapted from `MSSS.exists_palmKernel` and
`MSSS.palmKernel_ae_eq` in the file `MSSS/PointProcesses/Palm.lean` of
`https://github.com/bjbraams/lean-MSSS`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N N' : Ω → Measure X}

/-! ### The intensity measure -/

/-- The **intensity measure** of a random measure `N` on `(Ω, P)`: the mixture `P.bind N`, so
that `intensity P N B = 𝔼 N(B)` for measurable `B` and measurable `N`. -/
@[expose] def intensity (P : Measure Ω) (N : Ω → Measure X) : Measure X :=
  P.bind N

theorem intensity_def (P : Measure Ω) (N : Ω → Measure X) : intensity P N = P.bind N :=
  rfl

/-- The intensity of a measurable set is the mean mass `𝔼 N(B)`. -/
theorem intensity_apply (hN : AEMeasurable N P) {B : Set X} (hB : MeasurableSet B) :
    intensity P N B = ∫⁻ ω, N ω B ∂P :=
  bind_apply hB hN

/-- **Campbell's formula**: `∫ f d(intensity P N) = 𝔼 ∫ f dN` for `f ≥ 0`, an identity in
`ℝ≥0∞` with no integrability assumption. -/
theorem lintegral_intensity (hN : AEMeasurable N P) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (intensity P N)) :
    ∫⁻ x, f x ∂intensity P N = ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P :=
  lintegral_bind hN hf

/-- Almost everywhere equal random measures have the same intensity. -/
theorem intensity_congr (h : N =ᵐ[P] N') : intensity P N = intensity P N' :=
  bind_congr_right h

/-- For σ-finite intensity there is a countable measurable partition of `X` into sets of finite
intensity on each of which almost every `N ω` is finite. -/
theorem exists_partition_ae_ne_top (hN : AEMeasurable N P) [SigmaFinite (intensity P N)] :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ (∀ n, intensity P N (C n) ≠ ∞) ∧ ∀ᵐ ω ∂P, ∀ n, N ω (C n) ≠ ∞ := by
  set C := disjointed (spanningSets (intensity P N))
  have hcm : ∀ n, MeasurableSet (C n) := .disjointed (measurableSet_spanningSets _)
  have hfin (n : ℕ) : intensity P N (C n) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top _ n)).ne
  exact ⟨C, hcm, disjoint_disjointed _, iUnion_disjointed.trans (iUnion_spanningSets _), hfin,
    (ae_forall_measure_lt_top_of_bind hN fun n ↦ (hfin n).lt_top).mono fun _ h n ↦ (h n).ne⟩

/-! ### The Campbell measure -/

/-- The **Campbell measure** of a random measure `N` on `(Ω, P)`: the measure on `X × Measure X`
with `C(B × L) = 𝔼[N(B) 1{N ∈ L}]`, defined as the mixture of `(N ω).map (x ↦ (x, N ω))`. -/
@[expose] def campbellMeasure (P : Measure Ω) (N : Ω → Measure X) : Measure (X × Measure X) :=
  P.bind fun ω ↦ (N ω).map fun x ↦ (x, N ω)

theorem campbellMeasure_def (P : Measure Ω) (N : Ω → Measure X) :
    campbellMeasure P N = P.bind fun ω ↦ (N ω).map fun x ↦ (x, N ω) :=
  rfl

/-- Almost everywhere equal random measures have the same Campbell measure. -/
theorem campbellMeasure_congr (h : N =ᵐ[P] N') : campbellMeasure P N = campbellMeasure P N' :=
  bind_congr_right (h.mono fun ω hω ↦ by simp only [hω])

/-- The image of a measure `ν` under `x ↦ (x, ν)` gives a rectangle `A × L` the mass `ν A` if
`ν ∈ L` and `0` otherwise. -/
theorem map_prodMk_const_apply_prod (ν : Measure X) {A : Set X} (hA : MeasurableSet A)
    {L : Set (Measure X)} (hL : MeasurableSet L) :
    (ν.map fun x ↦ (x, ν)) (A ×ˢ L) = L.indicator (fun μ ↦ μ A) ν := by
  classical
  rw [map_apply measurable_prodMk_right (hA.prod hL), mk_preimage_prod_left_eq_if]
  by_cases h : ν ∈ L <;> simp [h]

/-- The set of measures that are finite on each set `C n`. -/
private lemma measurableSet_forall_ne_top {C : ℕ → Set X} (hC : ∀ n, MeasurableSet (C n)) :
    MeasurableSet {μ : Measure X | ∀ n, μ (C n) ≠ ∞} :=
  by
    simp only [ofPred_forall]
    exact .iInter fun n ↦ measurable_coe (hC n) (measurableSet_singleton ∞).compl

/-- For σ-finite intensity, `ω ↦ (N ω).map (x ↦ (x, N ω))` is almost everywhere measurable, so
the Campbell measure is not the junk value. -/
theorem aemeasurable_map_prodMk (hN : AEMeasurable N P) [SigmaFinite (intensity P N)] :
    AEMeasurable (fun ω ↦ (N ω).map fun x ↦ (x, N ω)) P := by
  classical
  obtain ⟨C, hcm, -, hc, -, hfin⟩ := exists_partition_ae_ne_top hN
  obtain ⟨N', hN', hNN'⟩ := id hN
  let good := N' ⁻¹' {μ | ∀ n, μ (C n) ≠ ∞}
  have hgood : MeasurableSet good := hN' (measurableSet_forall_ne_top hcm)
  refine ⟨fun ω ↦ if ω ∈ good then (N' ω).map fun x ↦ (x, N' ω) else 0, ?_, ?_⟩
  · refine Measurable.measure_of_isPiSystem_of_iUnion generateFrom_prod.symm isPiSystem_prod
      (B := fun n ↦ C n ×ˢ univ) (fun n ↦ ⟨C n, hcm n, univ, by simp, rfl⟩) ?_ (fun ω n ↦ ?_) ?_
    · rw [← iUnion_prod_const, hc, univ_prod_univ]
    · split_ifs with h
      · rw [map_prodMk_const_apply_prod _ (hcm n) .univ, indicator_of_mem (mem_univ _)]
        exact h n
      · exact ENNReal.zero_ne_top
    · rintro _ ⟨A, hA, L, hL, rfl⟩
      simp_rw [apply_ite (fun μ : Measure (X × Measure X) ↦ μ (A ×ˢ L)),
        map_prodMk_const_apply_prod _ hA hL, zero_apply]
      exact Measurable.ite hgood ((measurable_coe hA).indicator hL |>.comp hN') measurable_const
  · filter_upwards [hfin, hNN'] with ω hω hω'
    have hg : ω ∈ good := fun n ↦ hω' ▸ hω n
    simp only [ite_eq_left hg, hω']

/-- Integration against the Campbell measure: `∫ g dC = 𝔼 ∫ g(x, N) N(dx)` for measurable
`g ≥ 0`, when the intensity is σ-finite. -/
theorem lintegral_campbellMeasure (hN : AEMeasurable N P) [SigmaFinite (intensity P N)]
    {g : X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂campbellMeasure P N = ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
  rw [campbellMeasure, lintegral_bind (aemeasurable_map_prodMk hN) hg.aemeasurable]
  exact lintegral_congr fun ω ↦ lintegral_map hg measurable_prodMk_right

/-- The Campbell measure of a rectangle `B × L` is `𝔼[N(B) 1{N ∈ L}]`, when the intensity is
σ-finite. -/
theorem campbellMeasure_apply_prod (hN : AEMeasurable N P) [SigmaFinite (intensity P N)] {B : Set X}
    (hB : MeasurableSet B) {L : Set (Measure X)} (hL : MeasurableSet L) :
    campbellMeasure P N (B ×ˢ L) = ∫⁻ ω in N ⁻¹' L, N ω B ∂P := by
  rw [campbellMeasure, bind_apply (hB.prod hL) (aemeasurable_map_prodMk hN),
    ← lintegral_indicator₀ (hN.nullMeasurableSet_preimage hL)]
  exact lintegral_congr fun ω ↦ map_prodMk_const_apply_prod _ hB hL

/-- The first marginal of the Campbell measure is the intensity, when the intensity is
σ-finite. -/
theorem map_fst_campbellMeasure (hN : AEMeasurable N P) [SigmaFinite (intensity P N)] :
    (campbellMeasure P N).map Prod.fst = intensity P N := by
  ext A hA
  rw [map_apply measurable_fst hA, ← prod_univ, campbellMeasure_apply_prod hN hA .univ,
    preimage_univ, restrict_univ, intensity_apply hN hA]

/-- **The Campbell measure of rectangles and its marginal**: for σ-finite intensity,
`C(B × L) = 𝔼[N(B) 1{N ∈ L}]`, and the first marginal of `C` is the intensity. -/
theorem campbellMeasure_prod (hN : AEMeasurable N P) [SigmaFinite (intensity P N)] {B : Set X}
    (hB : MeasurableSet B) {L : Set (Measure X)} (hL : MeasurableSet L) :
    campbellMeasure P N (B ×ˢ L) = ∫⁻ ω in N ⁻¹' L, N ω B ∂P ∧
      (campbellMeasure P N).map Prod.fst = intensity P N :=
  ⟨campbellMeasure_apply_prod hN hB hL, map_fst_campbellMeasure hN⟩

/-- If almost every `N ω` lies in a measurable set `S` of measures, then so does the second
coordinate of almost every point of the Campbell measure. -/
theorem ae_campbellMeasure_snd_mem (hN : AEMeasurable N P) [SigmaFinite (intensity P N)]
    {S : Set (Measure X)} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, N ω ∈ S) :
    ∀ᵐ p ∂campbellMeasure P N, p.2 ∈ S := by
  have hset : {p : X × Measure X | p.2 ∉ S} = univ ×ˢ Sᶜ := by ext; simp
  rw [ae_iff, hset, campbellMeasure_apply_prod hN .univ hS.compl]
  exact setLIntegral_measure_zero _ _ (ae_iff.1 h)

/-! ### Palm kernels -/

/-- `κ` is a **Palm kernel** of `N`: a Markov kernel with
`campbellMeasure P N = intensity P N ⊗ₘ κ`, a disintegration of the Campbell measure against
the intensity. -/
@[expose] def IsPalmKernel (P : Measure Ω) (N : Ω → Measure X) (κ : Kernel X (Measure X)) :
    Prop :=
  IsMarkovKernel κ ∧ campbellMeasure P N = intensity P N ⊗ₘ κ

/-- `κ` is a **reduced Palm kernel** of `N`: a Markov kernel satisfying the Campbell–Little–Mecke
formula with the point `x` removed from `N`,
`𝔼 ∫ g(x, N - δ_x) N(dx) = ∫∫ g(x, μ) κ(x, dμ) intensity(dx)` for measurable `g ≥ 0`. -/
@[expose] def IsReducedPalmKernel (P : Measure Ω) (N : Ω → Measure X)
    (κ : Kernel X (Measure X)) : Prop :=
  IsMarkovKernel κ ∧
    ∀ g : X → Measure X → ℝ≥0∞, Measurable (uncurry g) →
      ∫⁻ ω, ∫⁻ x, g x (N ω - dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g x μ ∂κ x ∂intensity P N

theorem isPalmKernel_iff {κ : Kernel X (Measure X)} :
    IsPalmKernel P N κ ↔ IsMarkovKernel κ ∧ campbellMeasure P N = intensity P N ⊗ₘ κ :=
  Iff.rfl

theorem isReducedPalmKernel_iff {κ : Kernel X (Measure X)} :
    IsReducedPalmKernel P N κ ↔ IsMarkovKernel κ ∧
      ∀ g : X → Measure X → ℝ≥0∞, Measurable (uncurry g) →
        ∫⁻ ω, ∫⁻ x, g x (N ω - dirac x) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g x μ ∂κ x ∂intensity P N :=
  Iff.rfl

/-- Being a Palm kernel depends on `N` only up to almost everywhere equality. -/
theorem isPalmKernel_congr (h : N =ᵐ[P] N') {κ : Kernel X (Measure X)} :
    IsPalmKernel P N κ ↔ IsPalmKernel P N' κ := by
  rw [isPalmKernel_iff, isPalmKernel_iff, campbellMeasure_congr h, intensity_congr h]

/-- Being a reduced Palm kernel depends on `N` only up to almost everywhere equality. -/
theorem isReducedPalmKernel_congr (h : N =ᵐ[P] N') {κ : Kernel X (Measure X)} :
    IsReducedPalmKernel P N κ ↔ IsReducedPalmKernel P N' κ := by
  have hL (g : X → Measure X → ℝ≥0∞) : ∫⁻ ω, ∫⁻ x, g x (N ω - dirac x) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ x, g x (N' ω - dirac x) ∂N' ω ∂P :=
    lintegral_congr_ae (h.mono fun ω hω ↦ by simp only [hω])
  simp only [isReducedPalmKernel_iff, hL, intensity_congr h]

/-- **The Campbell–Little–Mecke formula**: for a Palm kernel `κ` of a measurable `N` with
σ-finite intensity, `𝔼 ∫ g(x, N) N(dx) = ∫∫ g(x, μ) κ(x, dμ) intensity(dx)` for measurable
`g ≥ 0`. -/
theorem IsPalmKernel.lintegral {κ : Kernel X (Measure X)} [SigmaFinite (intensity P N)]
    (hκ : IsPalmKernel P N κ) (hN : AEMeasurable N P) {g : X → Measure X → ℝ≥0∞}
    (hg : Measurable (uncurry g)) :
    ∫⁻ ω, ∫⁻ x, g x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ μ, g x μ ∂κ x ∂intensity P N := by
  obtain ⟨_, h⟩ := hκ
  have h' := lintegral_campbellMeasure hN hg
  rw [h, lintegral_compProd hg] at h'
  exact h'.symm

/-- **Existence of Palm kernels**: an almost everywhere measurable random measure on a standard
Borel space with σ-finite intensity has a Palm kernel. -/
theorem exists_isPalmKernel [StandardBorelSpace X] (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] : ∃ κ : Kernel X (Measure X), IsPalmKernel P N κ := by
  obtain ⟨C, hcm, hd, hc, -, hfin⟩ := exists_partition_ae_ne_top hN
  obtain ⟨Y, _, _, _, enc, D, _, henc, hD⟩ :=
    TauCeti.MeasureTheory.exists_standardBorelSpace_code hcm hd hc
  have hDm : Measurable fun y ↦ D y := D.measurable
  let ρ := (campbellMeasure P N).map (Prod.map id enc)
  have hρ : ρ.fst = intensity P N := by
    rw [fst, map_map measurable_fst (measurable_id.prodMap henc)]
    exact map_fst_campbellMeasure hN
  have : SigmaFinite ρ.fst := by rw [hρ]; infer_instance
  refine ⟨ρ.sigmaFiniteCondKernel.map fun y ↦ D y, Kernel.IsMarkovKernel.map _ hDm, ?_⟩
  rw [compProd_map hDm, ← hρ, compProd_fst_sigmaFiniteCondKernel,
    map_map (measurable_id.prodMap hDm) (measurable_id.prodMap henc)]
  have hae : (Prod.map id (fun y ↦ D y) ∘ Prod.map id enc) =ᵐ[campbellMeasure P N] id :=
    (ae_campbellMeasure_snd_mem hN (measurableSet_forall_ne_top hcm) hfin).mono
      fun p hp ↦ Prod.ext rfl (hD _ hp)
  rw [map_congr hae, map_id]

/-- **Existence of reduced Palm kernels**: an almost everywhere measurable random measure on a
standard Borel space with σ-finite intensity has a reduced Palm kernel, the image of a Palm
kernel under `μ ↦ μ - δ_x`. -/
theorem exists_isReducedPalmKernel [StandardBorelSpace X] (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] : ∃ κ : Kernel X (Measure X), IsReducedPalmKernel P N κ := by
  obtain ⟨κ, hκ⟩ := exists_isPalmKernel hN
  have := hκ.1
  obtain ⟨C, hcm, hd, hc, -, hfin⟩ := exists_partition_ae_ne_top hN
  obtain ⟨Y, _, _, _, enc, D, _, henc, hD⟩ :=
    TauCeti.MeasureTheory.exists_standardBorelSpace_code hcm hd hc
  let φ : X × Measure X → Measure X := fun p ↦ D (enc p.2) - dirac p.1
  have hφ : Measurable φ := by
    simpa [φ] using Kernel.measurable_sub_dirac (Kernel.prodMkLeft X (D.comap enc henc))
      measurable_fst
  let κr := (Kernel.deterministic id measurable_id ×ₖ κ).map φ
  refine ⟨κr, Kernel.IsMarkovKernel.map _ hφ, fun g hg ↦ ?_⟩
  have hgx (x : X) : Measurable (g x) := hg.comp measurable_prodMk_left
  have hin (x : X) : ∫⁻ μ, g x μ ∂κr x = ∫⁻ μ, g x (φ (x, μ)) ∂κ x := by
    rw [Kernel.lintegral_map _ hφ _ (hgx x), Kernel.prod_apply, Kernel.deterministic_apply,
      id, dirac_prod]
    exact lintegral_map ((hgx x).comp hφ) measurable_prodMk_left
  simp_rw [hin]
  rw [← hκ.lintegral hN (g := fun x μ ↦ g x (φ (x, μ))) (hg.comp (measurable_fst.prodMk hφ))]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  simp only [φ, hD _ hω]

/-- **Uniqueness of Palm kernels**: two Palm kernels of an almost everywhere measurable random
measure on a standard Borel space with σ-finite intensity agree for intensity-almost every
`x`. -/
theorem IsPalmKernel.ae_eq [StandardBorelSpace X] (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] {κ κ' : Kernel X (Measure X)} (hκ : IsPalmKernel P N κ)
    (hκ' : IsPalmKernel P N κ') : κ =ᵐ[intensity P N] κ' := by
  obtain ⟨C, hcm, hd, hc, -, hfin⟩ := exists_partition_ae_ne_top hN
  obtain ⟨_, h⟩ := hκ
  obtain ⟨_, h'⟩ := hκ'
  have hS := measurableSet_forall_ne_top hcm
  have hae := ae_campbellMeasure_snd_mem hN hS hfin
  refine ae_eq_of_compProd_eq_of_ae_ne_top hcm hd hc (h.symm.trans h') ?_ ?_
  · rw [h] at hae
    exact (ae_compProd_iff (measurable_snd hS)).1 hae
  · rw [h'] at hae
    exact (ae_compProd_iff (measurable_snd hS)).1 hae

/-- A reduced Palm kernel is carried, for intensity-almost every `x`, by the measures that are
finite on each piece of a countable family on which almost every `N ω` is finite. -/
private lemma IsReducedPalmKernel.ae_ae_ne_top {κ : Kernel X (Measure X)}
    (hκ : IsReducedPalmKernel P N κ) {C : ℕ → Set X} (hC : ∀ n, MeasurableSet (C n))
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (C n) ≠ ∞) :
    ∀ᵐ x ∂intensity P N, ∀ᵐ ν ∂κ x, ∀ n, ν (C n) ≠ ∞ := by
  obtain ⟨_, h⟩ := hκ
  have hS := measurableSet_forall_ne_top hC
  have h₀ := h (fun _ μ ↦ {μ : Measure X | ∀ n, μ (C n) ≠ ∞}ᶜ.indicator 1 μ)
    ((measurable_one.indicator hS.compl).comp measurable_snd)
  have hL : ∫⁻ ω, ∫⁻ x, {μ : Measure X | ∀ n, μ (C n) ≠ ∞}ᶜ.indicator 1 (N ω - dirac x)
      ∂N ω ∂P = 0 := by
    refine (lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)).trans lintegral_zero
    refine (lintegral_congr fun x ↦ indicator_of_notMem ?_ _).trans lintegral_zero
    exact not_not.2 fun n ↦ ((sub_le (μ := N ω) (ν := dirac x)) (C n)).trans_lt
      (hω n).lt_top |>.ne
  simp_rw [hL, lintegral_indicator_one hS.compl] at h₀
  filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hS.compl)).1 h₀.symm] with x hx
  exact measure_eq_zero_iff_ae_notMem.1 hx |>.mono fun ν hν ↦ not_not.1 hν

/-- **Uniqueness of reduced Palm kernels**: two reduced Palm kernels of an almost everywhere
measurable random measure on a standard Borel space with σ-finite intensity agree for
intensity-almost every `x`. -/
theorem IsReducedPalmKernel.ae_eq [StandardBorelSpace X] (hN : AEMeasurable N P)
    [SigmaFinite (intensity P N)] {κ κ' : Kernel X (Measure X)} (hκ : IsReducedPalmKernel P N κ)
    (hκ' : IsReducedPalmKernel P N κ') : κ =ᵐ[intensity P N] κ' := by
  obtain ⟨C, hcm, hd, hc, -, hfin⟩ := exists_partition_ae_ne_top hN
  have := hκ.1
  have := hκ'.1
  have hprod : intensity P N ⊗ₘ κ = intensity P N ⊗ₘ κ' := by
    ext s hs
    have hg : Measurable (uncurry fun x μ ↦ s.indicator (1 : X × Measure X → ℝ≥0∞) (x, μ)) :=
      measurable_one.indicator hs
    have hs1 : Measurable (s.indicator (1 : X × Measure X → ℝ≥0∞)) := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_compProd hs1,
      lintegral_compProd hs1]
    exact (hκ.2 _ hg).symm.trans (hκ'.2 _ hg)
  exact ae_eq_of_compProd_eq_of_ae_ne_top hcm hd hc hprod (hκ.ae_ae_ne_top hcm hfin)
    (hκ'.ae_ae_ne_top hcm hfin)

end MeasureTheory.Measure
