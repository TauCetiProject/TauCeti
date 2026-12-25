/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.Palm
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.PointProcess.Poisson.Sampling.Mecke

/-!
# The Mecke equation for Poisson random measures

For a Poisson random measure `N` with σ-finite intensity `Λ`, the Mecke equation is
`𝔼 ∫ f(x, N) N(dx) = ∫ 𝔼 f(x, N + δ_x) Λ(dx)` for measurable `f ≥ 0`: integrating over the points
of `N` is the same as adding a point with intensity `Λ`. The location space is an arbitrary
measurable space, and `Λ` may have atoms.

The equation can fail for an s-finite `Λ`. On a part of `X` where `Λ` takes only the values `0` and
`∞`, being a Poisson random measure only determines each value `N(A)` almost surely, so `N` may
have extra mass at a point which depends on the rest of `N`, and `f` can detect that point.

The proof first treats functions `f(x, μ) = 1_B(x) g(μ)` with `Λ(B) < ∞`, where no σ-finiteness is
needed. There `N` is the sum of its independent restrictions to `B` and to the complement of `B`,
the first of which is a Poisson number of independent points, so that the Mecke identity for
Poisson sampling applies. For σ-finite `Λ` this identifies the Campbell measure of `N`, the
measure `C(B × L) = 𝔼[N(B) 1{N ∈ L}]` on `X × Measure X`, as the image of `Λ ⊗ P` under
`(x, ω) ↦ (x, N ω + δ_x)`.

The second moment of Poisson integrals needs no σ-finiteness: for `f = 1_B` with `Λ(B) < ∞` it is
the Mecke equation on `B`, and for `Λ(B) = ∞` the count `N(B)` is almost surely infinite.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_measure_mul`:
  `𝔼[N(B) g(N)] = ∫_B 𝔼 g(N + δ_x) Λ(dx)` for a measurable set `B` of finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.campbellMeasure_eq_map`: the Campbell measure of a
  Poisson random measure with σ-finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke`: the Mecke equation.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral`: the second
  moment `𝔼[∫ f dN ∫ g dN] = ∫ f dΛ ∫ g dΛ + ∫ f g dΛ`, for every intensity `Λ`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero`: almost surely no two
  distinct atoms of `N` form a pair in a given `Λ ⊗ Λ`-null set.

Applied to `f(x, μ) = μ({y ≠ x | (x, y) ∈ B})`, the Mecke equation bounds the mean of
`∫ f(x, N) N(dx)`, which counts the ordered pairs of distinct atoms in a set `B` of pairs, by
`(Λ ⊗ Λ)(B)`: adding `δ_x` to `N` gives no mass to the points `y ≠ x`. So when `B` is
`Λ ⊗ Λ`-null, almost surely no two distinct atoms form a pair in `B`. This is how general position
of Poisson processes is proved: the exceptional configurations are null sets of pairs.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27, and, for the second factorial moment measure `Λ ⊗ Λ`, Corollary 4.10, p. 34.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- The Mecke equation for the total mass, for an intensity given as a multiple of a probability
measure: the case of a Poisson number of independent points. -/
private theorem IsPoissonRandomMeasure.lintegral_measure_univ_mul_of_smul {r : ℝ≥0}
    {Q : Measure X} [IsProbabilityMeasure Q] (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • Q))
    {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, N ω univ * g (N ω) ∂P =
      ∫⁻ x, ∫⁻ ω, g (N ω + Measure.dirac x) ∂P ∂((r : ℝ≥0∞) • Q) := by
  -- Both sides depend only on the law of `N`, so pass to the sampling model.
  let S : ℕ × (ℕ → X) → Measure X := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  let R : Measure (ℕ × (ℕ → X)) := (poissonMeasure r).prod (Measure.infinitePi fun _ ↦ Q)
  have hS : Measurable S := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hlaw : P.map N = R.map S := by
    have := (h.identDistrib (isPoissonRandomMeasure_finitePoissonLaw r Q)).map_eq
    rwa [Measure.map_id, finitePoissonLaw_eq_map_prod_infinitePi] at this
  have htransfer {G : Measure X → ℝ≥0∞} (hG : Measurable G) :
      ∫⁻ ω, G (N ω) ∂P = ∫⁻ p, G (S p) ∂R := by
    rw [← lintegral_map hG h.measurable, hlaw, lintegral_map hG hS]
  have hfst : HasLaw (Prod.fst : ℕ × (ℕ → X) → ℕ) (poissonMeasure r) R :=
    ⟨by fun_prop, by simp [R]⟩
  have hsnd (i : ℕ) : HasLaw (fun p : ℕ × (ℕ → X) ↦ p.2 i) Q R :=
    ⟨by fun_prop, by
      rw [← Function.comp_def (fun x : ℕ → X ↦ x i), ← Measure.map_map (by fun_prop) (by fun_prop)]
      simp [R, Measure.infinitePi_map_eval]⟩
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (p : ℕ × (ℕ → X)) ↦ p.2 i) R := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [(hsnd _).map_eq]
    simp [R]
  have hmecke := IndepFun.mecke_poissonMeasure_sample (P := R) (N := Prod.fst)
    (Z := fun i p ↦ p.2 i) (indepFun_prod measurable_id measurable_id) hind hsnd hfst
    (g := fun p ↦ g p.2) (by fun_prop)
  have hsum (p : ℕ × (ℕ → X)) : ∑ i : Fin p.1, Measure.dirac (p.2 i) = S p :=
    Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (p.2 i)) p.1
  simp only [hsum, lintegral_const] at hmecke
  rw [htransfer (G := fun μ ↦ μ univ * g μ) ((Measure.measurable_coe .univ).mul hg),
    lintegral_smul_measure, smul_eq_mul]
  simp only [mul_comm (S _ univ), hmecke, add_comm (Measure.dirac _)]
  congr 1
  exact lintegral_congr fun x ↦
    (htransfer (G := fun μ ↦ g (μ + Measure.dirac x)) (hg.comp (by fun_prop))).symm

/-- The Mecke equation for the total mass, for a finite intensity. -/
private theorem IsPoissonRandomMeasure.lintegral_measure_univ_mul [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) {g : Measure X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, N ω univ * g (N ω) ∂P = ∫⁻ x, ∫⁻ ω, g (N ω + Measure.dirac x) ∂P ∂Λ := by
  rcases eq_or_ne Λ 0 with rfl | h0
  · rw [lintegral_zero_measure]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h.ae_eq_zero_measure] with ω hω
    rw [hω, zero_apply, zero_mul]
  have h0' : Λ univ ≠ 0 := Measure.measure_univ_ne_zero.2 h0
  have : IsProbabilityMeasure ((Λ univ)⁻¹ • Λ) :=
    ⟨by simp [ENNReal.inv_mul_cancel h0' (measure_ne_top Λ univ)]⟩
  have hΛ : ((Λ univ).toNNReal : ℝ≥0∞) • (Λ univ)⁻¹ • Λ = Λ := by
    rw [smul_smul, ENNReal.coe_toNNReal (measure_ne_top Λ univ),
      ENNReal.mul_inv_cancel h0' (measure_ne_top Λ univ), one_smul]
  have h' := h
  rw [← hΛ] at h'
  rw [h'.lintegral_measure_univ_mul_of_smul hg, hΛ]

/-- The restrictions of a Poisson random measure to a set and to its complement are integrated
independently. -/
private theorem IsPoissonRandomMeasure.lintegral_restrict_restrict_compl
    (h : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B)
    {G : Measure X × Measure X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ((N ω).restrict B, (N ω).restrict Bᶜ) ∂P =
      ∫⁻ ω', ∫⁻ ω, G ((N ω).restrict B, (N ω').restrict Bᶜ) ∂P ∂P := by
  have := h.isProbabilityMeasure
  have hN₁ := (h.restrict hB).measurable
  have hN₂ := (h.restrict hB.compl).measurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable).1
    (h.indepFun_restrict hB hB.compl disjoint_compl_right)
  rw [← lintegral_map hG (hN₁.prodMk hN₂), hmap, Measure.map_prod_map _ _ hN₁ hN₂,
    lintegral_map hG (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  rfl

/-- **The Mecke equation on a set of finite intensity**: for a Poisson random measure `N` with
intensity `Λ`, a measurable set `B` with `Λ B < ∞` and a measurable `g ≥ 0`,
`𝔼[N(B) g(N)] = ∫_B 𝔼 g(N + δ_x) Λ(dx)`. -/
theorem IsPoissonRandomMeasure.lintegral_measure_mul (h : IsPoissonRandomMeasure P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞) {g : Measure X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, N ω B * g (N ω) ∂P = ∫⁻ x in B, ∫⁻ ω, g (N ω + Measure.dirac x) ∂P ∂Λ := by
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure (Λ.restrict B) := ⟨by simpa using hΛB.lt_top⟩
  have hN₁ := h.restrict hB
  have hN₂ := (h.restrict hB.compl).measurable
  -- `N` is the sum of its independent restrictions to `B` and to `Bᶜ`.
  have hsum (ω : Ω) : (N ω).restrict B + (N ω).restrict Bᶜ = N ω :=
    Measure.restrict_add_restrict_compl hB
  calc
    ∫⁻ ω, N ω B * g (N ω) ∂P
        = ∫⁻ ω, (N ω).restrict B univ * g ((N ω).restrict B + (N ω).restrict Bᶜ) ∂P := by
          simp only [hsum, Measure.restrict_apply_univ]
    _ = ∫⁻ ω', ∫⁻ ω, (N ω).restrict B univ *
          g ((N ω).restrict B + (N ω').restrict Bᶜ) ∂P ∂P :=
          h.lintegral_restrict_restrict_compl hB (G := fun p ↦ p.1 univ * g (p.1 + p.2))
            (((Measure.measurable_coe .univ).comp measurable_fst).mul (hg.comp (by fun_prop)))
    _ = ∫⁻ ω', ∫⁻ x in B, ∫⁻ ω, g ((N ω).restrict B + Measure.dirac x +
          (N ω').restrict Bᶜ) ∂P ∂Λ ∂P :=
          lintegral_congr fun ω' ↦ hN₁.lintegral_measure_univ_mul
            (g := fun μ ↦ g (μ + (N ω').restrict Bᶜ)) (hg.comp (by fun_prop))
    _ = ∫⁻ x in B, ∫⁻ ω', ∫⁻ ω, g ((N ω).restrict B + Measure.dirac x +
          (N ω').restrict Bᶜ) ∂P ∂P ∂Λ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          refine Measurable.lintegral_prod_right' (f := fun p : (Ω × X) × Ω ↦
            g ((N p.2).restrict B + Measure.dirac p.1.2 + (N p.1.1).restrict Bᶜ)) (hg.comp ?_)
          exact ((hN₁.measurable.comp measurable_snd).add
            (Measure.measurable_dirac.comp (by fun_prop))).add (hN₂.comp (by fun_prop))
    _ = ∫⁻ x in B, ∫⁻ ω, g (N ω + Measure.dirac x) ∂P ∂Λ := by
          refine lintegral_congr fun x ↦ ?_
          rw [← h.lintegral_restrict_restrict_compl hB
            (G := fun p ↦ g (p.1 + Measure.dirac x + p.2)) (hg.comp (by fun_prop))]
          refine lintegral_congr fun ω ↦ ?_
          rw [add_right_comm, hsum]

/-- The image of `Λ ⊗ P` under `(x, ω) ↦ (x, N ω + δ_x)` agrees with the Campbell measure of `N`
on rectangles whose first side has finite intensity. -/
private theorem IsPoissonRandomMeasure.campbellMeasure_apply_prod [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞)
    {L : Set (Measure X)} (hL : MeasurableSet L) :
    Measure.campbellMeasure P N (B ×ˢ L) =
      ((Λ.prod P).map fun p ↦ (p.1, N p.2 + Measure.dirac p.1)) (B ×ˢ L) := by
  have := h.isProbabilityMeasure
  have hN := h.measurable
  have : SigmaFinite (Measure.intensity P N) := by rwa [h.intensity_eq]
  have hm : Measurable fun p : X × Ω ↦ (p.1, N p.2 + Measure.dirac p.1) := by fun_prop
  rw [Measure.campbellMeasure_apply_prod hN.aemeasurable hB hL,
    Measure.map_apply hm (hB.prod hL), Measure.prod_apply (hm (hB.prod hL))]
  calc
    ∫⁻ ω in N ⁻¹' L, N ω B ∂P = ∫⁻ ω, N ω B * L.indicator 1 (N ω) ∂P := by
      rw [← lintegral_indicator (hN hL)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : N ω ∈ L <;> simp [hω]
    _ = ∫⁻ x, B.indicator (fun x ↦ ∫⁻ ω, L.indicator 1 (N ω + Measure.dirac x) ∂P) x ∂Λ := by
      rw [h.lintegral_measure_mul hB hΛB (measurable_one.indicator hL), lintegral_indicator hB]
    _ = _ := by
      refine lintegral_congr fun x ↦ ?_
      have hpre : Prod.mk x ⁻¹' ((fun p : X × Ω ↦ (p.1, N p.2 + Measure.dirac p.1)) ⁻¹' B ×ˢ L) =
          {ω | x ∈ B ∧ N ω + Measure.dirac x ∈ L} := rfl
      rw [hpre]
      by_cases hx : x ∈ B
      · have hadd : Measurable fun ω ↦ N ω + Measure.dirac x := by fun_prop
        simp only [indicator_of_mem hx, hx, true_and]
        exact lintegral_indicator_one (hadd hL)
      · simp [hx]

/-- **The Campbell measure of a Poisson random measure** `N` with σ-finite intensity `Λ` is the
image of `Λ ⊗ P` under `(x, ω) ↦ (x, N ω + δ_x)`. -/
theorem IsPoissonRandomMeasure.campbellMeasure_eq_map [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    Measure.campbellMeasure P N =
      (Λ.prod P).map fun p ↦ (p.1, N p.2 + Measure.dirac p.1) := by
  have := h.isProbabilityMeasure
  have hN := h.measurable
  have : SigmaFinite (Measure.intensity P N) := by rwa [h.intensity_eq]
  -- Both measures are finite on the sets `S n ×ˢ univ`, so rectangles determine them there.
  refine (Measure.ext_iff_of_iUnion_eq_univ
    (s := fun n ↦ spanningSets Λ n ×ˢ (univ : Set (Measure X))) ?_).2 fun n ↦ ?_
  · rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]
  have hSm := measurableSet_spanningSets Λ n
  have hS := (measure_spanningSets_lt_top Λ n).ne
  have : IsFiniteMeasure
      ((Measure.campbellMeasure P N).restrict (spanningSets Λ n ×ˢ univ)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.campbellMeasure_apply_prod hN.aemeasurable hSm .univ,
      preimage_univ, setLIntegral_univ, h.lintegral_apply hSm]
    exact hS.lt_top⟩
  refine Measure.ext_prod fun {B L} hB hL ↦ ?_
  rw [Measure.restrict_apply (hB.prod hL), Measure.restrict_apply (hB.prod hL), prod_inter_prod,
    inter_univ, h.campbellMeasure_apply_prod (hB.inter hSm)
      (measure_ne_top_of_subset inter_subset_right hS) hL]

/-- **The Mecke equation**: for a Poisson random measure `N` with σ-finite intensity `Λ` and a
measurable `f ≥ 0`, `𝔼 ∫ f(x, N) N(dx) = ∫ 𝔼 f(x, N + δ_x) Λ(dx)`. -/
theorem IsPoissonRandomMeasure.lintegral_mecke [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ)
    {f : X → Measure X → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ := by
  have := h.isProbabilityMeasure
  have hN := h.measurable
  have : SigmaFinite (Measure.intensity P N) := by rwa [h.intensity_eq]
  have hm : Measurable fun p : X × Ω ↦ (p.1, N p.2 + Measure.dirac p.1) := by fun_prop
  have hC := Measure.lintegral_campbellMeasure (P := P) hN.aemeasurable hf
  rw [h.campbellMeasure_eq_map, lintegral_map hf hm] at hC
  exact hC.symm.trans (lintegral_prod _ (hf.comp hm).aemeasurable)

/-- The second moment formula for the indicator of a measurable set `B` and a measurable `g`. For
`Λ B < ∞` this is the Mecke equation on `B`; for `Λ B = ∞` the count `N(B)` is almost surely
infinite. -/
private theorem IsPoissonRandomMeasure.lintegral_measure_mul_lintegral
    (h : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, N ω B * ∫⁻ x, g x ∂N ω ∂P = Λ B * (∫⁻ x, g x ∂Λ) + ∫⁻ x in B, g x ∂Λ := by
  have := h.isProbabilityMeasure
  have hG : Measurable fun μ : Measure X ↦ ∫⁻ x, g x ∂μ := Measure.measurable_lintegral hg
  have hmean := h.lintegral_lintegral hg.aemeasurable
  by_cases hΛB : Λ B = ∞
  · have hae : (fun ω ↦ N ω B * ∫⁻ x, g x ∂N ω) =ᵐ[P] fun ω ↦ ∞ * ∫⁻ x, g x ∂N ω :=
      (h.ae_eq_top hB hΛB).mono fun ω hω ↦ by simp only [hω]
    rw [lintegral_congr_ae hae, lintegral_const_mul ∞ (f := fun ω ↦ ∫⁻ x, g x ∂N ω)
      (hG.comp h.measurable), hmean, hΛB]
    rcases eq_or_ne (∫⁻ x, g x ∂Λ) 0 with h0 | h0
    · have h0' : ∫⁻ x in B, g x ∂Λ = 0 := nonpos_iff_eq_zero.1 (h0 ▸ setLIntegral_le_lintegral B g)
      rw [h0, h0', add_zero]
    · rw [ENNReal.top_mul h0, top_add]
  · rw [h.lintegral_measure_mul hB hΛB hG]
    simp_rw [lintegral_add_measure, lintegral_dirac' _ hg]
    simp_rw [lintegral_add_right _ measurable_const, hmean, lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_left measurable_const, setLIntegral_const, mul_comm]

/-- **Second moment of Poisson integrals**: for a Poisson random measure `N` with intensity `Λ`
and `f, g ≥ 0`, `𝔼[∫ f dN ∫ g dN] = ∫ f dΛ ∫ g dΛ + ∫ f g dΛ`, an identity in `ℝ≥0∞` with no
integrability or σ-finiteness assumption. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral
    (h : IsPoissonRandomMeasure P N Λ) {f g : X → ℝ≥0∞} (hf : AEMeasurable f Λ)
    (hg : AEMeasurable g Λ) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) * ∫⁻ x, g x ∂N ω ∂P =
      (∫⁻ x, f x ∂Λ) * (∫⁻ x, g x ∂Λ) + ∫⁻ x, f x * g x ∂Λ := by
  -- Almost surely `f` and `g` agree `N ω`-almost everywhere with measurable functions.
  wlog hm : Measurable f ∧ Measurable g generalizing f g
  · have hae {u v : X → ℝ≥0∞} (huv : u =ᵐ[Λ] v) :
        (fun ω ↦ ∫⁻ x, u x ∂N ω) =ᵐ[P] fun ω ↦ ∫⁻ x, v x ∂N ω := by
      rw [← h.intensity_eq, Measure.intensity_def] at huv
      exact (Measure.ae_ae_of_ae_bind h.measurable.aemeasurable huv).mono
        fun _ hω ↦ lintegral_congr_ae hω
    refine (lintegral_congr_ae ((hae hf.ae_eq_mk).mul (hae hg.ae_eq_mk))).trans
      ((this hf.measurable_mk.aemeasurable hg.measurable_mk.aemeasurable
        ⟨hf.measurable_mk, hg.measurable_mk⟩).trans ?_)
    rw [lintegral_congr_ae hf.ae_eq_mk, lintegral_congr_ae hg.ae_eq_mk]
    exact congrArg _ (lintegral_congr_ae (hf.ae_eq_mk.mul hg.ae_eq_mk)).symm
  obtain ⟨hf, hg⟩ := hm
  have hmeas {u : X → ℝ≥0∞} (hu : Measurable u) :
      Measurable fun ω ↦ (∫⁻ x, u x ∂N ω) * ∫⁻ x, g x ∂N ω :=
    ((Measure.measurable_lintegral hu).comp h.measurable).mul
      ((Measure.measurable_lintegral hg).comp h.measurable)
  have hmul {u : X → ℝ≥0∞} (hu : Measurable u) : Measurable fun x ↦ u x * g x := hu.mul hg
  refine Measurable.ennreal_induction (motive := fun u ↦
    ∫⁻ ω, (∫⁻ x, u x ∂N ω) * ∫⁻ x, g x ∂N ω ∂P =
      (∫⁻ x, u x ∂Λ) * (∫⁻ x, g x ∂Λ) + ∫⁻ x, u x * g x ∂Λ)
    (fun c B hB ↦ ?_) (fun u v _ hu _ ihu ihv ↦ ?_) (fun u hu hmono ih ↦ ?_) hf
  · have hB' : Measurable fun ω ↦ N ω B * ∫⁻ x, g x ∂N ω := by
      simpa [lintegral_indicator_one hB] using hmeas (measurable_one.indicator hB)
    simp_rw [← indicator_mul_left, lintegral_indicator_const hB, lintegral_indicator hB,
      lintegral_const_mul c hg, mul_assoc]
    rw [lintegral_const_mul c hB', h.lintegral_measure_mul_lintegral hB hg, mul_add]
  · simp_rw [Pi.add_apply, lintegral_add_left hu, add_mul]
    rw [lintegral_add_left (hmeas hu), lintegral_add_left (hmul hu), ihu, ihv]
    ring
  · have hmono' (ν : Measure X) : Monotone fun n ↦ ∫⁻ x, u n x ∂ν :=
      fun _ _ hmn ↦ lintegral_mono (hmono hmn)
    simp_rw [lintegral_iSup hu hmono, ENNReal.iSup_mul]
    rw [lintegral_iSup (fun n ↦ hmeas (hu n))
        fun _ _ hmn ω ↦ mul_le_mul_left (hmono' (N ω) hmn) _,
      lintegral_iSup (fun n ↦ hmul (hu n)) fun _ _ hmn x ↦ mul_le_mul_left (hmono hmn x) _]
    have h₁ : Monotone fun n ↦ (∫⁻ x, u n x ∂Λ) * ∫⁻ x, g x ∂Λ :=
      fun _ _ hmn ↦ mul_le_mul_left (hmono' Λ hmn) _
    have h₂ : Monotone fun n ↦ ∫⁻ x, u n x * g x ∂Λ :=
      fun _ _ hmn ↦ lintegral_mono fun x ↦ mul_le_mul_left (hmono hmn x) _
    exact (iSup_congr ih).trans (ENNReal.iSup_add_iSup_of_monotone h₁ h₂).symm

/-- The mass that `μ` restricted to `S` gives to the partners `y` of `x` in `T`, scaled by
`(1 + μ S)⁻¹` so that it is the evaluation of a finite kernel. -/
private def pairMass (S : Set X) (T : Set (X × X)) (x : X) (μ : Measure X) : ℝ≥0∞ :=
  (1 + μ S)⁻¹ * μ.restrict S (Prod.mk x ⁻¹' T)

/-- `pairMass S T` is jointly measurable: it is the evaluation on the sections of `T` of a finite
kernel. -/
private theorem measurable_pairMass {S : Set X} (hS : MeasurableSet S) {T : Set (X × X)}
    (hT : MeasurableSet T) : Measurable (uncurry (pairMass S T)) := by
  let κ : Kernel (Measure X) X := (Kernel.mk _ (Measure.measurable_restrict hS)).normalize
  have h := Kernel.measurable_kernel_prodMk_left (κ := Kernel.prodMkLeft X κ)
    (t := {p : (X × Measure X) × X | (p.1.1, p.2) ∈ T})
    ((measurable_fst.fst.prodMk measurable_snd) hT)
  convert h using 1
  ext ⟨x, μ⟩
  simp [pairMass, κ, Kernel.normalize_apply, preimage]

/-- By the Mecke equation, for a set `T` of pairs off the diagonal, the mean of
`∫ pairMass S T x N N(dx)` is at most `(Λ ⊗ Λ)(T)`: adding the point `x` to `N` adds no partner
of `x`. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral_pairMass_le [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {S : Set X} (hS : MeasurableSet S) {T : Set (X × X)}
    (hT : MeasurableSet T) (hdiag : ∀ x, (x, x) ∉ T) :
    ∫⁻ ω, ∫⁻ x, pairMass S T x (N ω) ∂N ω ∂P ≤ Λ.prod Λ T := by
  rw [h.lintegral_mecke (measurable_pairMass hS hT), Measure.prod_apply hT]
  refine lintegral_mono fun x ↦ ?_
  rw [← h.lintegral_apply (measurable_prodMk_left hT)]
  refine lintegral_mono fun ω ↦ ?_
  rw [pairMass]
  refine (mul_le_of_le_one_left' (ENNReal.inv_le_one.2 le_self_add)).trans ?_
  refine (Measure.restrict_le_self _).trans ?_
  simp [Measure.dirac_apply' _ (measurable_prodMk_left hT), hdiag x]

/-- Inside a measurable set `S` of finite intensity, almost surely no two distinct atoms of a
Poisson random measure with σ-finite intensity `Λ` form a pair in a measurable `Λ ⊗ Λ`-null set. -/
private theorem IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero_of_mem [SigmaFinite Λ]
    [MeasurableEq X] (h : IsPoissonRandomMeasure P N Λ) {S : Set X} (hS : MeasurableSet S)
    (hΛS : Λ S ≠ ∞) {T : Set (X × X)} (hT : MeasurableSet T) (hΛT : Λ.prod Λ T = 0) :
    ∀ᵐ ω ∂P, ∀ x ∈ (N ω).positiveSingletons, ∀ y ∈ (N ω).positiveSingletons, x ∈ S → y ∈ S →
      x ≠ y → (x, y) ∉ T := by
  have := h.isProbabilityMeasure
  -- Only the pairs of points of `S` off the diagonal matter.
  set T' : Set (X × X) := (T ∩ S ×ˢ S) \ diagonal X
  have hT' : MeasurableSet T' := (hT.inter (hS.prod hS)).diff measurableSet_diagonal
  have hmean : ∫⁻ ω, ∫⁻ x, pairMass S T' x (N ω) ∂N ω ∂P = 0 :=
    nonpos_iff_eq_zero.mp ((h.lintegral_lintegral_pairMass_le hS hT' fun x hx ↦ hx.2 rfl).trans
      ((measure_mono (sdiff_subset.trans inter_subset_left)).trans hΛT.le))
  have hfin : ∀ᵐ ω ∂P, N ω S ≠ ∞ := by
    refine (MeasureTheory.ae_lt_top ((Measure.measurable_coe hS).comp h.measurable) ?_).mono
      fun _ h ↦ h.ne
    rwa [Function.comp_def, h.lintegral_apply hS]
  -- The integrand vanishes off `S`, so the inner integral only sees `N ω` restricted to `S`, whose
  -- mass is almost surely finite; this makes the inner integral almost everywhere measurable.
  have hmeas : AEMeasurable (fun ω ↦ ∫⁻ x, pairMass S T' x (N ω) ∂N ω) P := by
    refine (Measurable.aemeasurable_lintegral_measure (μ := fun ω ↦ (N ω).restrict S)
      (f := fun ω x ↦ pairMass S T' x (N ω))
      ((measurable_pairMass hS hT').comp (measurable_snd.prodMk (h.measurable.comp measurable_fst)))
      (h.restrict hS).measurable (hfin.mono fun ω hω ↦ by rwa [Measure.restrict_apply_univ])).congr
      (.of_forall fun ω ↦ setLIntegral_eq_of_support_subset fun x hx ↦ ?_)
    by_contra hxS
    have : Prod.mk x ⁻¹' T' = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hxS hy.1.2.1
    exact hx (by simp [pairMass, this])
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 hmean, hfin] with ω hω hωS x hx y hy hxS hyS
    hxy hxyT
  -- The atom `x` contributes `pairMass S T' x (N ω) * N ω {x}` to an integral that vanishes, while
  -- both factors are positive: the first because the atom `y` is a partner of `x`.
  have hle : pairMass S T' x (N ω) * N ω {x} ≤ 0 := by
    rw [← lintegral_singleton (μ := N ω) (fun z ↦ pairMass S T' z (N ω)) x]
    exact (setLIntegral_le_lintegral _ _).trans_eq hω
  have hy' : y ∈ Prod.mk x ⁻¹' T' := ⟨⟨hxyT, hxS, hyS⟩, hxy⟩
  have hpos : pairMass S T' x (N ω) ≠ 0 := by
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 (by simp [hωS])) fun h0 ↦
      (Measure.mem_positiveSingletons_iff _ _).1 hy ?_
    rw [Measure.restrict_apply (measurable_prodMk_left hT')] at h0
    exact measure_mono_null (singleton_subset_iff.2 (mem_inter hy' hyS)) h0
  exact mul_ne_zero hpos ((Measure.mem_positiveSingletons_iff _ _).1 hx)
    (nonpos_iff_eq_zero.mp hle)

/-- **Distinct atoms avoid null sets of pairs.** For a Poisson random measure `N` with σ-finite
intensity `Λ` on a space with measurable diagonal, and a set `B` of pairs with
`(Λ ⊗ Λ)(B) = 0`, almost surely no two distinct atoms `x ≠ y` of `N` form a pair `(x, y) ∈ B`. -/
theorem IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero [SigmaFinite Λ] [MeasurableEq X]
    (h : IsPoissonRandomMeasure P N Λ) {B : Set (X × X)} (hB : Λ.prod Λ B = 0) :
    ∀ᵐ ω ∂P, ∀ x ∈ (N ω).positiveSingletons, ∀ y ∈ (N ω).positiveSingletons, x ≠ y →
      (x, y) ∉ B := by
  obtain ⟨T, hBT, hT, hΛT⟩ := exists_measurable_superset_of_null hB
  have hn (n : ℕ) := h.ae_notMem_of_prod_eq_zero_of_mem (measurableSet_spanningSets Λ n)
    (measure_spanningSets_lt_top Λ n).ne hT hΛT
  filter_upwards [ae_all_iff.2 hn] with ω hω x hx y hy hxy hxyB
  -- Both atoms lie in the spanning set whose index is the larger of theirs.
  have hmono := monotone_spanningSets Λ
  exact hω (max (spanningSetsIndex Λ x) (spanningSetsIndex Λ y)) x hx y hy
    (hmono (le_max_left _ _) (mem_spanningSetsIndex Λ x))
    (hmono (le_max_right _ _) (mem_spanningSetsIndex Λ y)) hxy (hBT hxyB)

end TauCeti.Probability
