/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.PointProcess.ParticleCount
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Consistent densities of finitely many labelled particles

Let `ν` be a law of `n` particles labelled by `ι`, with a symmetric density `ρₙ / n!` with respect
to `μ^⊗n`. Suppose that `ρₙ` is the last member of a family of functions `ρₖ` of `k` points with

`∫ ρₖ₊₁(x₁, …, xₖ, z) dμ(z) = (n - k) ρₖ(x₁, …, xₖ)`.

This is the form of the integration lemmas of Gaudin and Mehta for the determinants and Pfaffians
of a projection kernel. Then `ρₖ` is the `k`-point correlation function of `ν`: the sum over the
injective choices `a` of `k` labels of the laws of `x ∘ a` is `ρₖ μ^⊗k`. Expanding a product over
the particles gives the multiplicative statistics

`𝔼 ∏ᵢ (1 + g(xᵢ)) = ∑ₖ (1 / k!) ∫ g(y₁) ⋯ g(yₖ) ρₖ(y) dμ^⊗k(y)`,

and `g = -1_B` gives the probability that no particle lies in `B`.

## Main definitions

* `TauCeti.IsConsistentDensity ν μ ρ`: the law `ν` has the consistent densities `ρ`.

## Main results

* `TauCeti.IsConsistentDensity.descFactorial_mul_lintegral_comp`: the marginals of `k` labelled
  particles.
* `TauCeti.IsConsistentDensity.sum_map_comp`,
  `TauCeti.IsConsistentDensity.lintegral_sum_embedding_comp`: `ρ k` is the `k`-point correlation
  function.
* `TauCeti.IsConsistentDensity.lintegral_particleCount`: `ρ 1` is the density of particles.
* `TauCeti.IsConsistentDensity.integral_prod_one_add`: multiplicative statistics.
* `TauCeti.IsConsistentDensity.measureReal_particleCount_eq_zero`: gap probabilities.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  §5.1 and §6.1.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.2 and §4.2.
-/

public section

noncomputable section

open MeasureTheory Finset Function
open scoped ENNReal Nat

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- The law `ν` of particles labelled by `ι` has the **consistent densities** `ρ` with respect to
`μ`: with `n = card ι`, the density of `ν` is `ρ n / n!` in every enumeration of the labels, and
integrating the last point out of `ρ (k + 1)` gives `(n - k) ρ k`, where `n - k` is truncated
subtraction. -/
structure IsConsistentDensity (ν : Measure (ι → E)) (μ : Measure E)
    (ρ : ∀ k : ℕ, (Fin k → E) → ℝ≥0∞) : Prop where
  /-- Every density is almost everywhere measurable. -/
  aemeasurable (k : ℕ) : AEMeasurable (ρ k) (Measure.pi fun _ ↦ μ)
  /-- Integrating the last point out of `ρ (k + 1)` gives `(n - k) ρ k`. -/
  lintegral_snoc (k : ℕ) (x : Fin k → E) :
    ∫⁻ z, ρ (k + 1) (Fin.snoc x z) ∂μ = (Fintype.card ι - k : ℕ) * ρ k x
  /-- In every enumeration of the labels, the law has the density `ρ n / n!`. -/
  eq_withDensity (e : Fin (Fintype.card ι) ≃ ι) :
    ν = ((Fintype.card ι)! : ℝ≥0∞)⁻¹ •
      (Measure.pi fun _ ↦ μ).withDensity fun x ↦ ρ (Fintype.card ι) (x ∘ e)

namespace IsConsistentDensity

variable {ν : Measure (ι → E)} {μ : Measure E} [SigmaFinite μ]
  {ρ : ∀ k : ℕ, (Fin k → E) → ℝ≥0∞} {k : ℕ}

/-- Forgetting the last point is measurable. -/
private theorem measurable_init (k : ℕ) :
    Measurable (Fin.init : (Fin (k + 1) → E) → Fin k → E) :=
  MeasureTheory.measurable_comp_apply Fin.castSucc

/-- Integrating a function of the first `k` points against `ρ (k + 1)`. -/
private theorem lintegral_init_mul (h : IsConsistentDensity ν μ ρ) {f : (Fin k → E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : Fin (k + 1) → E, f (Fin.init y) * ρ (k + 1) y ∂(Measure.pi fun _ ↦ μ) =
      (Fintype.card ι - k : ℕ) * ∫⁻ y, f y * ρ k y ∂(Measure.pi fun _ ↦ μ) := by
  have hS := measurePreserving_finSnoc fun _ : Fin (k + 1) ↦ μ
  have hm : AEMeasurable (fun y : Fin (k + 1) → E ↦ f (Fin.init y) * ρ (k + 1) y)
      (Measure.pi fun _ ↦ μ) := (hf.comp (measurable_init k)).aemeasurable.mul (h.aemeasurable _)
  have hρ := (h.aemeasurable (k + 1)).comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  have hc := hm.comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  simp only [Function.comp_def] at hc
  rw [← hS.map_eq, lintegral_map' (hS.map_eq ▸ hm) hS.aemeasurable, lintegral_prod _ hc,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hρ.prodMk_left] with x hx
  simp only [Function.comp_apply] at hx
  simp only [Fin.init_snoc]
  rw [lintegral_const_mul'' _ hx, h.lintegral_snoc, mul_left_comm]

/-- **The marginals of `k` labelled particles.** For an injective choice `a` of `k` of the `n`
labels and measurable `f ≥ 0`, `n (n - 1) ⋯ (n - k + 1) 𝔼 f (x ∘ a) = ∫ f ρₖ dμ^⊗k`. -/
theorem descFactorial_mul_lintegral_comp (h : IsConsistentDensity ν μ ρ) (a : Fin k ↪ ι)
    {f : (Fin k → E) → ℝ≥0∞} (hf : Measurable f) :
    (Fintype.card ι).descFactorial k * ∫⁻ x, f (x ∘ a) ∂ν =
      ∫⁻ y, f y * ρ k y ∂(Measure.pi fun _ ↦ μ) := by
  classical
  have hk : k ≤ Fintype.card ι := by simpa using Fintype.card_le_of_embedding a
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m generalizing k with
  | zero =>
    -- All labels are chosen, so `a` is an enumeration of the labels.
    obtain rfl : k = Fintype.card ι := hm.symm
    let e : Fin (Fintype.card ι) ≃ ι :=
      .ofBijective a ((Fintype.bijective_iff_injective_and_card a).2 ⟨a.injective, by simp⟩)
    have hp : MeasurePreserving (fun x : ι → E ↦ x ∘ e) (Measure.pi fun _ ↦ μ)
        (Measure.pi fun _ ↦ μ) := measurePreserving_pi_comp_equiv (fun _ ↦ μ) e
    have hρ := h.aemeasurable (Fintype.card ι)
    have hρ' := hρ.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
    simp only [Function.comp_def (ρ _)] at hρ'
    rw [h.eq_withDensity e, lintegral_smul_measure, smul_eq_mul, Nat.descFactorial_self,
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul,
      lintegral_withDensity_eq_lintegral_mul₀ hρ' (g := fun x ↦ f (x ∘ a))
        (hf.comp hp.measurable).aemeasurable, ← hp.map_eq,
      lintegral_map' (hp.map_eq ▸ hf.aemeasurable.mul hρ) hp.aemeasurable]
    exact lintegral_congr fun x ↦ mul_comm _ _
  | succ m ih =>
    -- Add one more label and integrate its particle out.
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range a := by
      by_contra! hr
      have := Fintype.card_le_of_surjective a hr
      rw [Fintype.card_fin] at this
      omega
    let b : Fin (k + 1) ↪ ι := ⟨Fin.snoc a i, Fin.snoc_injective_iff.2 ⟨a.injective, hi⟩⟩
    have hb (x : ι → E) : Fin.init (x ∘ b) = x ∘ a := by
      ext p
      simp [Fin.init, b]
    have hs := ih b (hf.comp (measurable_init k)) (by omega)
    simp only [Function.comp_def f, hb] at hs
    rw [h.lintegral_init_mul hf, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc] at hs
    exact (ENNReal.mul_right_inj (by exact_mod_cast (by omega : Fintype.card ι - k ≠ 0))
      (ENNReal.natCast_ne_top _)).1 hs

/-- **The correlation functions of consistent densities.** The sum over the injective choices `a`
of `k` labels of the laws of the particles `x ∘ a` is `ρₖ μ^⊗k`. For more points than particles
both sides vanish. -/
theorem sum_map_comp (h : IsConsistentDensity ν μ ρ) (k : ℕ) :
    ∑ a : Fin k ↪ ι, ν.map (fun x ↦ x ∘ a) = (Measure.pi fun _ ↦ μ).withDensity (ρ k) := by
  classical
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_finsetSum_measure,
    lintegral_withDensity_eq_lintegral_mul₀ (h.aemeasurable k) hf.aemeasurable]
  have hR : ∫⁻ y, (ρ k * f) y ∂(Measure.pi fun _ ↦ μ) = ∫⁻ y, f y * ρ k y ∂(Measure.pi fun _ ↦ μ) :=
    lintegral_congr fun y ↦ mul_comm _ _
  have hma (a : Fin k ↪ ι) : Measurable fun x : ι → E ↦ x ∘ a :=
    MeasureTheory.measurable_comp_apply a
  rw [hR]
  simp_rw [lintegral_map hf (hma _)]
  by_cases hk : k ≤ Fintype.card ι
  · have hD : ((Fintype.card ι).descFactorial k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 hk).ne'
    have hD' : ((Fintype.card ι).descFactorial k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have ha (a : Fin k ↪ ι) : ∫⁻ x, f (x ∘ a) ∂ν =
        (∫⁻ y, f y * ρ k y ∂(Measure.pi fun _ ↦ μ)) / (Fintype.card ι).descFactorial k := by
      rw [ENNReal.eq_div_iff hD hD', h.descFactorial_mul_lintegral_comp a hf]
    simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_div_cancel hD hD'
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : IsEmpty (Fin (j + 1) ↪ ι) := Function.Embedding.isEmpty_of_card_lt (by simpa using hk)
    -- Integrating one point out of `ρ k` gives zero, so `ρ k` vanishes almost everywhere.
    have h0 := h.lintegral_init_mul (k := j) (f := 1) measurable_one
    simp only [Pi.one_apply, one_mul, show Fintype.card ι - j = 0 by omega, Nat.cast_zero,
      zero_mul, lintegral_eq_zero_iff' (h.aemeasurable _)] at h0
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h0] with y hy
    rw [hy, Pi.zero_apply, mul_zero]

/-- **The correlation functions of consistent densities**, tested against functions: for every
measurable `f ≥ 0`, the expected sum of `f (x ∘ a)` over the injective choices `a` of `k` labels
is `∫ f ρₖ dμ^⊗k`. -/
theorem lintegral_sum_embedding_comp (h : IsConsistentDensity ν μ ρ) {f : (Fin k → E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∑ a : Fin k ↪ ι, f (x ∘ a) ∂ν = ∫⁻ y, f y * ρ k y ∂(Measure.pi fun _ ↦ μ) := by
  have hma (a : Fin k ↪ ι) : Measurable fun x : ι → E ↦ x ∘ a :=
    MeasureTheory.measurable_comp_apply a
  have hs := lintegral_withDensity_eq_lintegral_mul₀ (h.aemeasurable k) hf.aemeasurable
  rw [← h.sum_map_comp k, lintegral_finsetSum_measure] at hs
  simp_rw [lintegral_map hf (hma _)] at hs
  rw [lintegral_finsetSum (f := fun (a : Fin k ↪ ι) (x : ι → E) ↦ f (x ∘ a)) _
    fun a _ ↦ hf.comp (hma a), hs]
  exact lintegral_congr fun y ↦ mul_comm _ _

/-- **The density of particles.** The expected number of particles in a measurable window `B` is
the integral of the one-point function `ρ₁` over `B`. -/
theorem lintegral_particleCount (h : IsConsistentDensity ν μ ρ) {B : Set E}
    (hB : MeasurableSet B) :
    ∫⁻ x, particleCount x B ∂ν = ∫⁻ y in B, ρ 1 (fun _ ↦ y) ∂μ := by
  have hf : Measurable fun y : Fin 1 → E ↦ B.indicator (1 : E → ℝ≥0∞) (y 0) :=
    (measurable_one.indicator hB).comp (measurable_pi_apply 0)
  have hL (x : ι → E) : (particleCount x B : ℝ≥0∞) =
      ∑ a : Fin 1 ↪ ι, B.indicator (1 : E → ℝ≥0∞) ((x ∘ a) 0) := by
    rw [particleCount_eq_sum_indicator, Nat.cast_sum,
      ← (Equiv.embeddingUnique (α := Fin 1) (β := ι)).sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : Equiv.embeddingUnique a = a 0 := rfl
    rw [Function.comp_apply, ha]
    by_cases hx : x (a 0) ∈ B <;> simp [hx]
  have hU := (measurePreserving_funUnique μ (Fin 1)).symm
  simp_rw [hL]
  rw [h.lintegral_sum_embedding_comp hf, ← lintegral_indicator hB]
  refine (hU.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) _).symm.trans
    (lintegral_congr fun y ↦ ?_)
  have hy : (MeasurableEquiv.funUnique (Fin 1) E).symm y = fun _ ↦ y := rfl
  rw [hy]
  by_cases hyB : y ∈ B <;> simp [hyB]

/-- **Multiplicative statistics.** For a finite law with consistent densities and a bounded
measurable `g`, `𝔼 ∏ᵢ (1 + g(xᵢ)) = ∑ₖ (1 / k!) ∫ g(y₁) ⋯ g(yₖ) ρₖ(y) dμ^⊗k(y)`. -/
theorem integral_prod_one_add {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure ν]
    (h : IsConsistentDensity ν μ ρ) {g : E → 𝕜} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, ∏ i, (1 + g (x i)) ∂ν = ∑ k ∈ range (Fintype.card ι + 1), (k ! : 𝕜)⁻¹ *
      ∫ y, ∏ p, g (y p) ∂(Measure.pi fun _ : Fin k ↦ μ).withDensity (ρ k) := by
  have hprod (k : ℕ) : StronglyMeasurable fun y : Fin k → E ↦ ∏ p, g (y p) :=
    Finset.stronglyMeasurable_fun_prod _ fun p _ ↦ hg.comp_measurable (measurable_pi_apply p)
  have hbound (k : ℕ) (y : Fin k → E) : ‖∏ p, g (y p)‖ ≤ C ^ k := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p _ ↦ hC _).trans_eq (by simp)
  have hma (k : ℕ) (a : Fin k ↪ ι) : Measurable fun x : ι → E ↦ x ∘ a :=
    MeasureTheory.measurable_comp_apply a
  have hint (k : ℕ) (a : Fin k ↪ ι) :
      Integrable (fun y : Fin k → E ↦ ∏ p, g (y p)) (ν.map fun x ↦ x ∘ a) :=
    .of_bound (hprod k).aestronglyMeasurable _ (.of_forall (hbound k))
  have hint' (k : ℕ) (a : Fin k ↪ ι) : Integrable (fun x ↦ ∏ p, g ((x ∘ a) p)) ν :=
    (integrable_map_measure (hint k a).aestronglyMeasurable (hma k a).aemeasurable).1 (hint k a)
  have hexp (x : ι → E) : ∏ i, (1 + g (x i)) = ∑ k ∈ range (Fintype.card ι + 1),
      (k ! : 𝕜)⁻¹ * ∑ a : Fin k ↪ ι, ∏ p, g ((x ∘ a) p) := by
    rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.comp_apply]
    rw [sum_embedding_prod_eq_factorial_mul_sum_powersetCard (fun i ↦ g (x i)) k,
      inv_mul_cancel_left₀ (by exact_mod_cast k.factorial_ne_zero)]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_finsetSum _ fun a _ ↦ hint' k a).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hint' k a, ← h.sum_map_comp k,
    integral_finsetSum_measure fun a _ ↦ hint k a]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦
    (integral_map (hma k a).aemeasurable (hint k a).aestronglyMeasurable).symm

/-- **Gap probabilities.** For a finite law with consistent densities, no particle lies in the
measurable window `B` with probability `∑ₖ ((-1)ᵏ / k!) ∫_{Bᵏ} ρₖ dμ^⊗k`. -/
theorem measureReal_particleCount_eq_zero [IsFiniteMeasure ν] (h : IsConsistentDensity ν μ ρ)
    {B : Set E} (hB : MeasurableSet B) :
    ν.real {x | particleCount x B = 0} = ∑ k ∈ range (Fintype.card ι + 1), (-1) ^ k / k ! *
      ((Measure.pi fun _ : Fin k ↦ μ).withDensity (ρ k)).real (Set.univ.pi fun _ ↦ B) := by
  have hg : Measurable (B.indicator fun _ ↦ (-1 : ℝ)) := measurable_const.indicator hB
  have key := h.integral_prod_one_add hg.stronglyMeasurable (C := 1) fun x ↦ by
    by_cases hx : x ∈ B <;> simp [hx]
  have hL (x : ι → E) : ∏ i, (1 + B.indicator (fun _ ↦ (-1 : ℝ)) (x i)) =
      {x : ι → E | particleCount x B = 0}.indicator 1 x := by
    by_cases hx : particleCount x B = 0
    · rw [Set.indicator_of_mem hx]
      rw [particleCount_eq_zero_iff] at hx
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      simp only [particleCount_eq_zero_iff, not_forall, not_not] at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hR (k : ℕ) (y : Fin k → E) : ∏ p, B.indicator (fun _ ↦ (-1 : ℝ)) (y p) =
      (Set.univ.pi fun _ : Fin k ↦ B).indicator (fun _ ↦ (-1) ^ k) y := by
    by_cases hy : y ∈ Set.univ.pi fun _ : Fin k ↦ B
    · rw [Set.indicator_of_mem hy, Finset.prod_congr rfl fun p _ ↦
        Set.indicator_of_mem (hy p (Set.mem_univ p)) _]
      simp
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨p, hp⟩ : ∃ p, y p ∉ B := by simpa [Set.mem_pi] using hy
      exact Finset.prod_eq_zero (Finset.mem_univ p) (Set.indicator_of_notMem hp _)
  simp_rw [hL, hR] at key
  have hset : MeasurableSet {x : ι → E | particleCount x B = 0} :=
    measurable_particleCount hB (measurableSet_singleton 0)
  rw [integral_indicator_one hset] at key
  rw [key]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ (MeasurableSet.univ_pi fun _ ↦ hB), smul_eq_mul]
  ring

end IsConsistentDensity

end TauCeti
