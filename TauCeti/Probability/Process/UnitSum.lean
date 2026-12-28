/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.RandomSums.Realization

/-!
# Blocks of unit-law sums on conditioning sets

Let `ν` be a unit probability law on `𝕜 = ℝ` or `ℂ` (`MeasureTheory.Measure.IsUnitLaw`): the law
of a random sign over `ℝ`, the uniform law on the unit circle over `ℂ`. Let `r : ι → Ω → 𝕜` be
random scalars, adapted to a filtration `ℱ` indexed by a linear order `ι`, with law `ν` on a finite
set of times `s`, such that for each time `k` the scalars of `s` after `k` are independent of `ℱₖ`.
Let `x : ι → E` be vectors of a seminormed space over `𝕜`. This file shows that a block of the
random sum that starts at time `k` has, on every `ℱₖ`-measurable set `A`, the same moments as the
unconditioned random sum of its vectors: for `T ⊆ s` with all times `≥ k` and `0 ≤ q`,

`∫_A ‖∑ j ∈ T, rⱼ xⱼ‖ ^ q = μ(A) H_q(x|T) ^ q`,

where `H_q` is the random norm `ν.lawNorm q` of the coefficient law
(`TauCeti.setLIntegral_enorm_sum_smul_rpow_eq_mul_lawNorm`).

The scalars after `k` keep their joint law on `A`. The scalar at time `k` is known on `ℱₖ`, but it
does not matter: it has modulus one, so it can be divided out of the norm of the block, and the
joint law of the later scalars is invariant under multiplication by a common unit scalar.

The scalars of `s` are mutually independent, by
`TauCeti.Probability.iIndepFun_of_indep_iSup_comap`.
Conversely, the independence hypothesis holds for mutually independent scalars and the filtration
they generate (`TauCeti.indep_iSup_comap_of_iIndepFun`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Section 3.2.d, pp. 187–193.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 E : Type*} [LinearOrder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
  {F : Filtration ι m} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] {r : ι → Ω → 𝕜} {s : Finset ι}

/-- Scalars adapted to `ℱ` such that the scalars of `s` after each time `k` are independent of
`ℱₖ` are mutually independent on every `T ⊆ s`. -/
private theorem iIndepFun_restrict [IsProbabilityMeasure μ] (hr : StronglyAdapted F r)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ) {T : Finset ι} (hTs : T ⊆ s) : iIndepFun (fun j : T ↦ r j) μ :=
  (Probability.iIndepFun_of_indep_iSup_comap (s := (s : Set ι)) fun k _ ↦
    indep_of_indep_of_le_right (hfut k) (hr k).measurable.comap_le).precomp
      (Set.inclusion_injective hTs)

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [IsProbabilityMeasure ν] in
/-- A scalar `z` of modulus one can be divided out of `z v + ∑ yⱼ xⱼ`: under a product of unit laws
the scalars `z⁻¹ yⱼ` have the joint law of the `yⱼ`. -/
private theorem lintegral_enorm_smul_add_sum_smul_rpow_eq [SigmaFinite ν] (hν : ν.IsUnitLaw)
    {κ : Type*} [Fintype κ] {z : 𝕜} (hz : ‖z‖ = 1) (v : E) (x : κ → E) (q : ℝ) :
    ∫⁻ y, ‖z • v + ∑ j, y j • x j‖ₑ ^ q ∂(Measure.pi fun _ : κ ↦ ν) =
      ∫⁻ y, ‖v + ∑ j, y j • x j‖ₑ ^ q ∂(Measure.pi fun _ : κ ↦ ν) := by
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
  have hmp : MeasurePreserving (fun y : κ → 𝕜 ↦ (fun _ : κ ↦ z⁻¹) • y)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    hν.symmetricLaw.measurePreserving_smul_pi (a := fun _ : κ ↦ z⁻¹) fun _ ↦ by simp [hz]
  have hm : Measurable fun y : κ → 𝕜 ↦ ‖v + ∑ j, y j • x j‖ₑ ^ q :=
    (by fun_prop : Continuous fun y : κ → 𝕜 ↦ ‖v + ∑ j, y j • x j‖ₑ).measurable.pow_const q
  refine (lintegral_congr fun y ↦ congrArg (· ^ q) ?_).trans (hmp.lintegral_comp hm)
  have h : z • v + ∑ j, y j • x j = z • (v + ∑ j, (z⁻¹ • y j) • x j) := by
    simp only [smul_add, smul_sum, smul_smul, smul_eq_mul, mul_inv_cancel_left₀ hz₀]
  simp only [Pi.smul_apply']
  rw [h, eNorm_smul, ← ofReal_norm z, hz, ENNReal.ofReal_one, one_mul]

/-- **Dividing out the known scalar.** Let `Z` be an `ℱₖ`-measurable scalar of modulus one and
`T ⊆ s` a set of times after `k`. On every `A ∈ ℱₖ` the `q`-th moment of `Z v + ∑ j ∈ T, rⱼ xⱼ` is
`μ(A)` times its unconditioned `q`-th moment. -/
private theorem setLIntegral_enorm_smul_add_sum_smul_rpow_eq [IsProbabilityMeasure μ]
    (hν : ν.IsUnitLaw) (hr : StronglyAdapted F r) (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ)
    {k : ι} {A : Set Ω} (hA : MeasurableSet[F k] A) {T : Finset ι} (hTs : T ⊆ s)
    (hkT : ∀ j ∈ T, k < j) {Z : Ω → 𝕜} (hZ : Measurable[F k] Z) (hZ₁ : ∀ᵐ ω ∂μ, ‖Z ω‖ = 1)
    (v : E) (x : ι → E) (q : ℝ) :
    ∫⁻ ω in A, ‖Z ω • v + ∑ j ∈ T, r j ω • x j‖ₑ ^ q ∂μ =
      μ A * ∫⁻ ω, ‖Z ω • v + ∑ j ∈ T, r j ω • x j‖ₑ ^ q ∂μ := by
  -- The later scalars `Y` are independent of `ℱₖ` and have the product law.
  set Y : Ω → T → 𝕜 := fun ω j ↦ r j ω
  have hY : Measurable Y := Measurable.of_eval fun j ↦ ((hr j).mono (F.le j)).measurable
  have hYlaw : μ.map Y = Measure.pi fun _ ↦ ν :=
    (iIndepFun.hasLaw_pi (μ := fun _ ↦ ν) (X := fun j : T ↦ r j)
      (fun j ↦ hlaw j (hTs j.property)) (iIndepFun_restrict hr hfut hTs)).map_eq
  have hYind : Indep (MeasurableSpace.comap Y inferInstance) (F k) μ := by
    refine indep_of_indep_of_le_left (hfut k)
      ((MeasurableSpace.comap_process_pi fun j : T ↦ r j).trans_le (iSup_le fun j ↦ ?_))
    exact le_iSup₂_of_le (j : ι) (hTs j.property) (le_iSup_of_le (hkT j j.property) le_rfl)
  set G : 𝕜 × (T → 𝕜) → ℝ≥0∞ := fun p ↦ ‖p.1 • v + ∑ j, p.2 j • x j‖ₑ ^ q
  have hG : Measurable G :=
    (by fun_prop : Continuous fun p : 𝕜 × (T → 𝕜) ↦ ‖p.1 • v + ∑ j, p.2 j • x j‖ₑ).measurable
      |>.pow_const q
  -- On an event of `ℱₖ`, integrate `Y` out first; the result does not depend on `Z`.
  have key {B : Set Ω} (hB : MeasurableSet[F k] B) : ∫⁻ ω in B, G (Z ω, Y ω) ∂μ =
      μ B * ∫⁻ y, ‖v + ∑ j, y j • x j‖ₑ ^ q ∂(Measure.pi fun _ : T ↦ ν) := by
    have hZ' : Measurable Z := hZ.mono (F.le k) le_rfl
    rw [← lintegral_map hG (hZ'.prodMk hY),
      Probability.map_restrict_prodMk_eq_prod_of_indep (F.le k) hZ hY hYind hB,
      lintegral_prod _ hG.aemeasurable, hYlaw, lintegral_map hG.lintegral_prod_right' hZ',
      lintegral_congr_ae (ae_restrict_of_ae (hZ₁.mono fun ω hω ↦
        lintegral_enorm_smul_add_sum_smul_rpow_eq hν hω v (fun j : T ↦ x j) q)), lintegral_const,
      Measure.restrict_apply_univ, mul_comm]
  have huniv := key (B := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, one_mul] at huniv
  have hsum (ω : Ω) : ‖Z ω • v + ∑ j ∈ T, r j ω • x j‖ₑ ^ q = G (Z ω, Y ω) := by
    simp only [G, Y, ← sum_coe_sort T]
  simp only [hsum]
  rw [key hA, huniv]

/-- **Moments of a block of a unit-law sum on a conditioning set.** Let the scalars `r` be adapted
to `ℱ`, with a unit probability law `ν` on `s`, and let the scalars of `s` after each time `k` be
independent of `ℱₖ`. For `A ∈ ℱₖ`, a set `T ⊆ s` of times `≥ k` and `0 ≤ q`,

`∫_A ‖∑ j ∈ T, rⱼ xⱼ‖ ^ q = μ(A) H_q(x|T) ^ q`,

where `H_q` is the random norm `ν.lawNorm q`. So on every conditioning set of time `k` the block of
the random sum that starts at time `k` has the same moments as the unconditioned random sum of its
vectors. -/
theorem setLIntegral_enorm_sum_smul_rpow_eq_mul_lawNorm (hν : ν.IsUnitLaw)
    (hr : StronglyAdapted F r) (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ)
    {k : ι} {A : Set Ω} (hA : MeasurableSet[F k] A) {T : Finset ι} (hTs : T ⊆ s)
    (hkT : ∀ j ∈ T, k ≤ j) (x : ι → E) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω in A, ‖∑ j ∈ T, r j ω • x j‖ₑ ^ q ∂μ =
      μ A * ν.lawNorm (.ofReal q) (fun j : T ↦ x j) ^ q := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [mul_comm]
  have : IsProbabilityMeasure μ := (hlaw i (hTs hi)).isProbabilityMeasure_iff.2 inferInstance
  -- The unconditioned moment is the random norm, since the scalars of `T` are independent.
  have hfull : ∫⁻ ω, ‖∑ j ∈ T, r j ω • x j‖ₑ ^ q ∂μ =
      ν.lawNorm (.ofReal q) (fun j : T ↦ x j) ^ q := by
    have hm : AEStronglyMeasurable (fun ω ↦ ∑ j : T, r j ω • x j) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((hr j).mono (F.le j)).smul_const (x j)).aestronglyMeasurable
    have h := lintegral_rpow_enorm_eq_eLpNorm_rpow (p := .ofReal q) (by simpa using hq)
      ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal hq.le] at h
    rw [← (iIndepFun_restrict hr hfut hTs).eLpNorm_sum_smul_eq_lawNorm
      (fun j ↦ hlaw j (hTs j.property)), ← h]
    simp only [← sum_coe_sort T]
  rw [← hfull]
  by_cases hk : k ∈ T
  · -- The scalar at time `k` is known on `ℱₖ` and has modulus one.
    have hnorm : ∀ᵐ ω ∂μ, ‖r k ω‖ = 1 :=
      ae_of_ae_map (hlaw k (hTs hk)).aemeasurable ((hlaw k (hTs hk)).map_eq ▸ hν.ae_norm_eq_one)
    simp only [← add_sum_erase T (fun j ↦ r j _ • x j) hk]
    exact setLIntegral_enorm_smul_add_sum_smul_rpow_eq hν hr hlaw hfut hA
      ((erase_subset k T).trans hTs)
      (fun j hj ↦ lt_of_le_of_ne (hkT j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm)
      (hr k).measurable hnorm (x k) x q
  · simpa using setLIntegral_enorm_smul_add_sum_smul_rpow_eq hν hr hlaw hfut hA hTs
      (fun j hj ↦ lt_of_le_of_ne (hkT j hj) fun h ↦ hk (h ▸ hj)) (Z := fun _ ↦ 1)
      measurable_const (ae_of_all _ fun _ ↦ norm_one) 0 x q

end TauCeti
