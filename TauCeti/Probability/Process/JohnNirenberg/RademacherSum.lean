/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.JohnNirenberg.Inequality
public import TauCeti.Probability.Process.RademacherSum
import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Conditional oscillation of Rademacher partial sums

Let `ε : ℤ → Ω → ℝ` be random signs, adapted to a filtration `ℱ` indexed by `ℤ`, such that for
each time `k` the signs after `k` are independent of `ℱₖ`, and let `x : ℤ → E` be vectors of a
real normed space. For a finite set of times `s`, the partial sums

`Sₙ = ∑ j ∈ s, j ≤ n, εⱼ xⱼ`

form a strongly adapted sequence (`MeasureTheory.StronglyAdapted.sum_smul`). This file computes
the tests of its conditional oscillation `A_q` (`TauCeti.conditionalOscillation`) exactly: for
`k ≤ n` and an `ℱₖ`-measurable set `A`,

`∫_A ‖Sₙ - Sₖ₋₁‖ ^ q = μ(A) K_q(x|T) ^ q`,  `T = {j ∈ s | k ≤ j ≤ n}`,

where `K_q` is the Rademacher moment `TauCeti.rademacherMoment`
(`TauCeti.setLIntegral_enorm_sum_smul_rpow_eq_mul_rademacherMoment`, in
`TauCeti.Probability.Process.RademacherSum`). Since `K_q(x|T) ^ q ≤ 2 K_q(x|s) ^ q` for every
`0 < q`, with constant `1` for `1 ≤ q`, this gives

* `TauCeti.conditionalOscillation_sum_smul_le`: `A_q(S) ≤ 2 ^ (1 / q) K_q(x|s)` for `0 < q`;
* `TauCeti.conditionalOscillation_sum_smul_le_of_one_le`: `A_q(S) ≤ K_q(x|s)` for `1 ≤ q`;
* `TauCeti.ofReal_rademacherMoment_le_conditionalOscillation`: `K_q(x|s) ≤ A_q(S)`, by testing
  on the whole space.

The independence hypothesis holds for mutually independent signs and the filtration they generate
(`TauCeti.indep_iSup_comap_of_iIndepFun`).

Combined with the John–Nirenberg inequality for adapted sequences, which bounds the maximal
conditional oscillation `B_p ≥ A_p` by `K(p, q) A_q`, where `K(p, q)` is
`TauCeti.johnNirenbergFactor p q`
(`TauCeti.maximalConditionalOscillation_le_johnNirenbergFactor_mul`), these estimates give the
**Kahane–Khintchine inequality** for every finite family `x` of vectors in a real normed space:

* `TauCeti.rademacherMoment_le_two_rpow_inv_mul_johnNirenbergFactor_mul`:
  `K_p(x) ≤ 2 ^ (1 / q) K(p, q) K_q(x)` for `0 < p, q`;
* `TauCeti.rademacherMoment_le_johnNirenbergFactor_mul`: `K_p(x) ≤ K(p, q) K_q(x)` for `0 < p` and
  `1 ≤ q`;
* `TauCeti.rademacherMoment_le_mul_div_mul`: `K_p(x) ≤ 4e (p / q) K_q(x)` for
  `1 ≤ q ≤ p`, a constant growing linearly in `p / q`.

To apply the estimates to a given family, realize it as a Rademacher sum indexed by `ℤ` over
independent signs with their natural filtration, and chain `K_p ≤ A_p ≤ B_p ≤ K(p, q) A_q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Section 3.2.d, pp. 187–193.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  {ε : ℤ → Ω → ℝ} {s : Finset ℤ} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The partial sums and their conditional oscillation -/

/-- The increment `Sₙ - Sₖ₋₁` of the partial sums is the block of terms with times in `[k, n]`. -/
private theorem sum_smul_sub_sum_smul (s : Finset ℤ) (x : ℤ → E) (ω : Ω) {k n : ℤ}
    (hkn : k ≤ n) :
    (∑ j ∈ s with j ≤ n, ε j ω • x j) - ∑ j ∈ s with j ≤ k - 1, ε j ω • x j =
      ∑ j ∈ s with k ≤ j ∧ j ≤ n, ε j ω • x j := by
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> first | omega | simp

/-- Each test of the conditional `q`-oscillation of the partial sums is the Rademacher moment of
the block of vectors it sees. -/
private theorem setLAverage_rpow_inv_eq (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 0 < q) {k n : ℤ} (hkn : k ≤ n) {A : Set Ω}
    (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A) (h_top : μ A < ∞) :
    (⨍⁻ ω in A, ‖(∑ j ∈ s with j ≤ n, ε j ω • x j) -
        ∑ j ∈ s with j ≤ k - 1, ε j ω • x j‖ₑ ^ q ∂μ) ^ q⁻¹ =
      ENNReal.ofReal (rademacherMoment q fun j : (s.filter fun j ↦ k ≤ j ∧ j ≤ n) ↦ x j) := by
  simp_rw [sum_smul_sub_sum_smul s x _ hkn]
  rw [setLAverage_eq, setLIntegral_enorm_sum_smul_rpow_eq_mul_rademacherMoment hε hlaw hfut hA
    (filter_subset _ s) (fun j hj ↦ (mem_filter.1 hj).2.1) x hq.le,
    mul_div_assoc, ENNReal.mul_div_cancel h₀.ne' h_top.ne, ENNReal.rpow_rpow_inv hq.ne']

/-- **Conditional oscillation of a Rademacher sum.** Let the signs `ε` be adapted to `ℱ` with
Rademacher laws on the finite set of times `s`, and let the signs of `s` after each time `k` be
independent of `ℱₖ`. For `0 < q`, the conditional `q`-oscillation of the partial sums
`Sₙ = ∑ j ∈ s, j ≤ n, εⱼ xⱼ` is at most `2 ^ (1 / q) K_q(x|s)`. -/
theorem conditionalOscillation_sum_smul_le (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 0 < q) :
    conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, ε j ω • x j) q ≤
      ENNReal.ofReal (2 ^ q⁻¹ * rademacherMoment q fun j : s ↦ x j) := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  rw [setLAverage_rpow_inv_eq hε hlaw hfut x hq hkn hA h₀ h_top]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Take `q`-th roots in `K_q(x|T) ^ q ≤ 2 K_q(x|s) ^ q`.
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (rademacherMoment_nonneg _ _) _)
    (rademacherMoment_subtype_rpow_le_two_mul hq (filter_subset (fun j ↦ k ≤ j ∧ j ≤ n) s) x)
    (inv_nonneg.2 hq.le)
  rwa [Real.rpow_rpow_inv (rademacherMoment_nonneg _ _) hq.ne', Real.mul_rpow zero_le_two
    (Real.rpow_nonneg (rademacherMoment_nonneg _ _) _),
    Real.rpow_rpow_inv (rademacherMoment_nonneg _ _) hq.ne'] at h

/-- **Conditional oscillation of a Rademacher sum for `1 ≤ q`.** Under the hypotheses of
`TauCeti.conditionalOscillation_sum_smul_le`, for `1 ≤ q` the conditional `q`-oscillation of the
partial sums is at most `K_q(x|s)`. -/
theorem conditionalOscillation_sum_smul_le_of_one_le (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 1 ≤ q) :
    conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, ε j ω • x j) q ≤
      ENNReal.ofReal (rademacherMoment q fun j : s ↦ x j) := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  rw [setLAverage_rpow_inv_eq hε hlaw hfut x (by linarith) hkn hA h₀ h_top]
  exact ENNReal.ofReal_le_ofReal (rademacherMoment_subtype_monotone hq x (filter_subset _ s))

/-- **The Rademacher moment as a test of the conditional oscillation.** Under the hypotheses of
`TauCeti.conditionalOscillation_sum_smul_le`, for `0 < q` the Rademacher moment `K_q(x|s)`, the
`q`-th moment of the full sum, is at most the conditional `q`-oscillation of the partial sums. -/
theorem ofReal_rademacherMoment_le_conditionalOscillation (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (rademacherMoment q fun j : s ↦ x j) ≤
      conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, ε j ω • x j) q := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rademacherMoment_of_isEmpty hq.ne']
  -- Test on the whole space, from the first to the last time of `s`.
  have huniv : μ Set.univ = 1 := by
    obtain ⟨j, hj⟩ := hs
    rw [← Set.preimage_univ (f := ε j), ← Measure.map_apply_of_aemeasurable
      (hlaw j hj).aemeasurable MeasurableSet.univ, (hlaw j hj).map_eq, measure_univ]
  have hT : (s.filter fun j ↦ s.min' hs ≤ j ∧ j ≤ s.max' hs) = s :=
    filter_true_of_mem fun j hj ↦ ⟨s.min'_le j hj, s.le_max' j hj⟩
  have h := le_conditionalOscillation (μ := μ) (f := fun n ω ↦ ∑ j ∈ s with j ≤ n, ε j ω • x j)
    (p := q) (MeasurableSet.univ : MeasurableSet[F (s.min' hs)] Set.univ)
    (by simp [huniv]) (by simp [huniv]) (s.min'_le_max' hs)
  rwa [setLAverage_rpow_inv_eq hε hlaw hfut x hq (s.min'_le_max' hs) MeasurableSet.univ
    (by simp [huniv]) (by simp [huniv]), hT] at h

/-! ### Kahane–Khintchine inequality with the John–Nirenberg constant -/

omit [NormedSpace ℝ E] in
/-- Every finite family of vectors is realized, with the same Rademacher moments, by a Rademacher
sum indexed by `ℤ` on a probability space, whose signs after each time `k` are independent of
`ℱₖ`. -/
private theorem exists_rademacherSum_model {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (μ' : Measure Ω') (F' : Filtration ℤ m')
      (ε' : ℤ → Ω' → ℝ) (s' : Finset ℤ) (y : ℤ → E), IsProbabilityMeasure μ' ∧
      StronglyAdapted F' ε' ∧ (∀ j ∈ s', HasLaw (ε' j) Probability.rademacherMeasure μ') ∧
      (∀ k, Indep (⨆ (j) (_ : j ∈ s') (_ : k < j), MeasurableSpace.comap (ε' j) inferInstance)
        (F' k) μ') ∧
      ∀ r, rademacherMoment r (fun j : s' ↦ y j) = rademacherMoment r x := by
  obtain ⟨Ω', m', μ', ε', hmeas, hlaw, hind, hprob⟩ := exists_iid ℤ Probability.rademacherMeasure
  -- Place the family at distinct times `ψ i` and use the natural filtration of iid signs.
  set ψ : ι → ℤ := fun i ↦ ((Fintype.equivFin ι i : ℕ) : ℤ)
  have hψ : Function.Injective ψ :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  refine ⟨Ω', m', μ', Filtration.natural ε' fun j ↦ (hmeas j).stronglyMeasurable, ε',
    univ.image ψ, Function.extend ψ x 0, hprob, Filtration.stronglyAdapted_natural _,
    fun j _ ↦ hlaw j, fun k ↦ indep_iSup_comap_of_iIndepFun hmeas hind (fun _ ↦ le_rfl) _ k,
    fun r ↦ ?_⟩
  let e : ι ≃ univ.image ψ := Equiv.ofBijective
    (fun i ↦ ⟨ψ i, mem_image_of_mem ψ (mem_univ i)⟩)
    ⟨fun i j h ↦ hψ (congrArg Subtype.val h), fun ⟨j, hj⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hj
      exact ⟨i, rfl⟩⟩
  rw [← rademacherMoment_comp_equiv e]
  congr 1
  ext i
  exact hψ.extend_apply x 0 i

/-- If the conditional `q`-oscillation of the partial sums of every Rademacher sum with
independent future signs is at most `c K_q`, then `K_p(x) ≤ c K(p, q) K_q(x)` for every finite
family `x`: realize `x` as such a sum and chain `K_p ≤ A_p ≤ B_p ≤ K(p, q) A_q`. -/
private theorem rademacherMoment_le_mul_johnNirenbergFactor_mul_of_conditionalOscillation_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 ≤ c)
    (hosc : ∀ {Ω' : Type} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} {F' : Filtration ℤ m'}
      {ε' : ℤ → Ω' → ℝ} {s' : Finset ℤ}, StronglyAdapted F' ε' →
      (∀ j ∈ s', HasLaw (ε' j) Probability.rademacherMeasure μ') →
      (∀ k, Indep (⨆ (j) (_ : j ∈ s') (_ : k < j), MeasurableSpace.comap (ε' j) inferInstance)
        (F' k) μ') → ∀ y : ℤ → E,
      conditionalOscillation μ' F' (fun n ω ↦ ∑ j ∈ s' with j ≤ n, ε' j ω • y j) q ≤
        ENNReal.ofReal (c * rademacherMoment q fun j : s' ↦ y j)) :
    rademacherMoment p x ≤ c * johnNirenbergFactor p q * rademacherMoment q x := by
  obtain ⟨Ω', m', μ', F', ε', s', y, hprob, hε, hlaw, hfut, hy⟩ := exists_rademacherSum_model x
  have hK := johnNirenbergFactor_pos p hq
  rw [← hy, ← hy, ← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hc hK.le) (rademacherMoment_nonneg _ _))]
  calc ENNReal.ofReal (rademacherMoment p fun j : s' ↦ y j)
      ≤ maximalConditionalOscillation μ' F' (fun n ω ↦ ∑ j ∈ s' with j ≤ n, ε' j ω • y j) p :=
        (ofReal_rademacherMoment_le_conditionalOscillation hε hlaw hfut y hp).trans
          (conditionalOscillation_le_maximalConditionalOscillation _ _ _ _)
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          conditionalOscillation μ' F' (fun n ω ↦ ∑ j ∈ s' with j ≤ n, ε' j ω • y j) q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul (hε.sum_smul s' y) hp hq
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          ENNReal.ofReal (c * rademacherMoment q fun j : s' ↦ y j) := by
        gcongr
        exact hosc hε hlaw hfut y
    _ = ENNReal.ofReal (c * johnNirenbergFactor p q * rademacherMoment q fun j : s' ↦ y j) := by
        rw [← ENNReal.ofReal_mul hK.le]
        ring_nf

/-- **Kahane–Khintchine inequality with the John–Nirenberg constant.** For a finite family `x` of
vectors of a real normed space and exponents `0 < p` and `0 < q`, the Rademacher moments satisfy
`K_p(x) ≤ 2 ^ (1 / q) K(p, q) K_q(x)`, where `K(p, q)` is `TauCeti.johnNirenbergFactor p q`. -/
theorem rademacherMoment_le_two_rpow_inv_mul_johnNirenbergFactor_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → E) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    rademacherMoment p x ≤ 2 ^ q⁻¹ * johnNirenbergFactor p q * rademacherMoment q x :=
  rademacherMoment_le_mul_johnNirenbergFactor_mul_of_conditionalOscillation_le x hp hq
    (by positivity) fun hε hlaw hfut y ↦ conditionalOscillation_sum_smul_le hε hlaw hfut y hq

/-- **Kahane–Khintchine inequality with the John–Nirenberg constant for `1 ≤ q`.** For a finite
family `x` of vectors of a real normed space and exponents `0 < p` and `1 ≤ q`, the Rademacher
moments satisfy `K_p(x) ≤ K(p, q) K_q(x)`, where `K(p, q)` is `TauCeti.johnNirenbergFactor p q`. -/
theorem rademacherMoment_le_johnNirenbergFactor_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    rademacherMoment p x ≤ johnNirenbergFactor p q * rademacherMoment q x := by
  simpa using rademacherMoment_le_mul_johnNirenbergFactor_mul_of_conditionalOscillation_le x hp
    (one_pos.trans_le hq) zero_le_one fun hε hlaw hfut y ↦ by
      simpa using conditionalOscillation_sum_smul_le_of_one_le hε hlaw hfut y hq

/-- **Kahane–Khintchine inequality with linear growth.** For a finite family `x` of vectors of a
real normed space and exponents `1 ≤ q ≤ p`, the Rademacher moments satisfy
`K_p(x) ≤ 4e (p / q) K_q(x)`. -/
theorem rademacherMoment_le_mul_div_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → E) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    rademacherMoment p x ≤ 4 * Real.exp 1 * (p / q) * rademacherMoment q x :=
  (rademacherMoment_le_johnNirenbergFactor_mul x (by linarith) hq).trans <|
    mul_le_mul_of_nonneg_right (johnNirenbergFactor_le_mul_div hq hqp) (rademacherMoment_nonneg _ _)

end TauCeti
