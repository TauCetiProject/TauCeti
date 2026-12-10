/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Process.JohnNirenberg.Oscillation
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction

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
(`TauCeti.setLIntegral_enorm_sum_smul_rpow_eq_mul_rademacherMoment`). The signs after `k` are
uniform on their sign cube even after conditioning on `A`, and the sign at time `k`, which is
known on `ℱₖ`, does not matter, because the norm of a signed sum is unchanged when all its signs
are flipped together. Since `K_q(x|T) ^ q ≤ 2 K_q(x|s) ^ q` for every `0 < q`, with constant `1`
for `1 ≤ q`, this gives

* `TauCeti.conditionalOscillation_sum_smul_le`: `A_q(S) ≤ 2 ^ (1 / q) K_q(x|s)` for `0 < q`;
* `TauCeti.conditionalOscillation_sum_smul_le_of_one_le`: `A_q(S) ≤ K_q(x|s)` for `1 ≤ q`;
* `TauCeti.ofReal_rademacherMoment_le_conditionalOscillation`: `K_q(x|s) ≤ A_q(S)`, by testing
  on the whole space.

Combined with the John–Nirenberg inequality for adapted sequences, which bounds the maximal
conditional oscillation `B_p ≥ A_p` by a multiple `K(p, q) A_q`, these estimates give the
Kahane–Khintchine inequality `K_p(x) ≤ 2 ^ (1 / q) K(p, q) K_q(x)` for real signs at all exponents
`0 < p, q`, with a constant growing linearly in `p / q` for `p ≥ q ≥ 1`. The independence hypothesis
holds for mutually independent signs and the filtration they generate
(`TauCeti.indep_iSup_comap_of_iIndepFun`).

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
  {ε : ℤ → Ω → ℝ} {s : Finset ℤ}

/-! ### Cylinder sets of the signs -/

/-- **Future signs are uniform given the present.** If the signs of `s` after time `k` are
independent of `ℱₖ`, then for `B ∈ ℱₖ` and signs `cⱼ = ±1` prescribed on a set `T ⊆ s` of times
after `k`, the part of `B` where `εⱼ = cⱼ` for all `j ∈ T` has measure `μ(B) 2⁻ᵀ`. -/
private theorem measure_inter_setOf_forall_eq (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    {c : ℤ → ℝ} {T : Finset ℤ} (hTs : T ⊆ s) (hc : ∀ j ∈ T, c j = 1 ∨ c j = -1) :
    ∀ (k : ℤ) (B : Set Ω), MeasurableSet[F k] B → (∀ j ∈ T, k < j) →
      μ (B ∩ {ω | ∀ j ∈ T, ε j ω = c j}) = μ B * 2⁻¹ ^ T.card := by
  induction T using Finset.induction_on_min with
  | empty => intro k B _ _; simp
  | insert a T ha ih =>
    intro k B hB hk
    have hka : k < a := hk a (mem_insert_self a T)
    have has : a ∈ s := hTs (mem_insert_self a T)
    have hsign : MeasurableSet[F a] {ω | ε a ω = c a} :=
      (hε a).measurable (measurableSet_singleton _)
    -- The sign at the first time `a` is independent of `ℱₖ`.
    have hfirst : μ (B ∩ {ω | ε a ω = c a}) = μ B * 2⁻¹ := by
      have hle : MeasurableSpace.comap (ε a) inferInstance ≤
          ⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance :=
        le_iSup₂_of_le a has (le_iSup_of_le hka le_rfl)
      have hfut' : MeasurableSet[⨆ (j) (_ : j ∈ s) (_ : k < j),
          MeasurableSpace.comap (ε j) inferInstance] {ω | ε a ω = c a} :=
        hle _ ⟨{c a}, measurableSet_singleton _, rfl⟩
      rw [Set.inter_comm, (Indep_iff _ _ μ).1 (hfut k) _ _ hfut' hB, mul_comm]
      congr 1
      exact (hlaw a has).measure_preimage_singleton_of_rademacherMeasure
        (hc a (mem_insert_self a T))
    have hset : B ∩ {ω | ∀ j ∈ insert a T, ε j ω = c j} =
        (B ∩ {ω | ε a ω = c a}) ∩ {ω | ∀ j ∈ T, ε j ω = c j} := by
      ext ω
      simp [and_assoc]
    rw [hset, ih ((subset_insert a T).trans hTs) (fun j hj ↦ hc j (mem_insert_of_mem hj)) a _
      ((F.mono hka.le _ hB).inter hsign) ha, hfirst,
      card_insert_of_notMem fun h ↦ (ha a h).false, pow_succ]
    ring

/-- The signs `±1` on `T` described by a point `δ` of the sign cube of `T`, extended by `1`. -/
private def cubeSign (T : Finset ℤ) (δ : T → ℤˣ) (j : ℤ) : ℝ :=
  if h : j ∈ T then ((δ ⟨j, h⟩ : ℤ) : ℝ) else 1

private theorem cubeSign_of_mem {T : Finset ℤ} (δ : T → ℤˣ) {j : ℤ} (h : j ∈ T) :
    cubeSign T δ j = ((δ ⟨j, h⟩ : ℤ) : ℝ) := by
  simp [cubeSign, h]

private theorem cubeSign_eq_one_or_eq_neg_one (T : Finset ℤ) (δ : T → ℤˣ) (j : ℤ) :
    cubeSign T δ j = 1 ∨ cubeSign T δ j = -1 := by
  unfold cubeSign
  split_ifs
  · rcases Int.units_eq_one_or (δ ⟨j, ‹_›⟩) with h | h <;> simp [h]
  · exact Or.inl rfl

private theorem cubeSign_neg {T : Finset ℤ} (δ : T → ℤˣ) (j : ℤ) (h : j ∈ T) :
    cubeSign T (-δ) j = -cubeSign T δ j := by
  simp [cubeSign_of_mem _ h]

/-- **Decomposition along the sign cube.** If a function `G` takes the value `g δ` wherever the
signs on `T` are given by the point `δ` of the sign cube, then its integral over `A` is the sum of
the values `g δ` weighted by the measures of the corresponding parts of `A`. -/
private theorem setLIntegral_eq_sum_mul_measure (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ) {T : Finset ℤ}
    (hTs : T ⊆ s) {A : Set Ω} (G : Ω → ℝ≥0∞) (g : (T → ℤˣ) → ℝ≥0∞)
    (hG : ∀ δ ω, (∀ j ∈ T, ε j ω = cubeSign T δ j) → G ω = g δ) :
    ∫⁻ ω in A, G ω ∂μ = ∑ δ, g δ * μ (A ∩ {ω | ∀ j ∈ T, ε j ω = cubeSign T δ j}) := by
  set C : (T → ℤˣ) → Set Ω := fun δ ↦ {ω | ∀ j ∈ T, ε j ω = cubeSign T δ j}
  have hC (δ : T → ℤˣ) : MeasurableSet (C δ) := by
    simp only [C, Set.ofPred_forall]
    exact .biInter T.countable_toSet fun j _ ↦
      ((hε j).mono (F.le j)).measurable (measurableSet_singleton _)
  -- Almost every point lies in exactly one of the sets `C δ`.
  have hpm : ∀ᵐ ω ∂μ, ∀ j ∈ T, ε j ω = 1 ∨ ε j ω = -1 :=
    (Filter.eventually_all_finset T).2 fun j hj ↦
      Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw j (hTs hj)).map_eq
  have hae : G =ᵐ[μ.restrict A] fun ω ↦ ∑ δ, (C δ).indicator (fun _ ↦ g δ) ω := by
    refine ae_restrict_of_ae (hpm.mono fun ω hω ↦ ?_)
    let δ₀ : T → ℤˣ := fun j ↦ if ε j ω = 1 then 1 else -1
    dsimp only
    have hmem : ω ∈ C δ₀ := fun j hj ↦ by
      rw [cubeSign_of_mem _ hj]
      rcases hω j hj with h | h <;> norm_num [δ₀, h]
    rw [sum_eq_single δ₀ (fun δ _ hδ ↦ Set.indicator_of_notMem (fun hδω ↦ hδ (funext fun j ↦ ?_))
      _) (by simp), Set.indicator_of_mem hmem, hG δ₀ ω hmem]
    have h := (hδω j j.property).symm.trans (hmem j j.property)
    rw [cubeSign_of_mem _ j.property, cubeSign_of_mem _ j.property, Int.cast_inj] at h
    exact Units.ext h
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ fun δ _ ↦ measurable_const.indicator (hC δ)]
  refine sum_congr rfl fun δ _ ↦ ?_
  rw [lintegral_indicator_const (hC δ), Measure.restrict_apply (hC δ), Set.inter_comm]

/-- **Pairing a sign pattern with its negative.** For `A ∈ ℱₖ` and a set `T ⊆ s` of times
`≥ k`, the parts of `A` where the signs on `T` are `δ` and `-δ` together have measure
`2 μ(A) 2⁻ᵀ`. The sign at time `k` may depend on `A`, but it equals one of `±δₖ`. -/
private theorem measure_inter_add_measure_inter_neg (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A) {T : Finset ℤ} (hTs : T ⊆ s)
    (hkT : ∀ j ∈ T, k ≤ j) (δ : T → ℤˣ) :
    μ (A ∩ {ω | ∀ j ∈ T, ε j ω = cubeSign T δ j}) +
        μ (A ∩ {ω | ∀ j ∈ T, ε j ω = cubeSign T (-δ) j}) = 2 * (μ A * 2⁻¹ ^ T.card) := by
  have hcyl {T' : Finset ℤ} (hT' : T' ⊆ s) (δ' : T → ℤˣ) :=
    measure_inter_setOf_forall_eq hε hlaw hfut (c := cubeSign T δ') hT'
      (fun j _ ↦ cubeSign_eq_one_or_eq_neg_one T δ' j)
  by_cases hk : k ∈ T
  · -- Split off the sign at time `k`, which is known on `ℱₖ`.
    set T' := T.erase k
    have hlt : ∀ j ∈ T', k < j := fun j hj ↦
      lt_of_le_of_ne (hkT j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    have hsplit (c : ℤ → ℝ) : A ∩ {ω | ∀ j ∈ T, ε j ω = c j} =
        (A ∩ {ω | ε k ω = c k}) ∩ {ω | ∀ j ∈ T', ε j ω = c j} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hωA, h⟩
        exact ⟨⟨hωA, h k hk⟩, fun j hj ↦ h j (mem_of_mem_erase hj)⟩
      · rintro ⟨⟨hωA, hωk⟩, h⟩
        refine ⟨hωA, fun j hj ↦ ?_⟩
        rcases eq_or_ne j k with rfl | hjk
        · exact hωk
        · exact h j (mem_erase.2 ⟨hjk, hj⟩)
    have hsign (c : ℝ) : MeasurableSet[F k] {ω | ε k ω = c} :=
      (hε k).measurable (measurableSet_singleton _)
    have hT' : T' ⊆ s := (erase_subset k T).trans hTs
    rw [hsplit, hsplit, hcyl hT' δ k _ (hA.inter (hsign _)) hlt,
      hcyl hT' (-δ) k _ (hA.inter (hsign _)) hlt, cubeSign_neg δ k hk, ← add_mul,
      (hlaw k (hTs hk)).measure_inter_add_measure_inter_neg_of_rademacherMeasure (F.le k _ hA)
        (cubeSign_eq_one_or_eq_neg_one T δ k), card_erase_of_mem hk]
    -- `2 · 2⁻¹ ^ |T| = 2⁻¹ ^ (|T| - 1)` since `k ∈ T`.
    obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by have := card_pos.2 ⟨k, hk⟩; omega⟩
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [hn, Nat.add_sub_cancel, pow_succ]
    calc μ A * 2⁻¹ ^ n = μ A * 2⁻¹ ^ n * (2 * 2⁻¹) := by rw [h2, mul_one]
      _ = 2 * (μ A * (2⁻¹ ^ n * 2⁻¹)) := by ring
  · have hlt : ∀ j ∈ T, k < j := fun j hj ↦ lt_of_le_of_ne (hkT j hj) fun h ↦ hk (h ▸ hj)
    rw [hcyl hTs δ k A hA hlt, hcyl hTs (-δ) k A hA hlt, two_mul]

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Moments of a block of a Rademacher sum on a conditioning set.** Let the signs `ε` be
adapted to `ℱ` with Rademacher laws on `s`, and let the signs of `s` after each time `k` be
independent of `ℱₖ`. For `A ∈ ℱₖ`, a set `T ⊆ s` of times `≥ k` and `0 ≤ q`,

`∫_A ‖∑ j ∈ T, εⱼ xⱼ‖ ^ q = μ(A) K_q(x|T) ^ q`.

So on every conditioning set of time `k` the block of the Rademacher sum that starts at time `k`
has the same moments as the unconditioned Rademacher sum of its vectors. -/
theorem setLIntegral_enorm_sum_smul_rpow_eq_mul_rademacherMoment (hε : StronglyAdapted F ε)
    (hlaw : ∀ j ∈ s, HasLaw (ε j) Probability.rademacherMeasure μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (ε j) inferInstance)
      (F k) μ)
    {k : ℤ} {A : Set Ω} (hA : MeasurableSet[F k] A) {T : Finset ℤ} (hTs : T ⊆ s)
    (hkT : ∀ j ∈ T, k ≤ j) (x : ℤ → E) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω in A, ‖∑ j ∈ T, ε j ω • x j‖ₑ ^ q ∂μ =
      μ A * ENNReal.ofReal (rademacherMoment q fun j : T ↦ x j) ^ q := by
  set g : (T → ℤˣ) → ℝ≥0∞ := fun δ ↦ ‖∑ j, δ j • x j‖ₑ ^ q
  set a : (T → ℤˣ) → ℝ≥0∞ := fun δ ↦ μ (A ∩ {ω | ∀ j ∈ T, ε j ω = cubeSign T δ j})
  have hdecomp : ∫⁻ ω in A, ‖∑ j ∈ T, ε j ω • x j‖ₑ ^ q ∂μ = ∑ δ, g δ * a δ := by
    refine setLIntegral_eq_sum_mul_measure hε hlaw hTs _ g fun δ ω hω ↦ ?_
    rw [← sum_coe_sort T]
    refine congrArg (‖·‖ₑ ^ q) (sum_congr rfl fun j _ ↦ ?_)
    rw [hω j j.property, cubeSign_of_mem _ j.property, Int.cast_smul_eq_zsmul, Units.smul_def]
  -- Pairing each sign pattern with its negative: `g` is even and `a δ + a (-δ)` is constant.
  have hg (δ : T → ℤˣ) : g (-δ) = g δ := by
    simp only [g, Pi.neg_apply, Units.neg_smul, sum_neg_distrib, eNorm_neg]
  have hpair : 2 * ∑ δ, g δ * a δ = 2 * (μ A * 2⁻¹ ^ T.card * ∑ δ, g δ) := by
    calc 2 * ∑ δ, g δ * a δ = ∑ δ, g δ * a δ + ∑ δ, g (-δ) * a (-δ) := by
          rw [two_mul]
          exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.neg (T → ℤˣ)) (fun δ ↦ g δ * a δ)).symm
      _ = ∑ δ, g δ * (2 * (μ A * 2⁻¹ ^ T.card)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun δ _ ↦ ?_
          rw [hg, ← mul_add]
          exact congrArg (g δ * ·) (measure_inter_add_measure_inter_neg hε hlaw hfut hA hTs hkT δ)
      _ = 2 * (μ A * 2⁻¹ ^ T.card * ∑ δ, g δ) := by
          rw [← sum_mul]
          ring
  rw [hdecomp, (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hpair, mul_assoc,
    ofReal_rademacherMoment_rpow _ hq, Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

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

end TauCeti
