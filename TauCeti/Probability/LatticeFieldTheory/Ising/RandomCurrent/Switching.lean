/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Representation

import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# The switching lemma for random currents

For a ferromagnetic coupling, the *switching lemma* moves the sources of one of two currents to the
other: for sets `A`, `B` of sites and a function `F` of a current with values in `[0, ∞]`,
`∑_{∂n₁ = A, ∂n₂ = B} F(n₁ + n₂) w(n₁) w(n₂)` is the sum of `F(n₁ + n₂) w(n₁) w(n₂)` over the pairs
with `∂n₁ = A ∆ B` and `∂n₂ = ∅` for which `n₁ + n₂` admits a current `m ≤ n₁ + n₂` with sources
`B`. It turns products of Ising correlations into probabilities for a pair of independent currents,
and gives Griffiths' second inequality.

Both sides are sums over the total current `N = n₁ + n₂`. For given `N`, the weight `w(n₁) w(n₂)` is
`w(N)` times a product of binomial coefficients, and the sums of these over `n₂ ≤ N` with
`∂n₂ = B` and with `∂n₂ = ∅` agree by `sum_multiIndexChoose_sources_eq`.

## Main declarations

* `switching_lemma`: the switching lemma. It is the case `S = Set.univ` of
  `switching_lemma_indicator`, where the second current is carried by a set `S` of pairs, the
  coupling is nonnegative on `S`, and the current with sources `B` is sought below the part of
  `n₁ + n₂` on `S`.
* `TauCeti.LatticeFieldTheory.currentLaw J D`: the law `P^D` of a random current with sources `D`,
  with mass `w_J(n) / Z_D` at each `n` with `∂n = D`. It is a probability measure when `0 < Z_D`
  (`isProbabilityMeasure_currentLaw`).
* `integral_prod_mul_integral_prod_eq_mul_currentLaw`: the probability form
  `⟨σ_A⟩ ⟨σ_B⟩ = ⟨σ_{A ∆ B}⟩ P^{A ∆ B, ∅}(n₁ + n₂ ∈ 𝓕_B)`.
* `integral_prod_mul_integral_prod_le`: Griffiths' second inequality for Ising spins,
  `⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_{A ∆ B}⟩`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Lemma 3.3 and (3.6)–(3.9).
* The switching lemma with a restricted second current is adapted from LML
  (https://github.com/anhhuyalex/LML at commit b7f89bbbaba0620760fb5964cbea4b02acacbdae,
  Apache 2.0), file `LeanMachineLearning/ForMathlib/Probability/Gibbs/RandomCurrent.lean`.
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal symmDiff

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

/-! ### The switching lemma -/

open scoped Classical in
/-- The part of a sum over pairs of currents with a given total current `N`, in terms of binomial
coefficients. The second current is carried by the set `S` of pairs, on which the coupling is
nonnegative. -/
private theorem sum_Iic_mul_ofReal_currentWeight (S : Set (Sym2 V))
    (hJ : ∀ e : Edge V, e.val ∈ S → 0 ≤ J e) (A B : Finset V) (N : Current V) (c : ℝ≥0∞) :
    ∑ m ∈ Iic N, (if sources (N - m) = A ∧ sources m = B then
        c * ENNReal.ofReal (currentWeight J (N - m)) *
          ENNReal.ofReal (currentWeight (S.indicator J) m) else 0) =
      if sources N = A ∆ B then c * ENNReal.ofReal (currentWeight J N) *
        ((∑ m ∈ Iic ((Subtype.val ⁻¹' S).indicator N) with sources m = B,
          multiIndexChoose ((Subtype.val ⁻¹' S).indicator N) m : ℕ) : ℝ≥0∞) else 0 := by
  set N' : Current V := (Subtype.val ⁻¹' S).indicator N with hN'
  have hN'N : N' ≤ N := Set.indicator_le_self _ _
  have hle {m : Current V} (hm : m ≤ N) : m ≤ N' ↔ ∀ e : Edge V, m e ≠ 0 → e.val ∈ S := by
    refine forall_congr' fun e ↦ ?_
    by_cases he : e.val ∈ S <;> simp [hN', he, hm e]
  have hchoose {m : Current V} (hm : m ≤ N') : multiIndexChoose N m = multiIndexChoose N' m := by
    simp only [multiIndexChoose_def]
    refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : e.val ∈ S
    · simp [hN', he]
    · have h₀ : m e = 0 := by simpa [hN', Set.indicator, he] using hm e
      simp [h₀]
  have hweight {m : Current V} (hm : m ≤ N') :
      ENNReal.ofReal (currentWeight J (N - m)) * ENNReal.ofReal (currentWeight J m) =
        ENNReal.ofReal (currentWeight J N) * (multiIndexChoose N' m : ℝ≥0∞) := by
    have hm₀ : 0 ≤ currentWeight J m := by
      have h := currentWeight_nonneg (J := S.indicator J)
        (fun e ↦ Set.indicator_apply_nonneg (hJ e)) m
      rwa [currentWeight_indicator, ite_eq_left ((hle (hm.trans hN'N)).1 hm)] at h
    have hw := currentWeight_mul_currentWeight J (N - m) m
    rw [tsub_add_cancel_of_le (hm.trans hN'N), hchoose hm] at hw
    rw [← ENNReal.ofReal_mul' hm₀, hw, ENNReal.ofReal_mul' (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  calc _ = ∑ m ∈ Iic N, if sources N = A ∆ B then (if m ≤ N' then (if sources m = B then
          c * ENNReal.ofReal (currentWeight J N) *
            (multiIndexChoose N' m : ℝ≥0∞) else 0) else 0) else 0 := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hm' := mem_Iic.1 hm
        simp only [sources_sub_eq_and_iff hm', ite_and, currentWeight_indicator, ← hle hm']
        split_ifs with h₁ h₂ h₃
        · rw [mul_assoc, hweight h₃, mul_assoc]
        all_goals simp
    _ = _ := by
        have hsub : Iic N' = {m ∈ Iic N | m ≤ N'} := by
          ext m
          simpa using fun hm : m ≤ N' ↦ hm.trans hN'N
        split_ifs with h
        · rw [← sum_filter, ← hsub, ← sum_filter, ← mul_sum, Nat.cast_sum]
        · exact sum_const_zero

open scoped Classical in
/-- **The switching lemma with a restricted second current.** Let `S` be a set of pairs of sites,
and let the coupling `J` be nonnegative on `S`. Let `w⁺(n) = max(w_J(n), 0)`; if `J` is
ferromagnetic, this is the weight of `n`. For sets `A` and `B` of sites and a function `F` of a
current with values in `[0, ∞]`, the sum of `F(n₁ + n₂) w⁺(n₁) w⁺(n₂)` over the
currents `n₁` with sources `A` and the currents `n₂` carried by `S` with sources `B` is the same sum
over the pairs with `∂n₁ = A ∆ B` and `∂n₂ = ∅` for which the part of `n₁ + n₂` on `S` admits a
current `m` below it with sources `B`. The condition that `S` carries `n₂` is
expressed through the coupling `S.indicator J`, see `currentWeight_indicator`. -/
theorem switching_lemma_indicator (S : Set (Sym2 V))
    (hJ : ∀ e : Edge V, e.val ∈ S → 0 ≤ J e) (A B : Finset V) (F : Current V → ℝ≥0∞) :
    ∑' (n₁ : Current V) (n₂ : Current V), (if sources n₁ = A ∧ sources n₂ = B then
        F (n₁ + n₂) * ENNReal.ofReal (currentWeight J n₁) *
          ENNReal.ofReal (currentWeight (S.indicator J) n₂) else 0) =
      ∑' (n₁ : Current V) (n₂ : Current V), (if sources n₁ = A ∆ B ∧ sources n₂ = ∅ ∧
          (Subtype.val ⁻¹' S).indicator (n₁ + n₂) ∈ subcurrentEvent B then
        F (n₁ + n₂) * ENNReal.ofReal (currentWeight J n₁) *
          ENNReal.ofReal (currentWeight (S.indicator J) n₂) else 0) := by
  rw [tsum_tsum_eq_tsum_sum_Iic, tsum_tsum_eq_tsum_sum_Iic]
  refine tsum_congr fun N ↦ ?_
  have hN (m) (hm : m ∈ Iic N) : N - m + m = N := tsub_add_cancel_of_le (mem_Iic.1 hm)
  have hL := sum_Iic_mul_ofReal_currentWeight S hJ A B N (F N)
  have hR := sum_Iic_mul_ofReal_currentWeight S hJ (A ∆ B) ∅ N (F N)
  rw [← bot_eq_empty, symmDiff_bot, bot_eq_empty] at hR
  rw [sum_congr rfl fun m hm ↦ by rw [hN m hm], hL]
  by_cases hB : (Subtype.val ⁻¹' S).indicator N ∈ subcurrentEvent B
  · rw [sum_multiIndexChoose_sources_eq hB, ← hR]
    exact sum_congr rfl fun m hm ↦ by simp only [hN m hm, hB, and_true]
  · -- without a current `m` below `N` on `S` with sources `B`, both sides vanish
    have hempty : ({m ∈ Iic ((Subtype.val ⁻¹' S).indicator N) | sources m = B} :
        Finset (Current V)) = ∅ :=
      filter_eq_empty_iff.2 fun m hm hmB ↦ hB (mem_subcurrentEvent.2 ⟨m, mem_Iic.1 hm, hmB⟩)
    rw [hempty, sum_empty, Nat.cast_zero, mul_zero, ite_self]
    exact (sum_eq_zero fun m hm ↦ by simp only [hN m hm, hB, and_false, ite_false]).symm

open scoped Classical in
/-- **The switching lemma.** For a ferromagnetic coupling `J`, sets `A` and `B` of sites and a
function `F` of a current with values in `[0, ∞]`,
`∑_{∂n₁ = A, ∂n₂ = B} F(n₁ + n₂) w(n₁) w(n₂)` is the same sum over the pairs with `∂n₁ = A ∆ B` and
`∂n₂ = ∅` for which `n₁ + n₂` admits a current `m ≤ n₁ + n₂` with sources `B`. -/
theorem switching_lemma (hJ : ∀ e : Edge V, 0 ≤ J e) (A B : Finset V) (F : Current V → ℝ≥0∞) :
    ∑' (n₁ : Current V) (n₂ : Current V), (if sources n₁ = A ∧ sources n₂ = B then
        F (n₁ + n₂) * ENNReal.ofReal (currentWeight J n₁) *
          ENNReal.ofReal (currentWeight J n₂) else 0) =
      ∑' (n₁ : Current V) (n₂ : Current V),
        (if sources n₁ = A ∆ B ∧ sources n₂ = ∅ ∧ n₁ + n₂ ∈ subcurrentEvent B then
          F (n₁ + n₂) * ENNReal.ofReal (currentWeight J n₁) *
            ENNReal.ofReal (currentWeight J n₂) else 0) := by
  simpa only [Set.preimage_univ, Set.indicator_univ] using
    switching_lemma_indicator Set.univ (fun e _ ↦ hJ e) A B F

/-! ### The law of a random current -/

/-- For a ferromagnetic coupling, the sum `Z_D` over currents in `[0, ∞]`. -/
theorem tsum_ite_sources_ofReal_currentWeight (hJ : ∀ e : Edge V, 0 ≤ J e) (D : Finset V) :
    ∑' n : Current V, (if sources n = D then ENNReal.ofReal (currentWeight J n) else 0) =
      ENNReal.ofReal (sourcePartitionFunction J D) := by
  rw [sourcePartitionFunction_def, ENNReal.ofReal_tsum_of_nonneg
    (ite_sources_currentWeight_nonneg hJ D) (summable_ite_sources_currentWeight J D)]
  exact tsum_congr fun n ↦ by split_ifs <;> simp

/-- The law `P^D` of a random current with sources `D`: for a ferromagnetic coupling with
`0 < Z_D`, the probability measure with mass `w_J(n) / Z_D` at each current `n` with sources `D`.
For a ferromagnetic coupling with `Z_D = 0` it is the zero measure (`currentLaw_eq_zero`). For other
couplings the negative weights are replaced by `0`, and the measure has no probabilistic meaning. -/
def currentLaw (J : Sym2 V → ℝ) (D : Finset V) : Measure (Current V) :=
  (ENNReal.ofReal (sourcePartitionFunction J D))⁻¹ • Measure.sum fun n ↦
    (if sources n = D then ENNReal.ofReal (currentWeight J n) else 0) • Measure.dirac n

instance (J : Sym2 V → ℝ) (D : Finset V) : SFinite (currentLaw J D) := by
  rw [currentLaw]
  infer_instance

/-- Integration against the law of a random current. -/
theorem lintegral_currentLaw (J : Sym2 V → ℝ) (D : Finset V) (f : Current V → ℝ≥0∞) :
    ∫⁻ n, f n ∂currentLaw J D = (ENNReal.ofReal (sourcePartitionFunction J D))⁻¹ *
      ∑' n, (if sources n = D then ENNReal.ofReal (currentWeight J n) else 0) * f n := by
  rw [currentLaw, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The mass of a current `n` under `P^D` is `w_J(n) / Z_D` if `n` has sources `D`, and `0`
otherwise. -/
theorem currentLaw_singleton (J : Sym2 V → ℝ) (D : Finset V) (n : Current V) :
    currentLaw J D {n} = if sources n = D then
      ENNReal.ofReal (currentWeight J n) / ENNReal.ofReal (sourcePartitionFunction J D) else 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton n), lintegral_currentLaw,
    tsum_eq_single n fun m hm ↦ by simp [hm]]
  split_ifs <;> simp [ENNReal.div_eq_inv_mul]

/-- For a ferromagnetic coupling, the law `P^D` of a random current with sources `D` is a
probability measure when `Z_D` is positive. See `sourcePartitionFunction_pos_iff` for a criterion,
and `sourcePartitionFunction_empty_pos` for `D = ∅`. -/
theorem isProbabilityMeasure_currentLaw (hJ : ∀ e : Edge V, 0 ≤ J e) {D : Finset V}
    (hD : 0 < sourcePartitionFunction J D) : IsProbabilityMeasure (currentLaw J D) := by
  refine ⟨?_⟩
  have h := lintegral_currentLaw J D fun _ ↦ 1
  simp only [mul_one, tsum_ite_sources_ofReal_currentWeight hJ D, lintegral_one] at h
  rw [h, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hD).ne' ENNReal.ofReal_ne_top]

/-- For a ferromagnetic coupling with `Z_D = 0`, the law `P^D` is the zero measure. -/
theorem currentLaw_eq_zero (hJ : ∀ e : Edge V, 0 ≤ J e) {D : Finset V}
    (hD : sourcePartitionFunction J D = 0) : currentLaw J D = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← lintegral_one, lintegral_currentLaw]
  simp only [mul_one, tsum_ite_sources_ofReal_currentWeight hJ D, hD, ENNReal.ofReal_zero, mul_zero]

/-- Under the law `P^D`, almost every current has sources `D`. -/
theorem ae_sources_eq_currentLaw (J : Sym2 V → ℝ) (D : Finset V) :
    ∀ᵐ n ∂currentLaw J D, sources n = D := by
  refine Measure.ae_smul_measure (Measure.ae_sum_iff.2 fun n ↦ ?_) _
  split_ifs with h
  · refine Measure.ae_smul_measure ?_ _
    rwa [ae_dirac_eq, Filter.eventually_pure]
  · simp

/-! ### Products of Ising correlations -/

/-- Expectations of `[0, ∞]`-valued functions of two independent random currents. -/
private theorem lintegral_prod_currentLaw (A B : Finset V) (f : Current V × Current V → ℝ≥0∞) :
    ∫⁻ p, f p ∂(currentLaw J A).prod (currentLaw J B) =
      (ENNReal.ofReal (sourcePartitionFunction J A))⁻¹ *
        (ENNReal.ofReal (sourcePartitionFunction J B))⁻¹ *
          ∑' (n₁ : Current V) (n₂ : Current V), if sources n₁ = A ∧ sources n₂ = B then
            f (n₁, n₂) * ENNReal.ofReal (currentWeight J n₁) *
              ENNReal.ofReal (currentWeight J n₂) else 0 := by
  rw [lintegral_prod _ (Measurable.of_discrete).aemeasurable, lintegral_currentLaw, mul_assoc]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n₁ ↦ ?_
  rw [lintegral_currentLaw, mul_left_comm]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n₂ ↦ ?_
  split_ifs <;> simp_all [mul_comm, mul_left_comm]

/-- For ferromagnetic couplings `J` and `K`, the product `Z_A(J) Z_B(K)` in `[0, ∞]` is the sum of
`w_J(n₁) w_K(n₂)` over the pairs of currents with `∂n₁ = A` and `∂n₂ = B`. -/
theorem ofReal_sourcePartitionFunction_mul_ofReal {K : Sym2 V → ℝ} (hJ : ∀ e : Edge V, 0 ≤ J e)
    (hK : ∀ e : Edge V, 0 ≤ K e) (A B : Finset V) :
    ENNReal.ofReal (sourcePartitionFunction J A) * ENNReal.ofReal (sourcePartitionFunction K B) =
      ∑' (n₁ : Current V) (n₂ : Current V), if sources n₁ = A ∧ sources n₂ = B then
        ENNReal.ofReal (currentWeight J n₁) * ENNReal.ofReal (currentWeight K n₂) else 0 := by
  rw [← tsum_ite_sources_ofReal_currentWeight hJ A, ← tsum_ite_sources_ofReal_currentWeight hK B,
    ← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left, ite_zero_mul_ite_zero]

/-- The product `Z_A Z_B` as a sum over pairs of currents, after switching: for a ferromagnetic
coupling, `Z_A Z_B` is the sum of `w(n₁) w(n₂)` over the pairs of currents with `∂n₁ = A ∆ B`,
`∂n₂ = ∅` for which `n₁ + n₂` admits a current `m ≤ n₁ + n₂` with sources `B`. -/
private theorem ofReal_mul_eq_tsum (hJ : ∀ e : Edge V, 0 ≤ J e) (A B : Finset V) :
    ENNReal.ofReal (sourcePartitionFunction J A) * ENNReal.ofReal (sourcePartitionFunction J B) =
      ∑' (n₁ : Current V) (n₂ : Current V), if sources n₁ = A ∆ B ∧ sources n₂ = ∅ then
        (subcurrentEvent B).indicator 1 (n₁ + n₂) * ENNReal.ofReal (currentWeight J n₁) *
          ENNReal.ofReal (currentWeight J n₂) else 0 := by
  classical
  have h := switching_lemma hJ A B 1
  simp only [Pi.one_apply, one_mul] at h
  rw [ofReal_sourcePartitionFunction_mul_ofReal hJ hJ, h]
  refine tsum_congr fun n₁ ↦ tsum_congr fun n₂ ↦ ?_
  by_cases hB : n₁ + n₂ ∈ subcurrentEvent B
  · simp only [hB, and_true, Set.indicator_of_mem hB, Pi.one_apply, one_mul]
  · simp only [hB, and_false, ite_false, Set.indicator_of_notMem hB, zero_mul, ite_self]

/-- For a ferromagnetic coupling, `Z_A Z_B ≤ Z_{A ∆ B} Z_∅`. -/
theorem sourcePartitionFunction_mul_le (hJ : ∀ e : Edge V, 0 ≤ J e) (A B : Finset V) :
    sourcePartitionFunction J A * sourcePartitionFunction J B ≤
      sourcePartitionFunction J (A ∆ B) * sourcePartitionFunction J ∅ := by
  have hnn := sourcePartitionFunction_nonneg hJ
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hnn _) (hnn _)), ENNReal.ofReal_mul (hnn _),
    ENNReal.ofReal_mul (hnn _), ofReal_mul_eq_tsum hJ A B,
    ofReal_sourcePartitionFunction_mul_ofReal hJ hJ]
  refine tsum_le_tsum fun n₁ ↦ tsum_le_tsum fun n₂ ↦ ?_
  split_ifs
  · exact mul_le_mul_left (mul_le_of_le_one_left'
      (Set.indicator_le_self (subcurrentEvent B) (1 : Current V → ℝ≥0∞) _)) _
  · exact le_rfl

/-- **The switching lemma in probabilistic form.** For a ferromagnetic coupling, the
product `⟨σ_A⟩ ⟨σ_B⟩` of Ising correlations is `⟨σ_{A ∆ B}⟩` times the probability that `n₁ + n₂`
admits a current `m ≤ n₁ + n₂` with sources `B`, for independent random currents `n₁` with sources
`A ∆ B` and `n₂` without sources. If `Z_{A ∆ B} = 0`, then `currentLaw J (A ∆ B)` is the zero
measure, and both sides are `0`. -/
theorem integral_prod_mul_integral_prod_eq_mul_currentLaw (hJ : ∀ e : Edge V, 0 ≤ J e)
    (A B : Finset V) :
    (∫ σ, ∏ x ∈ A, σ x ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, ∏ x ∈ B, σ x ∂gibbsMeasure J rademacherMeasure =
      (∫ σ, ∏ x ∈ A ∆ B, σ x ∂gibbsMeasure J rademacherMeasure) *
        ((currentLaw J (A ∆ B)).prod (currentLaw J ∅)).real
          {p | p.1 + p.2 ∈ subcurrentEvent B} := by
  have h₀ := sourcePartitionFunction_empty_pos J
  rcases (sourcePartitionFunction_nonneg hJ (A ∆ B)).eq_or_lt with hAB | hAB
  · have hle := sourcePartitionFunction_mul_le hJ A B
    rw [← hAB, zero_mul] at hle
    have hz := hle.antisymm (mul_nonneg (sourcePartitionFunction_nonneg hJ A)
      (sourcePartitionFunction_nonneg hJ B))
    simp only [integral_prod_gibbsMeasure_rademacherMeasure]
    rw [div_mul_div_comm, hz, ← hAB, zero_div, zero_div, zero_mul]
  have hind (n₁ n₂ : Current V) :
      {p : Current V × Current V | p.1 + p.2 ∈ subcurrentEvent B}.indicator
        (1 : Current V × Current V → ℝ≥0∞) (n₁, n₂) =
          (subcurrentEvent B).indicator 1 (n₁ + n₂) :=
    Set.indicator_comp_right (fun p : Current V × Current V ↦ p.1 + p.2) (g := 1)
  have hP : (currentLaw J (A ∆ B)).prod (currentLaw J ∅) {p | p.1 + p.2 ∈ subcurrentEvent B} =
      (ENNReal.ofReal (sourcePartitionFunction J (A ∆ B)))⁻¹ *
        (ENNReal.ofReal (sourcePartitionFunction J ∅))⁻¹ *
          (ENNReal.ofReal (sourcePartitionFunction J A) *
            ENNReal.ofReal (sourcePartitionFunction J B)) := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_prod_currentLaw,
      ofReal_mul_eq_tsum hJ]
    simp only [hind]
  rw [measureReal_def, hP]
  simp only [integral_prod_gibbsMeasure_rademacherMeasure, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sourcePartitionFunction_nonneg hJ _)]
  field_simp

/-- **Griffiths' second inequality for Ising spins.** For a ferromagnetic coupling,
`⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_{A ∆ B}⟩`, where `σ_{A ∆ B} = σ_A σ_B` for spins `±1`. -/
theorem integral_prod_mul_integral_prod_le (hJ : ∀ e : Edge V, 0 ≤ J e) (A B : Finset V) :
    (∫ σ, ∏ x ∈ A, σ x ∂gibbsMeasure J rademacherMeasure) *
        ∫ σ, ∏ x ∈ B, σ x ∂gibbsMeasure J rademacherMeasure ≤
      ∫ σ, ∏ x ∈ A ∆ B, σ x ∂gibbsMeasure J rademacherMeasure := by
  have h₀ := sourcePartitionFunction_empty_pos J
  simp only [integral_prod_gibbsMeasure_rademacherMeasure]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h₀, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sourcePartitionFunction_mul_le hJ A B) h₀.le

end TauCeti.LatticeFieldTheory
