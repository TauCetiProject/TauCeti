/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import TauCeti.MeasureTheory.Integral.Selberg.Basic

/-!
# The Jacobi beta ensemble

For real parameters `β ≥ 0` and `a, b > -1` and a size `n`, the Jacobi beta ensemble is the
probability measure on `Fin n → ℝ` whose density with respect to Lebesgue measure is proportional
to the weight

`∏ᵢ 1_{0 < xᵢ < 1} xᵢ ^ a (1 - xᵢ) ^ b ∏_{i<j} |xᵢ - xⱼ| ^ β`

(Forrester, *Log-Gases and Random Matrices*, Chapter 3). Its partition function is Selberg's
integral, a product of Gamma functions
(`TauCeti.Probability.jacobiBetaPartition_eq_prod_Gamma`), so the ensemble is a probability measure
with an explicit density.

It is the eigenvalue law of the ratio `(A + B) ^ (-1/2) A (A + B) ^ (-1/2)` of two independent
Gaussian Gram matrices `A = X Xᴴ` and `B = Y Yᴴ`, with `β = 1` for real and `β = 2` for complex
entries (`TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal` and
`TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex`). For `n = 1` it is
the Beta law `ProbabilityTheory.betaMeasure (a + 1) (b + 1)`.

The permutation invariance, the mass `1 / n!` of the strictly decreasing chamber and the laws of
symmetric statistics are those of the ensembles with a general one-particle weight, in
`TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody`.

## Main definitions

* `TauCeti.Probability.jacobiOneBodyWeight`: the one-particle weight
  `1_{0 < t < 1} t ^ a (1 - t) ^ b`.
* `TauCeti.Probability.jacobiBetaPartition`: the partition function.
* `TauCeti.Probability.jacobiBetaEnsemble`: the ensemble.

## Main results

* `TauCeti.Probability.jacobiBetaPartition_eq_prod_Gamma`: the partition function.
* `TauCeti.Probability.jacobiBetaPartition_beta_one_eq_prod_Gamma` and
  `TauCeti.Probability.jacobiBetaPartition_beta_two_eq_prod_factorial`: the same at `β = 1, 2`, in
  the parametrization by the dimensions of the Gaussian matrices.
* `TauCeti.Probability.isProbabilityMeasure_jacobiBetaEnsemble`.
* `TauCeti.Probability.ae_forall_mem_Ioo_jacobiBetaEnsemble`: the particles lie in `(0, 1)`.
* `TauCeti.Probability.smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity`: the
  density of the decreasing rearrangement of the particles.
* `TauCeti.Probability.jacobiBetaEnsemble_one_map_eval_zero`: the ensemble with one particle is a
  Beta law.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Chapters 3 and 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat

namespace TauCeti.Probability

variable {β a b : ℝ} {n : ℕ}

/-- The **one-particle Jacobi weight** `1_{0 < t < 1} t ^ a (1 - t) ^ b`. -/
def jacobiOneBodyWeight (a b : ℝ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator fun t ↦ t ^ a * (1 - t) ^ b

/-- Defining formula for `TauCeti.Probability.jacobiOneBodyWeight`. -/
theorem jacobiOneBodyWeight_def (a b : ℝ) :
    jacobiOneBodyWeight a b = (Ioo (0 : ℝ) 1).indicator fun t ↦ t ^ a * (1 - t) ^ b := (rfl)

/-- On the open unit interval the Jacobi weight is `t ^ a (1 - t) ^ b`. -/
theorem jacobiOneBodyWeight_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    jacobiOneBodyWeight a b t = t ^ a * (1 - t) ^ b :=
  indicator_of_mem ht _

/-- Off the open unit interval the Jacobi weight vanishes. -/
theorem jacobiOneBodyWeight_of_notMem {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    jacobiOneBodyWeight a b t = 0 :=
  indicator_of_notMem ht _

/-- The Jacobi weight is nonnegative. -/
theorem jacobiOneBodyWeight_nonneg (a b t : ℝ) : 0 ≤ jacobiOneBodyWeight a b t :=
  indicator_nonneg (fun s (hs : s ∈ Ioo (0 : ℝ) 1) ↦ mul_nonneg (rpow_nonneg hs.1.le _)
    (rpow_nonneg (sub_nonneg.2 hs.2.le) _)) t

/-- The Jacobi weight is measurable. -/
@[fun_prop]
theorem measurable_jacobiOneBodyWeight (a b : ℝ) : Measurable (jacobiOneBodyWeight a b) :=
  (by fun_prop : Measurable fun t : ℝ ↦ t ^ a * (1 - t) ^ b).indicator measurableSet_Ioo

/-- The **partition function** of the Jacobi beta ensemble, the integral of
`∏ᵢ 1_{0 < xᵢ < 1} xᵢ ^ a (1 - xᵢ) ^ b ∏_{i<j} |xᵢ - xⱼ| ^ β` over `Fin n → ℝ`. -/
def jacobiBetaPartition (β a b : ℝ) (n : ℕ) : ℝ :=
  oneBodyBetaPartition β (jacobiOneBodyWeight a b) n

/-- Defining formula for `TauCeti.Probability.jacobiBetaPartition`. -/
theorem jacobiBetaPartition_def (β a b : ℝ) (n : ℕ) :
    jacobiBetaPartition β a b n = oneBodyBetaPartition β (jacobiOneBodyWeight a b) n := (rfl)

/-- **Selberg's integral as a partition function**: for `β ≥ 0` and `a, b > -1` the partition
function of the Jacobi beta ensemble with `n` particles is
`∏_{j<n} Γ(a + 1 + j β / 2) Γ(b + 1 + j β / 2) Γ(1 + (j + 1) β / 2) /
  (Γ(a + b + 2 + (n + j - 1) β / 2) Γ(1 + β / 2))`. -/
theorem jacobiBetaPartition_eq_prod_Gamma (hβ : 0 ≤ β) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    jacobiBetaPartition β a b n = ∏ j ∈ Finset.range n,
      Real.Gamma (a + 1 + j * (β / 2)) * Real.Gamma (b + 1 + j * (β / 2)) *
        Real.Gamma (1 + (j + 1) * (β / 2)) /
          (Real.Gamma (a + b + 2 + (n + j - 1) * (β / 2)) * Real.Gamma (1 + β / 2)) := by
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have h := integral_selberg (neg_lt_iff_pos_add.1 ha) (neg_lt_iff_pos_add.1 hb)
    (div_nonneg hβ zero_le_two) n
  rw [show a + 1 + (b + 1) = a + b + 2 by ring] at h
  rw [← h, jacobiBetaPartition_def, oneBodyBetaPartition_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) fun x hx ↦ ?_]
  · refine setIntegral_congr_fun hs fun x hx ↦ ?_
    simp only [oneBodyBetaWeight_def, add_sub_cancel_right,
      jacobiOneBodyWeight_of_mem (hx _ trivial)]
    rw [mul_div_cancel₀ _ two_ne_zero]
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ Ioo (0 : ℝ) 1 := by simpa only [mem_univ_pi, not_forall] using hx
    rw [oneBodyBetaWeight_def,
      Finset.prod_eq_zero (Finset.mem_univ i) (jacobiOneBodyWeight_of_notMem hi),
      zero_mul]

/-- For `β ≥ 0` and `a, b > -1` the partition function of the Jacobi beta ensemble is positive. -/
theorem jacobiBetaPartition_pos (hβ : 0 ≤ β) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    0 < jacobiBetaPartition β a b n := by
  rw [jacobiBetaPartition_eq_prod_Gamma hβ ha hb]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hn : (1 : ℝ) ≤ n := mod_cast (Nat.zero_le j).trans_lt (Finset.mem_range.1 hj)
  have h1 : 0 ≤ j * (β / 2) := by positivity
  have h2 : 0 ≤ (n + j - 1) * (β / 2) :=
    mul_nonneg (by linarith [j.cast_nonneg (α := ℝ)]) (by positivity)
  have g1 := Real.Gamma_pos_of_pos (s := a + 1 + j * (β / 2)) (by linarith)
  have g2 := Real.Gamma_pos_of_pos (s := b + 1 + j * (β / 2)) (by linarith)
  have g3 := Real.Gamma_pos_of_pos (s := a + b + 2 + (n + j - 1) * (β / 2)) (by linarith)
  positivity

/-- **The normalization of the real Jacobi eigenvalue density.** For real degrees
`ν₁, ν₂ > p - 1` the partition function at `β = 1` with parameters `(ν₁ - p - 1) / 2` and
`(ν₂ - p - 1) / 2` is
`∏_{j<p} Γ((ν₁ - j) / 2) Γ((ν₂ - j) / 2) Γ(1 + (j + 1) / 2) / (Γ((ν₁ + ν₂ - j) / 2) Γ(3 / 2))`. -/
theorem jacobiBetaPartition_beta_one_eq_prod_Gamma {p : ℕ} {ν₁ ν₂ : ℝ} (h₁ : (p : ℝ) - 1 < ν₁)
    (h₂ : (p : ℝ) - 1 < ν₂) :
    jacobiBetaPartition 1 ((ν₁ - p - 1) / 2) ((ν₂ - p - 1) / 2) p =
      ∏ j ∈ Finset.range p, Real.Gamma ((ν₁ - j) / 2) * Real.Gamma ((ν₂ - j) / 2) *
        Real.Gamma (1 + (j + 1) / 2) / (Real.Gamma ((ν₁ + ν₂ - j) / 2) * Real.Gamma (3 / 2)) := by
  rw [jacobiBetaPartition_eq_prod_Gamma zero_le_one (by linarith) (by linarith)]
  -- The factors other than `Γ(1 + (j + 1) / 2)` appear in the opposite order.
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [← Finset.prod_range_reflect (fun j : ℕ ↦ Real.Gamma ((ν₁ - j) / 2)),
    ← Finset.prod_range_reflect (fun j : ℕ ↦ Real.Gamma ((ν₂ - j) / 2)),
    ← Finset.prod_range_reflect (fun j : ℕ ↦ Real.Gamma ((ν₁ + ν₂ - j) / 2))]
  have hcast {j : ℕ} (hj : j ∈ Finset.range p) : ((p - 1 - j : ℕ) : ℝ) = p - 1 - j := by
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by rw [hcast hj]; ring_nf
      · exact Finset.prod_congr rfl fun j hj ↦ by rw [hcast hj]; ring_nf
    · exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  · congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by rw [hcast hj]; ring_nf
    · exact Finset.prod_congr rfl fun j _ ↦ by norm_num

/-- **The normalization of the complex Jacobi eigenvalue density.** For natural numbers
`p ≤ ν₁, ν₂` the partition function at `β = 2` with parameters `ν₁ - p` and `ν₂ - p` is
`∏_{j<p} (ν₁ - p + j)! (ν₂ - p + j)! (j + 1)! / (ν₁ + ν₂ - p + j)!`. -/
theorem jacobiBetaPartition_beta_two_eq_prod_factorial {p ν₁ ν₂ : ℕ} (h₁ : p ≤ ν₁) (h₂ : p ≤ ν₂) :
    jacobiBetaPartition 2 (ν₁ - p) (ν₂ - p) p =
      ∏ j ∈ Finset.range p,
        ((ν₁ - p + j) ! * (ν₂ - p + j) ! * (j + 1) ! / (ν₁ + ν₂ - p + j) ! : ℝ) := by
  have h₁' : (p : ℝ) ≤ ν₁ := by exact_mod_cast h₁
  have h₂' : (p : ℝ) ≤ ν₂ := by exact_mod_cast h₂
  rw [jacobiBetaPartition_eq_prod_Gamma zero_le_two (by linarith) (by linarith),
    div_self two_ne_zero]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have e₁ : (ν₁ : ℝ) - p + 1 + j * 1 = ((ν₁ - p + j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub h₁]
    ring
  have e₂ : (ν₂ : ℝ) - p + 1 + j * 1 = ((ν₂ - p + j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub h₂]
    ring
  have e₃ : (1 : ℝ) + (j + 1) * 1 = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e₄ : (ν₁ : ℝ) - p + (ν₂ - p) + 2 + (p + j - 1) * 1 = ((ν₁ + ν₂ - p + j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (h₁.trans (Nat.le_add_right _ _)), Nat.cast_add]
    ring
  rw [e₁, e₂, e₃, e₄]
  simp only [Real.Gamma_nat_eq_factorial]
  rw [one_add_one_eq_two, Real.Gamma_two, mul_one]

/-- The **Jacobi beta ensemble** of size `n` with parameters `β`, `a` and `b`: the measure on
`Fin n → ℝ` whose density with respect to Lebesgue measure is
`∏ᵢ 1_{0 < xᵢ < 1} xᵢ ^ a (1 - xᵢ) ^ b ∏_{i<j} |xᵢ - xⱼ| ^ β` divided by
`TauCeti.Probability.jacobiBetaPartition β a b n`. It is a probability measure for `β ≥ 0` and
`a, b > -1` (`TauCeti.Probability.isProbabilityMeasure_jacobiBetaEnsemble`). -/
def jacobiBetaEnsemble (β a b : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  oneBodyBetaEnsemble β (jacobiOneBodyWeight a b) n

/-- Defining formula for `TauCeti.Probability.jacobiBetaEnsemble`. -/
theorem jacobiBetaEnsemble_def (β a b : ℝ) (n : ℕ) :
    jacobiBetaEnsemble β a b n = oneBodyBetaEnsemble β (jacobiOneBodyWeight a b) n := (rfl)

/-- For `β ≥ 0` and `a, b > -1` the Jacobi beta ensemble is a probability measure. -/
theorem isProbabilityMeasure_jacobiBetaEnsemble (hβ : 0 ≤ β) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    IsProbabilityMeasure (jacobiBetaEnsemble β a b n) :=
  isProbabilityMeasure_oneBodyBetaEnsemble (jacobiOneBodyWeight_nonneg a b)
    (jacobiBetaPartition_pos hβ ha hb n)

/-- The particles of the Jacobi beta ensemble almost surely lie in the open unit interval. -/
theorem ae_forall_mem_Ioo_jacobiBetaEnsemble (β a b : ℝ) (n : ℕ) :
    ∀ᵐ x ∂jacobiBetaEnsemble β a b n, ∀ i, x i ∈ Ioo (0 : ℝ) 1 :=
  ae_forall_mem_oneBodyBetaEnsemble (measurable_jacobiOneBodyWeight a b) fun _ ht ↦
    jacobiOneBodyWeight_of_notMem ht

/-- The particles of the Jacobi beta ensemble are almost surely distinct. -/
theorem ae_injective_jacobiBetaEnsemble (β a b : ℝ) (n : ℕ) :
    ∀ᵐ x ∂jacobiBetaEnsemble β a b n, Function.Injective x :=
  ae_injective_oneBodyBetaEnsemble _ _ _

/-- The Jacobi beta ensemble is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_jacobiBetaEnsemble (β a b : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (jacobiBetaEnsemble β a b n)
      (jacobiBetaEnsemble β a b n) :=
  measurePreserving_comp_perm_oneBodyBetaEnsemble _ _ _ σ

/-- For `β ≥ 0` and `a, b > -1` the Jacobi beta ensemble gives mass `1 / n!` to the strictly
decreasing chamber. -/
theorem jacobiBetaEnsemble_setOf_strictAnti (hβ : 0 ≤ β) (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    jacobiBetaEnsemble β a b n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have := isProbabilityMeasure_jacobiBetaEnsemble hβ ha hb n
  rw [jacobiBetaEnsemble_def] at this ⊢
  exact oneBodyBetaEnsemble_setOf_strictAnti _ _ _

/-- A permutation-invariant statistic has the same law under the Jacobi beta ensemble as under
`n!` times its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_jacobiBetaEnsemble (β a b : ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ℝ≥0∞) • (jacobiBetaEnsemble β a b n).restrict {x | StrictAnti x}).map F =
      (jacobiBetaEnsemble β a b n).map F :=
  map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble _ _ hF hFσ

/-- **The ordered Jacobi beta density.** The measure `n!` times the Jacobi beta ensemble on the
strictly decreasing chamber, the law of the decreasing rearrangement of its particles, has the
density `n! Z⁻¹ ∏ᵢ xᵢ ^ a (1 - xᵢ) ^ b ∏_{i<j} |xᵢ - xⱼ| ^ β` on the strictly decreasing tuples with
entries in `(0, 1)` and zero elsewhere, where
`Z = TauCeti.Probability.jacobiBetaPartition β a b n`. -/
theorem smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity (β a b : ℝ) (n : ℕ) :
    (n.factorial : ℝ≥0∞) • (jacobiBetaEnsemble β a b n).restrict {x | StrictAnti x} =
      volume.withDensity ({x : Fin n → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}.indicator
        fun x ↦ ENNReal.ofReal (n.factorial / jacobiBetaPartition β a b n *
          (∏ i, x i ^ a * (1 - x i) ^ b) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)) := by
  rw [jacobiBetaEnsemble_def, smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_eq_withDensity,
    ← jacobiBetaPartition_def]
  refine congrArg _ (funext fun x ↦ ?_)
  classical
  by_cases hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_apply, mem_ofPred_eq, hx, implies_true, and_true,
      jacobiOneBodyWeight_of_mem]
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [indicator_of_notMem (s := {x : Fin n → ℝ | StrictAnti x ∧ _}) (by exact fun h ↦ hx h.2)]
    refine indicator_apply_eq_zero.2 fun _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (jacobiOneBodyWeight_of_notMem hi), mul_zero,
      zero_mul,
      ENNReal.ofReal_zero]

/-- **The one-point Jacobi beta ensemble is a Beta law**: for `a, b > -1` and `n = 1` the ensemble
is `betaMeasure (a + 1) (b + 1)`, for every `β`. -/
theorem jacobiBetaEnsemble_one_map_eval_zero (β : ℝ) (ha : -1 < a) (hb : -1 < b) :
    (jacobiBetaEnsemble β a b 1).map (fun x ↦ x 0) = betaMeasure (a + 1) (b + 1) := by
  have hZ : ∫ t, jacobiOneBodyWeight a b t = beta (a + 1) (b + 1) := by
    have h := jacobiBetaPartition_eq_prod_Gamma le_rfl ha hb 1
    rw [jacobiBetaPartition_def, oneBodyBetaPartition_one] at h
    rw [h, beta]
    norm_num
    ring_nf
  rw [jacobiBetaEnsemble_def, oneBodyBetaEnsemble_one_map_eval_zero, hZ, betaMeasure]
  refine congrArg _ (funext fun t ↦ ?_)
  rw [betaPDF, betaPDFReal]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [jacobiOneBodyWeight_of_mem ht, ite_eq_left (by exact ht), add_sub_cancel_right,
      add_sub_cancel_right, one_div, mul_assoc]
  · rw [jacobiOneBodyWeight_of_notMem ht, ite_eq_right (by exact ht), mul_zero]

end TauCeti.Probability
