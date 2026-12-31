/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Effective rates for the Hadamard–Perron theorem

A strict initial gap between unstable expansion and the larger of one and the stable rate
persists for all sufficiently small positive graph slopes and sufficiently small remainders.
The same conditions give the numerical inequalities used to prove cone invariance
and graph-transform contraction.

`TauCeti.HadamardPerron.contraction_induction` is the argument by which these contractions are used
along a sequence of maps: a uniform bound which improves by a fixed factor less than one from each
time to the next holds with every positive constant.

`TauCeti.HadamardPerron.RateConditions.strict_cone_gap` deduces the strict cone-gap inequality
from `RateConditions`, and `TauCeti.HadamardPerron.exists_uniform_stable_rates` selects uniform
slope and perturbation bounds for the stable Hadamard–Perron theorem.

`TauCeti.HadamardPerron.exists_rateConditions` chooses the slope and the remainder for given rates
`max 1 λ < μ`, such that the rates `λ′` and `μ′` of the theorem are as close as desired to `λ` and
`μ`.

## References

* V. Climenhaga and Y. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Ergodic Theory Dynam. Systems (2016), Theorem 11.1.
  <https://arxiv.org/abs/1303.2375>
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), Theorem 6.2.8.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti.HadamardPerron

/-- **Induction on bounds that contract.** Let `P n c` be statements, for `n : ℤ`, depending on a
bound `c`, which hold for every `c ≥ C`. If `P n c` implies `P (n + 1) c'` for every `c' > κ c`,
where `κ < 1`, then `P n c` holds for every `n` and every `c > 0`. -/
theorem contraction_induction {P : ℤ → ℝ → Prop} {κ C : ℝ} (hκ : κ < 1)
    (h0 : ∀ n c, C ≤ c → P n c)
    (hstep : ∀ n c c', 0 ≤ c → P n c → κ * c < c' → P (n + 1) c') {c : ℝ} (hc : 0 < c) (n : ℤ) :
    P n c := by
  rcases le_or_gt C c with hCc | hCc
  · exact h0 n c hCc
  have hC : 0 < C := hc.trans hCc
  rcases lt_or_ge κ 0 with hκ₀ | hκ₀
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    exact hstep m C c hC.le (h0 m C le_rfl) ((mul_neg_of_neg_of_pos hκ₀ hC).trans hc)
  have key (L : ℕ) : ∀ n c, κ ^ L * C < c → P n c := by
    induction L with
    | zero => exact fun n c hc ↦ h0 n c (by simpa using hc.le)
    | succ L ih =>
      intro n c hc
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
      rw [pow_succ', mul_assoc] at hc
      have hd : 0 < (c - κ * (κ ^ L * C)) / 2 := half_pos (sub_pos.2 hc)
      refine hstep m (κ ^ L * C + (c - κ * (κ ^ L * C)) / 2) c (by positivity)
        (ih _ _ (lt_add_of_pos_right _ hd)) ?_
      rw [mul_add]
      linarith [mul_le_of_le_one_left hd.le hκ.le]
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hκ
  exact key L n c ((lt_div_iff₀ hC).1 hL)

/-- The complementary cone increment rate `λ′` after a derivative perturbation
(Climenhaga–Pesin 2016, Theorem 11.1). -/
noncomputable def stableRate (lam : ℝ) (γ δ : ℝ≥0) : ℝ :=
  lam + (1 + (γ : ℝ)⁻¹) * δ

theorem stableRate_def (lam : ℝ) (γ δ : ℝ≥0) :
    stableRate lam γ δ = lam + (1 + (γ : ℝ)⁻¹) * δ := (rfl)

@[simp] theorem stableRate_zero (lam : ℝ) (γ : ℝ≥0) :
    stableRate lam γ 0 = lam := by simp [stableRate_def]

/-- The reduced unstable expansion rate `μ′` after a perturbation and cone conversion
(Climenhaga–Pesin 2016, Theorem 11.1). -/
noncomputable def unstableRate (μ : ℝ) (γ δ : ℝ≥0) : ℝ :=
  (μ - (1 + (γ : ℝ)) * δ) / (1 + (γ : ℝ))

theorem unstableRate_def (μ : ℝ) (γ δ : ℝ≥0) :
    unstableRate μ γ δ = (μ - (1 + (γ : ℝ)) * δ) / (1 + (γ : ℝ)) := (rfl)

@[simp] theorem unstableRate_zero (μ : ℝ) (γ : ℝ≥0) :
    unstableRate μ γ 0 = μ / (1 + (γ : ℝ)) := by simp [unstableRate_def]

/-- Rate inequalities for one graph slope and derivative perturbation bound. -/
structure RateConditions (μ lam : ℝ) (γ δ : ℝ≥0) : Prop where
  slope_pos : 0 < γ
  slope_le_one : γ ≤ 1
  cone_gap : δ * (1 + γ) ^ 2 ≤ (γ : ℝ) * (μ - lam)
  rate_gap : max 1 (stableRate lam γ δ) < unstableRate μ γ δ

/-- The horizontal increment bound is strictly above one. -/
theorem RateConditions.one_lt_expansion {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) : 1 < μ - (1 + (γ : ℝ)) * δ := by
  have hγ : 0 ≤ (γ : ℝ) := γ.coe_nonneg
  have ht : 1 < unstableRate μ γ δ := (le_max_left ..).trans_lt h.rate_gap
  rw [unstableRate_def, lt_div_iff₀ (by positivity : 0 < 1 + (γ : ℝ))] at ht
  linarith

/-- Converting the coordinate estimate to a cone estimate can only decrease the rate. -/
theorem RateConditions.unstableRate_le_expansion {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) : unstableRate μ γ δ ≤ μ - (1 + (γ : ℝ)) * δ := by
  rw [unstableRate_def]
  exact div_le_self (le_trans zero_le_one h.one_lt_expansion.le)
    (le_add_of_nonneg_right γ.coe_nonneg)

/-- The factor `λ + δ (1 + γ)` for the distance to a graph along the stable factor is at most the
complementary cone rate `λ′`. -/
theorem RateConditions.weighted_le_stableRate {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) : lam + δ * (1 + γ) ≤ stableRate lam γ δ := by
  have hγ₀ : (0 : ℝ) < γ := by exact_mod_cast h.slope_pos
  have hγ₁ : (γ : ℝ) ≤ 1 := by exact_mod_cast h.slope_le_one
  have hγinv : (γ : ℝ) ≤ (γ : ℝ)⁻¹ := hγ₁.trans ((one_le_inv₀ hγ₀).2 hγ₁)
  rw [stableRate_def, mul_comm (δ : ℝ)]
  gcongr

/-- The horizontal increment dominates the weighted vertical distortion. -/
theorem RateConditions.weighted_gap {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) :
    lam + δ * (1 + γ) < μ - (1 + (γ : ℝ)) * δ :=
  h.weighted_le_stableRate.trans_lt
    (((le_max_right ..).trans_lt h.rate_gap).trans_le h.unstableRate_le_expansion)

/-- The contraction factor `(λ + δ (1 + γ)) / (μ - (1 + γ) δ)` of the graph transform is less than
one. -/
theorem RateConditions.contraction_lt_one {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) :
    (lam + δ * (1 + γ)) / (μ - (1 + (γ : ℝ)) * δ) < 1 :=
  (div_lt_one (zero_lt_one.trans h.one_lt_expansion)).2 h.weighted_gap

/-- The contraction factor of the graph transform is nonnegative when `λ` is. -/
theorem RateConditions.contraction_nonneg {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) (hlam : 0 ≤ lam) :
    0 ≤ (lam + δ * (1 + γ)) / (μ - (1 + (γ : ℝ)) * δ) :=
  div_nonneg (add_nonneg hlam (by positivity)) (zero_lt_one.trans h.one_lt_expansion).le

/-- The strict cone-gap inequality `δ * (1 + γ) ^ 2 < γ * (μ - λ)` follows from
`RateConditions`. -/
theorem RateConditions.strict_cone_gap {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) :
    (δ : ℝ) * (1 + (γ : ℝ)) ^ 2 < (γ : ℝ) * (μ - lam) := by
  have hγ : (0 : ℝ) < γ := by exact_mod_cast h.slope_pos
  have hgap : stableRate lam γ δ < μ - (1 + (γ : ℝ)) * δ :=
    ((le_max_right ..).trans_lt h.rate_gap).trans_le h.unstableRate_le_expansion
  rw [stableRate_def] at hgap
  have hmul := mul_lt_mul_of_pos_left
    (show (1 + (γ : ℝ)⁻¹) * δ + (1 + (γ : ℝ)) * δ < μ - lam by linarith) hγ
  have hγne : (γ : ℝ) ≠ 0 := hγ.ne'
  have hid : (γ : ℝ) * ((1 + (γ : ℝ)⁻¹) * δ + (1 + (γ : ℝ)) * δ) =
      (δ : ℝ) * (1 + (γ : ℝ)) ^ 2 := by
    field_simp
    ring
  linarith

/-- For any rate gap at zero perturbation, choose the perturbation threshold for one positive
slope at most one (Climenhaga–Pesin 2016, Theorem 11.1). -/
theorem exists_remainder_threshold {μ lam : ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hbase : (1 + (γ : ℝ)) * max 1 lam < μ) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀, RateConditions μ lam γ δ := by
  let M := max (1 : ℝ) lam
  set g := (γ : ℝ) with hg_def
  let a := (1 + g) * (2 + g⁻¹)
  let c := (1 + g)^2
  let d := μ - (1 + g) * M
  have hg : 0 < g := by rw [hg_def]; exact_mod_cast hγ
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := sub_pos.mpr hbase
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  have hM' : M ≤ (1 + g) * M := by
    nlinarith [mul_nonneg hg.le hM]
  have hμlam : 0 < μ - lam := sub_pos.mpr
    (((le_max_right (1 : ℝ) lam).trans hM').trans_lt hbase)
  have hb : 0 < min (d/a) (g*(μ-lam)/c) :=
    lt_min (div_pos hd ha) (div_pos (mul_pos hg hμlam) hc)
  refine ⟨⟨_, hb.le⟩, by exact_mod_cast hb, ?_⟩
  intro δ hδ
  have hδ' : (δ : ℝ) < min (d/a) (g*(μ-lam)/c) := NNReal.coe_lt_coe.mpr hδ
  have hδa : (δ : ℝ) * a < d := (lt_div_iff₀ ha).1 (lt_min_iff.mp hδ').1
  have hδc : (δ : ℝ) * c < g * (μ - lam) := (lt_div_iff₀ hc).1 (lt_min_iff.mp hδ').2
  refine ⟨hγ, hγ₁, ?_, ?_⟩
  · simpa only [c, hg_def] using hδc.le
  rw [stableRate_def, unstableRate_def, ← hg_def]
  apply (lt_div_iff₀ (by positivity : 0 < 1 + g)).2
  have hmax : max 1 (lam + (1 + g⁻¹) * δ) ≤ M + (1 + g⁻¹) * δ := by
    apply max_le
    · exact (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))
    · have hle : lam ≤ M := le_max_right ..
      gcongr
  calc
    _ ≤ (M + (1 + g⁻¹) * δ) * (1 + g) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    _ < _ := by dsimp [a, d] at hδa; nlinarith

/-- One slope threshold works uniformly, with a positive remainder threshold for each smaller
positive slope (Climenhaga–Pesin 2016, Theorem 11.1 and Katok–Hasselblatt, Theorem 6.2.8). -/
theorem exists_slope_threshold {μ lam : ℝ} (hμ : max 1 lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ →
      ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀, RateConditions μ lam γ δ := by
  let M := max (1 : ℝ) lam
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hpos : 0 < min 1 ((μ-M)/M) := lt_min one_pos (div_pos (sub_pos.mpr hμ) hM)
  refine ⟨⟨_, hpos.le⟩, by exact_mod_cast hpos, ?_⟩
  intro γ hγ hγ₀
  have he : (γ : ℝ) < min 1 ((μ-M)/M) := NNReal.coe_lt_coe.mpr hγ₀
  obtain ⟨hγ₁, hγμ⟩ := lt_min_iff.mp he
  have hm : (γ : ℝ) * M < μ - M := (lt_div_iff₀ hM).1 hγμ
  exact exists_remainder_threshold hγ (by exact_mod_cast hγ₁.le) (by linarith)

/-- **Choice of constants.** If `max 1 λ < μ`, then for `λ₁ > λ` and `μ₁ < μ` there are a slope and
a remainder bound which satisfy `RateConditions`, with the strict smallness condition, and for which
the rates in the Hadamard–Perron theorem are less than `λ₁` and greater than `μ₁`. -/
theorem exists_rateConditions {μ lam μ₁ lam₁ : ℝ} (hμ : max 1 lam < μ) (hlam₁ : lam < lam₁)
    (hμ₁ : μ₁ < μ) :
    ∃ γ δ : ℝ≥0, 0 < δ ∧ RateConditions μ lam γ δ ∧ δ * (1 + γ) ^ 2 < γ * (μ - lam) ∧
      stableRate lam γ δ < lam₁ ∧ μ₁ < unstableRate μ γ δ := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_slope_threshold hμ
  have hγ : ∀ᶠ γ : ℝ≥0 in 𝓝[>] 0, μ₁ < μ / (1 + γ) := by
    have hc : ContinuousAt (fun γ : ℝ≥0 ↦ μ / (1 + (γ : ℝ))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds (by simpa using hμ₁)))
  obtain ⟨γ, hγμ, hγ₁⟩ := (hγ.and (Ioo_mem_nhdsGT hγ₀)).exists
  obtain ⟨δ₀, hδ₀, H'⟩ := H γ hγ₁.1 hγ₁.2
  have hγpos : (0 : ℝ) < γ := by exact_mod_cast hγ₁.1
  have hδ₁ : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, (δ : ℝ) * (1 + γ) ^ 2 < γ * (μ - lam) := by
    have hc : ContinuousAt (fun δ : ℝ≥0 ↦ (δ : ℝ) * (1 + γ) ^ 2) 0 := by fun_prop
    refine nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds ?_))
    simpa using mul_pos hγpos (sub_pos.2 ((le_max_right _ _).trans_lt hμ))
  have hδ₂ : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, stableRate lam γ δ < lam₁ := by
    have hc : ContinuousAt (fun δ : ℝ≥0 ↦ stableRate lam γ δ) 0 := by
      simp only [stableRate_def]
      fun_prop
    exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by simpa using hlam₁)))
  have hδ₃ : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, μ₁ < unstableRate μ γ δ := by
    have hc : ContinuousAt (fun δ : ℝ≥0 ↦ unstableRate μ γ δ) 0 := by
      simp only [unstableRate_def]
      fun_prop
    exact nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds (by simpa using hγμ)))
  obtain ⟨δ, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ :=
    (((hδ₁.and hδ₂).and hδ₃).and (Ioo_mem_nhdsGT hδ₀)).exists
  exact ⟨γ, δ, h₄.1, H' δ h₄.2, h₁, h₂, h₃⟩

section UniformRates

private theorem stable_rate_bounds_of_small {r₁ r' : ℝ} {γ δ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hδ_st : (δ : ℝ) ≤ (1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)))
    (hδ_un : (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ))))
    (hμ'_pos : 0 < unstableRate r₁⁻¹ γ δ) :
    stableRate r₁ γ δ < 1 ∧ Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' := by
  have hsqrt_le : Real.sqrt (1 + (γ : ℝ) ^ 2) ≤ 1 + (γ : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [γ.coe_nonneg]⟩
  refine ⟨?_, ?_⟩
  · rw [stableRate_def]
    have hmul : (1 + (γ : ℝ)⁻¹) * (δ : ℝ) ≤ (1 - r₁) / 2 :=
      (mul_le_mul_of_nonneg_left hδ_st (by positivity)).trans_eq (by field_simp)
    linarith
  · rw [div_le_iff₀ hμ'_pos, unstableRate_def]
    have hmul : (1 + (γ : ℝ)) * (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / 2 :=
      (mul_le_mul_of_nonneg_left hδ_un (by positivity)).trans_eq (by field_simp)
    have hnn : 0 ≤ (1 + (γ : ℝ)) * (δ : ℝ) := by positivity
    have hbound : r'⁻¹ * (1 + (γ : ℝ)) ^ 2 ≤ r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ) := by linarith
    have hr'pos : 0 < r' := hr₁0.trans hr₁'
    calc Real.sqrt (1 + (γ : ℝ) ^ 2) ≤ 1 + (γ : ℝ) := hsqrt_le
      _ = r' * (r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (1 + (γ : ℝ)) := by field_simp
      _ ≤ r' * ((r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ)) / (1 + (γ : ℝ))) := by
          rw [mul_div_assoc]; gcongr

private theorem exists_delta_of_threshold {r₁ r' : ℝ} {γ δ₀ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hγ_small : (γ : ℝ) ≤ (r' / r₁ - 1) / 8)
    (hγ_half : (γ : ℝ) ≤ 1 / 2) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < δ₀ ∧
      (δ : ℝ) ≤ (1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)) ∧
      (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ))) := by
  have hgap : 0 < r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2 := by
    have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
    have h1 : (1 + (γ : ℝ)) ^ 2 * r₁ < r' :=
      (lt_div_iff₀ hr₁0).1 (by nlinarith [γ.coe_nonneg, hγ_small, hγ_half, hlim])
    have h2 : (1 + (γ : ℝ)) ^ 2 / r' < r₁⁻¹ := by
      rw [div_lt_iff₀ (hr₁0.trans hr₁'), inv_mul_eq_div, lt_div_iff₀ hr₁0]; linarith
    simpa [div_eq_inv_mul] using sub_pos.2 h2
  let d₀ : ℝ := min ((δ₀ : ℝ) / 2)
    (min ((1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)))
      ((r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ)))))
  have hd₀_pos : 0 < d₀ := lt_min (half_pos (by exact_mod_cast hδ₀))
    (lt_min (div_pos (sub_pos.2 (hr₁'.trans hr'1)) (by positivity)) (div_pos hgap (by positivity)))
  refine ⟨⟨d₀, hd₀_pos.le⟩, by exact_mod_cast hd₀_pos,
    NNReal.coe_lt_coe.1 ((min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hδ₀))),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem exists_gamma_of_threshold {r₁ r' : ℝ} {γ_m : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hγm : 0 < γ_m) :
    ∃ γ : ℝ≥0, 0 < γ ∧ γ < γ_m ∧ γ < 1 ∧ (γ : ℝ) ≤ 1 / 2 ∧
      (γ : ℝ) ≤ (r' / r₁ - 1) / 8 := by
  have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
  let c₀ : ℝ := min ((γ_m : ℝ) / 2) (min (1 / 2) ((r' / r₁ - 1) / 8))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos (by exact_mod_cast hγm))
    (lt_min (by norm_num) (by linarith))
  have hhalf : c₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨c₀, hc₀_pos.le⟩, by exact_mod_cast hc₀_pos,
    NNReal.coe_lt_coe.1 ((min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hγm))),
    by exact_mod_cast (lt_of_le_of_lt hhalf (by norm_num : (1 / 2 : ℝ) < 1)),
    hhalf, (min_le_right _ _).trans (min_le_right _ _)⟩

/-- **Uniform slope and perturbation rates for the stable Hadamard–Perron theorem.** For any
`0 < r₁ < r' < 1`, there exist `γ ∈ (0, 1)` and `δ > 0` satisfying `RateConditions r₁⁻¹ r₁ γ δ`,
`stableRate r₁ γ δ < 1`, and `√(1 + γ²) / unstableRate r₁⁻¹ γ δ ≤ r'`. -/
theorem exists_uniform_stable_rates {r₁ r' : ℝ}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1) :
    ∃ γ δ : ℝ≥0, 0 < γ ∧ γ < 1 ∧ 0 < δ ∧
      RateConditions r₁⁻¹ r₁ γ δ ∧
      stableRate r₁ γ δ < 1 ∧
      Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' := by
  have hr₁1 : r₁ < 1 := hr₁'.trans hr'1
  have hr₁_lt_inv : r₁ < r₁⁻¹ := hr₁1.trans ((one_lt_inv₀ hr₁0).2 hr₁1)
  have hmax : max 1 r₁ < r₁⁻¹ := max_lt ((one_lt_inv₀ hr₁0).2 hr₁1) hr₁_lt_inv
  obtain ⟨γ_rc, hγ_rc, H_rc⟩ := exists_slope_threshold hmax
  obtain ⟨γ, hγ_pos, hγ_lt_rc, hγ_lt1, hγ_half, hγ_small⟩ :=
    exists_gamma_of_threshold hr₁0 hr₁' hγ_rc
  obtain ⟨δ_rc, hδ_rc, Hδ_rc⟩ := H_rc γ hγ_pos hγ_lt_rc
  obtain ⟨δ, hδ_pos, hδ_lt_rc, hδ_st, hδ_un⟩ :=
    exists_delta_of_threshold hr₁0 hr₁' hr'1 hγ_small hγ_half hδ_rc
  have hRC : RateConditions r₁⁻¹ r₁ γ δ := Hδ_rc δ hδ_lt_rc
  obtain ⟨hst, hcontr⟩ := stable_rate_bounds_of_small hr₁0 hr₁' hr'1
    hδ_st hδ_un (zero_lt_one.trans ((le_max_left ..).trans_lt hRC.rate_gap))
  exact ⟨γ, δ, hγ_pos, hγ_lt1, hδ_pos, hRC, hst, hcontr⟩

end UniformRates

end TauCeti.HadamardPerron
