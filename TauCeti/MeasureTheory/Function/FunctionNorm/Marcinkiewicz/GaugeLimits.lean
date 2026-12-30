/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Monotone
import TauCeti.MeasureTheory.Function.FunctionNorm.SetIntegral
import TauCeti.Order.Filter.AtTopBot.Tendsto
import TauCeti.Topology.Order.Monotone.OneSidedLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Limits of the gauge forced by order continuity of the dual norm

Let `ψ` be concave and nonnegative on `(0, ∞)`. If the dual norm of the Marcinkiewicz space
`M_ψ(μ)` is order continuous, then `ψ(0⁺) = 0` as soon as some set of finite measure contains
infinitely many disjoint sets of positive measure, and `ψ(t) → ∞` as `t → ∞` (for positive `ψ`) as
soon as there are infinitely many disjoint sets of finite measure bounded away from zero. On the
Lebesgue interval `(0, γ)` the first condition always holds, and on the half-line `(0, ∞)` both do.

Both statements come from one construction. For a set `A` of measure `m ∈ (0, ∞)`, the class
`(ψ(m) / m) 1_A` has Marcinkiewicz norm at most one, since `∫₀ᵗ (1_A)* = min(t, m)` and
`ψ(m) min(t, m) / m ≤ ψ(t)` by concavity. If `ψ ≥ a > 0` on `(0, ∞)` and the sets `A n` are
disjoint and lie in a set `s` of finite measure, then integration over `s` is a bounded functional
on `M_ψ(μ)` which takes the value `ψ(μ (A n)) ≥ a` at the `n`-th normalised indicator. If instead
`ψ ≤ L` and `μ (A n) ≥ m > 0`, then integration over the whole space is bounded and takes values at
least `ψ(m)`. Either way the normalised indicators form a norm-bounded disjoint sequence that is not
weakly null, so the dual norm is not order continuous. In fact the same functional bounds
`‖∑ₙ bₙ uₙ‖` from below by a multiple of `∑ₙ |bₙ|`, so the normalised indicators span a copy of
`ℓ¹`.

## Main results

Throughout, `ψ` is concave and nonnegative on `(0, ∞)`, and positive there in the statements about
`ψ(∞)`.

* `TauCeti.FunctionNorm.exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero`: if `ψ(0⁺) > 0` and
  some set of finite measure contains infinitely many disjoint sets of positive measure, then
  `M_ψ(μ)` contains a disjoint sequence equivalent to the unit vector basis of `ℓ¹`.
* `TauCeti.FunctionNorm.exists_disjoint_le_norm_sum_of_not_tendsto_atTop`: the same conclusion if
  `ψ` stays bounded and there are infinitely many disjoint sets of finite measure bounded away from
  zero.
* `TauCeti.FunctionNorm.tendsto_nhdsGT_zero_of_hasOrderContinuousDualNorm_marcinkiewicz`: order
  continuity of the dual norm forces `ψ(0⁺) = 0` when some set of finite measure contains
  infinitely many disjoint sets of positive measure.
* `TauCeti.FunctionNorm.tendsto_atTop_of_hasOrderContinuousDualNorm_marcinkiewicz`: order
  continuity of the dual norm forces `ψ(∞) = ∞` when there are infinitely many disjoint sets of
  finite measure bounded away from zero.
* The suffix `_positiveInterval` marks the statements about `ψ(0⁺)` on the Lebesgue interval
  `(0, γ)` with `γ > 0`, and the suffix `_Ioi` those about `ψ(∞)` on the half-line `(0, ∞)`. There
  the required disjoint sets always exist.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 5.2.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Function

namespace TauCeti.FunctionNorm

open MeasureTheory

universe v

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : ℝ → ℝ}

/-- The normalised indicator `(ψ(m) / m) 1_A` of a set `A` of measure `m ∈ (0, ∞)` lies in the
unit ball of `M_ψ(μ)`. -/
private theorem exists_norm_le_one_ae_eq_indicator (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {A : Set α} (hA : MeasurableSet A) (hA0 : 0 < μ A)
    (hAfin : μ A ≠ ∞) :
    ∃ u : (marcinkiewicz μ ψ).space, ‖u‖ ≤ 1 ∧
      (u : α → ℝ) =ᵐ[μ] A.indicator fun _ ↦ ψ (μ.real A) / μ.real A := by
  set m := μ.real A
  have hm : 0 < m := ENNReal.toReal_pos hA0.ne' hAfin
  have hc : 0 ≤ ψ m / m := div_nonneg (hψ₀ m hm) hm.le
  set F : α →ₘ[μ] ℝ := AEEqFun.mk (A.indicator fun _ ↦ ψ m / m)
    (aestronglyMeasurable_const.indicator hA)
  set G : α →ₘ[μ] ℝ≥0∞ := AEEqFun.mk (A.indicator fun _ ↦ ENNReal.ofReal (ψ m / m))
    (aestronglyMeasurable_const.indicator hA)
  have hF : (F : α → ℝ) =ᵐ[μ] A.indicator fun _ ↦ ψ m / m := AEEqFun.coeFn_mk _ _
  have hG' : (G : α → ℝ≥0∞) =ᵐ[μ] A.indicator fun _ ↦ ENNReal.ofReal (ψ m / m) :=
    AEEqFun.coeFn_mk _ _
  have hFG : (marcinkiewicz μ ψ).eNormOf F ≤ marcinkiewicz μ ψ G := by
    refine eNormOf_le_of_ae ?_
    filter_upwards [hF, hG'] with x hFx hGx
    rw [hFx, hGx]
    by_cases hx : x ∈ A
    · simp [hx, Real.eNorm_eq_ofReal hc]
    · simp [hx]
  have hG : marcinkiewicz μ ψ G ≤ 1 := by
    refine (marcinkiewicz_le_iff ENNReal.one_ne_top).2 fun t ht ↦ ?_
    calc μ.integratedDecreasingRearrangement G t
        = ENNReal.ofReal (ψ m / m) * min (ENNReal.ofReal t) (μ A) := by
          rw [μ.integratedDecreasingRearrangement_congr_ae hG',
            μ.integratedDecreasingRearrangement_indicator]
      _ = ENNReal.ofReal (ψ m / m * min t m) := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_min, ofReal_measureReal hAfin]
      _ ≤ 1 * ENNReal.ofReal (ψ t) := by
          rw [one_mul]
          exact ENNReal.ofReal_le_ofReal (hψ.div_mul_min_le hψ₀ hm ht)
  refine ⟨⟨F, mem_space_iff.2 ((hFG.trans hG).trans_lt ENNReal.one_lt_top)⟩, ?_,
    hF⟩
  rw [norm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hFG.trans hG)

/-- Normalised indicators of disjoint sets `A n ⊆ s`, where the Marcinkiewicz norm dominates the
integral over `s` with constant `C` and `ψ(μ (A n)) ≥ a`, satisfy the `ℓ¹` lower estimate
`a ∑ₙ |bₙ| ≤ C ‖∑ₙ bₙ uₙ‖`. -/
private theorem mul_sum_abs_le_mul_norm_sum (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A)) (hA0 : ∀ n, 0 < μ (A n))
    (hAfin : ∀ n, μ (A n) ≠ ∞) {s : Set α} (hAs : ∀ n, A n ⊆ s) {C : ℝ≥0}
    (hC : ∀ g : α →ₘ[μ] ℝ≥0∞, ∫⁻ x in s, g x ∂μ ≤ C * marcinkiewicz μ ψ g) {a : ℝ}
    (hψa : ∀ n, a ≤ ψ (μ.real (A n))) {u : ℕ → (marcinkiewicz μ ψ).space}
    (hu : ∀ n, (u n : α → ℝ) =ᵐ[μ] (A n).indicator fun _ ↦ ψ (μ.real (A n)) / μ.real (A n))
    (F : Finset ℕ) (b : ℕ → ℝ) :
    a * ∑ n ∈ F, |b n| ≤ C * ‖∑ n ∈ F, b n • u n‖ := by
  set c : ℕ → ℝ := fun n ↦ ψ (μ.real (A n)) / μ.real (A n)
  have hm (n : ℕ) : 0 < μ.real (A n) := ENNReal.toReal_pos (hA0 n).ne' (hAfin n)
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (hψ₀ _ (hm n)) (hm n).le
  set g := ∑ n ∈ F, b n • u n
  -- On `A k` with `k ∈ F`, the sum takes the single value `b k c k`.
  have hg : ∀ᵐ x ∂μ, ∀ k ∈ F, x ∈ A k → (g : α → ℝ) x = b k * c k := by
    have hcoe : ((g : _) : α →ₘ[μ] ℝ) = ∑ n ∈ F, b n • ((u n : _) : α →ₘ[μ] ℝ) := by
      simp [g]
    filter_upwards [AEEqFun.coeFn_finsetSum F (fun n ↦ b n • ((u n : _) : α →ₘ[μ] ℝ)),
      ae_all_iff.2 fun n ↦ AEEqFun.coeFn_smul (b n) ((u n : _) : α →ₘ[μ] ℝ),
      ae_all_iff.2 hu] with x hsum hsmul hind k hk hxk
    have hterm (n : ℕ) : (b n • ((u n : _) : α →ₘ[μ] ℝ) : α →ₘ[μ] ℝ) x =
        b n * (A n).indicator (fun _ ↦ c n) x := by simp [hsmul, hind, c]
    have hzero (n : ℕ) (hnk : n ≠ k) : (A n).indicator (fun _ ↦ c n) x = 0 :=
      indicator_of_notMem (disjoint_left.1 (hdisj hnk.symm) hxk) _
    calc (g : α → ℝ) x = ∑ n ∈ F, b n * (A n).indicator (fun _ ↦ c n) x := by
          simp [hcoe, hsum, hterm]
      _ = b k * (A k).indicator (fun _ ↦ c k) x :=
          Finset.sum_eq_single_of_mem k hk fun n _ hnk ↦ by simp [hzero n hnk]
      _ = b k * c k := by simp [hxk]
  have hlow : ENNReal.ofReal (a * ∑ n ∈ F, |b n|) ≤ ∫⁻ x in s, ‖(g : α → ℝ) x‖ₑ ∂μ := by
    calc ENNReal.ofReal (a * ∑ n ∈ F, |b n|)
        ≤ ∑ n ∈ F, ENNReal.ofReal (|b n| * ψ (μ.real (A n))) := by
          rw [Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦
            mul_nonneg (abs_nonneg _) (hψ₀ _ (hm n))]
          refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ ↦ ?_)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hψa n) (abs_nonneg _)
      _ = ∑ n ∈ F, ∫⁻ x in A n, ‖(g : α → ℝ) x‖ₑ ∂μ := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hval : |b n| * ψ (μ.real (A n)) = |b n * c n| * μ.real (A n) := by
            have := (hm n).ne'
            rw [abs_mul, abs_of_nonneg (hc n)]
            simp only [c]
            field_simp
          rw [setLIntegral_congr_fun_ae (hA n) (hg.mono fun x hx hxn ↦ by rw [hx n hn hxn]),
            setLIntegral_const, hval, ENNReal.ofReal_mul (abs_nonneg _),
            ofReal_measureReal (hAfin n), Real.eNorm_eq_ofReal_abs]
      _ = ∫⁻ x in ⋃ n ∈ F, A n, ‖(g : α → ℝ) x‖ₑ ∂μ :=
          (lintegral_biUnion_finset (hdisj.set_pairwise _) (fun n _ ↦ hA n) _).symm
      _ ≤ ∫⁻ x in s, ‖(g : α → ℝ) x‖ₑ ∂μ := lintegral_mono_set (iUnion₂_subset fun n _ ↦ hAs n)
  have h := hlow.trans (setLIntegral_enorm_le_mul_eNormOf hC (g : α →ₘ[μ] ℝ))
  rw [← ofReal_norm_eq_eNormOf, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The common construction: disjoint normalised indicators of sets inside a set `s` over which
the Marcinkiewicz norm dominates the integral. They form a disjoint sequence in the unit ball of
`M_ψ(μ)` that is not weakly null and is equivalent to the unit vector basis of `ℓ¹`. -/
private theorem exists_disjoint_of_setLIntegral_le (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) (hA0 : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) ≠ ∞)
    {s : Set α} (hAs : ∀ n, A n ⊆ s) {C : ℝ≥0}
    (hC : ∀ g : α →ₘ[μ] ℝ≥0∞, ∫⁻ x in s, g x ∂μ ≤ C * marcinkiewicz μ ψ g) {a : ℝ}
    (ha : 0 < a) (hψa : ∀ n, a ≤ ψ (μ.real (A n))) :
    ∃ u : ℕ → (marcinkiewicz μ ψ).space, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz μ ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ (F : Finset ℕ) (b : ℕ → ℝ), c * ∑ n ∈ F, |b n| ≤ ‖∑ n ∈ F, b n • u n‖ := by
  choose u hu1 hu using fun n ↦ exists_norm_le_one_ae_eq_indicator hψ hψ₀ (hA n) (hA0 n) (hAfin n)
  have hm (n : ℕ) : 0 < μ.real (A n) := ENNReal.toReal_pos (hA0 n).ne' (hAfin n)
  have hc (n : ℕ) : 0 ≤ ψ (μ.real (A n)) / μ.real (A n) := div_nonneg (hψ₀ _ (hm n)) (hm n).le
  -- Integration over `s` takes the value `ψ(μ (A n))` at `u n`.
  obtain ⟨φ, hφ, hφu⟩ := exists_strongDual_apply_eq_setIntegral hC
  have hφa (n : ℕ) : a ≤ φ (u n) := by
    have hval : φ (u n) = ψ (μ.real (A n)) := by
      rw [hφu, integral_congr_ae (ae_restrict_of_ae (hu n))]
      simp [integral_indicator_const _ (hA n), measureReal_restrict_apply (hA n),
        inter_eq_left.2 (hAs n), mul_div_cancel₀ _ (hm n).ne']
    exact (hψa n).trans_eq hval.symm
  have haC : a ≤ C :=
    calc a ≤ φ (u 0) := hφa 0
      _ ≤ ‖φ‖ * ‖u 0‖ := (Real.le_norm_self _).trans (φ.le_opNorm _)
      _ ≤ C * 1 := mul_le_mul hφ (hu1 0) (norm_nonneg _) C.coe_nonneg
      _ = C := mul_one _
  have hnonneg (n : ℕ) : 0 ≤ u n := coeFn_nonneg.1 <| (hu n).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]
    exact indicator_nonneg (fun _ _ ↦ hc n) x
  refine ⟨u, hnonneg, hu1, fun i j hij ↦ ?_,
    ⟨φ, fun h0 ↦ ha.not_ge (ge_of_tendsto' h0 hφa)⟩, a / C, div_pos ha (ha.trans_le haC),
    fun F b ↦ ?_⟩
  · refine le_antisymm ?_ (le_inf (hnonneg i) (hnonneg j))
    rw [← coeFn_le]
    filter_upwards [coeFn_inf (u i) (u j), hu i, hu j,
      AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hinf hi hj h0
    rw [hinf, Submodule.coe_zero, h0, Pi.inf_apply, hi, hj, Pi.zero_apply]
    by_cases hxi : x ∈ A i
    · rw [indicator_of_notMem (disjoint_left.1 (hdisj hij) hxi)]
      exact inf_le_right
    · rw [indicator_of_notMem hxi]
      exact inf_le_left
  · rw [div_mul_eq_mul_div, div_le_iff₀ (ha.trans_le haC), mul_comm _ (C : ℝ)]
    exact mul_sum_abs_le_mul_norm_sum hψ₀ hA hdisj hA0 hAfin hAs hC hψa hu F b

/-- Let `ψ` be concave and nonnegative on `(0, ∞)` with `ψ(0⁺) > 0`, and let `A n` be pairwise
disjoint measurable sets of positive measure inside a set `s` of finite measure. Then the
Marcinkiewicz space `M_ψ(μ)` contains a disjoint sequence of positive elements of norm at most one
that is not weakly null and is equivalent to the unit vector basis of `ℓ¹`:
`c ∑ₙ |bₙ| ≤ ‖∑ₙ bₙ uₙ‖` for some `c > 0`. -/
theorem exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) (hA0 : ∀ n, 0 < μ (A n)) {s : Set α} (hs : μ s ≠ ∞)
    (hAs : ∀ n, A n ⊆ s) (h0 : ¬Tendsto ψ (𝓝[>] 0) (𝓝 0)) :
    ∃ u : ℕ → (marcinkiewicz μ ψ).space, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz μ ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ (F : Finset ℕ) (b : ℕ → ℝ), c * ∑ n ∈ F, |b n| ≤ ‖∑ n ∈ F, b n • u n‖ := by
  obtain ⟨a, ha, hψa⟩ :=
    (hψ.monotoneOn_Ioi_of_nonneg hψ₀).exists_gt_forall_le_of_not_tendsto_nhdsGT hψ₀ h0
  have hAfin (n : ℕ) : μ (A n) ≠ ∞ := ne_top_of_le_ne_top hs (measure_mono (hAs n))
  have hs0 : 0 < μ.real s :=
    ENNReal.toReal_pos ((hA0 0).trans_le (measure_mono (hAs 0))).ne' hs
  refine exists_disjoint_of_setLIntegral_le hψ hψ₀ hA hdisj hA0 hAfin hAs
    (C := (ψ (μ.real s)).toNNReal) (fun g ↦ ?_) ha
    fun n ↦ hψa _ (ENNReal.toReal_pos (hA0 n).ne' (hAfin n))
  rw [mul_comm]
  exact setLIntegral_le_marcinkiewicz_mul g (ofReal_measureReal hs).ge (ha.trans_le (hψa _ hs0))

/-- Let `ψ` be concave and positive on `(0, ∞)` and bounded, and let `A n` be pairwise disjoint
measurable sets with `m ≤ μ (A n) < ∞` for some `m > 0`. Then the Marcinkiewicz space `M_ψ(μ)`
contains a disjoint sequence of positive elements of norm at most one that is not weakly null and
is equivalent to the unit vector basis of `ℓ¹`: `c ∑ₙ |bₙ| ≤ ‖∑ₙ bₙ uₙ‖` for some `c > 0`. -/
theorem exists_disjoint_le_norm_sum_of_not_tendsto_atTop (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) (hAfin : ∀ n, μ (A n) ≠ ∞) {m : ℝ} (hm : 0 < m)
    (hAm : ∀ n, ENNReal.ofReal m ≤ μ (A n)) (hT : ¬Tendsto ψ atTop atTop) :
    ∃ u : ℕ → (marcinkiewicz μ ψ).space, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz μ ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ (F : Finset ℕ) (b : ℕ → ℝ), c * ∑ n ∈ F, |b n| ≤ ‖∑ n ∈ F, b n • u n‖ := by
  have hψ₀' (t : ℝ) (ht : 0 < t) : 0 ≤ ψ t := (hψ₀ t ht).le
  have hmono := hψ.monotoneOn_Ioi_of_nonneg hψ₀'
  obtain ⟨L, hL⟩ : BddAbove (ψ '' Ioi 0) := by
    by_contra hub
    exact hT (hmono.tendsto_atTop_atTop_of_not_bddAbove (Ioi_mem_atTop 0) hub)
  replace hL (t : ℝ) (ht : 0 < t) : ψ t ≤ L := hL (mem_image_of_mem ψ ht)
  have hmA (n : ℕ) : m ≤ μ.real (A n) := (ENNReal.ofReal_le_iff_le_toReal (hAfin n)).1 (hAm n)
  refine exists_disjoint_of_setLIntegral_le hψ hψ₀' hA hdisj
    (fun n ↦ (ENNReal.ofReal_pos.2 hm).trans_le (hAm n)) hAfin (fun n ↦ subset_univ (A n))
    (C := L.toNNReal) (fun g ↦ ?_) (hψ₀ m hm)
    fun n ↦ hmono hm (hm.trans_le (hmA n)) (hmA n)
  rw [Measure.restrict_univ, mul_comm]
  exact lintegral_le_marcinkiewicz_mul g hψ₀ hL

/-- Let `ψ` be concave and nonnegative on `(0, ∞)`, and suppose that some set of finite measure
contains pairwise disjoint measurable sets `A n` of positive measure. If the dual norm of the
Marcinkiewicz space `M_ψ(μ)` is order continuous, then `ψ(t) → 0` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero_of_hasOrderContinuousDualNorm_marcinkiewicz
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A)) (hA0 : ∀ n, 0 < μ (A n))
    {s : Set α} (hs : μ s ≠ ∞) (hAs : ∀ n, A n ⊆ s)
    (h : HasOrderContinuousDualNorm.{v} (marcinkiewicz μ ψ).space) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
  by_contra h0
  obtain ⟨u, hu0, hu1, hud, ⟨φ, hφ⟩, -⟩ :=
    exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero hψ hψ₀ hA hdisj hA0 hs hAs h0
  exact hφ (hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.1 h
    u hu0 hu1 hud φ)

/-- Let `ψ` be concave and positive on `(0, ∞)`, and suppose that there are pairwise disjoint
measurable sets `A n` with `m ≤ μ (A n) < ∞` for some `m > 0`. If the dual norm of the
Marcinkiewicz space `M_ψ(μ)` is order continuous, then `ψ(t) → ∞` as `t → ∞`. -/
theorem tendsto_atTop_of_hasOrderContinuousDualNorm_marcinkiewicz
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 < ψ t) {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hdisj : Pairwise (Disjoint on A))
    (hAfin : ∀ n, μ (A n) ≠ ∞) {m : ℝ} (hm : 0 < m) (hAm : ∀ n, ENNReal.ofReal m ≤ μ (A n))
    (h : HasOrderContinuousDualNorm.{v} (marcinkiewicz μ ψ).space) :
    Tendsto ψ atTop atTop := by
  by_contra hT
  obtain ⟨u, hu0, hu1, hud, ⟨φ, hφ⟩, -⟩ :=
    exists_disjoint_le_norm_sum_of_not_tendsto_atTop hψ hψ₀ hA hdisj hAfin hm hAm hT
  exact hφ (hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.1 h
    u hu0 hu1 hud φ)

/-- Let `ψ` be concave and nonnegative on `(0, ∞)` with `ψ(0⁺) > 0`, and let `γ > 0`. Then the
Marcinkiewicz space `M_ψ(0, γ)` on the Lebesgue interval contains a disjoint sequence of positive
elements of norm at most one that is not weakly null and is equivalent to the unit vector basis of
`ℓ¹`: `c ∑ₙ |bₙ| ≤ ‖∑ₙ bₙ uₙ‖` for some `c > 0`. -/
theorem exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero_positiveInterval
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {γ : ℝ≥0∞} (hγ : 0 < γ)
    (h0 : ¬Tendsto ψ (𝓝[>] 0) (𝓝 0)) :
    ∃ u : ℕ → (marcinkiewicz (volume.restrict (Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < γ})) ψ).space,
      (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz
          (volume.restrict (Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < γ})) ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ (F : Finset ℕ) (b : ℕ → ℝ), c * ∑ n ∈ F, |b n| ≤ ‖∑ n ∈ F, b n • u n‖ := by
  obtain ⟨r, -, hr0, hrγ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hγ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- The dyadic intervals `(r / 2 ^ (n + 1), r / 2 ^ n]` are disjoint and lie in `(0, r]`.
  set f : ℕ → ℝ := fun n ↦ r / 2 ^ n
  have hf : Antitone f := fun i j hij ↦
    div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ one_le_two hij)
  have hsub (n : ℕ) : Ioc (f (n + 1)) (f n) ⊆ Ioc 0 r :=
    Ioc_subset_Ioc (by positivity) ((hf n.zero_le).trans_eq (by simp [f]))
  have hS : Ioc 0 r ⊆ Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < γ} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hrγ⟩
  refine exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero hψ hψ₀
    (A := fun n ↦ Ioc (f (n + 1)) (f n)) (fun _ ↦ measurableSet_Ioc)
    (by simpa [Order.succ_eq_add_one] using Antitone.pairwise_disjoint_on_Ioc_succ hf) (fun n ↦ ?_)
    ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne hsub h0
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 ((hsub n).trans hS),
    Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
  exact div_lt_div_of_pos_left hr (by positivity) (pow_lt_pow_right₀ one_lt_two n.lt_succ_self)

/-- Let `ψ` be concave and positive on `(0, ∞)` and bounded. Then the Marcinkiewicz space
`M_ψ(0, ∞)` on the half-line with Lebesgue measure contains a disjoint sequence of positive
elements of norm at most one that is not weakly null and is equivalent to the unit vector basis of
`ℓ¹`: `c ∑ₙ |bₙ| ≤ ‖∑ₙ bₙ uₙ‖` for some `c > 0`. -/
theorem exists_disjoint_le_norm_sum_of_not_tendsto_atTop_Ioi
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 < ψ t) (hT : ¬Tendsto ψ atTop atTop) :
    ∃ u : ℕ → (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
      (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ (F : Finset ℕ) (b : ℕ → ℝ), c * ∑ n ∈ F, |b n| ≤ ‖∑ n ∈ F, b n • u n‖ := by
  have hvol (n : ℕ) : volume.restrict (Ioi (0 : ℝ)) (Ioc (n : ℝ) (n + 1)) = 1 := by
    have hsub : Ioc (n : ℝ) (n + 1) ⊆ Ioi 0 := fun t ht ↦ n.cast_nonneg.trans_lt ht.1
    simp [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub]
  exact exists_disjoint_le_norm_sum_of_not_tendsto_atTop hψ hψ₀
    (A := fun n : ℕ ↦ Ioc (n : ℝ) (n + 1)) (fun _ ↦ measurableSet_Ioc)
    (by simpa [Order.succ_eq_add_one] using
      Monotone.pairwise_disjoint_on_Ioc_succ (Nat.mono_cast (α := ℝ)))
    (fun n ↦ by simp [hvol]) one_pos (fun n ↦ by simp [hvol]) hT

/-- On the Lebesgue interval `(0, γ)` with `γ > 0`, if `ψ` is concave and nonnegative on `(0, ∞)`
and the dual norm of `M_ψ(0, γ)` is order continuous, then `ψ(t) → 0` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero_of_hasOrderContinuousDualNorm_marcinkiewicz_positiveInterval
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) {γ : ℝ≥0∞} (hγ : 0 < γ)
    (h : HasOrderContinuousDualNorm.{v} (marcinkiewicz
      (volume.restrict (Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < γ})) ψ).space) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
  by_contra h0
  obtain ⟨u, hu0, hu1, hud, ⟨φ, hφ⟩, -⟩ :=
    exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero_positiveInterval hψ hψ₀ hγ h0
  exact hφ (hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.1 h
    u hu0 hu1 hud φ)

/-- On the half-line `(0, ∞)` with Lebesgue measure, if `ψ` is concave and positive on `(0, ∞)`
and the dual norm of `M_ψ(0, ∞)` is order continuous, then `ψ(t) → ∞` as `t → ∞`. -/
theorem tendsto_atTop_of_hasOrderContinuousDualNorm_marcinkiewicz_Ioi
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 < ψ t)
    (h : HasOrderContinuousDualNorm.{v} (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space) :
    Tendsto ψ atTop atTop := by
  by_contra hT
  obtain ⟨u, hu0, hu1, hud, ⟨φ, hφ⟩, -⟩ :=
    exists_disjoint_le_norm_sum_of_not_tendsto_atTop_Ioi hψ hψ₀ hT
  exact hφ (hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.1 h
    u hu0 hu1 hud φ)

end TauCeti.FunctionNorm
