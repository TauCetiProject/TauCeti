/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Generators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The slopes at the endpoints of elements of Thompson's group `F`

An element `f` of Thompson's group `F` is linear with slope a power of `2` on an interval
`[0, ε]` and on an interval `[1 - ε, 1]`. The exponents of these two slopes are homomorphisms
`TauCeti.ThompsonF.logSlopeZero` and `TauCeti.ThompsonF.logSlopeOne` from `F` to
`Multiplicative ℤ`, by the chain rule and because `f` fixes `0` and `1`. Together they map `F` onto
`ℤ²`, and an element has trivial image exactly when it is the identity near `0` and near `1`.
In particular `F` is not simple.

## Main definitions

* `TauCeti.ThompsonF.logSlopeZero`, `TauCeti.ThompsonF.logSlopeOne`: the base-two logarithms of
  the slopes at `0` and at `1`, as homomorphisms from `F` to `Multiplicative ℤ`.

## Main results

* `TauCeti.ThompsonF.logSlopeZero_eq_ofAdd_iff`, `TauCeti.ThompsonF.logSlopeOne_eq_ofAdd_iff`: the
  exponents are characterised by the values near `0` and near `1`.
* `TauCeti.ThompsonF.hasDerivWithinAt_Ici_zero`, `TauCeti.ThompsonF.hasDerivWithinAt_Iic_one`: the
  one-sided derivatives at the endpoints are the corresponding powers of `2`.
* `TauCeti.IsDyadicPLWith.logSlopeZero_eq`, `TauCeti.IsDyadicPLWith.logSlopeOne_eq`: the exponents
  are the first and the last exponent of any dyadic subdivision for the element.
* `TauCeti.ThompsonF.logSlopeZero_x_zero`, `TauCeti.ThompsonF.logSlopeZero_x_of_ne_zero`,
  `TauCeti.ThompsonF.logSlopeOne_x`: the values on the generators.
* `TauCeti.ThompsonF.logSlopeZero_prod_logSlopeOne_surjective`: the two homomorphisms map `F`
  onto `ℤ²`.
* `TauCeti.ThompsonF.mem_ker_logSlopeZero_prod_logSlopeOne_iff`: the kernel consists of the
  elements that are the identity near `0` and near `1`.
* `TauCeti.ThompsonF.not_isSimpleGroup`: `F` is not simple.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Theorem 4.1.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercises 26 and 31–35.
-/

public section

noncomputable section

open Filter Set Topology Multiplicative

namespace TauCeti

namespace ThompsonF

/-! ### The exponent of the slope at a fixed end -/

/-- Two powers of `2` that are slopes of the same map along a filter have the same exponent. -/
private theorem exponent_unique {f : ℝ → ℝ} {c : ℝ} {l : Filter ℝ} [l.NeBot]
    (hc : ∀ᶠ t in l, t ≠ c) {j k : ℤ} (hj : ∀ᶠ t in l, f t = c + (2 : ℝ) ^ j * (t - c))
    (hk : ∀ᶠ t in l, f t = c + (2 : ℝ) ^ k * (t - c)) : j = k := by
  obtain ⟨t, ht, htj, htk⟩ := (hc.and (hj.and hk)).exists
  have h := mul_right_cancel₀ (sub_ne_zero.2 ht) (add_left_cancel (htj.symm.trans htk))
  exact zpow_right_injective₀ two_pos (by norm_num) h

/-- The exponent of the slope at a point `c` along a filter `l` preserved by `F`, as a
homomorphism. It is used for the two endpoints of `[0, 1]`. -/
private def logSlope (c : ℝ) (l : Filter ℝ) [l.NeBot] (hc : ∀ᶠ t in l, t ≠ c)
    (hl : ∀ f : ThompsonF, Tendsto (f : ℝ ≃o ℝ) l l)
    (h : ∀ f : ThompsonF, ∃ k : ℤ, ∀ᶠ t in l, (f : ℝ ≃o ℝ) t = c + (2 : ℝ) ^ k * (t - c)) :
    ThompsonF →* Multiplicative ℤ :=
  MonoidHom.mk' (fun f ↦ ofAdd (h f).choose) fun f g ↦ by
    rw [← ofAdd_add]
    refine congrArg ofAdd (exponent_unique hc (h (f * g)).choose_spec ?_)
    filter_upwards [(hl g).eventually (h f).choose_spec, (h g).choose_spec] with t hf hg
    rw [Subgroup.coe_mul, RelIso.mul_apply, hf, hg, zpow_add₀ two_ne_zero]
    ring

private theorem logSlope_eq_ofAdd_iff {c : ℝ} {l : Filter ℝ} [l.NeBot] (hc : ∀ᶠ t in l, t ≠ c)
    (hl : ∀ f : ThompsonF, Tendsto (f : ℝ ≃o ℝ) l l)
    (h : ∀ f : ThompsonF, ∃ k : ℤ, ∀ᶠ t in l, (f : ℝ ≃o ℝ) t = c + (2 : ℝ) ^ k * (t - c))
    {f : ThompsonF} {k : ℤ} :
    logSlope c l hc hl h f = ofAdd k ↔
      ∀ᶠ t in l, (f : ℝ ≃o ℝ) t = c + (2 : ℝ) ^ k * (t - c) :=
  ⟨fun hk ↦ ofAdd.injective hk ▸ (h f).choose_spec,
    fun hk ↦ congrArg ofAdd (exponent_unique hc (h f).choose_spec hk)⟩

private theorem exists_eventually_nhdsGT_zero_apply_eq (f : ThompsonF) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[>] 0, (f : ℝ ≃o ℝ) t = 0 + (2 : ℝ) ^ k * (t - 0) := by
  obtain ⟨_ | n, p, k, h⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  · exact absurd (h.head_eq.symm.trans h.last_eq) zero_ne_one
  · exact ⟨k 0, by simpa using h.eventually_nhdsGT_zero_apply_eq⟩

private theorem exists_eventually_nhdsLT_one_apply_eq (f : ThompsonF) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝[<] 1, (f : ℝ ≃o ℝ) t = 1 + (2 : ℝ) ^ k * (t - 1) := by
  obtain ⟨_ | n, p, k, h⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  · exact absurd (h.head_eq.symm.trans h.last_eq) zero_ne_one
  · exact ⟨k (Fin.last n), by simpa using h.eventually_nhdsLT_one_apply_eq⟩

private theorem tendsto_nhdsGT_zero (f : ThompsonF) :
    Tendsto (f : ℝ ≃o ℝ) (𝓝[>] 0) (𝓝[>] 0) := by
  have h := (f : ℝ ≃o ℝ).continuous.continuousWithinAt.tendsto_nhdsWithin
    (s := Ioi 0) (t := Ioi ((f : ℝ ≃o ℝ) 0)) (x := 0) fun _ ht ↦ (f : ℝ ≃o ℝ).strictMono ht
  rwa [apply_zero] at h

private theorem tendsto_nhdsLT_one (f : ThompsonF) :
    Tendsto (f : ℝ ≃o ℝ) (𝓝[<] 1) (𝓝[<] 1) := by
  have h := (f : ℝ ≃o ℝ).continuous.continuousWithinAt.tendsto_nhdsWithin
    (s := Iio 1) (t := Iio ((f : ℝ ≃o ℝ) 1)) (x := 1) fun _ ht ↦ (f : ℝ ≃o ℝ).strictMono ht
  rwa [apply_one] at h

/-- The base-two logarithm of the slope at `0` of an element of `F`, as a homomorphism. -/
def logSlopeZero : ThompsonF →* Multiplicative ℤ :=
  logSlope 0 (𝓝[>] 0) (eventually_mem_nhdsWithin.mono fun _ ht ↦ ne_of_gt ht)
    tendsto_nhdsGT_zero exists_eventually_nhdsGT_zero_apply_eq

/-- The base-two logarithm of the slope at `1` of an element of `F`, as a homomorphism. -/
def logSlopeOne : ThompsonF →* Multiplicative ℤ :=
  logSlope 1 (𝓝[<] 1) (eventually_mem_nhdsWithin.mono fun _ ht ↦ ne_of_lt ht)
    tendsto_nhdsLT_one exists_eventually_nhdsLT_one_apply_eq

/-- The slope of `f` at `0` is `2 ^ k` exactly when `f t = 2 ^ k * t` for small `t > 0`. -/
theorem logSlopeZero_eq_ofAdd_iff {f : ThompsonF} {k : ℤ} :
    logSlopeZero f = ofAdd k ↔ ∀ᶠ t in 𝓝[>] 0, (f : ℝ ≃o ℝ) t = (2 : ℝ) ^ k * t := by
  rw [logSlopeZero, logSlope_eq_ofAdd_iff]
  simp only [zero_add, sub_zero]

/-- The slope of `f` at `1` is `2 ^ k` exactly when `f t = 1 + 2 ^ k * (t - 1)` for `t < 1` close
to `1`. -/
theorem logSlopeOne_eq_ofAdd_iff {f : ThompsonF} {k : ℤ} :
    logSlopeOne f = ofAdd k ↔ ∀ᶠ t in 𝓝[<] 1, (f : ℝ ≃o ℝ) t = 1 + (2 : ℝ) ^ k * (t - 1) :=
  logSlope_eq_ofAdd_iff _ tendsto_nhdsLT_one exists_eventually_nhdsLT_one_apply_eq

/-- Near `0`, an element of `F` is multiplication by the power of `2` with exponent
`logSlopeZero f`. -/
theorem eventually_nhdsGT_zero_apply_eq (f : ThompsonF) :
    ∀ᶠ t in 𝓝[>] 0, (f : ℝ ≃o ℝ) t = (2 : ℝ) ^ (logSlopeZero f).toAdd * t :=
  logSlopeZero_eq_ofAdd_iff.1 (ofAdd_toAdd _).symm

/-- Near `1`, an element of `F` is the homothety of centre `1` whose ratio is the power of `2` with
exponent `logSlopeOne f`. -/
theorem eventually_nhdsLT_one_apply_eq (f : ThompsonF) :
    ∀ᶠ t in 𝓝[<] 1, (f : ℝ ≃o ℝ) t = 1 + (2 : ℝ) ^ (logSlopeOne f).toAdd * (t - 1) :=
  logSlopeOne_eq_ofAdd_iff.1 (ofAdd_toAdd _).symm

/-- The right derivative at `0` of an element of `F` is the power of `2` with exponent
`logSlopeZero f`. -/
theorem hasDerivWithinAt_Ici_zero (f : ThompsonF) :
    HasDerivWithinAt (f : ℝ ≃o ℝ) ((2 : ℝ) ^ (logSlopeZero f).toAdd) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici]
  refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (eventually_nhdsGT_zero_apply_eq f) (by simp)
  simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_mul ((2 : ℝ) ^ (logSlopeZero f).toAdd)

/-- The left derivative at `1` of an element of `F` is the power of `2` with exponent
`logSlopeOne f`. -/
theorem hasDerivWithinAt_Iic_one (f : ThompsonF) :
    HasDerivWithinAt (f : ℝ ≃o ℝ) ((2 : ℝ) ^ (logSlopeOne f).toAdd) (Iic 1) 1 := by
  rw [← hasDerivWithinAt_Iio_iff_Iic]
  refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (eventually_nhdsLT_one_apply_eq f) (by simp)
  simpa using (((hasDerivWithinAt_id (1 : ℝ) (Iio 1)).sub_const 1).const_mul
    ((2 : ℝ) ^ (logSlopeOne f).toAdd)).const_add 1

end ThompsonF

namespace IsDyadicPLWith

variable {f : ThompsonF} {n : ℕ} {p : Fin (n + 2) → ℝ} {k : Fin (n + 1) → ℤ}

/-- The logarithm of the slope at `0` is the first exponent of any dyadic subdivision. -/
theorem logSlopeZero_eq (h : IsDyadicPLWith (f : ℝ ≃o ℝ) p k) :
    ThompsonF.logSlopeZero f = ofAdd (k 0) :=
  ThompsonF.logSlopeZero_eq_ofAdd_iff.2 (by simpa using h.eventually_nhdsGT_zero_apply_eq)

/-- The logarithm of the slope at `1` is the last exponent of any dyadic subdivision. -/
theorem logSlopeOne_eq (h : IsDyadicPLWith (f : ℝ ≃o ℝ) p k) :
    ThompsonF.logSlopeOne f = ofAdd (k (Fin.last n)) :=
  ThompsonF.logSlopeOne_eq_ofAdd_iff.2 (by simpa using h.eventually_nhdsLT_one_apply_eq)

end IsDyadicPLWith

namespace ThompsonF

/-! ### Trivial slopes -/

/-- The slope of `f` at `0` is `1` exactly when `f` is the identity near `0`. -/
theorem logSlopeZero_eq_one_iff {f : ThompsonF} :
    logSlopeZero f = 1 ↔ ∀ᶠ t in 𝓝 0, (f : ℝ ≃o ℝ) t = t := by
  rw [← ofAdd_zero, logSlopeZero_eq_ofAdd_iff, ← nhdsLE_sup_nhdsGT, eventually_sup]
  simp only [zpow_zero, one_mul, iff_and_self]
  exact fun _ ↦ eventually_mem_nhdsWithin.mono fun _ ht ↦ apply_of_nonpos f ht

/-- The slope of `f` at `1` is `1` exactly when `f` is the identity near `1`. -/
theorem logSlopeOne_eq_one_iff {f : ThompsonF} :
    logSlopeOne f = 1 ↔ ∀ᶠ t in 𝓝 1, (f : ℝ ≃o ℝ) t = t := by
  rw [← ofAdd_zero, logSlopeOne_eq_ofAdd_iff, ← nhdsLT_sup_nhdsGE, eventually_sup]
  simp only [zpow_zero, one_mul, add_sub_cancel, iff_self_and]
  exact fun _ ↦ eventually_mem_nhdsWithin.mono fun _ ht ↦ apply_of_one_le f ht

/-- Both slopes of `f` at the endpoints are `1` exactly when `f` is the identity near `0` and near
`1`. -/
theorem mem_ker_logSlopeZero_prod_logSlopeOne_iff {f : ThompsonF} :
    f ∈ (logSlopeZero.prod logSlopeOne).ker ↔
      (∀ᶠ t in 𝓝 0, (f : ℝ ≃o ℝ) t = t) ∧ ∀ᶠ t in 𝓝 1, (f : ℝ ≃o ℝ) t = t := by
  rw [MonoidHom.ker_prod, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker,
    logSlopeZero_eq_one_iff, logSlopeOne_eq_one_iff]

/-! ### Values on the shift and on the generators -/

/-- A shifted element is the identity near `0`. -/
@[simp]
theorem logSlopeZero_shift (f : ThompsonF) : logSlopeZero (shift f) = 1 :=
  logSlopeZero_eq_one_iff.2 <| mem_of_superset (Iic_mem_nhds one_half_pos) fun _ ht ↦
    shift_apply_of_le_half f ht

/-- The shift preserves the slope at `1`. -/
@[simp]
theorem logSlopeOne_shift (f : ThompsonF) : logSlopeOne (shift f) = logSlopeOne f := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * t - 1) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
      eventually_mem_nhdsWithin.mono fun t (ht : t < 1) ↦ by simp only [mem_Iio]; linarith⟩
    exact Continuous.tendsto' (by fun_prop) _ _ (by norm_num)
  rw [← ofAdd_toAdd (logSlopeOne f), logSlopeOne_eq_ofAdd_iff]
  filter_upwards [hlim.eventually (eventually_nhdsLT_one_apply_eq f)] with t ht
  rw [shift_apply, ht]
  ring

/-- The slope of `x 0` at `0` is `1 / 2`. -/
@[simp]
theorem logSlopeZero_x_zero : logSlopeZero (x 0) = ofAdd (-1) := by
  rw [logSlopeZero_eq_ofAdd_iff]
  filter_upwards [Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with t ht
  rw [x_apply_eq_add_div_two 0 ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩,
    zpow_neg_one]
  ring

/-- The generators other than `x 0` are the identity near `0`. -/
@[simp]
theorem logSlopeZero_x_of_ne_zero {n : ℕ} (hn : n ≠ 0) : logSlopeZero (x n) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← shift_x, logSlopeZero_shift]

/-- The slope of every generator at `1` is `2`. -/
@[simp]
theorem logSlopeOne_x (n : ℕ) : logSlopeOne (x n) = ofAdd 1 := by
  induction n with
  | zero =>
    rw [logSlopeOne_eq_ofAdd_iff]
    filter_upwards [Ico_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
    rw [x_apply_eq_two_mul_sub_one 0 ⟨by norm_num; linarith [ht.1], ht.2.le⟩]
    ring
  | succ n ih => rw [← shift_x, logSlopeOne_shift, ih]

/-! ### The map to `ℤ²` -/

/-- The slopes at the two endpoints take every pair of powers of `2` as values. -/
theorem logSlopeZero_prod_logSlopeOne_surjective :
    Function.Surjective (logSlopeZero.prod logSlopeOne) := by
  rintro ⟨a, b⟩
  refine ⟨x 0 ^ (-a.toAdd) * x 1 ^ (a.toAdd + b.toAdd), Prod.ext ?_ ?_⟩ <;>
    apply toAdd.injective <;> simp

/-- Thompson's group `F` is not simple: the elements that are the identity near `0` form a proper
nontrivial normal subgroup. -/
theorem not_isSimpleGroup : ¬ IsSimpleGroup ThompsonF := fun _ ↦ by
  rcases (logSlopeZero.normal_ker).eq_bot_or_eq_top with h | h
  · have hx : x 1 = 1 := by
      rw [← Subgroup.mem_bot, ← h, MonoidHom.mem_ker, logSlopeZero_x_of_ne_zero one_ne_zero]
    exact absurd (logSlopeOne_x 1) (by rw [hx, map_one, eq_comm, ofAdd_eq_one]; exact one_ne_zero)
  · have hx : x 0 ∈ logSlopeZero.ker := h ▸ Subgroup.mem_top _
    simp [MonoidHom.mem_ker] at hx

end ThompsonF

end TauCeti
