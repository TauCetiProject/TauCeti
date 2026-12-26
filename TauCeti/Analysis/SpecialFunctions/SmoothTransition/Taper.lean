/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth tapers

The smooth taper `w(t) = θ((T - t) / ε)`, where `θ` is the smooth transition
`Real.smoothTransition`, switches off smoothly over `[T - ε, T]`. It is used to cut off a function
at a point `T`, over a window of width `ε`, without disturbing it before the window.

For `ε > 0`:

* `w` is smooth, takes values in `[0, 1]` and is nonincreasing; it equals `1` exactly on
  `t ≤ T - ε` and `0` exactly on `t ≥ T` (`TauCeti.smoothTaper_eq_one_iff`,
  `TauCeti.smoothTaper_eq_zero_iff`);
* every derivative of `w` of positive order vanishes outside `(T - ε, T)`, in particular at both
  joins `T - ε` and `T` (`TauCeti.iteratedDeriv_smoothTaper_eq_zero_of_notMem_Ioo`);
* at the midpoint `T - ε / 2` the taper is `1 / 2` and its derivative is `-2 / ε`
  (`TauCeti.smoothTaper_sub_half`, `TauCeti.deriv_smoothTaper_sub_half`);
* `w(t)` vanishes faster than every power of `T - t`
  (`TauCeti.exists_smoothTaper_le_mul_abs_pow`), so the product of `w` with a function that grows
  at most polynomially in `1 / (T - t)` tends to zero at `T`, uniformly in parameters
  (`TauCeti.tendstoUniformly_smoothTaper_mul`).
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology Nat

namespace TauCeti

variable {T ε t : ℝ}

/-- The smooth taper `w(t) = θ((T - t) / ε)`, where `θ` is `Real.smoothTransition`. For `ε > 0` it
decreases from `1` to `0` over `[T - ε, T]`: it equals `1` up to `T - ε` and `0` from `T` on. For
`ε ≠ 0` it is `1 - θ((t - (T - ε)) / ε)` (`smoothTaper_eq_one_sub`). -/
def smoothTaper (T ε t : ℝ) : ℝ :=
  smoothTransition ((T - t) / ε)

/-- Unfold the smooth taper. -/
theorem smoothTaper_def (T ε t : ℝ) : smoothTaper T ε t = smoothTransition ((T - t) / ε) :=
  (rfl)

/-- The smooth taper is one minus the smooth transition started at `T - ε`. -/
theorem smoothTaper_eq_one_sub (hε : ε ≠ 0) :
    smoothTaper T ε t = 1 - smoothTransition ((t - (T - ε)) / ε) := by
  rw [smoothTaper_def, ← smoothTransition.one_sub]
  congr 1
  field_simp
  ring

/-- The smooth taper is nonnegative. -/
theorem smoothTaper_nonneg (T ε t : ℝ) : 0 ≤ smoothTaper T ε t :=
  smoothTransition.nonneg _

/-- The smooth taper is at most one. -/
theorem smoothTaper_le_one (T ε t : ℝ) : smoothTaper T ε t ≤ 1 :=
  smoothTransition.le_one _

/-- The smooth taper is smooth. -/
theorem contDiff_smoothTaper {n : ℕ∞} (T ε : ℝ) : ContDiff ℝ n (smoothTaper T ε) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

/-- The smooth taper is nonincreasing. -/
theorem antitone_smoothTaper (T : ℝ) (hε : 0 ≤ ε) : Antitone (smoothTaper T ε) :=
  fun _ _ h ↦ smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε)

/-- The smooth taper equals one exactly up to the start `T - ε` of the taper. -/
@[simp]
theorem smoothTaper_eq_one_iff (hε : 0 < ε) : smoothTaper T ε t = 1 ↔ t ≤ T - ε := by
  rw [smoothTaper_def, smoothTransition.eq_one_iff_one_le, one_le_div hε]
  constructor <;> intro h <;> linarith

/-- The smooth taper vanishes exactly from the end `T` of the taper on. -/
@[simp]
theorem smoothTaper_eq_zero_iff (hε : 0 < ε) : smoothTaper T ε t = 0 ↔ T ≤ t := by
  rw [smoothTaper_def, smoothTransition.zero_iff_nonpos, div_le_iff₀ hε, zero_mul, sub_nonpos]

/-- The smooth taper equals one up to the start `T - ε` of the taper. -/
@[simp]
theorem smoothTaper_eq_one_of_le_sub (hε : 0 < ε) (ht : t ≤ T - ε) : smoothTaper T ε t = 1 :=
  (smoothTaper_eq_one_iff hε).2 ht

/-- The smooth taper vanishes from the end `T` of the taper on. -/
@[simp]
theorem smoothTaper_eq_zero_of_le (hε : 0 ≤ ε) (ht : T ≤ t) : smoothTaper T ε t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε)

/-- The smooth taper is positive before the end `T` of the taper. -/
theorem smoothTaper_pos (hε : 0 < ε) (ht : t < T) : 0 < smoothTaper T ε t :=
  smoothTransition.pos_of_pos (div_pos (by linarith) hε)

/-- The smooth taper is less than one after the start `T - ε` of the taper. -/
theorem smoothTaper_lt_one (hε : 0 ≤ ε) (ht : T - ε < t) : smoothTaper T ε t < 1 := by
  rcases hε.eq_or_lt with rfl | hε
  · simp [smoothTaper_def]
  exact smoothTransition.lt_one_of_lt_one ((div_lt_one hε).2 (by linarith))

/-- The smooth taper is `1 / 2` at the midpoint `T - ε / 2` of the taper. -/
@[simp]
theorem smoothTaper_sub_half (hε : ε ≠ 0) : smoothTaper T ε (T - ε / 2) = 1 / 2 := by
  rw [smoothTaper_def, show (T - (T - ε / 2)) / ε = 1 / 2 by field_simp; ring,
    smoothTransition.half]

/-- The derivative of the smooth taper at `t` is `-θ'((T - t) / ε) / ε`. -/
theorem hasDerivAt_smoothTaper (T ε t : ℝ) :
    HasDerivAt (smoothTaper T ε) (-(deriv smoothTransition ((T - t) / ε) / ε)) t := by
  have h : HasDerivAt (fun y ↦ (T - y) / ε) (-1 / ε) t :=
    ((hasDerivAt_id' t).const_sub T).div_const ε
  rw [show -(deriv smoothTransition ((T - t) / ε) / ε) =
    deriv smoothTransition ((T - t) / ε) * (-1 / ε) by ring]
  exact h.smoothTransition

/-- The derivative of the smooth taper at `t` is `-θ'((T - t) / ε) / ε`. -/
theorem deriv_smoothTaper (T ε t : ℝ) :
    deriv (smoothTaper T ε) t = -(deriv smoothTransition ((T - t) / ε) / ε) :=
  (hasDerivAt_smoothTaper T ε t).deriv

/-- The derivative of the smooth taper is nonpositive. -/
theorem deriv_smoothTaper_nonpos (T : ℝ) (hε : 0 ≤ ε) (t : ℝ) : deriv (smoothTaper T ε) t ≤ 0 :=
  (antitone_smoothTaper T hε).deriv_nonpos

/-- The derivative of the smooth taper is `-2 / ε` at the midpoint `T - ε / 2` of the taper. -/
theorem deriv_smoothTaper_sub_half : deriv (smoothTaper T ε) (T - ε / 2) = -2 / ε := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [deriv_smoothTaper]
  rw [deriv_smoothTaper, show (T - (T - ε / 2)) / ε = 1 / 2 by field_simp; ring,
    smoothTransition.deriv_half, neg_div]

/-- The derivative of the smooth taper is smooth. -/
theorem contDiff_deriv_smoothTaper {n : ℕ∞} (T ε : ℝ) : ContDiff ℝ n (deriv (smoothTaper T ε)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_smoothTaper (n := ⊤) T ε)).2.of_le
    (by exact_mod_cast le_top)

/-- Every derivative of positive order of the smooth taper vanishes outside `(T - ε, T)`, in
particular at both ends `T - ε` and `T` of the taper. -/
theorem iteratedDeriv_smoothTaper_eq_zero_of_notMem_Ioo (hε : 0 ≤ ε) {n : ℕ} (hn : n ≠ 0)
    (ht : t ∉ Ioo (T - ε) T) : iteratedDeriv n (smoothTaper T ε) t = 0 := by
  -- `smoothTaper T ε` is the smooth transition composed with the affine map `s ↦ ε⁻¹ (T - s)`.
  have h := congrFun (iteratedDeriv_comp_const_sub n (fun u ↦ smoothTransition (ε⁻¹ * u)) T) t
  simp only [iteratedDeriv_comp_const_mul ((smoothTransition.contDiff (n := ⊤)).of_le
    (by exact_mod_cast le_top)) ε⁻¹] at h
  have hθ : ε⁻¹ * (T - t) ∉ Ioo 0 1 := by
    rw [← div_eq_inv_mul]
    rcases hε.eq_or_lt with rfl | hε
    · simp
    rw [mem_Ioo, div_pos_iff_of_pos_right hε, div_lt_one hε]
    exact fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
  simp only [smoothTransition.iteratedDeriv_eq_zero_of_notMem_Ioo hn hθ, mul_zero, smul_zero] at h
  rwa [show smoothTaper T ε = fun s ↦ smoothTransition (ε⁻¹ * (T - s)) from
    funext fun s ↦ by rw [smoothTaper_def, div_eq_inv_mul]]

/-- The derivative of the smooth taper vanishes outside `(T - ε, T)`. -/
theorem deriv_smoothTaper_eq_zero_of_notMem_Ioo (hε : 0 ≤ ε) (ht : t ∉ Ioo (T - ε) T) :
    deriv (smoothTaper T ε) t = 0 := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_smoothTaper_eq_zero_of_notMem_Ioo hε one_ne_zero ht

/-- The smooth taper vanishes at the end `T` faster than every power of `T - t`. -/
theorem exists_smoothTaper_le_mul_abs_pow (T ε : ℝ) (n : ℕ) :
    ∃ C, ∀ t, smoothTaper T ε t ≤ C * |T - t| ^ n := by
  obtain ⟨C₀, hθ⟩ := smoothTransition.exists_le_mul_abs_pow n
  refine ⟨C₀ / |ε| ^ n, fun t ↦ ?_⟩
  calc smoothTaper T ε t ≤ C₀ * |(T - t) / ε| ^ n := hθ _
    _ = C₀ / |ε| ^ n * |T - t| ^ n := by rw [abs_div, div_pow]; ring

/-- **Zero trace at the end of a taper.** If `g x t` grows at most like a power of
`1 / (T - t)` as `t ↑ T`, uniformly in `x`, then the tapered quantity `w(t) g x t` tends to zero
as `t → T`, uniformly in `x`. -/
theorem tendstoUniformly_smoothTaper_mul {X : Type*} (hε : 0 ≤ ε) {g : X → ℝ → ℝ} {M : ℝ}
    {m : ℕ} (hg : ∀ᶠ t in 𝓝[<] T, ∀ x, |g x t| ≤ M / (T - t) ^ m) :
    TendstoUniformly (fun t x ↦ smoothTaper T ε t * g x t) 0 (𝓝 T) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨C, hC⟩ := exists_smoothTaper_le_mul_abs_pow T ε (m + 1)
  have hlim : Tendsto (fun t ↦ C * |M| * |T - t|) (𝓝 T) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ C * |M| * |T - t| := by fun_prop
    simpa using this.tendsto T
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  constructor
  · filter_upwards [hg, nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds hδ)),
      self_mem_nhdsWithin] with t hgt hsmall htT x
    have hTt : 0 < T - t := sub_pos.2 htT
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (smoothTaper_nonneg T ε t)]
    calc smoothTaper T ε t * |g x t| ≤ C * |T - t| ^ (m + 1) * (|M| / (T - t) ^ m) :=
          mul_le_mul (hC t) ((hgt x).trans (by gcongr; exact le_abs_self M)) (abs_nonneg _)
            ((smoothTaper_nonneg T ε t).trans (hC t))
      _ = C * |M| * |T - t| := by
          rw [abs_of_pos hTt, pow_succ]
          field_simp
      _ < δ := hsmall
  · filter_upwards [self_mem_nhdsWithin] with t ht x
    simp [smoothTaper_eq_zero_of_le hε ht, hδ]

/-- **Zero trace at the end of a taper**, pointwise: if `g t` grows at most like a power of
`1 / (T - t)` as `t ↑ T`, then `w(t) g t` tends to zero as `t → T`. -/
theorem tendsto_smoothTaper_mul (hε : 0 ≤ ε) {g : ℝ → ℝ} {M : ℝ} {m : ℕ}
    (hg : ∀ᶠ t in 𝓝[<] T, |g t| ≤ M / (T - t) ^ m) :
    Tendsto (fun t ↦ smoothTaper T ε t * g t) (𝓝 T) (𝓝 0) :=
  (tendstoUniformly_smoothTaper_mul (X := Unit) (g := fun _ ↦ g) hε
    (hg.mono fun _ h _ ↦ h)).tendsto_at ()

end TauCeti
