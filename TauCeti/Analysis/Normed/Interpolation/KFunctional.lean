/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
import TauCeti.Analysis.Convex.Monotone

/-!
# The `K`-functional of a compatible couple

For a compatible couple `(X₀, X₁)` and `t ≥ 0`, Peetre's `K`-functional on the sum space is
`K(t, u) = inf {‖x₀‖ + t ‖x₁‖ | u = x₀ + x₁}`. It is the building block of the real
interpolation method: the space `(X₀, X₁)_{θ,q}` consists of the `u` for which
`t ↦ t^(-θ) K(t, u)` lies in `L^q(dt / t)`.

We prove the basic properties of `K` from Bergh–Löfström, §3.1:

* `K(1, ·)` is the sum norm (`kFunctional_one`);
* for fixed `t ≥ 0`, `K(t, ·)` is a seminorm (`kFunctional_add_le`, `kFunctional_smul`),
  and for `t > 0` a norm equivalent to the sum norm, with
  `min 1 t * ‖u‖ ≤ K(t, u) ≤ max 1 t * ‖u‖`; it is `max 1 t`-Lipschitz
  (`lipschitzWith_kFunctional`);
* for fixed `u`, `t ↦ K(t, u)` is nonnegative, monotone and concave on `[0, ∞)`, hence continuous
  on `(0, ∞)` (`continuousOn_kFunctional`) with `t ↦ K(t, u) / t` antitone on `(0, ∞)`
  (`antitoneOn_kFunctional_div`), and `K(t, u) ≤ max 1 (t / s) * K(s, u)` for `s > 0`;
* elements of `X₀`, `X₁` and the intersection satisfy `K(t, x₀) ≤ ‖x₀‖`, `K(t, x₁) ≤ t ‖x₁‖`
  and `K(t, x) ≤ min 1 t * ‖x‖`;
* an additive map of sum spaces restricting to maps `X₀ → Y₀`, `X₁ → Y₁` bounded by `M₀ > 0`
  and `M₁`, for instance a linear map or a real-linear map from a couple of complex spaces,
  satisfies `K(t, T u) ≤ M₀ K(t M₁ / M₀, u)` (`kFunctional_map_le`);
* the couple `(a X₀, b X₁)` with rescaled endpoint norms has
  `K(t, u) = ‖a‖ K_{(X₀, X₁)}(t ‖b‖ / ‖a‖, u)` for `t ≥ 0` (`kFunctional_rescale`);
* for the couple `(X, X)`, `K(t, u) = min 1 t * ‖u‖` (`kFunctional_refl`);
* for every `c > 1`, every `u` has near-optimal decompositions `u = a₀(s) + a₁(s)` with
  `‖a₀(s)‖ + s ‖a₁(s)‖ ≤ c K(s, u)` (`exists_decomposition_le_mul`), and such a decomposition
  satisfies `t ‖a₁(s)‖ ≤ c K(t, u)` for `0 < t ≤ s` (`mul_norm_le_mul_kFunctional`);
* in the exponential scale, `s ↦ log K(e ^ s, u)` is monotone with difference quotients at most
  `1` (`monotone_log_kFunctional_exp`, `log_kFunctional_exp_le_add`);
* every `x` in the intersection has a dyadic decomposition `x = ∑ⱼ uⱼ`, `j ∈ ℤ`, with
  `‖uⱼ‖_{X₀} ≤ 4 K(2 ^ j, x)` and `2 ^ j ‖uⱼ‖_{X₁} ≤ 6 K(2 ^ j, x)`
  (`CompatibleCouple.DyadicDecomposition`, `nonempty_dyadicDecomposition`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §3.1.
-/

public noncomputable section

namespace TauCeti

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-- Peetre's `K`-functional `K(t, u) = inf {‖x₀‖ + t ‖x₁‖ | u = x₀ + x₁}` on the sum space of a
compatible couple. It is meaningful for `t ≥ 0`, which the lemmas below assume where needed.
Negative parameters are outside the intended API: for `t < 0` the infimum need not be bounded
below, and no property of the value is claimed. -/
def kFunctional (t : ℝ) (u : C.SumSpace) : ℝ :=
  ⨅ x : {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u}, ‖x.val.1‖ + t * ‖x.val.2‖

variable {C} {s t : ℝ} {u v : C.SumSpace}

/-- Every element `u` of the sum space has a decomposition `u = x₀ + x₁`, so the infima over
decompositions defining `K(t, u)` and similar functionals range over a nonempty type. -/
lemma nonempty_decomposition (u : C.SumSpace) :
    Nonempty {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u} :=
  let ⟨x₀, x₁, h⟩ := C.exists_fstToSum_add_sndToSum_eq u
  ⟨⟨(x₀, x₁), h⟩⟩

/-- Each decomposition `u = x₀ + x₁` bounds `K(t, u)` by `‖x₀‖ + t ‖x₁‖`. -/
theorem kFunctional_le (ht : 0 ≤ t) {x₀ : X₀} {x₁ : X₁}
    (h : C.fstToSum x₀ + C.sndToSum x₁ = u) : C.kFunctional t u ≤ ‖x₀‖ + t * ‖x₁‖ := by
  rw [kFunctional]
  exact ciInf_le (f := fun x : {x : X₀ × X₁ // C.fstToSum x.1 + C.sndToSum x.2 = u} =>
    ‖x.val.1‖ + t * ‖x.val.2‖) ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩ ⟨(x₀, x₁), h⟩

/-- `K(t, u)` is the largest lower bound of `‖x₀‖ + t ‖x₁‖` over the decompositions
`u = x₀ + x₁`. -/
theorem le_kFunctional_iff (ht : 0 ≤ t) {r : ℝ} :
    r ≤ C.kFunctional t u ↔
      ∀ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u → r ≤ ‖x₀‖ + t * ‖x₁‖ := by
  refine ⟨fun hr x₀ x₁ h => hr.trans (kFunctional_le ht h), fun H => ?_⟩
  have := nonempty_decomposition u
  exact le_ciInf fun x => H x.val.1 x.val.2 x.property

theorem kFunctional_lt_iff (ht : 0 ≤ t) {r : ℝ} :
    C.kFunctional t u < r ↔
      ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u ∧ ‖x₀‖ + t * ‖x₁‖ < r := by
  simp only [← not_le, le_kFunctional_iff ht, not_forall, exists_prop]

theorem kFunctional_nonneg (ht : 0 ≤ t) : 0 ≤ C.kFunctional t u :=
  (le_kFunctional_iff ht).2 fun _ _ _ => by positivity

@[simp]
theorem kFunctional_zero (ht : 0 ≤ t) : C.kFunctional t 0 = 0 :=
  le_antisymm ((kFunctional_le ht (x₀ := 0) (x₁ := 0) (by simp)).trans_eq (by simp))
    (kFunctional_nonneg ht)

/-- At `t = 1` the `K`-functional is the norm of the sum space. -/
@[simp]
theorem kFunctional_one (u : C.SumSpace) : C.kFunctional 1 u = ‖u‖ := by
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) ((le_kFunctional_iff zero_le_one).2 ?_)
  · obtain ⟨x₀, x₁, h, hr⟩ := C.norm_sumSpace_lt_iff.1 hr
    exact (kFunctional_lt_iff zero_le_one).2 ⟨x₀, x₁, h, by simpa using hr⟩
  · rintro x₀ x₁ rfl
    simpa using C.norm_fstToSum_add_sndToSum_le x₀ x₁

variable (C) in
theorem kFunctional_fstToSum_le (ht : 0 ≤ t) (x : X₀) : C.kFunctional t (C.fstToSum x) ≤ ‖x‖ :=
  (kFunctional_le ht (x₀ := x) (x₁ := 0) (by simp)).trans_eq (by simp)

variable (C) in
theorem kFunctional_sndToSum_le (ht : 0 ≤ t) (x : X₁) :
    C.kFunctional t (C.sndToSum x) ≤ t * ‖x‖ :=
  (kFunctional_le ht (x₀ := 0) (x₁ := x) (by simp)).trans_eq (by simp)

/-- On the intersection, `K(t, x) ≤ min 1 t * ‖x‖`. -/
theorem kFunctional_fstToSum_interFst_le (ht : 0 ≤ t) (x : C.inter) :
    C.kFunctional t (C.fstToSum (C.interFst x)) ≤ min 1 t * ‖x‖ := by
  rcases le_total 1 t with h | h
  · rw [min_eq_left h, one_mul]
    exact (C.kFunctional_fstToSum_le ht _).trans (C.norm_interFst_le x)
  · rw [min_eq_right h, C.fstToSum_interFst]
    exact (C.kFunctional_sndToSum_le ht _).trans (by gcongr; exact C.norm_interSnd_le x)

/-- Near-optimal decompositions of an element of the intersection can be taken in the
intersection: if `K(t, x) < r`, then `x = y + z` with `y, z` in the intersection and
`‖y‖_{X₀} + t ‖z‖_{X₁} < r`. Indeed, in any decomposition `x = x₀ + x₁` with `x₀ ∈ X₀` and
`x₁ ∈ X₁`, both `x₀ = x - x₁` and `x₁ = x - x₀` lie in `X₀ ∩ X₁`. -/
theorem exists_add_eq_and_norm_interFst_add_mul_norm_interSnd_lt (ht : 0 ≤ t) (x : C.inter)
    {r : ℝ} (hr : C.kFunctional t (C.fstToSum (C.interFst x)) < r) :
    ∃ y z : C.inter, y + z = x ∧ ‖C.interFst y‖ + t * ‖C.interSnd z‖ < r := by
  obtain ⟨x₀, x₁, hx, hlt⟩ := (kFunctional_lt_iff ht).1 hr
  have hV : C.embed₀ x₀ + C.embed₁ x₁ = C.embed₀ (C.interFst x) := by
    simpa only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum] using
      congrArg C.sumSpaceEmbed hx
  have hx' := C.embed₀_interFst x
  refine ⟨⟨(x₀, C.interSnd x - x₁), ?_⟩, ⟨(C.interFst x - x₀, x₁), ?_⟩, ?_, ?_⟩
  · rw [mem_inter_iff, map_sub, ← hx', ← hV]
    abel
  · rw [mem_inter_iff, map_sub, ← hV]
    abel
  · ext <;> simp [interFst_apply, interSnd_apply]
  · simpa [interFst_apply, interSnd_apply] using hlt

/-- `t ↦ K(t, u)` is monotone on `[0, ∞)`. -/
theorem kFunctional_mono (hs : 0 ≤ s) (hst : s ≤ t) (u : C.SumSpace) :
    C.kFunctional s u ≤ C.kFunctional t u :=
  (le_kFunctional_iff (hs.trans hst)).2 fun _ _ h =>
    (kFunctional_le hs h).trans (by gcongr)

/-- `t ↦ K(t, u)` is concave on `[0, ∞)`, being an infimum of affine functions of `t`. -/
theorem concaveOn_kFunctional (u : C.SumSpace) :
    ConcaveOn ℝ (Set.Ici 0) (C.kFunctional · u) := by
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hs ht
  simp only [smul_eq_mul]
  refine (le_kFunctional_iff (by positivity)).2 fun x₀ x₁ h => ?_
  calc a * C.kFunctional s u + b * C.kFunctional t u
      ≤ a * (‖x₀‖ + s * ‖x₁‖) + b * (‖x₀‖ + t * ‖x₁‖) := by
        gcongr
        · exact kFunctional_le hs h
        · exact kFunctional_le ht h
    _ = ‖x₀‖ + (a * s + b * t) * ‖x₁‖ := by linear_combination ‖x₀‖ * hab

/-- Changing the parameter from `s` to `t` multiplies `K` by at most `max 1 (t / s)`. -/
theorem kFunctional_le_max_mul (hs : 0 < s) (ht : 0 ≤ t) (u : C.SumSpace) :
    C.kFunctional t u ≤ max 1 (t / s) * C.kFunctional s u := by
  conv_rhs => rw [kFunctional, Real.mul_iInf_of_nonneg (by positivity)]
  have := nonempty_decomposition u
  refine le_ciInf fun ⟨⟨x₀, x₁⟩, h⟩ => (kFunctional_le ht h).trans ?_
  have h₁ : 1 ≤ max 1 (t / s) := le_max_left _ _
  have h₂ : t / s ≤ max 1 (t / s) := le_max_right _ _
  calc ‖x₀‖ + t * ‖x₁‖ = 1 * ‖x₀‖ + t / s * (s * ‖x₁‖) := by field_simp
    _ ≤ max 1 (t / s) * ‖x₀‖ + max 1 (t / s) * (s * ‖x₁‖) := by gcongr
    _ = max 1 (t / s) * (‖x₀‖ + s * ‖x₁‖) := by ring

/-- For fixed `u`, `t ↦ K(t, u) / t` is antitone on `(0, ∞)`. -/
theorem antitoneOn_kFunctional_div (u : C.SumSpace) :
    AntitoneOn (fun t ↦ C.kFunctional t u / t) (Set.Ioi 0) :=
  ((concaveOn_kFunctional u).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_div_of_nonneg
    fun _ ht ↦ kFunctional_nonneg ht.le

/-- Changing the parameter from `s` to `t` multiplies `K` by at least `min 1 (t / s)`. -/
theorem min_mul_kFunctional_le (hs : 0 < s) (ht : 0 ≤ t) (u : C.SumSpace) :
    min 1 (t / s) * C.kFunctional s u ≤ C.kFunctional t u := by
  refine (le_kFunctional_iff ht).2 fun x₀ x₁ h => ?_
  have h₁ : min 1 (t / s) ≤ 1 := min_le_left _ _
  have h₂ : min 1 (t / s) ≤ t / s := min_le_right _ _
  calc min 1 (t / s) * C.kFunctional s u ≤ min 1 (t / s) * (‖x₀‖ + s * ‖x₁‖) := by
        gcongr
        exact kFunctional_le hs.le h
    _ = min 1 (t / s) * ‖x₀‖ + min 1 (t / s) * (s * ‖x₁‖) := by ring
    _ ≤ 1 * ‖x₀‖ + t / s * (s * ‖x₁‖) := by gcongr
    _ = ‖x₀‖ + t * ‖x₁‖ := by field_simp

/-- For `t ≥ 0`, `K(t, u)` is at most `max 1 t` times the sum norm of `u`. -/
theorem kFunctional_le_max_one_mul_norm (ht : 0 ≤ t) (u : C.SumSpace) :
    C.kFunctional t u ≤ max 1 t * ‖u‖ := by
  simpa using kFunctional_le_max_mul zero_lt_one ht u

/-- For `t ≥ 0`, `K(t, u)` is at least `min 1 t` times the sum norm of `u`; with the upper bound
`kFunctional_le_max_one_mul_norm`, `K(t, ·)` is equivalent to the sum norm for `t > 0`. -/
theorem min_one_mul_norm_le_kFunctional (ht : 0 ≤ t) (u : C.SumSpace) :
    min 1 t * ‖u‖ ≤ C.kFunctional t u := by
  simpa using min_mul_kFunctional_le zero_lt_one ht u

/-- For `t > 0`, `K(t, ·)` vanishes only at zero. -/
theorem kFunctional_eq_zero_iff [T1Space V] (ht : 0 < t) :
    C.kFunctional t u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ kFunctional_zero ht.le⟩
  have h' := min_one_mul_norm_le_kFunctional ht.le u
  rw [h] at h'
  have hu : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right h' (lt_min zero_lt_one ht)
  exact norm_le_zero_iff.1 hu

/-- For `t > 0`, `K(t, u)` is positive exactly when `u ≠ 0`. -/
theorem kFunctional_pos_iff [T1Space V] (ht : 0 < t) :
    0 < C.kFunctional t u ↔ u ≠ 0 :=
  (kFunctional_nonneg ht.le).lt_iff_ne'.trans (kFunctional_eq_zero_iff ht).not

/-- Exchanging the endpoints inverts the parameter of the `K`-functional: for `t > 0`,
`K_{(X₁, X₀)}(t, u) = t K_{(X₀, X₁)}(t⁻¹, u)`. -/
theorem kFunctional_swap [T1Space V] (ht : 0 < t) (u : C.SumSpace) :
    C.swap.kFunctional t (C.sumSwap u) = t * C.kFunctional t⁻¹ u := by
  -- decompositions of `u` in the two couples correspond by exchanging their components
  have hdec (y₀ : X₁) (y₁ : X₀) :
      C.swap.fstToSum y₀ + C.swap.sndToSum y₁ = C.sumSwap u ↔
        C.fstToSum y₁ + C.sndToSum y₀ = u := by
    rw [← C.sumSwap.injective.eq_iff, map_add, sumSwap_fstToSum, sumSwap_sndToSum, add_comm]
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' ht, div_eq_inv_mul]
    refine (le_kFunctional_iff (inv_nonneg.2 ht.le)).2 fun x₀ x₁ hx ↦ ?_
    calc t⁻¹ * C.swap.kFunctional t (C.sumSwap u) ≤ t⁻¹ * (‖x₁‖ + t * ‖x₀‖) :=
          mul_le_mul_of_nonneg_left (kFunctional_le ht.le ((hdec x₁ x₀).2 hx))
            (inv_nonneg.2 ht.le)
      _ = ‖x₀‖ + t⁻¹ * ‖x₁‖ := by field_simp; ring
  · refine (le_kFunctional_iff ht.le).2 fun y₀ y₁ hy ↦ ?_
    calc t * C.kFunctional t⁻¹ u ≤ t * (‖y₁‖ + t⁻¹ * ‖y₀‖) :=
          mul_le_mul_of_nonneg_left (kFunctional_le (inv_nonneg.2 ht.le) ((hdec y₀ y₁).1 hy))
            ht.le
      _ = ‖y₀‖ + t * ‖y₁‖ := by field_simp; ring

/-- For `t ≥ 0`, `K(t, ·)` is subadditive: `K(t, u + v) ≤ K(t, u) + K(t, v)`. -/
theorem kFunctional_add_le (ht : 0 ≤ t) (u v : C.SumSpace) :
    C.kFunctional t (u + v) ≤ C.kFunctional t u + C.kFunctional t v := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨x₀, x₁, hx, hxε⟩ :=
    (kFunctional_lt_iff ht).1 (lt_add_of_pos_right (C.kFunctional t u) (half_pos hε))
  obtain ⟨y₀, y₁, hy, hyε⟩ :=
    (kFunctional_lt_iff ht).1 (lt_add_of_pos_right (C.kFunctional t v) (half_pos hε))
  refine (kFunctional_le ht (x₀ := x₀ + y₀) (x₁ := x₁ + y₁) ?_).trans_lt ?_
  · rw [← hx, ← hy, map_add, map_add]
    abel
  · have := mul_le_mul_of_nonneg_left (norm_add_le x₁ y₁) ht
    linarith [norm_add_le x₀ y₀]

/-- For `t ≥ 0`, `K(t, ·)` is subadditive over finite sums. -/
theorem kFunctional_sum_le {ι : Type*} (ht : 0 ≤ t) (s : Finset ι) (u : ι → C.SumSpace) :
    C.kFunctional t (∑ i ∈ s, u i) ≤ ∑ i ∈ s, C.kFunctional t (u i) :=
  Finset.le_sum_of_subadditive _ (kFunctional_zero ht).le (kFunctional_add_le ht) s u

private lemma kFunctional_smul_le (ht : 0 ≤ t) (c : 𝕜) (u : C.SumSpace) :
    C.kFunctional t (c • u) ≤ ‖c‖ * C.kFunctional t u := by
  conv_rhs => rw [kFunctional, Real.mul_iInf_of_nonneg (norm_nonneg c)]
  have := nonempty_decomposition u
  refine le_ciInf fun ⟨⟨x₀, x₁⟩, h⟩ =>
    (kFunctional_le ht (x₀ := c • x₀) (x₁ := c • x₁) ?_).trans_eq ?_
  · rw [map_smul, map_smul, ← smul_add, h]
  · simp only [norm_smul]
    ring

/-- For `t ≥ 0`, `K(t, ·)` is absolutely homogeneous: `K(t, c • u) = ‖c‖ * K(t, u)`. -/
theorem kFunctional_smul (ht : 0 ≤ t) (c : 𝕜) (u : C.SumSpace) :
    C.kFunctional t (c • u) = ‖c‖ * C.kFunctional t u := by
  refine le_antisymm (kFunctional_smul_le ht c u) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [kFunctional_zero ht]
  · calc ‖c‖ * C.kFunctional t u = ‖c‖ * C.kFunctional t (c⁻¹ • c • u) := by
          rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * C.kFunctional t (c • u)) := by
          gcongr
          exact kFunctional_smul_le ht _ _
      _ = C.kFunctional t (c • u) := by
          rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul]

/-- For `t ≥ 0`, `K(t, ·)` is Lipschitz for the sum norm, with constant `max 1 t`. -/
theorem lipschitzWith_kFunctional (ht : 0 ≤ t) :
    LipschitzWith (max 1 t).toNNReal (C.kFunctional t) :=
  LipschitzWith.of_le_add_mul' _ fun u v =>
    calc C.kFunctional t u = C.kFunctional t (v + (u - v)) := by rw [add_sub_cancel]
      _ ≤ C.kFunctional t v + C.kFunctional t (u - v) := kFunctional_add_le ht _ _
      _ ≤ C.kFunctional t v + max 1 t * dist u v := by
        rw [dist_eq_norm]
        gcongr
        exact kFunctional_le_max_one_mul_norm ht _

theorem continuous_kFunctional (ht : 0 ≤ t) : Continuous (C.kFunctional t) :=
  (lipschitzWith_kFunctional ht).continuous

/-- For fixed `u`, `t ↦ K(t, u)` is continuous on `(0, ∞)`, the interior of the half-line on
which it is concave. -/
theorem continuousOn_kFunctional (u : C.SumSpace) :
    ContinuousOn (C.kFunctional · u) (Set.Ioi 0) := by
  simpa using (concaveOn_kFunctional u).continuousOn_interior

/-- For every `c > 1`, every `u` has, for each `s > 0`, a near-optimal decomposition
`u = a₀(s) + a₁(s)` with `‖a₀(s)‖ + s ‖a₁(s)‖ ≤ c K(s, u)`. -/
theorem exists_decomposition_le_mul [T1Space V] {c : ℝ} (hc : 1 < c) (u : C.SumSpace) :
    ∃ (a₀ : ℝ → X₀) (a₁ : ℝ → X₁), (∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = u) ∧
      ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ c * C.kFunctional s u := by
  have (s : ℝ) (hs : 0 < s) :
      ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u ∧ ‖x₀‖ + s * ‖x₁‖ ≤ c * C.kFunctional s u := by
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, 0, by simp, by simp [kFunctional_zero hs.le]⟩
    have hK : 0 < C.kFunctional s u :=
      (kFunctional_nonneg hs.le).lt_of_ne' fun h => hu ((kFunctional_eq_zero_iff hs).1 h)
    obtain ⟨x₀, x₁, h, hlt⟩ := (kFunctional_lt_iff hs.le).1 (lt_mul_left hK hc)
    exact ⟨x₀, x₁, h, hlt.le⟩
  choose! a₀ a₁ ha hle using this
  exact ⟨a₀, a₁, ha, hle⟩

/-- For a decomposition `u = x₀ + x₁` with `‖x₀‖ + s ‖x₁‖ ≤ c K(s, u)` and `c ≥ 0`,
`t ‖x₁‖ ≤ c K(t, u)` for every `0 < t ≤ s`. -/
theorem mul_norm_le_mul_kFunctional {c : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hts : t ≤ s)
    {x₀ : X₀} {x₁ : X₁} (hx : ‖x₀‖ + s * ‖x₁‖ ≤ c * C.kFunctional s u) :
    t * ‖x₁‖ ≤ c * C.kFunctional t u := by
  have hs : 0 < s := ht.trans_le hts
  -- `K(t, u) / t` is decreasing: `t K(s, u) ≤ s K(t, u)`
  have hK := kFunctional_le_max_mul ht hs.le u
  rw [max_eq_right ((one_le_div ht).2 hts), div_mul_eq_mul_div, le_div_iff₀ ht] at hK
  refine le_of_mul_le_mul_left ?_ hs
  nlinarith [mul_le_mul_of_nonneg_left hx ht.le, mul_nonneg ht.le (norm_nonneg x₀),
    mul_le_mul_of_nonneg_left hK hc]

/-- In the exponential scale, `s ↦ log K(e ^ s, u)` is monotone. -/
theorem monotone_log_kFunctional_exp [T1Space V] (u : C.SumSpace) :
    Monotone fun s ↦ Real.log (C.kFunctional (Real.exp s) u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [kFunctional_zero (Real.exp_pos _).le, Real.log_zero]
    exact monotone_const
  exact fun s s' h ↦ Real.log_le_log ((kFunctional_pos_iff (Real.exp_pos s)).2 hu)
    (kFunctional_mono (Real.exp_pos s).le (Real.exp_le_exp.2 h) u)

/-- In the exponential scale, `s ↦ log K(e ^ s, u)` has difference quotients at most `1`:
`log K(e ^ t, u) ≤ log K(e ^ s, u) + (t - s)` for `s ≤ t`, since `K(t, u) / t` is decreasing. -/
theorem log_kFunctional_exp_le_add [T1Space V] (hst : s ≤ t) (u : C.SumSpace) :
    Real.log (C.kFunctional (Real.exp t) u) ≤
      Real.log (C.kFunctional (Real.exp s) u) + (t - s) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [kFunctional_zero (Real.exp_pos _).le, Real.log_zero, zero_add]
    linarith
  have hK (r : ℝ) : 0 < C.kFunctional (Real.exp r) u := (kFunctional_pos_iff (Real.exp_pos r)).2 hu
  have h := kFunctional_le_max_mul (C := C) (Real.exp_pos s) (Real.exp_pos t).le u
  rw [max_eq_right ((one_le_div (Real.exp_pos s)).2 (Real.exp_le_exp.2 hst)), ← Real.exp_sub] at h
  have := Real.log_le_log (hK t) h
  rwa [Real.log_mul (Real.exp_pos _).ne' (hK s).ne', Real.log_exp, add_comm] at this

section Dyadic

variable (C)

/-- Near-optimal decompositions `x = x⁰ⱼ + x¹ⱼ` inside the intersection for `K(2 ^ j, x)` at every
dyadic scale, with `‖x⁰ⱼ‖_{X₀} ≤ 2 K(2 ^ j, x)` and `2 ^ j ‖x¹ⱼ‖_{X₁} ≤ 2 K(2 ^ j, x)`. -/
private theorem exists_dyadic_split [T1Space V] (x : C.inter) :
    ∃ d : ℤ → C.inter × C.inter, (∀ j, (d j).1 + (d j).2 = x) ∧
      (∀ j : ℤ, ‖C.interFst (d j).1‖ ≤ 2 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x))) ∧
      (∀ j : ℤ, (2 : ℝ) ^ j * ‖C.interSnd (d j).2‖ ≤
        2 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x))) := by
  set K : ℝ → ℝ := fun t => C.kFunctional t (C.fstToSum (C.interFst x))
  have hpos (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hK0 (j : ℤ) : 0 ≤ K (2 ^ j) := kFunctional_nonneg (hpos j).le
  have hd (j : ℤ) : ∃ d : C.inter × C.inter, d.1 + d.2 = x ∧
      ‖C.interFst d.1‖ + 2 ^ j * ‖C.interSnd d.2‖ ≤ 2 * K (2 ^ j) := by
    by_cases hx : x = 0
    · exact ⟨(0, 0), by simp [hx], by simpa using mul_nonneg zero_le_two (hK0 j)⟩
    -- `K(2 ^ j, x) > 0`, so a decomposition within a factor `2` of the infimum exists
    have hKpos : 0 < K (2 ^ j) := by
      refine (hK0 j).lt_of_ne fun h => hx ?_
      have h0 := (kFunctional_eq_zero_iff (hpos j)).1 h.symm
      exact C.interFst_injective (C.fstToSum_injective (by simpa using h0))
    obtain ⟨y, z, hyz, hlt⟩ := C.exists_add_eq_and_norm_interFst_add_mul_norm_interSnd_lt
      (hpos j).le x (r := 2 * K (2 ^ j)) (by linarith)
    exact ⟨(y, z), hyz, hlt.le⟩
  choose d hdsum hdle using hd
  refine ⟨d, hdsum, fun j => ?_, fun j => ?_⟩
  · linarith [hdle j, mul_nonneg (hpos j).le (norm_nonneg (C.interSnd (d j).2))]
  · linarith [hdle j, norm_nonneg (C.interFst (d j).1)]

/-- The bounds on one dyadic piece `x⁰ⱼ - x⁰ⱼ₋₁ = x¹ⱼ₋₁ - x¹ⱼ`, from those on the near-optimal
decompositions at the scales `2 ^ j` and `2 ^ (j - 1)` and monotonicity of `K`. -/
private theorem norm_dyadic_piece_le {x : C.inter} {d : ℤ → C.inter × C.inter}
    (hdsum : ∀ j, (d j).1 + (d j).2 = x)
    (hd₁ : ∀ j : ℤ, ‖C.interFst (d j).1‖ ≤ 2 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x)))
    (hd₂ : ∀ j : ℤ, (2 : ℝ) ^ j * ‖C.interSnd (d j).2‖ ≤
      2 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x))) (j : ℤ) :
    ‖C.interFst ((d j).1 - (d (j - 1)).1)‖ ≤
        4 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x)) ∧
      (2 : ℝ) ^ j * ‖C.interSnd ((d j).1 - (d (j - 1)).1)‖ ≤
        6 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x)) := by
  have hmono := kFunctional_mono (zpow_pos two_pos (j - 1)).le
    (zpow_le_zpow_right₀ one_le_two (by omega : j - 1 ≤ j)) (C.fstToSum (C.interFst x))
  have hu' : (d j).1 - (d (j - 1)).1 = (d (j - 1)).2 - (d j).2 := by
    rw [sub_eq_sub_iff_add_eq_add, hdsum j, add_comm, hdsum (j - 1)]
  have h2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]
    ring_nf
  refine ⟨?_, ?_⟩
  · rw [map_sub]
    linarith [norm_sub_le (C.interFst (d j).1) (C.interFst (d (j - 1)).1), hd₁ j, hd₁ (j - 1)]
  · calc (2 : ℝ) ^ j * ‖C.interSnd ((d j).1 - (d (j - 1)).1)‖ ≤
          2 ^ j * (‖C.interSnd (d (j - 1)).2‖ + ‖C.interSnd (d j).2‖) := by
          rw [hu', map_sub]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (zpow_pos two_pos j).le
      _ = 2 * (2 ^ (j - 1) * ‖C.interSnd (d (j - 1)).2‖) + 2 ^ j * ‖C.interSnd (d j).2‖ := by
          rw [h2]
          ring
      _ ≤ _ := by linarith [hd₂ j, hd₂ (j - 1)]

omit [ContinuousAdd V] in
/-- A dyadic decomposition of an element `x` of the intersection, controlled by its
`K`-functional: `x = ∑ⱼ uⱼ` with `‖uⱼ‖_{X₀} ≤ 4 K(2 ^ j, x)` and `2 ^ j ‖uⱼ‖_{X₁} ≤ 6 K(2 ^ j, x)`.
The partial sums over `-N < j ≤ N` differ from `x` by `y_N + z_N`, where `y_N` is small in `X₀`
and `z_N` is small in `X₁`. -/
structure DyadicDecomposition (x : C.inter) where
  /-- The dyadic pieces. -/
  u : ℤ → C.inter
  /-- The part of the `N`-th remainder that is small in `X₀`. -/
  y : ℕ → C.inter
  /-- The part of the `N`-th remainder that is small in `X₁`. -/
  z : ℕ → C.inter
  norm_interFst_le (j : ℤ) :
    ‖C.interFst (u j)‖ ≤ 4 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x))
  zpow_mul_norm_interSnd_le (j : ℤ) :
    (2 : ℝ) ^ j * ‖C.interSnd (u j)‖ ≤ 6 * C.kFunctional (2 ^ j) (C.fstToSum (C.interFst x))
  sum_add_add_eq (N : ℕ) : ∑ i ∈ Finset.range (2 * N), u ((i : ℤ) + 1 - N) + y N + z N = x
  norm_interFst_sum_le (N : ℕ) :
    ‖C.interFst (∑ i ∈ Finset.range (2 * N), u ((i : ℤ) + 1 - N))‖ ≤ 4 * ‖C.interFst x‖
  norm_interFst_y_le (N : ℕ) : ‖C.interFst (y N)‖ ≤ 2 * 2⁻¹ ^ N * ‖C.interSnd x‖
  norm_interSnd_z_le (N : ℕ) : ‖C.interSnd (z N)‖ ≤ 2 * 2⁻¹ ^ N * ‖C.interFst x‖

/-- Every element `x` of the intersection has a dyadic decomposition. The pieces are
`uⱼ = x⁰ⱼ - x⁰ⱼ₋₁`, where `x = x⁰ⱼ + x¹ⱼ` is a near-optimal decomposition for `K(2 ^ j, x)` inside
the intersection. -/
theorem nonempty_dyadicDecomposition [T1Space V] (x : C.inter) :
    Nonempty (C.DyadicDecomposition x) := by
  obtain ⟨d, hdsum, hd₁, hd₂⟩ := C.exists_dyadic_split x
  set K : ℝ → ℝ := fun t => C.kFunctional t (C.fstToSum (C.interFst x)) with hK_def
  have hKx₀ (j : ℤ) : K (2 ^ j) ≤ ‖C.interFst x‖ := C.kFunctional_fstToSum_le (by positivity) _
  have hKx₁ (j : ℤ) : K (2 ^ j) ≤ 2 ^ j * ‖C.interSnd x‖ := by
    simp only [hK_def, fstToSum_interFst]
    exact C.kFunctional_sndToSum_le (by positivity) _
  have htel (N : ℕ) : ∑ i ∈ Finset.range (2 * N), ((d ((i : ℤ) + 1 - N)).1 -
      (d ((i : ℤ) + 1 - N - 1)).1) = (d N).1 - (d (-N)).1 := by
    convert Finset.sum_range_sub (fun i : ℕ => (d ((i : ℤ) - N)).1) (2 * N) using 2 with i <;>
      push_cast <;> ring_nf
  refine ⟨⟨fun j => (d j).1 - (d (j - 1)).1, fun N => (d (-N)).1, fun N => (d N).2,
    fun j => (C.norm_dyadic_piece_le hdsum hd₁ hd₂ j).1,
    fun j => (C.norm_dyadic_piece_le hdsum hd₁ hd₂ j).2, fun N => ?_, fun N => ?_, fun N => ?_,
    fun N => ?_⟩⟩
  · rw [htel, sub_add_cancel, hdsum]
  · rw [htel, map_sub]
    linarith [norm_sub_le (C.interFst (d N).1) (C.interFst (d (-N)).1), hd₁ N, hd₁ (-N),
      hKx₀ N, hKx₀ (-N)]
  · have h := hKx₁ (-N)
    have h1 := hd₁ (-N)
    rw [zpow_neg, zpow_natCast] at h h1
    calc ‖C.interFst (d (-N)).1‖ ≤ 2 * K ((2 ^ N)⁻¹) := h1
      _ ≤ 2 * ((2 ^ N)⁻¹ * ‖C.interSnd x‖) := by linarith
      _ = 2 * 2⁻¹ ^ N * ‖C.interSnd x‖ := by rw [inv_pow]; ring
  · have h := hd₂ N
    have hN : (0 : ℝ) < 2 ^ N := pow_pos two_pos N
    have h' := hKx₀ N
    rw [zpow_natCast] at h h'
    calc ‖C.interSnd (d N).2‖ ≤ 2 * ‖C.interFst x‖ / 2 ^ N := by
          rw [le_div_iff₀ hN]
          nlinarith
      _ = 2 * 2⁻¹ ^ N * ‖C.interFst x‖ := by rw [inv_pow]; ring

end Dyadic

section Map

variable {𝕜' Y₀ Y₁ W : Type*} [NormedField 𝕜'] [NormedAddCommGroup Y₀] [NormedSpace 𝕜' Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜' Y₁] [AddCommGroup W] [Module 𝕜' W] [TopologicalSpace W]
  [ContinuousAdd W] {D : CompatibleCouple 𝕜' Y₀ Y₁ W}

/-- An additive map `T` between the sum spaces of two couples, possibly over different scalar
fields, that restricts to maps `T₀ : X₀ → Y₀` and `T₁ : X₁ → Y₁` with `‖T₀ x‖ ≤ M₀ ‖x‖` and
`‖T₁ x‖ ≤ M₁ ‖x‖`, where `M₀ > 0`, satisfies `K(t, T u) ≤ M₀ K(t M₁ / M₀, u)`. -/
theorem kFunctional_map_le (T : C.SumSpace →+ D.SumSpace) {T₀ : X₀ → Y₀} {T₁ : X₁ → Y₁}
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ x, T (C.sndToSum x) = D.sndToSum (T₁ x)) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (ht : 0 ≤ t)
    (u : C.SumSpace) : D.kFunctional t (T u) ≤ M₀ * C.kFunctional (t * M₁ / M₀) u := by
  conv_rhs => rw [kFunctional, Real.mul_iInf_of_nonneg hM₀.le]
  have := nonempty_decomposition u
  refine le_ciInf fun ⟨⟨x₀, x₁⟩, h⟩ => (kFunctional_le ht (x₀ := T₀ x₀) (x₁ := T₁ x₁) ?_).trans ?_
  · rw [← h, map_add, hT₀, hT₁]
  · calc ‖T₀ x₀‖ + t * ‖T₁ x₁‖ ≤ M₀ * ‖x₀‖ + t * (M₁ * ‖x₁‖) := by
          gcongr
          · exact h₀ x₀
          · exact h₁ x₁
      _ = M₀ * (‖x₀‖ + t * M₁ / M₀ * ‖x₁‖) := by field_simp

end Map

section Rescale

variable (C) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0)

/-- The `K`-functional of `(a X₀, b X₁)` is `K(t, u) = ‖a‖ K_{(X₀, X₁)}(t ‖b‖ / ‖a‖, u)` for
`t ≥ 0`. -/
theorem kFunctional_rescale (ht : 0 ≤ t) (u : C.SumSpace) :
    (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u) =
      ‖a‖ * C.kFunctional (t * ‖b‖ / ‖a‖) u := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h₁ := kFunctional_map_le (D := C.rescale ha hb) (C.rescaleSumEquiv ha hb : C.SumSpace →+ _)
    (C.rescaleSumEquiv_fstToSum ha hb) (C.rescaleSumEquiv_sndToSum ha hb) ha'
    (fun x => (norm_smul a x).le) (fun x => (norm_smul b x).le) ht u
  rw [AddMonoidHom.coe_ofClass] at h₁
  refine le_antisymm h₁ ?_
  have h := kFunctional_map_le (D := C)
    ((C.rescaleSumEquiv ha hb).symm : (C.rescale ha hb).SumSpace →+ _)
    (C.rescaleSumEquiv_symm_fstToSum ha hb) (C.rescaleSumEquiv_symm_sndToSum ha hb)
    (inv_pos.2 ha') (fun x => by rw [norm_smul, norm_inv])
    (fun x => by rw [norm_smul, norm_inv]) (by positivity : 0 ≤ t * ‖b‖ / ‖a‖)
    (C.rescaleSumEquiv ha hb u)
  have ht' : t * ‖b‖ / ‖a‖ * ‖b‖⁻¹ / ‖a‖⁻¹ = t := by
    field_simp [norm_ne_zero_iff.2 hb]
  rw [AddMonoidHom.coe_ofClass, ContinuousLinearEquiv.symm_apply_apply, ht'] at h
  calc ‖a‖ * C.kFunctional (t * ‖b‖ / ‖a‖) u
      ≤ ‖a‖ * (‖a‖⁻¹ * (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u)) := by gcongr
    _ = (C.rescale ha hb).kFunctional t (C.rescaleSumEquiv ha hb u) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha'.ne', one_mul]

end Rescale

section Refl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For the couple `(X, X)`, `K(t, u) = min 1 t * ‖u‖`. -/
theorem kFunctional_refl (ht : 0 ≤ t) (u : (refl 𝕜 X).SumSpace) :
    (refl 𝕜 X).kFunctional t u = min 1 t * ‖u‖ := by
  refine le_antisymm ?_ (min_one_mul_norm_le_kFunctional ht u)
  rw [← norm_refl_sumSpaceEmbed u]
  rcases le_total 1 t with h | h
  · simpa [min_eq_left h] using (refl 𝕜 X).kFunctional_fstToSum_le ht ((refl 𝕜 X).sumSpaceEmbed u)
  · simpa [min_eq_right h] using (refl 𝕜 X).kFunctional_sndToSum_le ht ((refl 𝕜 X).sumSpaceEmbed u)

end Refl

end CompatibleCouple

end TauCeti
