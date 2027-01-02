/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Analysis.RoughPath.YoungIntegral.Control
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Iterated

/-!
# The signature of a path and Chen's identity

The signature of a path `X : ℝ → ℝ^d` over `[s, t]` is the family of its iterated integrals
`∫_{s < r₁ < ⋯ < rₙ < t} dX^{w₁}_{r₁} ⋯ dX^{wₙ}_{rₙ}`, one for each word `w = w₁ ⋯ wₙ` in the
letters `0, …, d - 1`. The coordinate `TauCeti.RoughPath.sigCoord X w s t` is built letter by
letter from the front by Young integration: it is `1` for the empty word, and
`sigCoord X (i :: w) s t = ∫_s^t sigCoord X w r t dX^i_r`.

Let `ω` be a control on `[a, b]` with `‖X t - X s‖ ≤ ω(s, t) ^ α` for `a ≤ s ≤ t ≤ b`, where
`α > 1/2`; for `α = 1/p` this says that `ω` controls the `p`-variation of `X`, with `p < 2`. Then
`r ↦ sigCoord X w r t` has increments bounded by a multiple of `ω ^ α`, uniformly in `t`, so all
the Young integrals above converge, and Chen's identity
`sigCoord X w s t = ∑ₖ sigCoord X (w.take k) s u * sigCoord X (w.drop k) u t` holds for
`a ≤ s ≤ u ≤ t ≤ b`.

For a path with a continuous derivative, the coordinates are the iterated Riemann integrals
`TauCeti.iteratedIntegral` of the derivatives, up to the sign that comes from reversing the
interval: in `iteratedIntegral` the first letter carries the largest variable, here it carries the
smallest one.

## Main definitions

* `TauCeti.RoughPath.sigCoord X w s t`: the coordinate of the word `w` of the signature of `X` over
  `[s, t]`.

## Main results

* `TauCeti.RoughPath.sigCoord_nil`, `TauCeti.RoughPath.sigCoord_cons`,
  `TauCeti.RoughPath.sigCoord_singleton`, `TauCeti.RoughPath.sigCoord_self_cons`: the recursion,
  the value `X t i - X s i` on the word `[i]`, and the vanishing over degenerate intervals.
* `TauCeti.RoughPath.exists_abs_sigCoord_sub_le_control`: the regularity of a coordinate in the
  left endpoint.
* `TauCeti.RoughPath.hasPartitionLimit_sigCoord_cons_control`: convergence of the defining Young
  integral over partitions.
* `TauCeti.RoughPath.sigCoord_chen_control`: Chen's identity.
* `TauCeti.RoughPath.sigCoord_eq_iteratedIntegral`: the signature for a word whose coordinates
  have continuous derivatives.

## References

* T. J. Lyons, M. Caruana and T. Lévy, *Differential Equations Driven by Rough Paths*, Springer,
  2007, Definitions 2.5 and 2.6, Theorem 2.9 and Corollary 2.13.
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, Definition 7.2 and Theorem 7.11.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

namespace RoughPath

variable {d : ℕ}

/-- The coordinate of the word `w = w₁ ⋯ wₙ` of the signature of `X` over `[s, t]`: the iterated
integral `∫_{s < r₁ < ⋯ < rₙ < t} dX^{w₁}_{r₁} ⋯ dX^{wₙ}_{rₙ}`, built letter by letter from the
front by Young integration. As for `TauCeti.youngIntegral`, the value is a junk value when the
dyadic sums of one of the integrals diverge. -/
def sigCoord (X : ℝ → Vec d) : List (Fin d) → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | i :: w, s, t =>
      youngIntegral (fun r ↦ X r i) (fun r ↦ sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ) s t

@[simp]
theorem sigCoord_nil (X : ℝ → Vec d) (s t : ℝ) : sigCoord X [] s t = 1 := by
  rw [sigCoord]

theorem sigCoord_cons (X : ℝ → Vec d) (i : Fin d) (w : List (Fin d)) (s t : ℝ) :
    sigCoord X (i :: w) s t =
      youngIntegral (fun r ↦ X r i) (fun r ↦ sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ)
        s t := by
  rw [sigCoord]

/-- The signature coordinate of a one-letter word is the increment of that coordinate. -/
@[simp]
theorem sigCoord_singleton (X : ℝ → Vec d) (i : Fin d) (s t : ℝ) :
    sigCoord X [i] s t = X t i - X s i := by
  simp [sigCoord_cons]

/-- Over a degenerate interval, the signature coordinates of nonempty words vanish. -/
@[simp]
theorem sigCoord_self_cons (X : ℝ → Vec d) (i : Fin d) (w : List (Fin d)) (s : ℝ) :
    sigCoord X (i :: w) s s = 0 := by
  rw [sigCoord_cons, youngIntegral_self]

section Control

variable {a b : ℝ} {α : ℝ≥0} {ω : ControlOn ℝ (Icc a b)} {X : ℝ → Vec d}

/-- The coordinates of `X` are controlled on `[a, t]`, `t ≤ b`, by the restriction of `ω`. -/
private theorem norm_coord_sub_le_control
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ω.toFun s t : ℝ) ^ (α : ℝ))
    (i : Fin d) {t : ℝ} (ht : t ≤ b) (s r : ℝ) (hs : a ≤ s) (hsr : s ≤ r) (hr : r ≤ t) :
    ‖X r i - X s i‖ ≤
      ((ω.mono (Icc_subset_Icc_right ht)).toFun s r : ℝ) ^ (α : ℝ) := by
  rw [ControlOn.mono_toFun]
  simpa only [PiLp.sub_apply] using
    (PiLp.norm_apply_le (X r - X s) i).trans (hX s r hs hsr (hr.trans ht))

/-- If the increments of `r ↦ sigCoord X w r t` are at most `C ω ^ α`, then the Young integrand
built from it is controlled on `[a, t]` by the multiple `C ^ (1/α) ω`. -/
private theorem norm_integrand_sub_le_control (hα : 0 < α) {w : List (Fin d)} {C : ℝ≥0}
    (hC : ∀ s r t, a ≤ s → s ≤ r → r ≤ t → t ≤ b →
      |sigCoord X w r t - sigCoord X w s t| ≤ C * (ω.toFun s r : ℝ) ^ (α : ℝ))
    {t : ℝ} (ht : t ≤ b) (s r : ℝ) (hs : a ≤ s) (hsr : s ≤ r) (hr : r ≤ t) :
    ‖sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ -
        sigCoord X w s t • ContinuousLinearMap.id ℝ ℝ‖ ≤
      ((C ^ (α : ℝ)⁻¹ • ω.mono (Icc_subset_Icc_right ht)).toFun s r : ℝ) ^ (α : ℝ) := by
  rw [← sub_smul (sigCoord X w r t) (sigCoord X w s t) (ContinuousLinearMap.id ℝ ℝ)]
  simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  rw [← NNReal.coe_rpow,
    ControlOn.rpow_inv_smul_toFun_rpow _ _ (NNReal.coe_ne_zero.2 hα.ne'), ControlOn.mono_toFun]
  exact_mod_cast hC s r t hs hsr hr ht

/-- **Regularity of the signature in the left endpoint.** If `‖X t - X s‖ ≤ ω(s, t) ^ α` for
`a ≤ s ≤ t ≤ b` with `α > 1/2`, then for each word `w` there is a constant `C` such that the
increment of `sigCoord X w · t` over `[s, r]` is at most `C ω(s, r) ^ α` for all
`a ≤ s ≤ r ≤ t ≤ b`. -/
theorem exists_abs_sigCoord_sub_le_control (hα : 1 / 2 < α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ω.toFun s t : ℝ) ^ (α : ℝ))
    (w : List (Fin d)) :
    ∃ C : ℝ≥0, ∀ s r t, a ≤ s → s ≤ r → r ≤ t → t ≤ b →
      |sigCoord X w r t - sigCoord X w s t| ≤ C * (ω.toFun s r : ℝ) ^ (α : ℝ) := by
  have hα0 : 0 < α := lt_of_le_of_lt zero_le hα
  have hαα : 1 < (α : ℝ) + α := by
    exact_mod_cast (add_halves (1 : ℝ≥0)).symm.trans_lt (add_lt_add hα hα)
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons i w ih =>
    obtain ⟨C, hC⟩ := ih
    -- `K` is the constant of the Young–Loève estimate.
    obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = 1 / (1 - 2 ^ (1 - ((α : ℝ) + α))) :=
      ⟨⟨_, one_div_nonneg.2 (sub_nonneg.2
        (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))⟩, rfl⟩
    refine ⟨1 + (1 + K) * (C * ω.toFun a b ^ (α : ℝ)), fun s r t hs hsr hrt ht ↦ ?_⟩
    have hXt := norm_coord_sub_le_control hX i ht
    have hYt := norm_integrand_sub_le_control hα0 hC ht
    -- The increment over `[s, r]` is, up to sign, the Young integral over `[s, r]`.
    rw [sigCoord_cons, sigCoord_cons, (youngIntegral_control hαα hXt hYt).1 s r t hs hsr hrt le_rfl,
      sub_add_cancel_right, abs_neg, ← Real.norm_eq_abs]
    refine (norm_youngIntegral_le_control hαα hXt hYt hs hsr hrt).trans ?_
    have hω {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
        C * (ω.toFun x y : ℝ) ^ (α : ℝ) ≤ C * (ω.toFun a b : ℝ) ^ (α : ℝ) := by
      have hab := hx.trans (hxy.trans hy)
      gcongr
      exact ω.toFun_le_toFun_of_le (left_mem_Icc.2 hab) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
        (right_mem_Icc.2 hab) hx hxy hy
    have hdiag : |sigCoord X w t t| ≤ 1 := by cases w <;> simp
    have hYs : ‖sigCoord X w s t • ContinuousLinearMap.id ℝ ℝ‖ ≤
        1 + C * (ω.toFun a b : ℝ) ^ (α : ℝ) := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      have h := (hC s t t hs (hsr.trans hrt) le_rfl ht).trans (hω hs (hsr.trans hrt) ht)
      linarith [abs_sub_abs_le_abs_sub (sigCoord X w s t) (sigCoord X w t t),
        abs_sub_comm (sigCoord X w s t) (sigCoord X w t t)]
    have hYω : ((C ^ (α : ℝ)⁻¹ • ω.mono (Icc_subset_Icc_right ht)).toFun s r : ℝ) ^ (α : ℝ) ≤
        C * (ω.toFun a b : ℝ) ^ (α : ℝ) := by
      rw [← NNReal.coe_rpow, ControlOn.rpow_inv_smul_toFun_rpow _ _ (NNReal.coe_ne_zero.2 hα0.ne'),
        ControlOn.mono_toFun]
      exact_mod_cast hω hs hsr (hrt.trans ht)
    rw [ControlOn.mono_toFun, ← hK]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith [mul_le_mul_of_nonneg_left hYω K.coe_nonneg]

/-- Suppose `ω` is a control on `[a, b]` and `‖X v - X u‖ ≤ ω(u, v) ^ α` for `a ≤ u ≤ v ≤ b`
with `α > 1/2`. For `a ≤ s` and `t ≤ b`, the left-point sums for the Young integral defining
`sigCoord X (i :: w) s t` converge to that coordinate as the mesh of partitions of `[s, t]`
tends to zero. -/
theorem hasPartitionLimit_sigCoord_cons_control (hα : 1 / 2 < α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ω.toFun s t : ℝ) ^ (α : ℝ))
    (i : Fin d) (w : List (Fin d)) {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    HasPartitionLimit (fun u v ↦ sigCoord X w u t * (X v i - X u i)) s t
      (sigCoord X (i :: w) s t) := by
  have hαα : 1 < (α : ℝ) + α := by
    exact_mod_cast (add_halves (1 : ℝ≥0)).symm.trans_lt (add_lt_add hα hα)
  obtain ⟨C, hC⟩ := exists_abs_sigCoord_sub_le_control hα hX w
  rw [sigCoord_cons]
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    hasPartitionLimit_youngIntegral_control hαα (norm_coord_sub_le_control hX i ht)
      (norm_integrand_sub_le_control (lt_of_le_of_lt zero_le hα) hC ht) hs le_rfl

/-- **Chen's identity**, control form (Lyons–Caruana–Lévy, Theorem 2.9 and Corollary 2.13;
Friz–Victoir, Theorem 7.11): if `‖X t - X s‖ ≤ ω(s, t) ^ α` for `a ≤ s ≤ t ≤ b` with a control `ω`
on `[a, b]` and `α > 1/2`, then for `a ≤ s ≤ u ≤ t ≤ b` the signature coordinate of a word `w`
over `[s, t]` is the sum, over the ways to cut `w` in two, of the products of the coordinates over
`[s, u]` and `[u, t]`. -/
theorem sigCoord_chen_control (hα : 1 / 2 < α)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ω.toFun s t : ℝ) ^ (α : ℝ))
    (w : List (Fin d)) {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    sigCoord X w s t =
      ∑ k ∈ Finset.range (w.length + 1),
        sigCoord X (w.take k) s u * sigCoord X (w.drop k) u t := by
  have hα0 : 0 < α := lt_of_le_of_lt zero_le hα
  have hαα : 1 < (α : ℝ) + α := by
    exact_mod_cast (add_halves (1 : ℝ≥0)).symm.trans_lt (add_lt_add hα hα)
  induction w generalizing s with
  | nil => simp
  | cons i w ih =>
    obtain ⟨C, hC⟩ := exists_abs_sigCoord_sub_le_control hα hX w
    rw [sigCoord_cons, (youngIntegral_control hαα (norm_coord_sub_le_control hX i ht)
      (norm_integrand_sub_le_control hα0 hC ht)).1 s u t hs hsu hut le_rfl, ← sigCoord_cons,
      List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
      sigCoord_nil, one_mul]
    congr 1
    -- On `[s, u]`, Chen's identity for `w` writes the integrand as a linear combination.
    have hY : EqOn (fun r ↦ sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ)
        (∑ k ∈ Finset.range (w.length + 1), sigCoord X (w.drop k) u t •
          fun r ↦ sigCoord X (w.take k) r u • ContinuousLinearMap.id ℝ ℝ) (Icc s u) := by
      intro r hr
      simp only [ih (hs.trans hr.1) hr.2, Finset.sum_smul, Finset.sum_apply, Pi.smul_apply,
        smul_smul, mul_comm]
    rw [youngIntegral_congr hsu (eqOn_refl _ _) (hY.mono Ico_subset_Icc_self),
      youngIntegral_sum_smul]
    · simp only [sigCoord_cons, smul_eq_mul, mul_comm]
    · intro k _
      simpa only [sigCoord_cons, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
        (hasPartitionLimit_sigCoord_cons_control hα hX i (w.take k) hs
          (hut.trans ht)).tendsto_dyadicSum hsu

end Control

/-- For each letter `i` in `w`, suppose the coordinate `X · i` is continuous on `[s, t]` with
derivative `κ i` on `(s, t)`, where `κ i` is continuous on `[s, t]`. Then the signature coordinate
for `w` over `[s, t]` is the iterated Riemann integral of these derivatives.
Since `iteratedIntegral` attaches the first letter to the variable farthest from its first
endpoint, the word is integrated from `t` to `s`, which gives one sign for each letter. -/
theorem sigCoord_eq_iteratedIntegral {X : ℝ → Vec d} {κ : Fin d → ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (w : List (Fin d))
    (hXc : ∀ i ∈ w, ContinuousOn (fun r ↦ X r i) (Icc s t))
    (hX : ∀ i ∈ w, ∀ r ∈ Ioo s t, HasDerivAt (fun r ↦ X r i) (κ i r) r)
    (hκ : ∀ i ∈ w, ContinuousOn (κ i) (Icc s t)) :
    sigCoord X w s t = (-1) ^ w.length * iteratedIntegral κ t s w := by
  induction w generalizing s with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hXci, hXcw⟩ := List.forall_mem_cons.mp hXc
    obtain ⟨hXi, hXw⟩ := List.forall_mem_cons.mp hX
    obtain ⟨hκi, hκw⟩ := List.forall_mem_cons.mp hκ
    have hw : EqOn (fun r ↦ sigCoord X w r t)
        (fun r ↦ (-1) ^ w.length * iteratedIntegral κ t r w) (Icc s t) := fun r hr ↦
      ih hr.2 (fun j hj ↦ (hXcw j hj).mono (Icc_subset_Icc_left hr.1))
        (fun j hj q hq ↦ hXw j hj q ⟨hr.1.trans_lt hq.1, hq.2⟩)
        (fun j hj ↦ (hκw j hj).mono (Icc_subset_Icc_left hr.1))
    have hI : ContinuousOn (fun r ↦ iteratedIntegral κ t r w) (Icc s t) :=
      ordConnected_Icc.continuousOn_iteratedIntegral w
        (fun j hj ↦ (hκw j hj).locallyIntegrableOn measurableSet_Icc)
    have hY : ContinuousOn (fun r ↦ sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ) (Icc s t) :=
      ((continuousOn_const.mul hI).congr hw).smul continuousOn_const
    rw [sigCoord_cons]
    calc
      _ = ∫ r in s..t, (sigCoord X w r t • ContinuousLinearMap.id ℝ ℝ) (κ i r) :=
        youngIntegral_eq_intervalIntegral_of_hasDerivAt hst hXci hXi hκi hY
      _ = (-1) ^ w.length * ∫ r in s..t, κ i r * iteratedIntegral κ t r w := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hst] at hr
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hw hr]
        ring
      _ = _ := by
        rw [iteratedIntegral_cons, intervalIntegral.integral_symm t s, List.length_cons, pow_succ]
        ring

end RoughPath

end TauCeti
