/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Bocher
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Isolated singularities of harmonic functions: poles and dipoles

Let `E` be a real inner product space of dimension `n`. The radial pole `‖x - a‖ ^ (2 - n)` and the
dipole `⟪e, x⟫ ‖x‖ ^ (-n)` are harmonic away from `a` and from the origin
(`TauCeti.harmonicOnNhd_norm_sub_rpow_two_sub_finrank`,
`TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank`). They show that the hypotheses of the
removable singularity theorem and of Bôcher's theorem are needed.

* **The growth condition for removability.** A harmonic function `u` on a punctured neighbourhood of
  `a` extends across `a` if `‖x - a‖ ^ (n - 2) u x → 0`
  (`TauCeti.exists_harmonicOnNhd_eqOn_of_tendsto`). Boundedness of that product does not suffice:
  for `n ≥ 3` and the radial pole it is constantly `1`, and the pole agrees near `a` with no
  function continuous at `a`
  (`TauCeti.Examples.IsolatedSingularity.not_eventually_eq_norm_sub_rpow`).
* **The sign in Bôcher's theorem.** In `TauCeti.bocher` the coefficient of the pole is nonnegative
  because `u` is bounded below. For `u = c - ‖x - a‖ ^ (2 - n)` the coefficient can only be `-1`
  (`TauCeti.Examples.IsolatedSingularity.eq_neg_one_of_const_sub_norm_sub_rpow_eq`). With `c = 1`
  this shows that `u ≥ 0` is needed in the description of the nonnegative harmonic functions on
  `E \ {a}` (`TauCeti.exists_eq_add_mul_norm_rpow_of_harmonicOnNhd_compl_singleton`).
* **A function that is not a pole plus a harmonic function.** For `e ≠ 0` the dipole is
  `v x + b ‖x‖ ^ (2 - n)` for no real `b` and no `v` continuous at the origin
  (`TauCeti.Examples.IsolatedSingularity.not_eventually_inner_mul_norm_rpow_eq`). Accordingly it
  is unbounded below near the origin for `n ≥ 2` and violates the growth condition
  (`not_isBoundedUnder_ge_inner_mul_norm_rpow` and
  `not_tendsto_norm_rpow_mul_inner_mul_norm_rpow`, in the same namespace).
* **Two poles.** For `a' ≠ a` and `n ≥ 3`, the decomposition of
  `‖x - a‖ ^ (2 - n) + ‖x - a'‖ ^ (2 - n)` at `a` given by Bôcher's theorem has coefficient `1` and
  harmonic part `‖x - a'‖ ^ (2 - n)`
  (`TauCeti.Examples.IsolatedSingularity.eq_one_and_eqOn_of_two_poles`).

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Chapter 2, Exercise 2, Chapter 3 (Theorem 3.9 and Corollary 3.14) and Theorem 9.9.
-/

public section

namespace TauCeti.Examples.IsolatedSingularity

open Filter InnerProductSpace Module Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a a' e : E}

/-! ### Radial poles -/

/-- The radial pole `u x = ‖x - a‖ ^ (2 - n)` is exactly on the borderline of the removable
singularity theorem: `‖x - a‖ ^ (n - 2) u x = 1` for `x ≠ a`. -/
theorem norm_sub_rpow_mul_norm_sub_rpow {x : E} (hx : x ≠ a) :
    ‖x - a‖ ^ (finrank ℝ E - 2 : ℝ) * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) = 1 := by
  rw [← Real.rpow_add (norm_pos_iff.2 (sub_ne_zero.2 hx)), sub_add_sub_cancel', sub_self,
    Real.rpow_zero]

/-- **A bounded product `‖x - a‖ ^ (n - 2) u x` does not make a singularity removable.** In
dimension `n ≥ 3`, no function continuous at `a` agrees with the radial pole `‖x - a‖ ^ (2 - n)`
near `a`; in particular the pole has no harmonic extension across `a`. -/
theorem not_eventually_eq_norm_sub_rpow (hE : 3 ≤ finrank ℝ E) {v : E → ℝ}
    (hv : ContinuousAt v a) : ¬∀ᶠ x in 𝓝[≠] a, v x = ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) := fun h ↦
  zero_ne_one (eq_and_eventuallyEq_of_add_mul_norm_rpow_eq hE hv (w := fun _ ↦ 0) (b := 0) (c := 1)
    continuousAt_const (by simpa using h)).1

/-- **The lower bound in Bôcher's theorem is needed.** In dimension `n ≥ 3`, if
`c - ‖x - a‖ ^ (2 - n) = v x + b ‖x - a‖ ^ (2 - n)` near `a` with `v` continuous at `a`, then
`b = -1`. So this harmonic function, which is bounded above near `a` but not below, has no such
representation with `b ≥ 0`. -/
theorem eq_neg_one_of_const_sub_norm_sub_rpow_eq (hE : 3 ≤ finrank ℝ E) {v : E → ℝ}
    (hv : ContinuousAt v a) {b c : ℝ}
    (h : ∀ᶠ x in 𝓝[≠] a, c - ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) =
      v x + b * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) : b = -1 :=
  (eq_and_eventuallyEq_of_add_mul_norm_rpow_eq hE hv (w := fun _ ↦ c) (c := -1) continuousAt_const
    (h.mono fun x hx ↦ by rw [← hx]; ring)).1

/-- **Two poles.** In dimension `n ≥ 3`, let `s` be a neighbourhood of `a` and `a' ≠ a`. If
`‖x - a‖ ^ (2 - n) + ‖x - a'‖ ^ (2 - n) = v x + b ‖x - a‖ ^ (2 - n)` on `s \ {a}` with `v`
continuous at `a`, then `b = 1` and `v x = ‖x - a'‖ ^ (2 - n)` on `s`. -/
theorem eq_one_and_eqOn_of_two_poles (hE : 3 ≤ finrank ℝ E) {s : Set E} (hs : s ∈ 𝓝 a)
    (ha' : a' ≠ a) {v : E → ℝ} (hv : ContinuousAt v a) {b : ℝ}
    (h : ∀ x ∈ s \ {a}, ‖x - a‖ ^ (2 - finrank ℝ E : ℝ) + ‖x - a'‖ ^ (2 - finrank ℝ E : ℝ) =
      v x + b * ‖x - a‖ ^ (2 - finrank ℝ E : ℝ)) :
    b = 1 ∧ EqOn v (fun x ↦ ‖x - a'‖ ^ (2 - finrank ℝ E : ℝ)) s := by
  have hw : ContinuousAt (fun x ↦ ‖x - a'‖ ^ (2 - finrank ℝ E : ℝ)) a :=
    (by fun_prop : ContinuousAt (fun x ↦ ‖x - a'‖) a).rpow_const
      (.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 ha'.symm)))
  obtain ⟨rfl, hva⟩ := eq_and_eventuallyEq_of_add_mul_norm_rpow_eq hE hv hw (b := b) (c := 1) <| by
    filter_upwards [sdiff_mem_nhdsWithin_compl hs {a}] with x hx
    rw [← h x hx]
    ring
  refine ⟨rfl, fun x hx ↦ ?_⟩
  rcases eq_or_ne x a with rfl | hxa
  · exact hva.self_of_nhds
  · linarith [h x ⟨hx, hxa⟩]

/-! ### Dipoles -/

/-- The points `t e` tend to the origin as `t → 0`, `t > 0`, without reaching it. -/
private theorem tendsto_smul_nhdsGT_zero (he : e ≠ 0) :
    Tendsto (fun t : ℝ ↦ t • e) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ e)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using smul_ne_zero (ne_of_gt ht) he

omit [InnerProductSpace ℝ E] in
/-- The distance `t ‖e‖` of `t e` to the origin tends to `0` from above as `t → 0`, `t > 0`. -/
private theorem tendsto_mul_norm_nhdsGT_zero (he : e ≠ 0) :
    Tendsto (fun t : ℝ ↦ t * ‖e‖) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_mul_const ‖e‖).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht (norm_pos_iff.2 he)

/-- The value of `⟪e, x⟫ ‖x‖ ^ p` at `x = t e`, `t > 0`. -/
private theorem inner_smul_mul_norm_smul_rpow (he : e ≠ 0) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    ⟪e, t • e⟫ * ‖t • e‖ ^ p = ‖e‖ * (t * ‖e‖) ^ (1 + p) := by
  rw [Real.rpow_add (mul_pos ht (norm_pos_iff.2 he)), Real.rpow_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le]
  ring

/-- **The dipole is not a pole plus a continuous function.** For `e ≠ 0`, no real `b` and no `v`
continuous at the origin satisfy `⟪e, x⟫ ‖x‖ ^ (-n) = v x + b ‖x‖ ^ (2 - n)` near the origin: the
pole is even, while the values of the dipole at `t e` and `-t e` differ by at least `2 ‖e‖` for
small `t > 0`. -/
theorem not_eventually_inner_mul_norm_rpow_eq [FiniteDimensional ℝ E] (he : e ≠ 0) {v : E → ℝ}
    (hv : ContinuousAt v 0) (b : ℝ) :
    ¬∀ᶠ x in 𝓝[≠] 0, ⟪e, x⟫ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) =
      v x + b * ‖x‖ ^ (2 - finrank ℝ E : ℝ) := by
  intro h
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  have : Nontrivial E := ⟨⟨e, 0, he⟩⟩
  have hn : (1 : ℝ) ≤ finrank ℝ E := mod_cast finrank_pos (R := ℝ) (M := E)
  have hp := tendsto_smul_nhdsGT_zero he
  have hm := tendsto_smul_nhdsGT_zero (neg_ne_zero.2 he)
  simp only [smul_neg] at hm
  have hv' := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : E)}ᶜ))
  have hlim : Tendsto (fun t : ℝ ↦ v (t • e) - v (-(t • e))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hv'.comp hp).sub (hv'.comp hm)
  refine absurd (ge_of_tendsto hlim ?_) (not_le.2 (by positivity : 0 < 2 * ‖e‖))
  filter_upwards [hp.eventually h, hm.eventually h, self_mem_nhdsWithin,
    (tendsto_mul_norm_nhdsGT_zero he).eventually (Ioo_mem_nhdsGT one_pos)] with t h₁ h₂ ht hr
  have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le
    (by linarith : 1 + -(finrank ℝ E : ℝ) ≤ 0)
  rw [inner_neg_right, norm_neg, neg_mul] at h₂
  rw [inner_smul_mul_norm_smul_rpow he ht] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_left hpow he'.le]

/-- In dimension `n ≥ 2`, the dipole `⟪e, x⟫ ‖x‖ ^ (-n)`, `e ≠ 0`, is unbounded below near the
origin. So the lower bound in Bôcher's theorem excludes it, as it must. -/
theorem not_isBoundedUnder_ge_inner_mul_norm_rpow (hE : 2 ≤ finrank ℝ E) (he : e ≠ 0) :
    ¬IsBoundedUnder (· ≥ ·) (𝓝[≠] 0) fun x : E ↦ ⟪e, x⟫ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
  rintro ⟨m, hm⟩
  have hE' : (2 : ℝ) ≤ finrank ℝ E := mod_cast hE
  have hneg := tendsto_smul_nhdsGT_zero (neg_ne_zero.2 he)
  have htop : Tendsto (fun t : ℝ ↦ ‖e‖ * (t * ‖e‖) ^ (1 + -(finrank ℝ E : ℝ))) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp
      (tendsto_mul_norm_nhdsGT_zero he)).const_mul_atTop (norm_pos_iff.2 he)
  obtain ⟨t, hmt, hgt, ht⟩ := ((hneg.eventually (eventually_map.1 hm)).and
    ((htop.eventually_gt_atTop (-m)).and self_mem_nhdsWithin)).exists
  rw [smul_neg, inner_neg_right, norm_neg, neg_mul, inner_smul_mul_norm_smul_rpow he ht] at hmt
  linarith

/-- The dipole `u x = ⟪e, x⟫ ‖x‖ ^ (-n)`, `e ≠ 0`, violates the growth condition
`‖x‖ ^ (n - 2) u x → 0` of the removable singularity theorem, as it must. -/
theorem not_tendsto_norm_rpow_mul_inner_mul_norm_rpow (he : e ≠ 0) :
    ¬Tendsto (fun x : E ↦ ‖x‖ ^ (finrank ℝ E - 2 : ℝ) * (⟪e, x⟫ * ‖x‖ ^ (-(finrank ℝ E : ℝ))))
      (𝓝[≠] 0) (𝓝 0) := by
  intro h
  -- At `t e` the product is `‖e‖ (t ‖e‖)⁻¹`, which tends to `∞` as `t → 0`.
  have htop : Tendsto (fun t : ℝ ↦ ‖e‖ * (t * ‖e‖) ^ (-1 : ℝ)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp
      (tendsto_mul_norm_nhdsGT_zero he)).const_mul_atTop (norm_pos_iff.2 he)
  refine not_tendsto_nhds_of_tendsto_atTop htop 0
    ((h.comp (tendsto_smul_nhdsGT_zero he)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hr : 0 < t * ‖e‖ := mul_pos ht (norm_pos_iff.2 he)
  rw [Function.comp_apply, inner_smul_mul_norm_smul_rpow he ht, norm_smul,
    Real.norm_of_nonneg (le_of_lt ht), mul_left_comm, ← Real.rpow_add hr]
  ring_nf

end TauCeti.Examples.IsolatedSingularity
