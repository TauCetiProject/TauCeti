/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Contour
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.Probability.BrownianMotion.Excursion
import Mathlib.Probability.HasLawExists
import TauCeti.Combinatorics.Tree.Plane.DyckWord
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.Excursion.Consistency
import TauCeti.Probability.LocalLimit.WeakConvergence
import TauCeti.Probability.RandomWalk.Excursion
import TauCeti.Probability.RandomWalk.PlaneTree
import TauCeti.Topology.Algebra.Order.Floor

/-!
# The contour of a uniform plane tree and the normalized Brownian excursion

The contour of a uniform plane tree with `n + 1` vertices is a walk of length `2 * n` with steps `1`
and `-1`. This file proves that its finite-dimensional marginals, divided by `√(2n)`, converge to
those of the normalized Brownian excursion, for any number of times in `(0, 1)`. So every limit in
law of the rescaled contour functions is a normalized excursion.

The contour has the law of the simple random walk conditioned to hit `-1` for the first time at time
`2 * n + 1` (`TauCeti.Probability.IsSimpleRandomWalk.hasLaw_partialSum_cond_firstPassage`), whose
local limits are the densities of the excursion
(`TauCeti.Probability.IsSimpleRandomWalk.tendsto_pow_mul_cond_real_forall_partialSum_eq`). The
contour at time `k` has the parity of `k`, so its possible heights form a lattice of span `2`, and
the local limits on this lattice give the convergence in distribution
(`TauCeti.Probability.tendstoInDistribution_of_localLimit_lattice`).

## Main results

* `TauCeti.PlaneTree.tendsto_pow_mul_uniformOn_real_contour_getD_eq`: the local limits of the
  contour of a uniform plane tree at finitely many times.
* `TauCeti.PlaneTree.tendstoInDistribution_contourFunction_apply`: the marginals of its contour
  function, divided by `√(2n)`, converge in distribution to those of the normalized excursion.
* `TauCeti.PlaneTree.isNormalizedExcursion_of_tendstoInDistribution_contourFunction`: a limit in
  distribution of these rescaled contour functions in `C([0, 1])` is a normalized excursion.

## References

* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*,
  arXiv:1101.4856v2, proof of Theorem 2.10, pp. 12–14: the one-time marginal, and a sketch for two
  times.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace TauCeti

namespace PlaneTree

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {p : ℕ}

/-- The time scales `2n` and `2n + 1` are equivalent. -/
private theorem tendsto_two_mul_div_add_one (hn : Tendsto n l atTop) :
    Tendsto (fun i ↦ (2 * n i : ℝ) / ((2 * n i + 1 : ℕ) : ℝ)) l (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp
    (tendsto_id.const_mul_atTop' (two_pos (α := ℕ)) |>.comp hn)
  exact h.congr fun i ↦ by simp

private theorem tendsto_sqrt_two_mul_atTop : Tendsto (fun n : ℕ ↦ √(2 * n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- Times `k i r` at the proportions `t r < 1` of `2 n i` are eventually at most `2 n i`. -/
private theorem eventually_forall_le_two_mul (hn : Tendsto n l atTop) {k : ι → Fin (p + 1) → ℕ}
    {t : Fin (p + 1) → ℝ} (ht : StrictMono t) (ht1 : t (Fin.last p) < 1)
    (hk : ∀ r, Tendsto (fun i ↦ (k i r : ℝ) / (2 * n i)) l (𝓝 (t r))) :
    ∀ᶠ i in l, ∀ r, k i r ≤ 2 * n i := by
  refine eventually_all.2 fun r ↦ ?_
  filter_upwards [(hk r).eventually_lt_const ((ht.monotone (Fin.le_last r)).trans_lt ht1),
    hn.eventually_gt_atTop 0] with i hi hi0
  exact_mod_cast ((div_lt_one (by positivity)).1 hi).le

/-- **Local limits of the contour of a uniform plane tree.** Let `C` be the contour of a uniform
plane tree with `n i + 1` vertices, where `n i → ∞`. Let `k i r / (2 n i) → t r` for times
`0 < t 0 < ⋯ < t p < 1` and `y i r / √(2 n i) → x r`, where eventually `k i r` and `y i r` have the
same parity for every `r`. Then `(√(2 n i) / 2) ^ (p + 1)` times the probability that `C` is at
height `y i r` at time `k i r` for every `r` tends to the marginal density of the normalized
excursion at the times `t`, at the point `x`. -/
theorem tendsto_pow_mul_uniformOn_real_contour_getD_eq (hn : Tendsto n l atTop)
    {k y : ι → Fin (p + 1) → ℕ} {t x : Fin (p + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (ht1 : t (Fin.last p) < 1) (hk : ∀ r, Tendsto (fun i ↦ (k i r : ℝ) / (2 * n i)) l (𝓝 (t r)))
    (hy : ∀ r, Tendsto (fun i ↦ (y i r : ℝ) / √(2 * n i)) l (𝓝 (x r)))
    (hpar : ∀ᶠ i in l, ∀ r, Even (k i r + y i r)) :
    Tendsto (fun i ↦ (√(2 * n i) / 2) ^ (p + 1) *
        (uniformOn {T : PlaneTree Unit | T.size = n i + 1}).real
          {T | ∀ r, T.contour.getD (k i r) 0 = y i r}) l (𝓝 (excursionDensity t x)) := by
  obtain ⟨Ω, _, P, ξ, -, hξ, hind, -⟩ := exists_iid ℕ Probability.signLaw
  have h : Probability.IsSimpleRandomWalk P ξ := ⟨hξ, hind⟩
  have hn0 := hn.eventually_gt_atTop 0
  -- The time scale `2n` of the contour and the time scale `2n + 1` of the walk are equivalent.
  have hratio := tendsto_two_mul_div_add_one hn
  have hsqrt : Tendsto (fun i ↦ √(2 * n i) / √((2 * n i + 1 : ℕ) : ℝ)) l (𝓝 1) := by
    simpa only [Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_one] using hratio.sqrt
  have hk' (r) : Tendsto (fun i ↦ (k i r : ℝ) / ((2 * n i + 1 : ℕ) : ℝ)) l (𝓝 (t r)) := by
    refine (mul_one (t r) ▸ (hk r).mul hratio).congr' (hn0.mono fun i hi ↦ ?_)
    exact div_mul_div_cancel₀ (by positivity)
  have hy' (r) : Tendsto (fun i ↦ (y i r : ℝ) / √((2 * n i + 1 : ℕ) : ℝ)) l (𝓝 (x r)) := by
    refine (mul_one (x r) ▸ (hy r).mul hsqrt).congr' (hn0.mono fun i hi ↦ ?_)
    exact div_mul_div_cancel₀ (by positivity)
  have hwalk := h.tendsto_pow_mul_cond_real_forall_partialSum_eq (n := fun i ↦ 2 * n i + 1)
    (tendsto_atTop_mono (fun i ↦ by omega) hn) (.of_forall fun i ↦ ⟨n i, rfl⟩) ht ht0 ht1 hk' hy'
    hpar
  have hlim := (hsqrt.pow (p + 1)).mul hwalk
  rw [one_pow, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_forall_le_two_mul hn ht ht1 hk] with i hi
  have hlaw := (h.hasLaw_partialSum_cond_firstPassage (n i)).measureReal_eq
    (p := fun f ↦ ∀ r, f ⟨k i r, Nat.lt_succ_of_le (hi r)⟩ = y i r) .of_discrete
  rw [map_measureReal_apply .of_discrete .of_discrete] at hlaw
  simp only [preimage_ofPred_eq, Nat.cast_inj] at hlaw
  rw [hlaw, ← mul_assoc, ← mul_pow, div_mul_div_cancel₀ (by positivity)]

/-- The parities of the times are negligible at the scale `√(2n)`. -/
private theorem tendsto_mod_two_div_sqrt (k : ℕ → ℕ) :
    Tendsto (fun n : ℕ ↦ ((k n % 2 : ℕ) : ℝ) / √(2 * n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (tendsto_sqrt_two_mul_atTop.const_div_atTop 1)
  have : ((k n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg _)

/-- The local limits of the halves of the heights, at the lattice points next to a point `x` with
positive coordinates. -/
private theorem tendsto_inv_prod_mul_uniformOn_real_contour_getD_of_pos {k : ℕ → Fin (p + 1) → ℕ}
    {t : Fin (p + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (ht1 : t (Fin.last p) < 1)
    (hk : ∀ r, Tendsto (fun n : ℕ ↦ (k n r : ℝ) / (2 * n)) atTop (𝓝 (t r))) {x : Fin (p + 1) → ℝ}
    (hx : ∀ r, 0 < x r) :
    Tendsto (fun n : ℕ ↦ (∏ _r : Fin (p + 1), 2 / √(2 * n))⁻¹ *
      (uniformOn {T : PlaneTree Unit | T.size = n + 1}).real
        {T | (fun r ↦ ((T.contour.getD (k n r) 0 / 2 : ℕ) : ℤ)) =
          fun r ↦ ⌊(x r - (k n r % 2 : ℕ) / √(2 * n)) / (2 / √(2 * n))⌋}) atTop
      (𝓝 (excursionDensity t x)) := by
  set a : ℕ → Fin (p + 1) → ℝ := fun n r ↦ (k n r % 2 : ℕ) / √(2 * n)
  set L : ℕ → Fin (p + 1) → ℤ := fun n r ↦ ⌊(x r - a n r) / (2 / √(2 * n))⌋
  -- The lattice points next to `x` are heights `y n r / √(2n)` with the parity of `k n r`.
  set y : ℕ → Fin (p + 1) → ℕ := fun n r ↦ 2 * (L n r).toNat + k n r % 2
  have hL : ∀ᶠ n in atTop, ∀ r, ((L n r).toNat : ℤ) = L n r := by
    refine eventually_all.2 fun r ↦
      ((tendsto_mod_two_div_sqrt (k · r)).eventually_lt_const (hx r)).mono fun n hn ↦ ?_
    exact Int.toNat_of_nonneg <|
      Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 hn.le) (by positivity))
  have hy (r) : Tendsto (fun n : ℕ ↦ (y n r : ℝ) / √(2 * n)) atTop (𝓝 (x r)) := by
    refine (tendsto_add_mul_floor_sub_div (a := fun n ↦ a n r)
      ((tendsto_sqrt_two_mul_atTop.eventually_gt_atTop 0).mono fun n hn ↦ (div_pos two_pos hn).ne')
      (tendsto_sqrt_two_mul_atTop.const_div_atTop 2) (x r)).congr' ?_
    filter_upwards [hL] with n hn
    have hr : ((L n r).toNat : ℝ) = L n r := by exact_mod_cast hn r
    simp only [y, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hr, a, L]
    ring
  refine (tendsto_pow_mul_uniformOn_real_contour_getD_eq tendsto_id ht ht0 ht1 hk hy
    (.of_forall fun n r ↦ Nat.even_iff.2 (by simp only [y]; omega))).congr' ?_
  filter_upwards [hL, eventually_forall_le_two_mul tendsto_id ht ht1 hk] with n hn hkn
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, inv_div]
  refine congrArg _ (measureReal_congr ?_)
  filter_upwards [ae_size_eq_uniformOn (n + 1)] with T hT
  refine Iff.trans (forall_congr' fun r ↦ ?_) (funext_iff (g := L n)).symm
  have := T.contour_getD_mod_two (i := k n r) (by simpa [hT] using hkn r)
  have := hn r
  simp only [y]
  omega

/-- The local limits of the halves of the heights, at the lattice points next to almost every `x`.
If a coordinate of `x` is negative, so is this coordinate of the lattice points, and the limit is
`0`. -/
private theorem ae_tendsto_inv_prod_mul_uniformOn_real_contour_getD {k : ℕ → Fin (p + 1) → ℕ}
    {t : Fin (p + 1) → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (ht1 : t (Fin.last p) < 1)
    (hk : ∀ r, Tendsto (fun n : ℕ ↦ (k n r : ℝ) / (2 * n)) atTop (𝓝 (t r))) :
    ∀ᵐ x : Fin (p + 1) → ℝ, Tendsto (fun n : ℕ ↦ (∏ _r : Fin (p + 1), 2 / √(2 * n))⁻¹ *
      (uniformOn {T : PlaneTree Unit | T.size = n + 1}).real
        {T | (fun r ↦ ((T.contour.getD (k n r) 0 / 2 : ℕ) : ℤ)) =
          fun r ↦ ⌊(x r - (k n r % 2 : ℕ) / √(2 * n)) / (2 / √(2 * n))⌋}) atTop
      (𝓝 ((univ.pi fun _ ↦ Ioi (0 : ℝ)).indicator (excursionDensity t) x)) := by
  filter_upwards [ae_all_iff.2 fun r ↦ Measure.ae_eval_ne _ r (0 : ℝ)] with x hx
  by_cases hpos : ∀ r, 0 < x r
  · rw [indicator_of_mem (mem_univ_pi.2 hpos)]
    exact tendsto_inv_prod_mul_uniformOn_real_contour_getD_of_pos ht ht0 ht1 hk hpos
  obtain ⟨r, hr⟩ := not_forall.1 hpos
  rw [indicator_of_notMem fun h ↦ hr (mem_univ_pi.1 h r)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_sqrt_two_mul_atTop.eventually_gt_atTop 0,
    (tendsto_mod_two_div_sqrt (k · r)).eventually_const_lt ((hx r).lt_of_le (not_lt.1 hr))]
    with n hn0 hn
  have hneg : ⌊(x r - (k n r % 2 : ℕ) / √(2 * n)) / (2 / √(2 * n))⌋ < 0 :=
    Int.floor_lt_zero.2 (div_neg_of_neg_of_pos (sub_neg.2 hn) (by positivity))
  have hempty : {T : PlaneTree Unit | (fun r ↦ ((T.contour.getD (k n r) 0 / 2 : ℕ) : ℤ)) =
      fun r ↦ ⌊(x r - (k n r % 2 : ℕ) / √(2 * n)) / (2 / √(2 * n))⌋} = ∅ :=
    eq_empty_of_forall_notMem fun T hT ↦ (congrFun hT r ▸ hneg).not_ge (Int.natCast_nonneg _)
  rw [hempty, measureReal_empty, mul_zero]

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- The heights of the contour at integer times `k n r`, with `k n r / (2n) → t r`. -/
private theorem tendstoInDistribution_contour_getD {k : ℕ → Fin (p + 1) → ℕ}
    {t : Fin (p + 1) → ℝ}
    (hk : ∀ r, Tendsto (fun n : ℕ ↦ (k n r : ℝ) / (2 * n)) atTop (𝓝 (t r)))
    {Z : Ω' → Fin (p + 1) → ℝ}
    (hZ : HasLaw Z ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
      fun x ↦ ENNReal.ofReal (excursionDensity t x)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (T : PlaneTree Unit) r ↦ (√(2 * n))⁻¹ * (T.contour.getD (k n r) 0 : ℝ)) atTop Z
      (fun n ↦ uniformOn {T | T.size = n + 1}) μ' := by
  -- The density has mass one, so it does not vanish identically, and the times are ordered.
  obtain ⟨x, hx⟩ : ∃ x, excursionDensity t x ≠ 0 := by
    by_contra! h
    exact (hZ.isProbabilityMeasure_iff.1 inferInstance).ne_zero _ (by simp [h])
  obtain ⟨ht, ht0, ht1⟩ := strictMono_and_pos_and_lt_one_of_excursionDensity_ne_zero hx
  -- As a law on `ℝ^(p + 1)`, the law of `Z` has a density that vanishes outside `(0, ∞)^(p + 1)`.
  rw [← withDensity_indicator (.univ_pi fun _ ↦ measurableSet_Ioi)] at hZ
  simp only [← Function.comp_def ENNReal.ofReal, indicator_comp_of_zero ENNReal.ofReal_zero] at hZ
  have h := Probability.tendstoInDistribution_of_localLimit_lattice
    (a := fun n r ↦ (k n r % 2 : ℕ) / √(2 * n)) (h := fun n _ ↦ 2 / √(2 * n))
    (Y := fun n (T : PlaneTree Unit) r ↦ (T.contour.getD (k n r) 0 / 2 : ℕ))
    (fun n ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ tendsto_sqrt_two_mul_atTop.const_div_atTop 2)
    (ae_tendsto_inv_prod_mul_uniformOn_real_contour_getD ht ht0 ht1 hk) hZ
  refine h.congr' (fun n ↦ Measurable.of_discrete.aemeasurable) ?_ .rfl
  filter_upwards [eventually_forall_le_two_mul tendsto_id ht ht1 hk] with n hkn
  filter_upwards [ae_size_eq_uniformOn (n + 1)] with T hT
  refine funext fun r ↦ ?_
  have hpar : (T.contour.getD (k n r) 0 : ℝ) =
      2 * (T.contour.getD (k n r) 0 / 2 : ℕ) + (k n r % 2 : ℕ) := by
    have := T.contour_getD_mod_two (i := k n r) (by simpa [hT] using hkn r)
    exact_mod_cast show T.contour.getD (k n r) 0 = _ by omega
  simp only [Int.cast_natCast]
  rw [hpar]
  ring

/-- The marginals of the contour function under the uniform laws. -/
private theorem tendstoInDistribution_uniformOn_contourFunction_apply {s : Fin (p + 1) → I}
    {Z : Ω' → Fin (p + 1) → ℝ}
    (hZ : HasLaw Z ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
      fun x ↦ ENNReal.ofReal (excursionDensity (fun r ↦ (s r : ℝ)) x)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (T : PlaneTree Unit) r ↦ (√(2 * n))⁻¹ * T.contourFunction (s r)) atTop Z
      (fun n ↦ uniformOn {T | T.size = n + 1}) μ' := by
  have hn : Tendsto (fun n : ℕ ↦ (2 * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  -- Compare the contour function with the contour at the times `⌊2 n s⌋`.
  refine (tendstoInDistribution_contour_getD (k := fun n r ↦ ⌊(2 * n : ℝ) * s r⌋₊)
    (fun r ↦ ?_) hZ).of_dist_le (c := fun n ↦ (√(2 * n))⁻¹)
    (fun n ↦ Measurable.of_discrete.aemeasurable) (.of_forall fun n ↦ ?_)
    (tendsto_inv_atTop_zero.comp tendsto_sqrt_two_mul_atTop)
  · simpa only [mul_comm, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (s r).property.1).comp hn
  · filter_upwards [ae_size_eq_uniformOn (n + 1)] with T hT
    refine (dist_pi_le_iff (by positivity)).2 fun r ↦ ?_
    have h := abs_interpolate_apply_sub_le (n := 2 * n)
      (f := fun k ↦ (T.contour.getD k 0 : ℝ)) zero_le_one
      (fun j _ ↦ by exact_mod_cast T.abs_contour_getD_succ_sub_le_one j) (s r)
    rw [contourFunction_eq_interpolate, hT, Nat.add_sub_cancel, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    push_cast at h
    exact mul_le_of_le_one_right (by positivity) h

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {T : ∀ i, Ω i → PlaneTree Unit}

/-- **The marginals of the contour of a uniform plane tree.** Let `T i` be a uniform plane tree with
`n i + 1` vertices, where `n i → ∞`, and let `Z` be a random vector with the marginal density of the
normalized excursion at the times `s`. Then the values of the contour function of `T i` at the times
`s`, divided by `√(2 n i)`, converge jointly in distribution to `Z`. Such a `Z` exists only if
`0 < s 0 < ⋯ < s p < 1`, because the density vanishes at all other times. -/
theorem tendstoInDistribution_contourFunction_apply
    (hT : ∀ i, HasLaw (T i) (uniformOn {T | T.size = n i + 1}) (μ i)) (hn : Tendsto n l atTop)
    {s : Fin (p + 1) → I} {Z : Ω' → Fin (p + 1) → ℝ}
    (hZ : HasLaw Z ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
      fun x ↦ ENNReal.ofReal (excursionDensity (fun r ↦ (s r : ℝ)) x)) μ') :
    TendstoInDistribution (fun i ω r ↦ (√(2 * n i))⁻¹ * (T i ω).contourFunction (s r)) l Z μ μ' :=
  have hX (i : ι) := (hasLaw_map (P := uniformOn {T : PlaneTree Unit | T.size = n i + 1})
    (X := fun T r ↦ (√(2 * n i))⁻¹ * T.contourFunction (s r))
      Measurable.of_discrete.aemeasurable).comp (hT i)
  ((tendstoInDistribution_uniformOn_contourFunction_apply hZ).comp_tendsto hn).congr_map
    (fun i ↦ (hX i).aemeasurable) hZ.aemeasurable (.of_forall fun i ↦ (hX i).map_eq.symm) rfl

/-- **Limits in law of contours of uniform plane trees are normalized excursions.** Let `T i` be a
uniform plane tree with `n i + 1` vertices, where `n i → ∞`. If its contour function, divided by
`√(2 n i)`, converges in distribution in `C([0, 1])` to `e`, then `e` is a normalized Brownian
excursion. -/
theorem isNormalizedExcursion_of_tendstoInDistribution_contourFunction [l.NeBot]
    (hT : ∀ i, HasLaw (T i) (uniformOn {T | T.size = n i + 1}) (μ i)) (hn : Tendsto n l atTop)
    {e : Ω' → C(I, ℝ)}
    (he : TendstoInDistribution (fun i ω ↦ (√(2 * n i))⁻¹ • (T i ω).contourFunction) l e μ μ') :
    IsNormalizedExcursion e μ' := by
  refine isNormalizedExcursion_iff.2 fun p s hs hs0 hs1 ↦ ?_
  set ν : Measure (Fin (p + 1) → ℝ) := (volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
    fun x ↦ ENNReal.ofReal (excursionDensity (fun r ↦ (s r : ℝ)) x)
  have : IsProbabilityMeasure ν :=
    ⟨(withDensity_apply _ .univ).trans <| by
      rw [Measure.restrict_univ]
      exact lintegral_excursionDensity ((Subtype.val_strictMono _).comp hs) hs0 hs1⟩
  have heval := he.continuous_comp (g := fun (f : C(I, ℝ)) r ↦ f (s r)) (by fun_prop)
  exact (tendstoInDistribution_unique _ heval
    (tendstoInDistribution_contourFunction_apply hT hn .id)).trans Measure.map_id

end PlaneTree

end TauCeti
