/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Analysis.BoxIntegral.Descriptive.LusinN
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Real.DiniDeriv.DenjoyYoungSaks
import TauCeti.MeasureTheory.Covering.OneDim
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# The Denjoy–Lusin theorem

A function `F : ℝ → ℝ` that is generalized of bounded variation in the restricted sense (VBG*) on
an arbitrary set `E ⊆ ℝ` is differentiable at almost every point of `E`. No continuity or
measurability is assumed, of `F` or of `E`. In particular ACG* functions are differentiable almost
everywhere on the sets on which they are ACG*.

## Main results

* `TauCeti.IsVBGStarOn.ae_isBigO_sub`: a function VBG* on `E` satisfies `F y - F x = O(y - x)`
  as `y → x` at almost every `x ∈ E`.
* `TauCeti.IsVBGStarOn.ae_differentiableAt`: **the Denjoy–Lusin theorem**, a function VBG* on `E`
  is differentiable at almost every point of `E`.
* `TauCeti.IsACGStarOn.ae_differentiableAt`: the same for ACG* functions.
* `TauCeti.IsACGStarOn.monotoneOn_of_ae_deriv_nonneg`: a function `ACG*` on an order-connected set,
  with nonnegative derivative almost everywhere there, is monotone.

## Implementation notes

Thomson proves the theorem with the variational measure of `F`. Here the Denjoy–Young–Saks theorem
reduces it to a bound on difference quotients. If the restricted variation `V` of `F` on `E` is
finite, the points of `E` at which the difference quotients of `F` exceed `n` in absolute value
arbitrarily close to them have outer measure at most `2 V / n`. At almost every `x ∈ E` the set `E`
has, for every `y` near `x`, a point `e` with `y` between `x` and `e` and `|e - x| ≤ 2 |y - x|`;
so a large difference quotient of `F` at `x` and `y` gives an interval between `x` and `e`, with
endpoints in `E`, on which the oscillation of `F` is large compared with the length. The Vitali
covering theorem (`TauCeti.Real.volume_le_of_vitali_uIcc_cover`) bounds the measure by the total
length of disjoint such intervals, whose oscillation sum is at most `V`. So
`F y - F x = O(y - x)` at almost every point of `E`, and Stepanov's theorem on the real line
(`TauCeti.Real.ae_differentiableAt_of_isBigO`), a consequence of the Denjoy–Young–Saks theorem,
gives differentiability almost everywhere.

## References

* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  Theorem (44.1), p. 103.
* S. Saks, *Theory of the Integral*, 2nd ed., Monografie Matematyczne 7, 1937, Chapter VII.
-/

public section

namespace TauCeti

open Set Filter Topology MeasureTheory Asymptotics Metric
open scoped ENNReal

variable {F : ℝ → ℝ} {E : Set ℝ}

/-- At a point `x ∈ E` at which the distance to `E` has derivative zero, every `y` near `x` lies
in an interval `uIcc x e` with `e ∈ E` and `|e - x| ≤ 2 |y - x|`. -/
private theorem eventually_exists_mem_uIcc {x : ℝ} (hx : x ∈ E)
    (h₀ : HasFDerivAt (infDist · E) (0 : ℝ →L[ℝ] ℝ) x) :
    ∀ᶠ y in 𝓝 x, ∃ e ∈ E, y ∈ uIcc x e ∧ |e - x| ≤ 2 * |y - x| := by
  -- Look for a point of `E` near `y + (y - x) / 4`, which lies beyond `y` as seen from `x`.
  have ht : Tendsto (fun y ↦ y + (y - x) / 4) (𝓝 x) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ht.eventually (eventually_exists_mem_norm_sub_le_of_hasFDerivAt_infDist hx h₀
    (by norm_num : (0 : ℝ) < 1 / 5))] with y ⟨e, he, hey⟩
  have hz : y + (y - x) / 4 - x = 5 / 4 * (y - x) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
    abs_le] at hey
  refine ⟨e, he, ?_, ?_⟩
  · rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hey
      exact mem_uIcc.2 (.inl ⟨hxy, by linarith⟩)
    · rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hey
      exact mem_uIcc.2 (.inr ⟨by linarith, hxy⟩)
  · rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hey ⊢
      rw [abs_le]
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hey ⊢
      rw [abs_le]
      constructor <;> linarith

/-- The points `x ∈ E` at which the distance to `E` has derivative zero and
`(n + 1) |y - x| < |F y - F x|` for `y` arbitrarily close to `x` form a set of outer measure at most
`2 V / (n + 1)`, where `V` is the restricted variation of `F` on `E`. -/
private theorem volume_setOf_frequently_lt_le (n : ℕ) :
    volume {x ∈ E | HasFDerivAt (infDist · E) (0 : ℝ →L[ℝ] ℝ) x ∧
      ∃ᶠ y in 𝓝 x, ((n + 1 : ℕ) : ℝ) * |y - x| < |F y - F x|} ≤
        2 * eVariationStarOn F E / ((n + 1 : ℕ) : ℝ≥0∞) := by
  have hn : n + 1 ≠ 0 := n.succ_ne_zero
  generalize n + 1 = n at hn ⊢
  -- The intervals between points of `E` on which the oscillation of `F` is at least `n / 2` times
  -- the length, indexed by their endpoints.
  refine Real.volume_le_of_vitali_uIcc_cover (c := Prod.fst) (d := Prod.snd)
    (t := {p : ℝ × ℝ | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧
      ENNReal.ofReal |p.2 - p.1| * n ≤ 2 * ediam (F '' uIcc p.1 p.2)})
    (fun p hp ↦ hp.2.2.1) (fun x ⟨hxE, h₀, hfreq⟩ ε hε ↦ ?_) fun u hut hdisj ↦ ?_
  · obtain ⟨y, hyF, ⟨e, he, hye, hex⟩, hyx⟩ := (hfreq.and_eventually
      ((eventually_exists_mem_uIcc hxE h₀).and (Metric.ball_mem_nhds x (half_pos hε)))).exists
    rw [Real.dist_eq] at hyx
    have hosc : ENNReal.ofReal |F y - F x| ≤ ediam (F '' uIcc x e) := by
      rw [← Real.dist_eq, ← edist_dist]
      exact edist_le_ediam_of_mem (mem_image_of_mem F hye) (mem_image_of_mem F left_mem_uIcc)
    refine ⟨(x, e), ⟨hxE, he, fun hxe ↦ ?_, ?_⟩, rfl, by dsimp only; linarith⟩
    · obtain rfl : x = e := hxe
      rw [uIcc_self, mem_singleton_iff] at hye
      simp [hye] at hyF
    · calc ENNReal.ofReal |e - x| * n = ENNReal.ofReal (|e - x| * n) := by
            rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (2 * |F y - F x|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [abs_nonneg (y - x), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        _ ≤ 2 * ediam (F '' uIcc x e) := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            gcongr
  · -- A disjoint subfamily is a family of intervals with endpoints in `E`.
    rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 hn)) (.inl (ENNReal.natCast_ne_top n)),
      Finset.sum_mul]
    calc ∑ p ∈ u, ENNReal.ofReal |p.2 - p.1| * n ≤ ∑ p ∈ u, 2 * ediam (F '' uIcc p.1 p.2) :=
          Finset.sum_le_sum fun p hp ↦ (hut hp).2.2.2
      _ = 2 * ∑ p ∈ u, ediam (F '' Icc (p.1 ⊓ p.2) (p.1 ⊔ p.2)) := by
          simp only [Finset.mul_sum, uIcc]
      _ ≤ 2 * eVariationStarOn F E := by
          have hdisj' : (u : Set (ℝ × ℝ)).PairwiseDisjoint
              fun p ↦ Ioo (p.1 ⊓ p.2) (p.1 ⊔ p.2) :=
            hdisj.mono fun p ↦ Ioo_subset_Icc_self
          refine mul_le_mul_right ?_ 2
          refine sum_ediam_image_Icc_le_eVariationStarOn
            (I := fun p : ℝ × ℝ ↦ (p.1 ⊓ p.2, p.1 ⊔ p.2)) (fun p hp ↦ ?_) hdisj'
          rcases le_total p.1 p.2 with h | h <;> simp [h, (hut hp).1, (hut hp).2.1]

/-- A function of finite restricted variation on an arbitrary set `E` satisfies
`F y - F x = O(y - x)` as `y → x` at almost every point `x ∈ E`. -/
private theorem ae_isBigO_sub_of_eVariationStarOn_ne_top (h : eVariationStarOn F E ≠ ⊤) :
    ∀ᵐ x, x ∈ E → (fun y ↦ F y - F x) =O[𝓝 x] fun y ↦ y - x := by
  -- The bad points at which the distance to `E` has derivative zero form a null set, since they
  -- lie in every set of `volume_setOf_frequently_lt_le`.
  have hnull : volume {x ∈ E | HasFDerivAt (infDist · E) (0 : ℝ →L[ℝ] ℝ) x ∧
      ¬(fun y ↦ F y - F x) =O[𝓝 x] fun y ↦ y - x} = 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * eVariationStarOn F E / n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top
        (.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h))
    refine nonpos_iff_eq_zero.1
      (ge_of_tendsto (hlim.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n ↦ ?_))
    refine (measure_mono ?_).trans (volume_setOf_frequently_lt_le (F := F) n)
    rintro x ⟨hxE, h₀, hO⟩
    refine ⟨hxE, h₀, ?_⟩
    simp only [isBigO_iff, not_exists, not_eventually, not_le, Real.norm_eq_abs] at hO
    exact hO ((n + 1 : ℕ) : ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_hasFDerivAt_infDist_zero E]
    with x hxB h₀ hxE
  by_contra hO
  exact hxB ⟨hxE, h₀ (subset_closure hxE), hO⟩

/-- A function `VBG*` on an arbitrary set `E` satisfies `F y - F x = O(y - x)` as `y → x` at almost
every point `x ∈ E`. -/
theorem IsVBGStarOn.ae_isBigO_sub (h : IsVBGStarOn F E) :
    ∀ᵐ x, x ∈ E → (fun y ↦ F y - F x) =O[𝓝 x] fun y ↦ y - x := by
  obtain ⟨S, rfl, hS⟩ := h
  filter_upwards [ae_all_iff.2 fun n ↦ ae_isBigO_sub_of_eVariationStarOn_ne_top (hS n)]
    with x hO hxE
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxE
  exact hO n hn

/-- **The Denjoy–Lusin theorem.** A function `VBG*` on an arbitrary set `E` is differentiable at
almost every point of `E` (Thomson, Theorem (44.1)). -/
theorem IsVBGStarOn.ae_differentiableAt (h : IsVBGStarOn F E) :
    ∀ᵐ x, x ∈ E → DifferentiableAt ℝ F x := by
  filter_upwards [h.ae_isBigO_sub, Real.ae_differentiableAt_of_isBigO F] with x hO hd hxE
  exact hd (hO hxE)

/-- A function `ACG*` on an arbitrary set `E` is differentiable at almost every point of `E`. -/
theorem IsACGStarOn.ae_differentiableAt (h : IsACGStarOn F E) :
    ∀ᵐ x, x ∈ E → DifferentiableAt ℝ F x :=
  h.isVBGStarOn.ae_differentiableAt

/-- **Monotonicity of `ACG*` functions.** A function which is `ACG*` on an order-connected set `E`,
with `deriv F x ≥ 0` for almost every `x ∈ E`, is monotone on `E`. Differentiability is not
assumed: it holds almost everywhere by `TauCeti.IsACGStarOn.ae_differentiableAt`. -/
theorem IsACGStarOn.monotoneOn_of_ae_deriv_nonneg [hE : E.OrdConnected] (h : IsACGStarOn F E)
    (h0 : ∀ᵐ x, x ∈ E → 0 ≤ deriv F x) : MonotoneOn F E :=
  h.hasLusinN.monotoneOn_of_ae_deriv_nonneg hE h.1
    (h.ae_differentiableAt.mono fun _ hx hxE ↦ hx (interior_subset hxE))
    (h0.mono fun _ hx hxE ↦ hx (interior_subset hxE))

end TauCeti
