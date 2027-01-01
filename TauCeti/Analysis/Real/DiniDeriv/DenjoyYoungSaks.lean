/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Topology.Instances.EReal

/-!
# The Denjoy–Young–Saks theorem

For an arbitrary function `f : ℝ → ℝ`, not assumed measurable, the four Dini derivatives at almost
every point are related in one of four ways: they agree and are finite, so that `f` is
differentiable; or, on one or on both of the two diagonals `(D⁺f, D₋f)` and `(D⁻f, D₊f)`, the upper
derivative is `+∞` and the lower one is `-∞`, while on the other diagonal they agree and are finite.

## Main results

- `ae_upperRightDini_eq_lowerLeftDini_or_eq_top_and_eq_bot` and
  `ae_upperLeftDini_eq_lowerRightDini_or_eq_top_and_eq_bot`: at almost every point, the upper Dini
  derivative on one side and the lower one on the other side are either equal and finite, or equal
  to `⊤` and `⊥`.
- `ae_dini_alternatives`: the Denjoy–Young–Saks theorem.
- `ae_lowerDini_ne_top_and_upperDini_ne_bot`: at almost every point no lower Dini derivative is `⊤`
  and no upper one is `⊥`. In particular an arbitrary function has an infinite derivative, even
  from one side, only on a null set.
- `ae_differentiableAt_of_dini`: a function is differentiable at almost every point where, on each
  of the two diagonals, one of the two Dini derivatives is finite on its unbounded side. This
  contains Lebesgue's theorem that monotone functions are differentiable almost everywhere.
- `ae_differentiableAt_of_isBigO`: Stepanov's theorem on the real line, a function is
  differentiable at almost every point `x` at which `f y - f x = O(y - x)`.

## Implementation notes

The points where `D⁺f < ⊤` are covered by countably many sets `E`, on each of which
`f y - f x ≤ K * (y - x)` for `x ∈ E` and `x < y < q`. So `K * x - f x` is monotone on `E`, and `f`
has a derivative `d` within `E` at almost every `x ∈ E`. The set `E` is so dense near almost all of
its points that this controls `f` on one side off `E` as well: `f y ≤ f x + d * (y - x) + o(y - x)`
for all `y` near `x`. This gives `D⁺f x ≤ d ≤ D₋f x`, and by Young's countability theorem
`D₋f ≤ D⁺f` off a countable set. The other cases follow by replacing `f` with `-f` and with
`t ↦ f (-t)`. Thomson instead proves that the exceptional sets are null with the Vitali covering
theorem.

## References

- B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  §70, p. 166.
- S. Saks, *Theory of the Integral*, 2nd ed., Monografie Matematyczne 7, 1937, Chapter IX, §4.
- CKMA, *Core knowledge in mathematical analysis*, a Lean project under the Apache 2.0 licence
  (https://github.com/bjbraams/lean-CKMA, commit f4bd822), `CKMA/Analysis/Real/Dini.lean` and the
  directory `CKMA/Analysis/Real/Dini/`: an earlier formalization of the Denjoy–Young–Saks theorem.
  It also treats one diagonal first (`CKMA.Dini.ae_oppositePair`), gets the other from `-f`, and
  combines the two. There the result on a diagonal comes from Vitali coverings and Lebesgue density
  points; the proof here goes through derivatives within the sets `E` instead.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set
open scoped Topology

namespace TauCeti.Real

/-- If `infDist · E` has derivative zero at a point `x` of `E`, then for `η > 0` and every `y ≠ x`
near `x` there is a point of `E` between `y - 2 * η * |y - x|` and `y`. -/
private theorem eventually_exists_mem_Ioo {E : Set ℝ} {x η : ℝ} (hxE : x ∈ E)
    (h₀ : HasFDerivAt (infDist · E) (0 : ℝ →L[ℝ] ℝ) x) (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ∃ e ∈ E, e ∈ Ioo (y - 2 * η * |y - x|) y := by
  -- The distance to `E` is small at the midpoint `y - η * |y - x|` of the interval.
  have ht : Tendsto (fun y ↦ y - η * |y - x|) (𝓝 x) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ht.eventually
    ((hasFDerivAt_iff_isLittleO.1 h₀).def (by positivity : 0 < η / (2 * (1 + η))))] with y hy hyx
  have hs : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
  simp only [infDist_zero_of_mem hxE, zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg infDist_nonneg] at hy
  obtain ⟨e, he, hye⟩ : ∃ e ∈ E, dist (y - η * |y - x|) e < η * |y - x| := by
    refine (infDist_lt_iff ⟨x, hxE⟩).1 (hy.trans_lt ?_)
    calc η / (2 * (1 + η)) * |y - η * |y - x| - x|
        ≤ η / (2 * (1 + η)) * ((1 + η) * |y - x|) := by
          gcongr
          rw [abs_le]
          constructor <;> nlinarith [abs_le.1 (le_refl |y - x|), mul_pos hη hs]
      _ = η * |y - x| / 2 := by field_simp
      _ < η * |y - x| := half_lt_self (by positivity)
  rw [Real.dist_eq, abs_lt] at hye
  exact ⟨e, he, by linarith, by linarith⟩

/-- Let `x` be a point of `E` at which `f` has derivative `d` within `E` and `infDist · E` has
derivative zero. If `f y - f e ≤ K * (y - e)` whenever `e ∈ E` and `e < y < q`, then
`f y ≤ f x + d * (y - x) + o(y - x)` as `y → x`, with `y` not restricted to `E`. -/
private theorem eventually_sub_le_of_hasDerivWithinAt {f : ℝ → ℝ} {E : Set ℝ} {K q d x : ℝ}
    (hE : ∀ e ∈ E, ∀ y ∈ Ioo e q, f y - f e ≤ K * (y - e)) (hxE : x ∈ E) (hxq : x < q)
    (hd : HasDerivWithinAt f d E x) (h₀ : HasFDerivAt (infDist · E) (0 : ℝ →L[ℝ] ℝ) x)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ y in 𝓝 x, f y - f x ≤ d * (y - x) + c * |y - x| := by
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, (2 * |K - d| + c) * η < c / 2 :=
    exists_pos_mul_lt (half_pos hc) _
  obtain ⟨δ, hδ, hfE⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hasDerivWithinAt_iff_isLittleO.1 hd).def (half_pos hc)))
  have hsmall : ∀ᶠ y in 𝓝 x, (1 + 2 * η) * |y - x| < δ :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_exists_mem_Ioo hxE h₀ hη, hsmall, gt_mem_nhds hxq] with y hy hyδ hyq
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hs : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
  obtain ⟨e, he, hye, hey⟩ := hy hyx
  have hex : |e - x| ≤ (1 + 2 * η) * |y - x| := by
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 (le_refl |y - x|), mul_pos hη hs]
  have hfe := (abs_le.1 (hfE (hex.trans_lt hyδ) he)).2
  rw [smul_eq_mul, Real.norm_eq_abs] at hfe
  -- Go from `x` to `e` within `E`, and from `e` to `y` with slope at most `K`.
  calc f y - f x = (f y - f e) + (f e - f x - (e - x) * d) + (e - x) * d := by ring
    _ ≤ K * (y - e) + c / 2 * ((1 + 2 * η) * |y - x|) + (e - x) * d := by
        gcongr
        · exact hE e he y ⟨hey, hyq⟩
        · exact hfe.trans (by gcongr)
    _ = d * (y - x) + (K - d) * (y - e) + c / 2 * ((1 + 2 * η) * |y - x|) := by ring
    _ ≤ d * (y - x) + |K - d| * (2 * η * |y - x|) + c / 2 * ((1 + 2 * η) * |y - x|) := by
        gcongr
        · exact le_abs_self _
        · linarith
    _ = d * (y - x) + (c / 2 + (2 * |K - d| + c) * η) * |y - x| := by ring
    _ ≤ d * (y - x) + c * |y - x| := by gcongr; linarith

/-- At almost every point where `D⁺f < ⊤`, the Dini derivatives `D⁺f` and `D₋f` are equal and
finite. -/
private theorem ae_exists_eq_of_upperRightDini_ne_top (f : ℝ → ℝ) : ∀ᵐ x,
    upperRightDini f x ≠ ⊤ → ∃ d : ℝ, upperRightDini f x = d ∧ lowerLeftDini f x = d := by
  -- The points from which the slopes of `f` up to `q` are at most `K`.
  let E (K : ℕ) (q : ℚ) : Set ℝ := {x | x < q ∧ ∀ y ∈ Ioo x (q : ℝ), f y - f x ≤ K * (y - x)}
  -- `f` is the difference of `K * x` and a function monotone on `E K q`.
  have hd (K : ℕ) (q : ℚ) : ∀ᵐ x, x ∈ E K q → DifferentiableWithinAt ℝ f (E K q) x := by
    have hmono : MonotoneOn (fun x ↦ K * x - f x) (E K q) := by
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      · linarith [hx.2 y ⟨hxy, hy.1⟩]
    filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with x hx hxE
    have h := (differentiableWithinAt_id.const_mul (K : ℝ)).sub (hx hxE)
    exact h.congr (fun y _ ↦ by simp) (by simp)
  filter_upwards [ae_all_iff.2 fun K ↦ ae_all_iff.2 (hd K),
    ae_all_iff.2 fun K ↦ ae_all_iff.2 fun q ↦ ae_hasFDerivAt_infDist_zero (E K q),
    (countable_setOf_upperRightDini_lt_lowerLeftDini f).ae_notMem volume] with x hx hx₀ hyoung htop
  -- Since `D⁺f x < ⊤`, the point `x` lies in one of the sets `E K q`.
  obtain ⟨K, q, hxE⟩ : ∃ K q, x ∈ E K q := by
    rw [ne_eq, upperRightDini_def] at htop
    obtain ⟨r, hr⟩ := EReal.isBoundedUnder_le_of_limsup_ne_top htop
    obtain ⟨K, hK⟩ := exists_nat_ge r
    obtain ⟨u, hxu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_map.1 hr)
    obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn hxu
    refine ⟨K, q, hxq, fun y hy ↦ ?_⟩
    have hy' : slope f x y ≤ r := hu ⟨hy.1, hy.2.trans hqu⟩
    rw [slope_def_field] at hy'
    exact (div_le_iff₀ (sub_pos.2 hy.1)).1 (hy'.trans hK)
  obtain ⟨hle, hge⟩ := upperRightDini_le_and_le_lowerLeftDini_of_eventually_sub_le fun c hc ↦
    eventually_sub_le_of_hasDerivWithinAt (E := E K q) (fun e he ↦ he.2) hxE hxE.1
      (hx K q hxE).hasDerivWithinAt (hx₀ K q (subset_closure hxE)) hc
  have hyoung := not_lt.1 hyoung
  exact ⟨_, hle.antisymm (hge.trans hyoung), (hyoung.trans hle).antisymm hge⟩

/-- **The Denjoy–Young–Saks theorem on one diagonal.** For an arbitrary `f`, at almost every `x`
the upper right and the lower left Dini derivatives are either equal and finite, or equal to `⊤`
and `⊥` respectively (Thomson, §70). -/
theorem ae_upperRightDini_eq_lowerLeftDini_or_eq_top_and_eq_bot (f : ℝ → ℝ) : ∀ᵐ x,
    (∃ d : ℝ, upperRightDini f x = d ∧ lowerLeftDini f x = d) ∨
      (upperRightDini f x = ⊤ ∧ lowerLeftDini f x = ⊥) := by
  -- The case `D₋f x > ⊥` is the case `D⁺ < ⊤` for `t ↦ f (-t)` at `-x`.
  filter_upwards [ae_exists_eq_of_upperRightDini_ne_top f,
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (ae_exists_eq_of_upperRightDini_ne_top fun t ↦ f (-t))] with x hx hx'
  simp only [upperRightDini_comp_neg, lowerLeftDini_comp_neg, neg_neg, ne_eq,
    EReal.neg_eq_top_iff] at hx'
  by_cases htop : upperRightDini f x = ⊤
  · by_cases hbot : lowerLeftDini f x = ⊥
    · exact .inr ⟨htop, hbot⟩
    · obtain ⟨d, -, hd⟩ := hx' hbot
      simp [htop] at hd
  · exact .inl (hx htop)

/-- **The Denjoy–Young–Saks theorem on the other diagonal.** For an arbitrary `f`, at almost every
`x` the upper left and the lower right Dini derivatives are either equal and finite, or equal to
`⊤` and `⊥` respectively (Thomson, §70). -/
theorem ae_upperLeftDini_eq_lowerRightDini_or_eq_top_and_eq_bot (f : ℝ → ℝ) : ∀ᵐ x,
    (∃ d : ℝ, upperLeftDini f x = d ∧ lowerRightDini f x = d) ∨
      (upperLeftDini f x = ⊤ ∧ lowerRightDini f x = ⊥) := by
  filter_upwards [ae_upperRightDini_eq_lowerLeftDini_or_eq_top_and_eq_bot (-f)] with x hx
  simp only [upperRightDini_neg, lowerLeftDini_neg, EReal.neg_eq_top_iff,
    EReal.neg_eq_bot_iff] at hx
  refine hx.imp ?_ And.symm
  rintro ⟨d, h₁, h₂⟩
  exact ⟨-d, by rw [EReal.coe_neg, ← h₂, neg_neg], by rw [EReal.coe_neg, ← h₁, neg_neg]⟩

/-- **The Denjoy–Young–Saks theorem.** For an arbitrary `f : ℝ → ℝ`, at almost every `x` one of the
following holds (Thomson, §70):
* the four Dini derivatives of `f` at `x` are equal and finite;
* `D⁺f x = ⊤`, `D₋f x = ⊥`, and `D₊f x = D⁻f x` is finite;
* `D⁻f x = ⊤`, `D₊f x = ⊥`, and `D₋f x = D⁺f x` is finite;
* `D⁺f x = D⁻f x = ⊤` and `D₊f x = D₋f x = ⊥`. -/
theorem ae_dini_alternatives (f : ℝ → ℝ) : ∀ᵐ x,
    (∃ d : ℝ, upperRightDini f x = d ∧ lowerRightDini f x = d ∧ upperLeftDini f x = d ∧
        lowerLeftDini f x = d) ∨
      (upperRightDini f x = ⊤ ∧ lowerLeftDini f x = ⊥ ∧
        ∃ d : ℝ, lowerRightDini f x = d ∧ upperLeftDini f x = d) ∨
      (upperLeftDini f x = ⊤ ∧ lowerRightDini f x = ⊥ ∧
        ∃ d : ℝ, lowerLeftDini f x = d ∧ upperRightDini f x = d) ∨
      (upperRightDini f x = ⊤ ∧ upperLeftDini f x = ⊤ ∧ lowerRightDini f x = ⊥ ∧
        lowerLeftDini f x = ⊥) := by
  filter_upwards [ae_upperRightDini_eq_lowerLeftDini_or_eq_top_and_eq_bot f,
    ae_upperLeftDini_eq_lowerRightDini_or_eq_top_and_eq_bot f] with x h₁ h₂
  rcases h₁ with ⟨a, ha₁, ha₂⟩ | ⟨h₁, h₁'⟩ <;> rcases h₂ with ⟨b, hb₁, hb₂⟩ | ⟨h₂, h₂'⟩
  · -- `b = D₊f x ≤ D⁺f x = a` and `a = D₋f x ≤ D⁻f x = b`.
    have hba := lowerRightDini_le_upperRightDini f x
    have hab := lowerLeftDini_le_upperLeftDini f x
    rw [hb₂, ha₁] at hba
    rw [ha₂, hb₁] at hab
    exact .inl ⟨a, ha₁, hb₂.trans (hba.antisymm hab), hb₁.trans (hba.antisymm hab), ha₂⟩
  · exact .inr (.inr (.inl ⟨h₂, h₂', a, ha₂, ha₁⟩))
  · exact .inr (.inl ⟨h₁, h₁', b, hb₂, hb₁⟩)
  · exact .inr (.inr (.inr ⟨h₁, h₂, h₂', h₁'⟩))

/-- For an arbitrary `f : ℝ → ℝ`, at almost every point no lower Dini derivative is `⊤` and no
upper Dini derivative is `⊥`. -/
theorem ae_lowerDini_ne_top_and_upperDini_ne_bot (f : ℝ → ℝ) : ∀ᵐ x,
    lowerRightDini f x ≠ ⊤ ∧ lowerLeftDini f x ≠ ⊤ ∧ upperRightDini f x ≠ ⊥ ∧
      upperLeftDini f x ≠ ⊥ := by
  filter_upwards [ae_upperRightDini_eq_lowerLeftDini_or_eq_top_and_eq_bot f,
    ae_upperLeftDini_eq_lowerRightDini_or_eq_top_and_eq_bot f] with x h₁ h₂
  rcases h₁ with ⟨a, ha₁, ha₂⟩ | ⟨h₁, h₁'⟩ <;> rcases h₂ with ⟨b, hb₁, hb₂⟩ | ⟨h₂, h₂'⟩ <;>
    simp [*]

/-- For an arbitrary `f : ℝ → ℝ`, at almost every `x` with `D⁺f x < ⊤` or `D₋f x > ⊥`, and with
`D⁻f x < ⊤` or `D₊f x > ⊥`, the function `f` is differentiable. -/
theorem ae_differentiableAt_of_dini (f : ℝ → ℝ) : ∀ᵐ x,
    (upperRightDini f x ≠ ⊤ ∨ lowerLeftDini f x ≠ ⊥) →
      (upperLeftDini f x ≠ ⊤ ∨ lowerRightDini f x ≠ ⊥) → DifferentiableAt ℝ f x := by
  filter_upwards [ae_dini_alternatives f] with x hx h₁ h₂
  rcases hx with ⟨d, hd⟩ | h | h | h
  · exact (hasDerivAt_iff_dini.2 hd).differentiableAt
  all_goals simp [h] at h₁ h₂

/-- **Stepanov's theorem on the real line.** An arbitrary `f : ℝ → ℝ` is differentiable at almost
every point `x` at which `f y - f x = O(y - x)` as `y → x`. -/
theorem ae_differentiableAt_of_isBigO (f : ℝ → ℝ) :
    ∀ᵐ x, ((fun y ↦ f y - f x) =O[𝓝 x] fun y ↦ y - x) → DifferentiableAt ℝ f x := by
  filter_upwards [ae_differentiableAt_of_dini f] with x hd hO
  -- `|f y - f x| ≤ K |y - x|` near `x` bounds both upper Dini derivatives by `K`.
  obtain ⟨K, hK⟩ := hO.bound
  simp only [Real.norm_eq_abs] at hK
  refine hd (.inl (ne_top_of_le_ne_top (EReal.coe_ne_top K)
    (upperRightDini_le_of_eventually_sub_le fun c hc ↦ ?_)))
    (.inl (ne_top_of_le_ne_top (EReal.coe_ne_top K)
    (upperLeftDini_le_of_eventually_le_sub fun c hc ↦ ?_)))
  · filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with y hy (hxy : x < y)
    rw [abs_of_pos (sub_pos.2 hxy)] at hy
    nlinarith [le_abs_self (f y - f x)]
  · filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with y hy (hxy : y < x)
    rw [abs_of_neg (sub_neg.2 hxy)] at hy
    nlinarith [neg_abs_le (f y - f x)]

end TauCeti.Real
