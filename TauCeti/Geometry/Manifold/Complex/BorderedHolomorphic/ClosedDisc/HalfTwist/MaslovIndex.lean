/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist.Section
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.MaslovIndex
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Degree

/-!
# The normalization of the boundary Maslov index

For every integer `k`, the half-twisted bundle pair `(ℂ, e^{ikθ/2} ℝ)` over the closed unit disc
(`Complex.UnitClosedDisc.halfTwistCore k`) has Maslov index `k`
(`Complex.UnitClosedDisc.maslovIndex_halfTwistCore`). This is the normalization axiom of the
boundary Maslov index (McDuff–Salamon, Theorem C.3.5). The Maslov index is the first Chern number
`c₁(E_F)[Σ_ℂ]` of the doubled bundle over the Schottky double of the disc, the Riemann sphere
(`TauCeti.FiniteRankBundleCore.maslovIndex`), and it is computed here by counting, with signs, the
zeros of the double of the boundary-real section `Complex.UnitClosedDisc.halfTwistSection k`
(`TauCeti.evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_smul`).

Write `|k| = 2m + e` with `e ∈ {0, 1}`. The section is the half-twist profile, `z^m (1 + z)^e` for
`k ≥ 0` and its conjugate for `k < 0`, read in the frames of the pair. Its double vanishes over `0`
on both sheets when `m ≥ 1`, and at the boundary point `-1` when `e = 1`. In the preferred charts of
the double these zeros read as follows.

* **Over the centre.** The chart of the double at either copy of `0` is the doubled Cayley chart
  centred at `1`, which sends the first copy to `I` and the second to `-I`. There the section is
  the profile itself, so near `I` it is `(z - I)^m` (for `k ≥ 0`) or its conjugate (for `k < 0`)
  times a continuous nonvanishing factor. On the second sheet it is conjugated, and, the profile
  being real on the real line, it is the profile of the conjugate point: again a power of order `m`
  of `z + I` or of its conjugate.
* **At the seam.** The chart at `-1` is the doubled Cayley chart centred at `-1`, sending `-1` to
  `0`. On the upper half-plane the section, read in the frame at `-1`, is `G z * z` (for `k > 0`)
  or `G z * conj z` (for `k < 0`). On the lower half-plane it is the conjugate reading at the
  reflected point, `conj (G (conj z))` times the same power. These two factors agree at `0`
  because `G 0` is real: the frame at `-1` is there a square root of `(-1)^k = -1`, so `± I`.

Holomorphic zeros count positively and antiholomorphic ones negatively
(`TauCeti.sectionIndex_eq_of_eventuallyEq_mul_pow_mul_conj_pow`), so the zeros contribute
`±m` twice and `±e` once, in total `±(2m + e) = k`.

## Main results

* `Complex.UnitClosedDisc.maslovIndex_halfTwistCore`: `μ(ℂ, e^{ikθ/2} ℝ) = k`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.3.5 (normalization of the boundary Maslov index), Appendix C.3 (doubling).
-/

public section

noncomputable section

open Set Filter Topology Bundle CategoryTheory TauCeti TauCeti.FiniteRankBundleCore
  ComplexConjugate
open scoped Manifold Complex.UnitDisc

namespace Complex.UnitClosedDisc

local notation "A" => (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ

/-- The doubled bundle of the half-twisted pair over the Riemann sphere. -/
local notation "D" k => FiniteRankBundleCore.doubleAlong (halfTwistCore k)
  (isRealAlong_halfTwistCore k)

/-- The double of the boundary-real section of the half-twisted pair, as a section of the
doubled bundle: its value on the constant vector `1`. -/
private def doubledSection (k : ℤ) (y : SchottkyDouble 𝕔𝔻) : (D k).core.Fiber y :=
  (doubleAlongSection (isRealAlong_halfTwistCore k) (halfTwistSection k)
    (halfTwistSection_real k)).fiberMap y fun _ ↦ 1

/-- The reading of the doubled section in the preferred chart and trivialization at `x`: the
section read in the frame at the folded point, at the point `u` of the disc where the doubled chart
lands, conjugated on the second sheet. -/
private theorem preferredChartReading_doubledSection (k : ℤ) (x : SchottkyDouble 𝕔𝔻) (z : ℂ)
    (hz : (chartAt ClosedUpperHalfPlane (DoubleAlong.fold A x)).symm
      (ClosedUpperHalfPlane.fold z) ∈ halfTwistDomain (DoubleAlong.fold A x)) :
    preferredChartReading ℂ (Fin (D k).rank → ℂ) (doubledSection k) x z =
      (if 0 ≤ z.im then
        (exp (halfTwistExponent k (DoubleAlong.fold A x) ((chartAt ClosedUpperHalfPlane
          (DoubleAlong.fold A x)).symm (ClosedUpperHalfPlane.fold z))))⁻¹ *
          halfTwistProfile k ((chartAt ClosedUpperHalfPlane
            (DoubleAlong.fold A x)).symm (ClosedUpperHalfPlane.fold z))
      else conj ((exp (halfTwistExponent k (DoubleAlong.fold A x) ((chartAt ClosedUpperHalfPlane
          (DoubleAlong.fold A x)).symm (ClosedUpperHalfPlane.fold z))))⁻¹ *
          halfTwistProfile k ((chartAt ClosedUpperHalfPlane
            (DoubleAlong.fold A x)).symm (ClosedUpperHalfPlane.fold z)))) • fun _ ↦ 1 := by
  rw [preferredChartReading_apply, trivializationAt_core, VectorBundleCore.localTriv_apply]
  simp only [(D k).indexAt_eq]
  rw [SchottkyDouble.chartAt_eq]
  split_ifs with him
  · rw [SchottkyDouble.doubleChart_symm_apply_of_im_nonneg _ him, doubledSection]
    have h := coordChange_doubleAlongSection_inl (isRealAlong_halfTwistCore k) (halfTwistSection k)
      (halfTwistSection_real k) x ((chartAt ClosedUpperHalfPlane (DoubleAlong.fold A x)).symm
        (ClosedUpperHalfPlane.fold z)) (fun _ ↦ 1)
    -- The fibres of the double are `Fin 1 → ℂ` by `rfl` (`rank_doubleAlong`, `rank_halfTwistCore`).
    exact h.trans (coordChange_fiberMap_halfTwistSection k hz _)
  · have hb : (chartAt ClosedUpperHalfPlane (DoubleAlong.fold A x)).symm
        (ClosedUpperHalfPlane.fold z) ∈
          (halfTwistCore k).core.baseSet (DoubleAlong.fold A x) := by
      rwa [VectorBundleCore.baseSet_at, halfTwistCore, LocalFrames.localTriv_baseSet_core,
        halfTwistFrames_domain]
    rw [SchottkyDouble.doubleChart_symm_apply_of_im_neg _ (not_le.1 him), doubledSection]
    have h := coordChange_doubleAlongSection_inr (isRealAlong_halfTwistCore k) (halfTwistSection k)
      (halfTwistSection_real k) x hb (fun _ ↦ 1)
    refine h.trans ((congrArg star (coordChange_fiberMap_halfTwistSection k hz _)).trans ?_)
    -- As on the first sheet, the fibres are `Fin 1 → ℂ` by `rfl`.
    have key (c : ℂ) (i : Fin 1) :
        (star (c • star fun _ : Fin 1 ↦ (1 : ℂ))) i = (conj c • fun _ : Fin 1 ↦ (1 : ℂ)) i := by
      simp
    ext i
    exact key _ i

/-! ### Factorizations of the half-twist profile -/

/-- The signed order of the zero of the half-twist profile at `0`: `m = |k| / 2` for `k ≥ 0` and
`-m` for `k < 0`. -/
private def centerOrder (k : ℤ) : ℤ :=
  if 0 ≤ k then ((k.natAbs / 2 : ℕ) : ℤ) else -((k.natAbs / 2 : ℕ) : ℤ)

/-- At a point `w = (z - c) h`, the half-twist profile is a power of `z - c` (for `k ≥ 0`) or of its
conjugate (for `k < 0`) of order `|k| / 2`, times `h ^ m (1 + w) ^ e` or its conjugate. -/
private theorem halfTwistProfile_sub_mul (k : ℤ) (c h z : ℂ) :
    halfTwistProfile k ((z - c) * h) =
      (if 0 ≤ k then h ^ (k.natAbs / 2) * (1 + (z - c) * h) ^ (k.natAbs % 2)
        else conj (h ^ (k.natAbs / 2) * (1 + (z - c) * h) ^ (k.natAbs % 2))) *
        (z - c) ^ (centerOrder k).toNat * conj (z - c) ^ (-centerOrder k).toNat := by
  rcases le_or_gt 0 k with hk | hk
  · simp only [halfTwistProfile_of_nonneg hk, centerOrder, hk, ite_true, Int.toNat_natCast,
      Int.toNat_neg_natCast, pow_zero, mul_one, mul_pow]
    ring
  · simp only [halfTwistProfile_of_neg hk, centerOrder, not_le.2 hk, ite_false, neg_neg,
      Int.toNat_natCast, map_mul, map_pow, mul_pow]
    rw [show (-((k.natAbs / 2 : ℕ) : ℤ)).toNat = 0 by omega, pow_zero, mul_one]
    ring

/-- The sign of an odd `k`, the signed order of the zero of the half-twist profile at `-1`. -/
private def seamOrder (k : ℤ) : ℤ := if 0 ≤ k then 1 else -1

/-- For odd `k`, at a point `w` with `1 + w = q z`, the half-twist profile is `z` (for `k > 0`) or
its conjugate (for `k < 0`), times `w ^ m q` or its conjugate. -/
private theorem halfTwistProfile_of_odd (k : ℤ) (hk : k.natAbs % 2 = 1) (w q z : ℂ)
    (hw : 1 + w = q * z) :
    halfTwistProfile k w =
      (if 0 ≤ k then w ^ (k.natAbs / 2) * q else conj (w ^ (k.natAbs / 2) * q)) *
        z ^ (seamOrder k).toNat * conj z ^ (-seamOrder k).toNat := by
  rcases le_or_gt 0 k with hk₀ | hk₀
  · simp only [halfTwistProfile_of_nonneg hk₀, seamOrder, hk₀, ite_true, hk, pow_one, hw]
    norm_num
    ring
  · simp only [halfTwistProfile_of_neg hk₀, seamOrder, not_le.2 hk₀, ite_false, hk, pow_one, hw]
    norm_num
    ring

/-! ### The readings at the zeros of the doubled section -/

/-- The inverse of the chart of the disc at `a`, at the fold of `z`. -/
private theorem coe_chartAt_symm_fold (a : 𝕔𝔻) (z : ℂ) :
    (((chartAt ClosedUpperHalfPlane a).symm (ClosedUpperHalfPlane.fold z) : 𝕔𝔻) : ℂ) =
      chartCenter a * (I - (ClosedUpperHalfPlane.fold z : ℂ)) /
        ((ClosedUpperHalfPlane.fold z : ℂ) + I) := by
  rw [chartAt_eq, coe_cayleyChart_symm_apply]

private theorem chartCenter_zero : chartCenter 0 = 1 := by
  simp [chartCenter_def]

private theorem chartCenter_neg_one : chartCenter (-1) = -1 := by
  simp [chartCenter_def, coe_neg]

/-- The chart of the double at the first copy of the centre of the disc sends it to `I`. -/
private theorem chartAt_inl_zero :
    chartAt ℂ (DoubleAlong.inl A (0 : 𝕔𝔻)) (DoubleAlong.inl A 0) = I := by
  rw [SchottkyDouble.chartAt_inl, SchottkyDouble.doubleChart_inl, chartAt_eq,
    coe_cayleyChart_apply, chartCenter_zero]
  simp

/-- The chart of the double at the second copy of the centre of the disc sends it to `-I`. -/
private theorem chartAt_inr_zero :
    chartAt ℂ (DoubleAlong.inr A (0 : 𝕔𝔻)) (DoubleAlong.inr A 0) = -I := by
  rw [SchottkyDouble.chartAt_inr, SchottkyDouble.doubleChart_inr _
    (mem_chart_source ClosedUpperHalfPlane 0), chartAt_eq, coe_cayleyChart_apply, chartCenter_zero]
  simp

/-- The chart of the double at the boundary point `-1` sends it to `0`. -/
private theorem chartAt_inl_neg_one :
    chartAt ℂ (DoubleAlong.inl A (-1 : 𝕔𝔻)) (DoubleAlong.inl A (-1)) = 0 := by
  rw [SchottkyDouble.chartAt_inl, SchottkyDouble.doubleChart_inl, chartAt_eq,
    coe_cayleyChart_apply, chartCenter_neg_one]
  simp [coe_neg]

/-- Near the image `I` of the first copy of the centre, the doubled section reads as a power of
`z - I` of order `|k| / 2` (for `k ≥ 0`) or of its conjugate (for `k < 0`), times a continuous
factor which does not vanish at `I`. -/
private theorem exists_preferredChartReading_inl_zero (k : ℤ) :
    ∃ g : ℂ → ℂ, ContinuousAt g I ∧ g I ≠ 0 ∧ ∀ᶠ z in 𝓝 I,
      preferredChartReading ℂ (Fin (D k).rank → ℂ) (doubledSection k)
          (DoubleAlong.inl A 0) z =
        (g z * (z - I) ^ (centerOrder k).toNat * conj (z - I) ^ (-centerOrder k).toNat) •
          fun _ ↦ 1 := by
  set h : ℂ → ℂ := fun z ↦ -1 / (z + I)
  set G : ℂ → ℂ := fun z ↦ h z ^ (k.natAbs / 2) * (1 + (z - I) * h z) ^ (k.natAbs % 2)
  have hI : (I + I : ℂ) ≠ 0 := by simp [← two_mul]
  have hh : ContinuousAt h I := continuousAt_const.div (by fun_prop) hI
  have hG : ContinuousAt G I := by fun_prop
  have hG₀ : G I ≠ 0 := by simp [G, h, hI]
  refine ⟨fun z ↦ if 0 ≤ k then G z else conj (G z), ?_, ?_, ?_⟩
  · split_ifs
    · exact hG
    · exact continuous_conj.continuousAt.comp hG
  · split_ifs <;> simpa using hG₀
  -- Near `I`, the chart lands on the first sheet, in the open disc.
  have hcont : ContinuousAt (fun z : ℂ ↦ (I - z) / (z + I)) I :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ I - z) I).div (by fun_prop) hI
  have hnorm : ∀ᶠ z in 𝓝 I, ‖(I - z) / (z + I)‖ < 1 :=
    hcont.norm.eventually (gt_mem_nhds (by simp))
  have him : ∀ᶠ z in 𝓝 I, 0 < z.im :=
    (continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
  filter_upwards [hnorm, him] with z hz him
  have hfold : (ClosedUpperHalfPlane.fold z : ℂ) = z :=
    ClosedUpperHalfPlane.coe_fold_of_im_nonneg him.le
  have hzI : z + I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hu' : (I - z) / (z + I) = (z - I) * h z := by
    simp only [h]
    field_simp
    ring
  have hu : (((chartAt ClosedUpperHalfPlane (0 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) : 𝕔𝔻) :
      ℂ) = (z - I) * h z := by
    rw [coe_chartAt_symm_fold, chartCenter_zero, hfold, one_mul, hu']
  have hdom : (chartAt ClosedUpperHalfPlane (0 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) ∈
      halfTwistDomain 0 := by
    rw [mem_halfTwistDomain_of_norm_lt_one (by simp), hu, ← hu']
    exact hz
  rw [preferredChartReading_doubledSection k _ z (by rwa [DoubleAlong.fold_inl])]
  simp only [him.le, ↓reduceIte, DoubleAlong.fold_inl]
  rw [halfTwistExponent_of_norm_lt_one k (by simp), Complex.exp_zero, inv_one, one_mul, hu,
    halfTwistProfile_sub_mul]

/-- Near the image `-I` of the second copy of the centre, the doubled section reads as a power of
`z + I` of order `|k| / 2` (for `k ≥ 0`) or of its conjugate (for `k < 0`), times a continuous
factor which does not vanish at `-I`. -/
private theorem exists_preferredChartReading_inr_zero (k : ℤ) :
    ∃ g : ℂ → ℂ, ContinuousAt g (-I) ∧ g (-I) ≠ 0 ∧ ∀ᶠ z in 𝓝 (-I),
      preferredChartReading ℂ (Fin (D k).rank → ℂ) (doubledSection k)
          (DoubleAlong.inr A 0) z =
        (g z * (z - -I) ^ (centerOrder k).toNat * conj (z - -I) ^ (-centerOrder k).toNat) •
          fun _ ↦ 1 := by
  set h : ℂ → ℂ := fun z ↦ -1 / (z - I)
  set G : ℂ → ℂ := fun z ↦ h z ^ (k.natAbs / 2) * (1 + (z - -I) * h z) ^ (k.natAbs % 2)
  have hI : (-I - I : ℂ) ≠ 0 := by simp [← two_mul, sub_eq_add_neg]
  have hh : ContinuousAt h (-I) := continuousAt_const.div (by fun_prop) hI
  have hG : ContinuousAt G (-I) := by fun_prop
  have hG₀ : G (-I) ≠ 0 := by simp [G, h, hI]
  refine ⟨fun z ↦ if 0 ≤ k then G z else conj (G z), ?_, ?_, ?_⟩
  · split_ifs
    · exact hG
    · exact continuous_conj.continuousAt.comp hG
  · split_ifs <;> simpa using hG₀
  -- Near `-I`, the chart lands on the second sheet, over the open disc.
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - -I) * h z) (-I) := by fun_prop
  have hnorm : ∀ᶠ z in 𝓝 (-I), ‖(z - -I) * h z‖ < 1 :=
    hcont.norm.eventually (gt_mem_nhds (by simp))
  have him : ∀ᶠ z in 𝓝 (-I), z.im < 0 :=
    (continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
  filter_upwards [hnorm, him] with z hz him
  have hfold : (ClosedUpperHalfPlane.fold z : ℂ) = conj z :=
    ClosedUpperHalfPlane.coe_fold_of_im_nonpos him.le
  have hu : conj (((chartAt ClosedUpperHalfPlane (0 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) :
      𝕔𝔻) : ℂ) = (z - -I) * h z := by
    rw [coe_chartAt_symm_fold, chartCenter_zero, hfold, one_mul]
    simp only [h, map_div₀, map_sub, map_add, conj_I, conj_conj]
    rw [show z + -I = z - I by ring, show -I - z = (z - -I) * -1 by ring, mul_div_assoc]
  have hdom : (chartAt ClosedUpperHalfPlane (0 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) ∈
      halfTwistDomain 0 := by
    rw [mem_halfTwistDomain_of_norm_lt_one (by simp), ← Complex.norm_conj, hu]
    exact hz
  rw [preferredChartReading_doubledSection k _ z (by rwa [DoubleAlong.fold_inr])]
  simp only [not_le.2 him, ↓reduceIte, DoubleAlong.fold_inr]
  rw [halfTwistExponent_of_norm_lt_one k (by simp), Complex.exp_zero, inv_one, one_mul,
    conj_halfTwistProfile, hu, halfTwistProfile_sub_mul]

/-! ### The reading at the boundary zero -/

/-- The point `-(I - z) / (z + I)` of the plane; on the closed upper half-plane it is the point of
the disc where the Cayley chart centred at `-1` lands. -/
private def seamPoint (z : ℂ) : ℂ := -1 * (I - z) / (z + I)

/-- The half-twisted frame at `-1`, `exp ((k / 2) (log (-1) + log (w / -1)))`, at a point `w` of the
plane. -/
private def seamFrame (k : ℤ) (w : ℂ) : ℂ := exp ((k / 2 : ℂ) * (log (-1) + log (w / -1)))

/-- The factor of the reading at `-1` on the upper half-plane: the section read in the frame at `-1`
at `seamPoint z`, divided by `z` (for `k > 0`) or by `conj z` (for `k < 0`). -/
private def seamFactor (k : ℤ) (z : ℂ) : ℂ :=
  (seamFrame k (seamPoint z))⁻¹ *
    if 0 ≤ k then seamPoint z ^ (k.natAbs / 2) * (2 / (z + I))
    else conj (seamPoint z ^ (k.natAbs / 2) * (2 / (z + I)))

private theorem seamPoint_zero : seamPoint 0 = -1 := by
  simp [seamPoint]

/-- The seam factor is continuous at `0`. -/
private theorem continuousAt_seamFactor (k : ℤ) : ContinuousAt (seamFactor k) 0 := by
  have hp : ContinuousAt seamPoint 0 :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ -1 * (I - z)) 0).div (by fun_prop) (by simp)
  have hframe : ContinuousAt (seamFrame k) (-1) := by
    have hlog : ContinuousAt (fun w : ℂ ↦ log (w / -1)) (-1) :=
      (continuousAt_clog one_mem_slitPlane).comp_of_eq (by fun_prop) (by simp)
    exact (continuousAt_const.mul (continuousAt_const.add hlog)).cexp
  have hq : ContinuousAt (fun z : ℂ ↦ 2 / (z + I)) 0 :=
    continuousAt_const.div (by fun_prop) (by simp)
  refine ((hframe.comp_of_eq hp seamPoint_zero).inv₀ (exp_ne_zero _)).mul ?_
  split_ifs
  · exact (hp.pow _).mul hq
  · exact continuous_conj.continuousAt.comp ((hp.pow _).mul hq)

/-- For odd `k` the seam factor is real at `0`: there the frame at `-1` is a square root of
`(-1) ^ k = -1`, so `± I`, and the other factor is `± 2 I`. -/
private theorem conj_seamFactor_zero (k : ℤ) (hk : k.natAbs % 2 = 1) :
    conj (seamFactor k 0) = seamFactor k 0 := by
  have hE : seamFrame k (-1) ^ 2 = -1 := by
    have h := sq_exp_halfTwistExponent k (i := -1) (z := -1) (by simp [coe_neg])
      (by simp [coe_neg])
    rw [halfTwistExponent_of_norm_eq_one k (by simp [coe_neg])] at h
    simp only [coe_neg, coe_one] at h
    rw [seamFrame, h, (Int.natAbs_odd.1 (Nat.odd_iff.2 hk)).neg_one_zpow]
  have hEconj : conj (seamFrame k (-1)) = -seamFrame k (-1) := by
    have h : (seamFrame k (-1) - I) * (seamFrame k (-1) + I) = 0 := by
      rw [show (seamFrame k (-1) - I) * (seamFrame k (-1) + I) = seamFrame k (-1) ^ 2 + 1 by
        ring_nf; rw [I_sq]; ring, hE]
      ring
    rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h, conj_I]
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, conj_I, neg_neg]
  have hX : conj ((-1 : ℂ) ^ (k.natAbs / 2) * (2 / I)) =
      -((-1 : ℂ) ^ (k.natAbs / 2) * (2 / I)) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_div₀, map_ofNat, conj_I, div_neg, mul_neg]
  rw [seamFactor, seamPoint_zero, zero_add, map_mul, map_inv₀, hEconj, inv_neg]
  split_ifs
  · rw [hX, neg_mul_neg]
  · rw [conj_conj, hX]
    ring

private theorem seamFactor_zero_ne_zero (k : ℤ) : seamFactor k 0 ≠ 0 := by
  rw [seamFactor, seamPoint_zero, zero_add]
  refine mul_ne_zero (inv_ne_zero (exp_ne_zero _)) ?_
  split_ifs <;> simp

/-- For odd `k`, the section read in the frame at `-1` at `seamPoint z` is the seam factor times
`z` (for `k > 0`) or `conj z` (for `k < 0`). -/
private theorem seamFrame_inv_mul_halfTwistProfile (k : ℤ) (hk : k.natAbs % 2 = 1) {z : ℂ}
    (hz : z + I ≠ 0) :
    (seamFrame k (seamPoint z))⁻¹ * halfTwistProfile k (seamPoint z) =
      seamFactor k z * z ^ (seamOrder k).toNat * conj z ^ (-seamOrder k).toNat := by
  have hw : 1 + seamPoint z = 2 / (z + I) * z := by
    simp only [seamPoint]
    field_simp
    ring
  rw [halfTwistProfile_of_odd k hk _ _ _ hw, seamFactor]
  ring

/-- For odd `k`, near the image `0` of the boundary point `-1`, the doubled section reads as `z`
(for `k > 0`) or its conjugate (for `k < 0`), times a continuous factor which does not vanish at
`0`. On the upper half-plane the factor is the seam factor, and on the lower half-plane it is its
reflection `conj (seamFactor k (conj z))`; these agree at `0`, where the seam factor is real. -/
private theorem exists_preferredChartReading_inl_neg_one (k : ℤ) (hk : k.natAbs % 2 = 1) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0,
      preferredChartReading ℂ (Fin (D k).rank → ℂ) (doubledSection k)
          (DoubleAlong.inl A (-1)) z =
        (g z * (z - 0) ^ (seamOrder k).toNat * conj (z - 0) ^ (-seamOrder k).toNat) •
          fun _ ↦ 1 := by
  refine ⟨schwarzReflection (seamFactor k),
    continuousAt_schwarzReflection_of_im_eq_zero (by simp) (continuousAt_seamFactor k)
      (Complex.conj_eq_iff_im.1 (conj_seamFactor_zero k hk)), by
      simpa using seamFactor_zero_ne_zero k, ?_⟩
  -- Near `0`, the chart lands in the domain of the frame at `-1`, and `z + I`, `conj z + I` do not
  -- vanish.
  have hfold : Tendsto (fun z : ℂ ↦ (ClosedUpperHalfPlane.fold z : ℂ)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_subtypeVal.comp ClosedUpperHalfPlane.continuous_fold).tendsto 0
    have h0 : (ClosedUpperHalfPlane.fold 0 : ℂ) = 0 :=
      ClosedUpperHalfPlane.coe_fold_of_im_nonneg (le_refl _)
    simpa [Function.comp_def, h0] using h
  have hdom : ∀ᶠ z in 𝓝 0, 0 < (seamPoint (ClosedUpperHalfPlane.fold z) / -1).re := by
    have hp : ContinuousAt seamPoint 0 :=
      (by fun_prop : ContinuousAt (fun z : ℂ ↦ -1 * (I - z)) 0).div (by fun_prop) (by simp)
    have h := (continuous_re.tendsto _).comp ((hp.tendsto.comp hfold).div_const (-1 : ℂ))
    rw [seamPoint_zero] at h
    exact h.eventually (lt_mem_nhds (by simp))
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), z + I ≠ 0 ∧ conj z + I ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun z : ℂ ↦ z + I) 0).eventually_ne (by simp)).and
      ((by fun_prop : ContinuousAt (fun z : ℂ ↦ conj z + I) 0).eventually_ne (by simp))
  filter_upwards [hdom, hne] with z hz ⟨hzI, hzI'⟩
  have hcoe : (((chartAt ClosedUpperHalfPlane (-1 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) :
      𝕔𝔻) : ℂ) = seamPoint (ClosedUpperHalfPlane.fold z) := by
    rw [coe_chartAt_symm_fold, chartCenter_neg_one, seamPoint]
  have hn : ‖((-1 : 𝕔𝔻) : ℂ)‖ = 1 := by simp [coe_neg]
  have hdom' : (chartAt ClosedUpperHalfPlane (-1 : 𝕔𝔻)).symm (ClosedUpperHalfPlane.fold z) ∈
      halfTwistDomain (-1) := by
    rw [mem_halfTwistDomain_of_norm_eq_one hn, hcoe, coe_neg, coe_one]
    exact hz
  rw [preferredChartReading_doubledSection k _ z (by rwa [DoubleAlong.fold_inl]),
    DoubleAlong.fold_inl, halfTwistExponent_of_norm_eq_one k hn, hcoe, coe_neg, coe_one,
    sub_zero, ← seamFrame.eq_1, schwarzReflection_def]
  congr 1
  split_ifs with him
  · rw [ClosedUpperHalfPlane.coe_fold_of_im_nonneg him,
      seamFrame_inv_mul_halfTwistProfile k hk hzI]
  · rw [ClosedUpperHalfPlane.coe_fold_of_im_nonpos (not_le.1 him).le,
      seamFrame_inv_mul_halfTwistProfile k hk hzI']
    simp only [map_mul, map_pow, conj_conj]

/-! ### The normalization -/

/-- The doubled section vanishes exactly over the zeros of the half-twist profile. -/
private theorem doubledSection_eq_zero_iff (k : ℤ) (y : SchottkyDouble 𝕔𝔻) :
    doubledSection k y = 0 ↔ halfTwistProfile k (DoubleAlong.fold A y) = 0 := by
  rw [← halfTwistSection_eq_zero_iff, ← doubleAlongSection_eq_zero_iff (isRealAlong_halfTwistCore k)
    (halfTwistSection k) (halfTwistSection_real k)]
  -- A linear map of `Fin 1 → ℂ` vanishing on the constant vector `1` vanishes; the fibres are
  -- `Fin 1 → ℂ` by `rfl` (`rank_doubleAlong`, `rank_halfTwistCore`).
  have key (T : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) (h : T (fun _ ↦ 1) = 0) : T = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v 0 • fun _ ↦ (1 : ℂ) := funext fun j ↦ by simp [Subsingleton.elim j 0]
    rw [hv, map_smul, h, smul_zero, zero_apply]
  exact ⟨key _, fun h ↦ by rw [doubledSection, h]; rfl⟩

private theorem neg_one_mem_compl_borderedInterior : (-1 : 𝕔𝔻) ∈ A :=
  notMem_borderedInterior_iff.2 (by simp [coe_neg])

private theorem zero_notMem_compl_borderedInterior : (0 : 𝕔𝔻) ∉ A := by
  simp [mem_compl_iff, mem_borderedInterior_iff]

/-- The zeros of the doubled section: the two copies of `0` when `|k| ≥ 2`, and the boundary point
`-1` when `k` is odd. -/
private theorem eq_of_doubledSection_eq_zero (k : ℤ) {y : SchottkyDouble 𝕔𝔻}
    (hy : doubledSection k y = 0) :
    (y = DoubleAlong.inl A 0 ∨ y = DoubleAlong.inr A 0) ∧ 2 ≤ k.natAbs ∨
      y = DoubleAlong.inl A (-1) ∧ k.natAbs % 2 = 1 := by
  rw [doubledSection_eq_zero_iff, halfTwistProfile_eq_zero_iff] at hy
  rcases hy with ⟨h0, hk⟩ | ⟨h1, hk⟩
  · refine .inl ⟨?_, hk⟩
    have h0' : DoubleAlong.fold A y = 0 := coe_eq_zero.1 h0
    induction y using DoubleAlong.induction_on with
    | hl x => exact .inl (by rw [← h0', DoubleAlong.fold_inl])
    | hr x => exact .inr (by rw [← h0', DoubleAlong.fold_inr])
  · refine .inr ⟨?_, hk⟩
    have h1' : DoubleAlong.fold A y = -1 := coe_injective (by rw [h1, coe_neg, coe_one])
    induction y using DoubleAlong.induction_on with
    | hl x => rw [← h1', DoubleAlong.fold_inl]
    | hr x =>
      rw [DoubleAlong.fold_inr] at h1'
      subst h1'
      exact (DoubleAlong.inl_coe_eq_inr _ ⟨-1, neg_one_mem_compl_borderedInterior⟩).symm

open Classical in
/-- The signed order of the doubled section at a point: `centerOrder k` away from `-1`,
`seamOrder k` at `-1` for odd `k`, and `0` at `-1` for even `k`. -/
private def signedOrder (k : ℤ) (y : SchottkyDouble 𝕔𝔻) : ℤ :=
  if DoubleAlong.fold A y = -1 then seamOrder k * (k.natAbs % 2 : ℕ) else centerOrder k

private theorem zero_ne_neg_one : (0 : 𝕔𝔻) ≠ -1 := fun h ↦ by
  simpa [coe_neg] using congrArg ((↑) : 𝕔𝔻 → ℂ) h

private theorem signedOrder_inl_zero (k : ℤ) :
    signedOrder k (DoubleAlong.inl A 0) = centerOrder k := by
  simp [signedOrder, DoubleAlong.fold_inl, zero_ne_neg_one]

private theorem signedOrder_inr_zero (k : ℤ) :
    signedOrder k (DoubleAlong.inr A 0) = centerOrder k := by
  simp [signedOrder, DoubleAlong.fold_inr, zero_ne_neg_one]

private theorem signedOrder_inl_neg_one (k : ℤ) :
    signedOrder k (DoubleAlong.inl A (-1)) = seamOrder k * (k.natAbs % 2 : ℕ) := by
  simp [signedOrder, DoubleAlong.fold_inl]

/-- At each of its zeros, the doubled section reads as a power of order `signedOrder k y` of the
centred coordinate (or of its conjugate, for negative order), times a continuous nonvanishing
factor. -/
private theorem exists_preferredChartReading_of_doubledSection_eq_zero (k : ℤ)
    {y : SchottkyDouble 𝕔𝔻} (hy : doubledSection k y = 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g (chartAt ℂ y y) ∧ g (chartAt ℂ y y) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ y y),
        preferredChartReading ℂ (Fin (D k).rank → ℂ) (doubledSection k) y z =
          (g z * (z - chartAt ℂ y y) ^ (signedOrder k y).toNat *
            conj (z - chartAt ℂ y y) ^ (-signedOrder k y).toNat) • fun _ ↦ 1 := by
  rcases eq_of_doubledSection_eq_zero k hy with ⟨rfl | rfl, -⟩ | ⟨rfl, hk⟩
  · rw [chartAt_inl_zero, signedOrder_inl_zero]
    exact exists_preferredChartReading_inl_zero k
  · rw [chartAt_inr_zero, signedOrder_inr_zero]
    exact exists_preferredChartReading_inr_zero k
  · rw [chartAt_inl_neg_one, signedOrder_inl_neg_one, hk, Nat.cast_one, mul_one]
    exact exists_preferredChartReading_inl_neg_one k hk

/-- The signed orders of the zeros of the doubled section add up to `k`: `±m` at each copy of
`0` and `±e` at `-1`, where `|k| = 2m + e`. -/
private theorem sum_signedOrder (k : ℤ) (hZ : {y | doubledSection k y = 0}.Finite) :
    ∑ y ∈ hZ.toFinset, signedOrder k y = k := by
  classical
  -- The zeros lie in `{0, 0', -1}`, and the signed order vanishes at those that are not zeros.
  have hsub : hZ.toFinset ⊆ {DoubleAlong.inl A 0, DoubleAlong.inr A 0, DoubleAlong.inl A (-1)} :=
    fun y hy ↦ by
      rcases eq_of_doubledSection_eq_zero k (hZ.mem_toFinset.1 hy) with
        ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hvan : ∀ y ∈ ({DoubleAlong.inl A 0, DoubleAlong.inr A 0, DoubleAlong.inl A (-1)} :
      Finset (SchottkyDouble 𝕔𝔻)), y ∉ hZ.toFinset → signedOrder k y = 0 := by
    intro y hy hyZ
    rw [hZ.mem_toFinset, mem_ofPred_eq, doubledSection_eq_zero_iff,
      halfTwistProfile_eq_zero_iff] at hyZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · have : k.natAbs / 2 = 0 := by
        by_contra h
        exact hyZ (.inl ⟨by simp, by omega⟩)
      simp [signedOrder_inl_zero, centerOrder, this]
    · have : k.natAbs / 2 = 0 := by
        by_contra h
        exact hyZ (.inl ⟨by simp, by omega⟩)
      simp [signedOrder_inr_zero, centerOrder, this]
    · have : k.natAbs % 2 = 0 := by
        by_contra h
        exact hyZ (.inr ⟨by simp [coe_neg], by omega⟩)
      simp [signedOrder_inl_neg_one, this]
  rw [Finset.sum_subset hsub hvan]
  have h01 : DoubleAlong.inl A (0 : 𝕔𝔻) ≠ DoubleAlong.inr A 0 := fun h ↦
    zero_notMem_compl_borderedInterior ((DoubleAlong.inl_eq_inr_iff _).1 h).2
  have h02 : DoubleAlong.inl A (0 : 𝕔𝔻) ≠ DoubleAlong.inl A (-1) := fun h ↦
    zero_ne_neg_one ((DoubleAlong.inl_eq_inl_iff _).1 h)
  have h12 : DoubleAlong.inr A (0 : 𝕔𝔻) ≠ DoubleAlong.inl A (-1) := fun h ↦
    zero_ne_neg_one ((DoubleAlong.inr_eq_inl_iff _).1 h).1
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, signedOrder_inl_zero, signedOrder_inr_zero, signedOrder_inl_neg_one]
  have := Nat.div_add_mod k.natAbs 2
  simp only [centerOrder, seamOrder]
  split_ifs with h
  · have := Int.natAbs_of_nonneg h
    omega
  · have := Int.ofNat_natAbs_of_nonpos (not_le.1 h).le
    omega

/-- **Normalization of the boundary Maslov index** (McDuff–Salamon, Theorem C.3.5):
`μ(ℂ, e^{ikθ/2} ℝ) = k` on the closed unit disc, for every integer `k`. -/
theorem maslovIndex_halfTwistCore (k : ℤ) :
    (halfTwistCore k).maslovIndex (isRealAlong_halfTwistCore k) = k := by
  have hZ : {y | doubledSection k y = 0}.Finite := by
    simpa only [doubledSection_eq_zero_iff, ← halfTwistSection_eq_zero_iff,
      ← doubleAlongSection_eq_zero_iff (isRealAlong_halfTwistCore k) (halfTwistSection k)
        (halfTwistSection_real k)] using finite_setOf_doubleAlongSection_halfTwistSection_eq_zero k
  rw [maslovIndex_def, SchottkyDouble.doubledBundleCore_eq,
    FiniteRankBundleCore.firstChernClass_def,
    evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_smul (by simp)
      (continuous_mk_fiberMap_of_trivial _ _) hZ (signedOrder k) (w := fun _ _ ↦ 1)
      (fun _ _ h ↦ one_ne_zero (congrFun h ⟨0, by simp⟩))
      fun _ hy ↦ exists_preferredChartReading_of_doubledSection_eq_zero k hy]
  exact sum_signedOrder k hZ

end Complex.UnitClosedDisc
