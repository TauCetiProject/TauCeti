/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.OuterProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.Instances.ENNReal

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Level-2 Hölder rough paths

A level-2 rough path over `ℝ^d` is a path `X : ℝ → Vec d` together with a second level
`XX : ℝ → ℝ → Ten2 d` with values in the `d × d` tensors, which plays the role of the iterated
integral `∫_s^t (X_r - X_s) ⊗ dX_r`. It is an `α`-Hölder rough path on `[0, T]` when Chen's
relation `XX s t = XX s u + XX u t + (X_u - X_s) ⊗ (X_t - X_u)` holds and the increments obey
`‖X_t - X_s‖ ≲ |t - s| ^ α` and `‖XX s t‖ ≲ |t - s| ^ (2α)`. It is weakly geometric when the
symmetric part of `XX s t` is `½ (X_t - X_s) ⊗ (X_t - X_s)`, as for the iterated integrals of a
smooth path (the product rule), and geometric when it is a limit of the iterated integrals of
`C¹` paths in the inhomogeneous rough path distance. These are the drivers of the controlled
rough integral and of rough differential equations for `α ∈ (1/3, 1/2]`.

The second level lives in `Ten2 d`, the Euclidean space over `Fin d × Fin d`, so its norm is the
Hilbert–Schmidt norm, and `outer x y = x ⊗ y` has coordinates `x i * y j` and norm `‖x‖ ‖y‖`.

## Main declarations

* `TauCeti.Vec`, `TauCeti.Ten2`: the Euclidean spaces `ℝ^d` and `ℝ^(d × d)`.
* `TauCeti.outer`: the tensor product `x ⊗ y`, as a continuous bilinear map, with
  `TauCeti.norm_outer`: `‖x ⊗ y‖ = ‖x‖ ‖y‖`.
* `TauCeti.transpose2`: the transpose of a second-level tensor, a linear isometric involution,
  with `TauCeti.transpose2_outer`: `(x ⊗ y)ᵀ = y ⊗ x`.
* `TauCeti.IsHolderRoughPath`, `TauCeti.IsGeometric`: Hölder and geometric rough paths on
  `[0, T]`. `TauCeti.IsWeaklyGeometric` expresses the symmetric-part identity; a weakly
  geometric Hölder rough path satisfies it together with `TauCeti.IsHolderRoughPath`.
* `TauCeti.roughPathDist`: the inhomogeneous `α`-Hölder rough path distance, in `ℝ≥0∞`, with
  `TauCeti.enorm_increment_sub_le_roughPathDist_mul` and
  `TauCeti.enorm_secondLevel_sub_le_roughPathDist_mul`: for `0 ≤ s < t ≤ T`, the increment
  differences are bounded by the distance times `(t - s) ^ α` and `(t - s) ^ (2 * α)`, respectively.
* `TauCeti.canonicalLift`: the iterated integral `∫_s^t (X_r - X_s) ⊗ X'_r dr` of a `C¹` path,
  with `TauCeti.canonicalLift_chen` and `TauCeti.canonicalLift_add_transpose2`: Chen's relation
  and weak geometricity at all times.
* `TauCeti.isHolderRoughPath_canonicalLift`: the canonical lift of a `C¹` path is a weakly
  geometric `α`-Hölder rough path on every `[0, T]` for every `α ≤ 1`, and
  `TauCeti.isGeometric_canonicalLift`: it is geometric.
* `TauCeti.isWeaklyGeometric_of_chen_of_lt`: by Chen's relation, weak geometricity
  only needs to be checked on ordered times; `TauCeti.IsGeometric.isWeaklyGeometric`: geometric
  rough paths are weakly geometric.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 2.1,
  (2.1)–(2.2) and (2.6), Definition 2.4 and Section 2.2.
-/

public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ENNReal Interval

namespace TauCeti

variable {d : ℕ}

/-! ### Hölder, weakly geometric and geometric rough paths -/

/-- `(X, XX)` is an `α`-Hölder rough path on `[0, T]`: Chen's relation holds for all triples of
times in `[0, T]`, and `‖X t - X s‖ ≤ C |t - s| ^ α`, `‖XX s t‖ ≤ C |t - s| ^ (2α)` there. -/
structure IsHolderRoughPath (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop where
  /-- Chen's relation. -/
  chen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)
  /-- The path is `α`-Hölder. -/
  holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α
  /-- The second level is `2α`-Hölder. -/
  holder₂ : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ C * |t - s| ^ (2 * α)

/-- `(X, XX)` is weakly geometric on `[0, T]`: the symmetric part of `XX s t` is
`½ (X t - X s) ⊗ (X t - X s)`. -/
def IsWeaklyGeometric (T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s)

/-- The symmetric-part identity characterizing weak geometricity. -/
theorem isWeaklyGeometric_iff {T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} :
    IsWeaklyGeometric T X XX ↔ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s) :=
  (Iff.rfl)

variable {T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}

/-- The second level of a rough path vanishes on the diagonal. -/
theorem secondLevel_self_of_chen (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u))
    {s : ℝ} (hs : s ∈ Icc 0 T) : XX s s = 0 := by
  have h := hchen s hs s hs s hs
  simpa using h

/-- Chen's relation at the times `s, t, s` determines the second level on reversed times. -/
theorem secondLevel_add_swap_of_chen (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : XX s t + XX t s = outer (X t - X s) (X t - X s) := by
  have h := hchen s hs t ht s hs
  have hneg : X s - X t = -(X t - X s) := (neg_sub _ _).symm
  simp only [secondLevel_self_of_chen hchen hs, hneg, map_neg] at h
  apply sub_eq_zero.mp
  calc _ = XX s t + XX t s + -outer (X t - X s) (X t - X s) := by abel
    _ = 0 := h.symm

/-- Weak geometricity of a rough path only needs to be checked at ordered times: Chen's relation
gives it on the diagonal and at reversed times. -/
theorem isWeaklyGeometric_of_chen_of_lt (hchen : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u))
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
      XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s)) :
    IsWeaklyGeometric T X XX := by
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact h s hs t ht hst
  · simp [secondLevel_self_of_chen hchen hs]
  · have hrev := h t ht s hs hts
    have hswap := secondLevel_add_swap_of_chen hchen ht hs
    have hP : outer (X s - X t) (X s - X t) = outer (X t - X s) (X t - X s) := by
      have hneg : X s - X t = -(X t - X s) := (neg_sub _ _).symm
      simp only [hneg, map_neg, neg_apply, neg_neg]
    rw [hP] at hrev hswap
    rw [eq_sub_of_add_eq' hswap, map_sub transpose2, transpose2_outer]
    calc _ = outer (X t - X s) (X t - X s) + outer (X t - X s) (X t - X s) -
          (XX t s + transpose2 (XX t s)) := by abel
      _ = _ := by rw [hrev, add_sub_cancel_right]

/-- The inhomogeneous `α`-Hölder rough path distance on `[0, T]`, in `ℝ≥0∞`:
`sup ‖ΔX - ΔY‖ / (t - s) ^ α + sup ‖XX - YY‖ / (t - s) ^ (2α)`, the suprema taken over
`0 ≤ s < t ≤ T`. -/
def roughPathDist (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) : ℝ≥0∞ :=
  (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
    ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α))

section roughPathDist

variable {α T : ℝ} {X Y : ℝ → Vec d} {XX YY : ℝ → ℝ → Ten2 d}

/-- The two normalized increment suprema defining the rough path distance. -/
theorem roughPathDist_def : roughPathDist α T X XX Y YY =
    (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
    ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) :=
  (rfl)

/-- Uniform bounds for the two normalized increment differences bound the rough path distance. -/
theorem roughPathDist_le_add {A B : ℝ≥0∞}
    (hA : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤ A)
    (hB : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
      ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) ≤ B) :
    roughPathDist α T X XX Y YY ≤ A + B := by
  rw [roughPathDist_def]
  exact add_le_add (iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun h ↦ hA s t h.1 h.2.1 h.2.2)
    (iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun h ↦ hB s t h.1 h.2.1 h.2.2)

@[simp]
theorem roughPathDist_self (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX X XX = 0 := by
  simp [roughPathDist]

theorem roughPathDist_comm (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Y YY = roughPathDist α T Y YY X XX := by
  simp only [roughPathDist, eNorm_sub_rev]

/-- The rough path distance satisfies the triangle inequality. -/
theorem roughPathDist_triangle (α T : ℝ) (X Y Z : ℝ → Vec d)
    (XX YY ZZ : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Z ZZ ≤ roughPathDist α T X XX Y YY + roughPathDist α T Y YY Z ZZ := by
  rw [roughPathDist_def, roughPathDist_def, roughPathDist_def, add_add_add_comm]
  apply add_le_add
  · refine iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun h ↦ ?_
    have htri := edist_triangle (X t - X s) (Y t - Y s) (Z t - Z s)
    simp only [eDist_eq_eNorm_sub] at htri
    refine (ENNReal.div_le_div_right htri _).trans ?_
    rw [ENNReal.add_div]
    exact add_le_add (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))
      (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))
  · refine iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun h ↦ ?_
    have htri := edist_triangle (XX s t) (YY s t) (ZZ s t)
    simp only [eDist_eq_eNorm_sub] at htri
    refine (ENNReal.div_le_div_right htri _).trans ?_
    rw [ENNReal.add_div]
    exact add_le_add (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))
      (le_iSup₂_of_le s t (le_iSup_of_le h le_rfl))

/-- The rough path distance between two Hölder rough paths with the same exponent is finite. -/
theorem roughPathDist_lt_top (hX : IsHolderRoughPath α T X XX) (hY : IsHolderRoughPath α T Y YY) :
    roughPathDist α T X XX Y YY < ⊤ := by
  obtain ⟨A, hA⟩ := hX.holder
  obtain ⟨B, hB⟩ := hY.holder
  obtain ⟨C, hC⟩ := hX.holder₂
  obtain ⟨D, hD⟩ := hY.holder₂
  refine lt_of_le_of_lt (roughPathDist_le_add
    (A := ENNReal.ofReal A + ENNReal.ofReal B)
    (B := ENNReal.ofReal C + ENNReal.ofReal D) ?_ ?_) (by simp)
  · intro s t hs hst ht
    have hc : ENNReal.ofReal ((t - s) ^ α) ≠ 0 := by
      simpa using Real.rpow_pos_of_pos (sub_pos.2 hst) α
    apply (ENNReal.div_le_iff hc ENNReal.ofReal_ne_top).2
    calc _ ≤ ‖X t - X s‖ₑ + ‖Y t - Y s‖ₑ := eNorm_sub_le
      _ ≤ _ := by
        rw [add_mul]
        apply add_le_add
        · simpa only [← ofReal_norm,
            ← ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.2 hst.le) _),
            abs_of_pos (sub_pos.2 hst)] using
            ENNReal.ofReal_le_ofReal (hA s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)
        · simpa only [← ofReal_norm,
            ← ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.2 hst.le) _),
            abs_of_pos (sub_pos.2 hst)] using
            ENNReal.ofReal_le_ofReal (hB s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)
  · intro s t hs hst ht
    have hc : ENNReal.ofReal ((t - s) ^ (2 * α)) ≠ 0 := by
      simpa using Real.rpow_pos_of_pos (sub_pos.2 hst) (2 * α)
    apply (ENNReal.div_le_iff hc ENNReal.ofReal_ne_top).2
    calc _ ≤ ‖XX s t‖ₑ + ‖YY s t‖ₑ := eNorm_sub_le
      _ ≤ _ := by
        rw [add_mul]
        apply add_le_add
        · simpa only [← ofReal_norm,
            ← ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.2 hst.le) _),
            abs_of_pos (sub_pos.2 hst)] using
            ENNReal.ofReal_le_ofReal (hC s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)
        · simpa only [← ofReal_norm,
            ← ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.2 hst.le) _),
            abs_of_pos (sub_pos.2 hst)] using
            ENNReal.ofReal_le_ofReal (hD s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)

/-- On `0 ≤ s < t ≤ T`, the first-level increment difference is bounded by the rough path
distance times `(t - s) ^ α`. -/
theorem enorm_increment_sub_le_roughPathDist_mul {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖(X t - X s) - (Y t - Y s)‖ₑ ≤
      roughPathDist α T X XX Y YY * ENNReal.ofReal ((t - s) ^ α) := by
  refine (le_iSup_div_rpow_mul (γ := α) (fun s t ↦ ‖(X t - X s) - (Y t - Y s)‖ₑ) hs hst ht).trans ?_
  rw [roughPathDist_def]
  gcongr
  exact le_self_add

/-- On `0 ≤ s < t ≤ T`, the second-level difference is bounded by the rough path distance
times `(t - s) ^ (2 * α)`. -/
theorem enorm_secondLevel_sub_le_roughPathDist_mul {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖XX s t - YY s t‖ₑ ≤ roughPathDist α T X XX Y YY * ENNReal.ofReal ((t - s) ^ (2 * α)) := by
  refine (le_iSup_div_rpow_mul (γ := 2 * α) (fun s t ↦ ‖XX s t - YY s t‖ₑ) hs hst ht).trans ?_
  rw [roughPathDist_def]
  gcongr
  exact le_add_self

end roughPathDist

/-- The canonical lift `∫_s^t (X r - X s) ⊗ X' r dr` of a path `X`, the second level of the
rough path it defines when `X` is `C¹`. -/
def canonicalLift (X : ℝ → Vec d) (s t : ℝ) : Ten2 d :=
  ∫ r in s..t, outer (X r - X s) (deriv X r)

theorem canonicalLift_def (X : ℝ → Vec d) (s t : ℝ) :
    canonicalLift X s t = ∫ r in s..t, outer (X r - X s) (deriv X r) :=
  (rfl)

/-- A geometric `α`-Hölder rough path on `[0, T]`: an `α`-Hölder rough path that is a limit of
canonical lifts of `C¹` paths in the `α`-Hölder rough path distance. -/
def IsGeometric (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) : Prop :=
  IsHolderRoughPath α T X XX ∧ ∃ Xn : ℕ → ℝ → Vec d, (∀ n, ContDiff ℝ 1 (Xn n)) ∧
    Tendsto (fun n ↦ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX) atTop (𝓝 0)

/-- Geometricity is Hölder regularity together with approximation by canonical smooth lifts. -/
theorem isGeometric_iff {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} :
    IsGeometric α T X XX ↔ IsHolderRoughPath α T X XX ∧
      ∃ Xn : ℕ → ℝ → Vec d, (∀ n, ContDiff ℝ 1 (Xn n)) ∧
        Tendsto (fun n ↦ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX) atTop (𝓝 0) :=
  (Iff.rfl)

/-- A geometric rough path is Hölder. -/
theorem IsGeometric.isHolderRoughPath {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : IsGeometric α T X XX) : IsHolderRoughPath α T X XX :=
  (isGeometric_iff.mp h).1

/-! ### The canonical lift of a `C¹` path -/

section canonicalLift

variable {X : ℝ → Vec d}

private theorem intervalIntegrable_outer (hX : ContDiff ℝ 1 X) (a b c : ℝ) :
    IntervalIntegrable (fun r ↦ outer (X r - X a) (deriv X r)) volume b c :=
  ((outer (ι := Fin d) (κ := Fin d)).continuous₂.comp ((hX.continuous.sub continuous_const).prodMk
    (hX.continuous_deriv le_rfl))).intervalIntegrable b c

/-- Chen's relation for the canonical lift of a `C¹` path, at all times. -/
theorem canonicalLift_chen (hX : ContDiff ℝ 1 X) (s u t : ℝ) :
    canonicalLift X s t =
      canonicalLift X s u + canonicalLift X u t + outer (X u - X s) (X t - X u) := by
  have hsplit : ∀ r, outer (X r - X s) (deriv X r) =
      outer (X r - X u) (deriv X r) + outer (X u - X s) (deriv X r) := fun r ↦ by
    rw [← add_apply, ← map_add, sub_add_sub_cancel]
  have hut : ∫ r in u..t, outer (X r - X s) (deriv X r) =
      canonicalLift X u t + outer (X u - X s) (X t - X u) := by
    have hc := hX.continuous_deriv le_rfl
    have hc' : Continuous fun r ↦ outer (X u - X s) (deriv X r) := by fun_prop
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (intervalIntegrable_outer hX u u t)
        (hc'.intervalIntegrable u t),
      ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable u t),
      intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ hX.differentiable one_ne_zero r)
        (hc.intervalIntegrable u t), canonicalLift_def]
  rw [add_assoc, ← hut, canonicalLift_def, canonicalLift_def,
    intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_outer hX s s u)
      (intervalIntegrable_outer hX s u t)]

@[simp]
theorem canonicalLift_self (X : ℝ → Vec d) (s : ℝ) : canonicalLift X s s = 0 := by
  simp [canonicalLift_def]

/-- Weak geometricity of the canonical lift of a `C¹` path, at all times: by the product rule,
`∫_s^t (X r - X s) ⊗ X' r + X' r ⊗ (X r - X s) dr = (X t - X s) ⊗ (X t - X s)`. -/
theorem canonicalLift_add_transpose2 (hX : ContDiff ℝ 1 X) (s t : ℝ) :
    canonicalLift X s t + transpose2 (canonicalLift X s t) = outer (X t - X s) (X t - X s) := by
  have hderiv : ∀ r, HasDerivAt (fun r ↦ outer (X r - X s) (X r - X s))
      (outer (X r - X s) (deriv X r) + transpose2 (outer (X r - X s) (deriv X r))) r := by
    intro r
    have h := (hX.differentiable one_ne_zero r).hasDerivAt.sub_const (X s)
    rw [transpose2_outer]
    exact outer.hasDerivAt_of_bilinear (fun _ ↦ h) (fun _ ↦ h)
  have hT : Continuous fun r ↦ transpose2 (outer (X r - X s) (deriv X r)) := by
    have := hX.continuous_deriv le_rfl
    fun_prop
  have hcomm : transpose2 (∫ r in s..t, outer (X r - X s) (deriv X r)) =
      ∫ r in s..t, transpose2 (outer (X r - X s) (deriv X r)) :=
    ((transpose2 (ι := Fin d) (κ := Fin d)).toLinearIsometry.intervalIntegral_comp_comm _).symm
  rw [canonicalLift_def, hcomm,
    ← intervalIntegral.integral_add (intervalIntegrable_outer hX s s t) (hT.intervalIntegrable s t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((intervalIntegrable_outer hX s s t).add (hT.intervalIntegrable s t))]
  simp

/-- The canonical lift of a `C¹` path is a weakly geometric `α`-Hölder rough path on `[0, T]`, for
every `α ≤ 1`. -/
theorem isHolderRoughPath_canonicalLift {α T : ℝ} (hα : α ≤ 1) (hX : ContDiff ℝ 1 X) :
    IsHolderRoughPath α T X (canonicalLift X) ∧ IsWeaklyGeometric T X (canonicalLift X) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hX.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) T)
  -- the mean value inequality on `[0, T]`
  have hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ M * |t - s| := fun s hs t ht ↦
    Convex.norm_image_sub_le_of_norm_deriv_le (fun r _ ↦ hX.differentiable one_ne_zero r) hM
      (convex_Icc 0 T) hs ht
  refine ⟨⟨fun s _ u _ t _ ↦ canonicalLift_chen hX s u t, ⟨M * T ^ (1 - α), ?_⟩,
    ⟨M * M * T ^ (2 - 2 * α), ?_⟩⟩, fun s _ t _ ↦ canonicalLift_add_transpose2 hX s t⟩
  · intro s hs t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    calc ‖X t - X s‖ ≤ M * |t - s| ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hlip s hs t ht
      _ ≤ M * (T ^ (1 - α) * |t - s| ^ α) := by
        gcongr
        exact Real.rpow_le_rpow_sub_mul_rpow_of_le (abs_nonneg _)
          (by simpa only [Real.dist_eq, sub_zero] using Real.dist_le_of_mem_Icc ht hs)
          one_ne_zero hα
      _ = _ := by ring
  · intro s hs t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
    -- the integrand `(X r - X s) ⊗ X' r` is at most `M |t - s| * M` on `[s, t]`
    have hbound : ∀ r ∈ Ι s t, ‖outer (X r - X s) (deriv X r)‖ ≤ M * |t - s| * M := by
      intro r hr
      have hr' : r ∈ uIcc s t := uIoc_subset_uIcc hr
      rw [norm_outer]
      gcongr
      · exact (hlip s hs r (hsub hr')).trans
          (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr') hM0)
      · exact hM r (hsub hr')
    calc ‖canonicalLift X s t‖ ≤ M * |t - s| * M * |t - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = M * M * |t - s| ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ ≤ M * M * (T ^ (2 - 2 * α) * |t - s| ^ (2 * α)) := by
        gcongr
        exact Real.rpow_le_rpow_sub_mul_rpow_of_le (abs_nonneg _)
          (by simpa only [Real.dist_eq, sub_zero] using Real.dist_le_of_mem_Icc ht hs)
          (by norm_num) (by linarith)
      _ = _ := by ring

/-- The canonical lift of a `C¹` path is a geometric `α`-Hölder rough path on `[0, T]`, for every
`α ≤ 1`: it is the limit of the constant sequence of its own canonical lifts. -/
theorem isGeometric_canonicalLift {α T : ℝ} (hα : α ≤ 1) (hX : ContDiff ℝ 1 X) :
    IsGeometric α T X (canonicalLift X) :=
  ⟨(isHolderRoughPath_canonicalLift hα hX).1, fun _ ↦ X, fun _ ↦ hX, by simp⟩

end canonicalLift

/-- Geometric rough paths are weakly geometric: weak geometricity of the canonical lifts passes
to the limit, since convergence in the rough path distance gives pointwise convergence of the
increments and of the second levels. -/
theorem IsGeometric.isWeaklyGeometric {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
    (h : IsGeometric α T X XX) : IsWeaklyGeometric T X XX := by
  obtain ⟨hX, Xn, hXn, hlim⟩ := isGeometric_iff.mp h
  refine isWeaklyGeometric_of_chen_of_lt hX.chen fun s hs t ht hst ↦ ?_
  have hinc : Tendsto (fun n ↦ Xn n t - Xn n s) atTop (𝓝 (X t - X s)) :=
    hlim.of_edist_le_mul ENNReal.ofReal_ne_top fun n ↦ by
      simpa only [eDist_eq_eNorm_sub] using
        (enorm_increment_sub_le_roughPathDist_mul (XX := canonicalLift (Xn n)) hs.1 hst ht.2)
  have hlev : Tendsto (fun n ↦ canonicalLift (Xn n) s t) atTop (𝓝 (XX s t)) :=
    hlim.of_edist_le_mul ENNReal.ofReal_ne_top fun n ↦ by
      simpa only [eDist_eq_eNorm_sub] using
        (enorm_secondLevel_sub_le_roughPathDist_mul (X := Xn n) (Y := X) hs.1 hst ht.2)
  have hout : Tendsto (fun n ↦ outer (Xn n t - Xn n s) (Xn n t - Xn n s)) atTop
      (𝓝 (outer (X t - X s) (X t - X s))) :=
    ((outer (ι := Fin d) (κ := Fin d)).continuous₂.tendsto _).comp (hinc.prodMk_nhds hinc)
  refine tendsto_nhds_unique ?_ hout
  simp_rw [← canonicalLift_add_transpose2 (hXn _)]
  exact hlev.add ((transpose2.continuous.tendsto _).comp hlev)

end TauCeti
