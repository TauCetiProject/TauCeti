/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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
* `TauCeti.IsHolderRoughPath`, `TauCeti.IsWeaklyGeometric`, `TauCeti.IsGeometric`: Hölder,
  weakly geometric and geometric rough paths on `[0, T]`.
* `TauCeti.roughPathDist`: the inhomogeneous `α`-Hölder rough path distance, in `ℝ≥0∞`, with
  `TauCeti.enorm_sub_le_roughPathDist` and `TauCeti.enorm_sub_le_roughPathDist₂`: it bounds the
  distance of the increments and of the second levels.
* `TauCeti.canonicalLift`: the iterated integral `∫_s^t (X_r - X_s) ⊗ X'_r dr` of a `C¹` path,
  with `TauCeti.canonicalLift_chen` and `TauCeti.canonicalLift_add_transpose2`: Chen's relation
  and weak geometricity at all times.
* `TauCeti.isHolderRoughPath_canonicalLift`: the canonical lift of a `C¹` path is a weakly
  geometric `α`-Hölder rough path on every `[0, T]` for every `α ≤ 1`, and
  `TauCeti.isGeometric_canonicalLift`: it is geometric.
* `TauCeti.IsHolderRoughPath.isWeaklyGeometric_of_lt`: by Chen's relation, weak geometricity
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

/-! ### Second-level tensors -/

/-- The Euclidean space `ℝ^d` in which rough paths take their values. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Second-level tensors over `ℝ^d`: the Euclidean space of `d × d` arrays, whose norm is the
Hilbert–Schmidt norm. -/
abbrev Ten2 (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-- The linear map underlying `TauCeti.outer`. -/
private def outerₗ : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Ten2 d :=
  LinearMap.mk₂ ℝ (fun x y ↦ WithLp.toLp 2 fun ij ↦ x ij.1 * y ij.2)
    (fun x x' y ↦ by ext ij; simp [add_mul])
    (fun c x y ↦ by ext ij; simp [mul_assoc])
    (fun x y y' ↦ by ext ij; simp [mul_add])
    (fun c x y ↦ by ext ij; simp [mul_left_comm])

private theorem norm_outerₗ (x y : Vec d) : ‖outerₗ x y‖ = ‖x‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [outerₗ, mul_pow]

/-- The tensor product `x ⊗ y` of two vectors of `ℝ^d`, with coordinates `x i * y j`, as a
continuous bilinear map. -/
def outer : Vec d →L[ℝ] Vec d →L[ℝ] Ten2 d :=
  LinearMap.mkContinuous₂ outerₗ 1 fun x y ↦ by rw [norm_outerₗ, one_mul]

@[simp]
theorem outer_apply (x y : Vec d) (ij : Fin d × Fin d) : outer x y ij = x ij.1 * y ij.2 :=
  (rfl)

@[simp]
theorem norm_outer (x y : Vec d) : ‖outer x y‖ = ‖x‖ * ‖y‖ :=
  norm_outerₗ x y

/-- The transpose of a second-level tensor, `(A i j) ↦ (A j i)`, as a linear isometric
equivalence. -/
def transpose2 : Ten2 d ≃ₗᵢ[ℝ] Ten2 d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (Fin d) (Fin d))

@[simp]
theorem transpose2_apply (A : Ten2 d) (ij : Fin d × Fin d) : transpose2 A ij = A ij.swap :=
  (rfl)

@[simp]
theorem transpose2_transpose2 (A : Ten2 d) : transpose2 (transpose2 A) = A := by
  ext ij
  simp

@[simp]
theorem transpose2_symm : (transpose2 : Ten2 d ≃ₗᵢ[ℝ] Ten2 d).symm = transpose2 := by
  ext A : 1
  rw [LinearIsometryEquiv.symm_apply_eq, transpose2_transpose2]

@[simp]
theorem transpose2_outer (x y : Vec d) : transpose2 (outer x y) = outer y x := by
  ext ij
  simp [mul_comm]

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

namespace IsHolderRoughPath

variable {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}

/-- The second level of a rough path vanishes on the diagonal. -/
theorem apply_self (hX : IsHolderRoughPath α T X XX) {s : ℝ} (hs : s ∈ Icc 0 T) : XX s s = 0 := by
  have h := hX.chen s hs s hs s hs
  simpa using h

/-- Chen's relation at the times `s, t, s` determines the second level on reversed times. -/
theorem add_apply_swap (hX : IsHolderRoughPath α T X XX) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) : XX s t + XX t s = outer (X t - X s) (X t - X s) := by
  have h := hX.chen s hs t ht s hs
  rw [hX.apply_self hs, ← neg_sub (X t) (X s), map_neg, ← sub_eq_add_neg, eq_comm,
    sub_eq_zero] at h
  exact h

/-- Weak geometricity of a rough path only needs to be checked at ordered times: Chen's relation
gives it on the diagonal and at reversed times. -/
theorem isWeaklyGeometric_of_lt (hX : IsHolderRoughPath α T X XX)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t →
      XX s t + transpose2 (XX s t) = outer (X t - X s) (X t - X s)) :
    IsWeaklyGeometric T X XX := by
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact h s hs t ht hst
  · simp [hX.apply_self hs]
  · have hrev := h t ht s hs hts
    have hswap := hX.add_apply_swap ht hs
    have hP : outer (X s - X t) (X s - X t) = outer (X t - X s) (X t - X s) := by
      rw [← neg_sub (X t) (X s), map_neg, map_neg, neg_apply, neg_neg]
    rw [hP] at hrev hswap
    rw [eq_sub_of_add_eq' hswap, map_sub transpose2, transpose2_outer]
    calc _ = outer (X t - X s) (X t - X s) + outer (X t - X s) (X t - X s) -
          (XX t s + transpose2 (XX t s)) := by abel
      _ = _ := by rw [hrev, add_sub_cancel_right]

end IsHolderRoughPath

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

@[simp]
theorem roughPathDist_self (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX X XX = 0 := by
  simp [roughPathDist]

theorem roughPathDist_comm (α T : ℝ) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (Y : ℝ → Vec d) (YY : ℝ → ℝ → Ten2 d) :
    roughPathDist α T X XX Y YY = roughPathDist α T Y YY X XX := by
  simp only [roughPathDist, eNorm_sub_rev]

/-- The rough path distance bounds the distance of the increments of the paths. -/
theorem enorm_sub_le_roughPathDist {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖(X t - X s) - (Y t - Y s)‖ₑ ≤
      roughPathDist α T X XX Y YY * ENNReal.ofReal ((t - s) ^ α) := by
  have hc : ENNReal.ofReal ((t - s) ^ α) ≠ 0 := by
    simpa using Real.rpow_pos_of_pos (sub_pos.2 hst) α
  calc ‖(X t - X s) - (Y t - Y s)‖ₑ
      = ‖(X t - X s) - (Y t - Y s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) *
          ENNReal.ofReal ((t - s) ^ α) := (ENNReal.div_mul_cancel hc ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      gcongr
      exact le_add_right (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- The rough path distance bounds the distance of the second levels. -/
theorem enorm_sub_le_roughPathDist₂ {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    ‖XX s t - YY s t‖ₑ ≤ roughPathDist α T X XX Y YY * ENNReal.ofReal ((t - s) ^ (2 * α)) := by
  have hc : ENNReal.ofReal ((t - s) ^ (2 * α)) ≠ 0 := by
    simpa using Real.rpow_pos_of_pos (sub_pos.2 hst) (2 * α)
  calc ‖XX s t - YY s t‖ₑ
      = ‖XX s t - YY s t‖ₑ / ENNReal.ofReal ((t - s) ^ (2 * α)) *
          ENNReal.ofReal ((t - s) ^ (2 * α)) :=
        (ENNReal.div_mul_cancel hc ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      gcongr
      exact le_add_left (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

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

/-! ### The canonical lift of a `C¹` path -/

section canonicalLift

variable {X : ℝ → Vec d}

private theorem intervalIntegrable_outer (hX : ContDiff ℝ 1 X) (a b c : ℝ) :
    IntervalIntegrable (fun r ↦ outer (X r - X a) (deriv X r)) volume b c :=
  (outer.continuous₂.comp ((hX.continuous.sub continuous_const).prodMk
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
    (transpose2.toLinearIsometry.intervalIntegral_comp_comm _).symm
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
  -- on `[0, T]`, `|t - s| ^ m ≤ T ^ (m - γ) * |t - s| ^ γ` for `γ ≤ m`, since `|t - s| ≤ T`
  have hpow : ∀ {m γ : ℝ}, 0 < m → γ ≤ m → ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |t - s| ^ m ≤ T ^ (m - γ) * |t - s| ^ γ := by
    intro m γ hm hγ s hs t ht
    have hT : |t - s| ≤ T :=
      abs_sub_le_iff.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rcases (abs_nonneg (t - s)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hm.ne']
      exact mul_nonneg (Real.rpow_nonneg ((abs_nonneg _).trans hT) _) (Real.rpow_nonneg le_rfl _)
    · rw [← sub_add_cancel m γ, Real.rpow_add hpos, add_sub_cancel_right]
      gcongr
  refine ⟨⟨fun s _ u _ t _ ↦ canonicalLift_chen hX s u t, ⟨M * T ^ (1 - α), ?_⟩,
    ⟨M * M * T ^ (2 - 2 * α), ?_⟩⟩, fun s _ t _ ↦ canonicalLift_add_transpose2 hX s t⟩
  · intro s hs t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
    calc ‖X t - X s‖ ≤ M * |t - s| ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hlip s hs t ht
      _ ≤ M * (T ^ (1 - α) * |t - s| ^ α) := by
        gcongr
        exact hpow one_pos hα s hs t ht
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
        exact hpow two_pos (by linarith) s hs t ht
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
  obtain ⟨hX, Xn, hXn, hlim⟩ := h
  refine hX.isWeaklyGeometric_of_lt fun s hs t ht hst ↦ ?_
  -- a sequence whose distance to a limit is bounded by `dₙ * c` with `dₙ → 0` converges to it
  have key : ∀ {E : Type} [NormedAddCommGroup E] {a : ℕ → E} {b : E} {c : ℝ≥0∞}, c ≠ ⊤ →
      (∀ n, ‖a n - b‖ₑ ≤ roughPathDist α T (Xn n) (canonicalLift (Xn n)) X XX * c) →
      Tendsto a atTop (𝓝 b) := by
    intro E _ a b c hc hab
    rw [tendsto_iff_edist_tendsto_0]
    have h0 := ENNReal.Tendsto.mul_const hlim (Or.inr hc)
    rw [zero_mul] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le)
      fun n ↦ (eDist_eq_eNorm_sub _ _).trans_le (hab n)
  have hinc : Tendsto (fun n ↦ Xn n t - Xn n s) atTop (𝓝 (X t - X s)) :=
    key ENNReal.ofReal_ne_top fun n ↦ enorm_sub_le_roughPathDist hs.1 hst ht.2
  have hlev : Tendsto (fun n ↦ canonicalLift (Xn n) s t) atTop (𝓝 (XX s t)) :=
    key ENNReal.ofReal_ne_top fun n ↦ enorm_sub_le_roughPathDist₂ hs.1 hst ht.2
  have hout : Tendsto (fun n ↦ outer (Xn n t - Xn n s) (Xn n t - Xn n s)) atTop
      (𝓝 (outer (X t - X s) (X t - X s))) :=
    (outer.continuous₂.tendsto _).comp (hinc.prodMk_nhds hinc)
  refine tendsto_nhds_unique ?_ hout
  simp_rw [← canonicalLift_add_transpose2 (hXn _)]
  exact hlev.add ((transpose2.continuous.tendsto _).comp hlev)

end TauCeti
