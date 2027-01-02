/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.HolderRoughPath
public import TauCeti.Analysis.RoughPath.Sewing.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Controlled paths and the rough integral

A path `Y : ℝ → W` is *controlled* by a path `X : ℝ → ℝ^d` on `[0, T]`, with *Gubinelli
derivative* `Y' : ℝ → ℝ^d →L[ℝ] W`, when `Y'` is `α`-Hölder and `Y` looks like `Y'` applied to the
increments of `X` up to a remainder of order `2α`:
`‖Y t - Y s - Y' s (X t - X s)‖ ≤ C |t - s| ^ (2α)`. Controlled paths are the integrands of rough
integration.

For an `α`-Hölder rough path `(X, XX)` with `α > 1/3`, an operator-valued integrand
`Y : ℝ → ℝ^d →L[ℝ] W` controlled by `X` with derivative `Y'`, the *rough integral* `∫_s^t Y dX` is
the sewing of the compensated increments `Y u (X v - X u) + Y' u (XX u v)`, where the bilinear map
`Y' u` acts on the second-level tensor `XX u v` by the contraction `RoughPath.contract2`. By Chen's
relation the defect of these increments is a remainder of `Y` times an increment of `X` plus an
increment of `Y'` times the second level, of order `3α > 1`, so the sewing lemma applies. The
integral is additive, lies within `O((t - s) ^ (3α))` of the compensated increment, and is again
controlled by `X`, with Gubinelli derivative `Y`.

The controlled distance compares two controlled paths `(Y, Y')` and `(Yt, Yt')` over two possibly
different drivers `X` and `Xt`: it adds the `α`-Hölder seminorm of `Y' - Yt'` and the
`2α`-Hölder seminorm of the difference of the two remainders, each taken with respect to its own
driver. Against the zero path over the same driver it is the seminorm of `(Y, Y')`.

The controlled distance is the analogue of `TauCeti.roughPathDist` for controlled paths.

## Main declarations

* `TauCeti.IsControlled α T X Y Y'`: `(Y, Y')` is controlled by `X` on `[0, T]`.
* `TauCeti.IsControlled.of_remainder_le`: the remainder bound needs checking only for `s ≤ t`.
* `TauCeti.IsControlled.of_exponent_le`: a controlled path is controlled for every smaller
  exponent.
* `TauCeti.IsControlled.exists_norm_sub_le`: a path controlled by an `α`-Hölder path is
  `α`-Hölder.
* `TauCeti.controlledDist α T X Y Y' Xt Yt Yt'`: the distance between controlled paths on `[0, T]`,
  in `ℝ≥0∞`.
* `TauCeti.controlledDist_self`, `TauCeti.controlledDist_comm`, `TauCeti.controlledDist_triangle`:
  the controlled distance is a pseudometric, with values in `ℝ≥0∞`.
* `TauCeti.enorm_sub_div_le_controlledDist`, `TauCeti.enorm_sub_div_le_controlledDist₂`,
  `TauCeti.controlledDist_le`: lower and upper bounds by the individual terms.
* `TauCeti.isControlled_iff_controlledDist_ne_top`: over an `α`-Hölder driver, a path is controlled
  exactly when its distance to the zero path is finite.
* `TauCeti.roughIncrement X XX Y Y'`: the compensated increments
  `Y u (X v - X u) + contract2 (Y' u) (XX u v)`.
* `TauCeti.roughIntegral X XX Y Y'`: the rough integral, the sewing of `roughIncrement X XX Y Y'`.
* `TauCeti.roughIntegral_self`, `TauCeti.roughIntegral_const_zero`: the rough integral over
  `[s, s]`, and of a constant integrand.
* `TauCeti.roughIncrement_defect_eq` and `TauCeti.norm_roughIncrement_defect_le`: the defect of the
  compensated increments, and its bound by `(Kx Kr + d ^ 2 Kxx Kd) (t - s) ^ (3α)`.
* `TauCeti.roughIntegral_spec`: **Gubinelli's theorem**: additivity, the local bound
  `‖∫_s^t Y dX - Y s (X t - X s) - Y' s (XX s t)‖ ≤ C (Kx Kr + Kxx Kd) (t - s) ^ (3α)` with `C`
  depending only on `α` and `d`, and controlledness of `t ↦ ∫_0^t Y dX`.
* `TauCeti.IsControlled.roughIntegral`: the rough integral of a controlled integrand is controlled.

## References

* M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. 216 (2004), 86–140.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 4.6,
  p. 70 (controlled paths), Theorem 4.10 and (4.22), p. 71 (the rough integral).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal

namespace TauCeti

open RoughPath

section ControlledDist

variable {d : ℕ} {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

-- The distance API adapts that of roughPathDist in TauCeti.Analysis.RoughPath.HolderRoughPath.
/-- The distance between the controlled paths `(Y, Y')` over `X` and `(Yt, Yt')` over `Xt` on
`[0, T]`, in `ℝ≥0∞`: the supremum of `‖ΔY' - ΔYt'‖ / (t - s) ^ α` plus the supremum of
`‖R - Rt‖ / (t - s) ^ (2α)` over `0 ≤ s < t ≤ T`, where `R s t = Y t - Y s - Y' s (X t - X s)` and
`Rt s t = Yt t - Yt s - Yt' s (Xt t - Xt s)` are the remainders. It is `0` for `T ≤ 0`, and it does
not change when constants are added to `Y` and `Yt`. -/
def controlledDist (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) : ℝ≥0∞ :=
  (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
    ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
      ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α))

variable {α T : ℝ}

theorem controlledDist_def (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X Y Y' Xt Yt Yt' =
      (⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α)) +
        ⨆ (s : ℝ) (t : ℝ) (_ : 0 ≤ s ∧ s < t ∧ t ≤ T),
          ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
            ENNReal.ofReal ((t - s) ^ (2 * α)) :=
  (rfl)

@[simp]
theorem controlledDist_self (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X Y Y' X Y Y' = 0 := by
  simp [controlledDist_def, ← ofReal_norm]

/-- The controlled distance depends only on the two drivers, paths and Gubinelli derivatives
on `[0, T]`. -/
theorem controlledDist_congr {X Xt Z Zt : ℝ → Vec d} {Y Yt U Ut : ℝ → W}
    {Y' Yt' U' Ut' : ℝ → Vec d →L[ℝ] W}
    (hX : EqOn X Z (Icc 0 T)) (hY : EqOn Y U (Icc 0 T)) (hY' : EqOn Y' U' (Icc 0 T))
    (hXt : EqOn Xt Zt (Icc 0 T)) (hYt : EqOn Yt Ut (Icc 0 T)) (hYt' : EqOn Yt' Ut' (Icc 0 T)) :
    controlledDist α T X Y Y' Xt Yt Yt' = controlledDist α T Z U U' Zt Ut Ut' := by
  unfold controlledDist
  congr 1 <;> refine iSup_congr fun s ↦ iSup_congr fun t ↦ iSup_congr fun h ↦ ?_
  all_goals
    have hs : s ∈ Icc 0 T := ⟨h.1, h.2.1.le.trans h.2.2⟩
    have ht : t ∈ Icc 0 T := ⟨h.1.trans h.2.1.le, h.2.2⟩
  · rw [hY' hs, hY' ht, hYt' hs, hYt' ht]
  · rw [hX hs, hX ht, hY hs, hY ht, hY' hs, hXt hs, hXt ht, hYt hs, hYt ht, hYt' hs]

/-- Translating the first path by a constant preserves the controlled distance. -/
@[simp]
theorem controlledDist_const_add_left (c : W) (X Xt : ℝ → Vec d) (Y Yt : ℝ → W)
    (Y' Yt' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X (fun t ↦ c + Y t) Y' Xt Yt Yt' = controlledDist α T X Y Y' Xt Yt Yt' := by
  simp only [controlledDist, add_sub_add_left_eq_sub]

/-- Translating the second path by a constant preserves the controlled distance. -/
@[simp]
theorem controlledDist_const_add_right (c : W) (X Xt : ℝ → Vec d) (Y Yt : ℝ → W)
    (Y' Yt' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X Y Y' Xt (fun t ↦ c + Yt t) Yt' = controlledDist α T X Y Y' Xt Yt Yt' := by
  simp only [controlledDist, add_sub_add_left_eq_sub]

theorem controlledDist_comm (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X Y Y' Xt Yt Yt' = controlledDist α T Xt Yt Yt' X Y Y' := by
  simp only [controlledDist_def]
  congr 1 <;> refine iSup_congr fun s ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_ <;>
    rw [eNorm_sub_rev]

/-- The term of the Gubinelli derivatives in `controlledDist` at a pair of times
`0 ≤ s ≤ t ≤ T` is at most the distance. -/
theorem enorm_sub_div_le_controlledDist (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤
      controlledDist α T X Y Y' Xt Yt Yt' := by
  rcases hst.eq_or_lt with rfl | hst
  · simp [← ofReal_norm]
  · exact le_add_right (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- The term of the remainders in `controlledDist` at a pair of times `0 ≤ s ≤ t ≤ T` is at most
the distance. -/
theorem enorm_sub_div_le_controlledDist₂ (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α)) ≤
      controlledDist α T X Y Y' Xt Yt Yt' := by
  rcases hst.eq_or_lt with rfl | hst
  · simp [← ofReal_norm]
  · exact le_add_left (le_iSup₂_of_le s t (le_iSup_of_le ⟨hs, hst, ht⟩ le_rfl))

/-- `controlledDist α T X Y Y' Xt Yt Yt' ≤ a + b` when every term of the Gubinelli derivatives is
at most `a` and every term of the remainders is at most `b`. -/
theorem controlledDist_le {X : ℝ → Vec d} {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W}
    {Xt : ℝ → Vec d} {Yt : ℝ → W} {Yt' : ℝ → Vec d →L[ℝ] W} {a b : ℝ≥0∞}
    (ha : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ₑ / ENNReal.ofReal ((t - s) ^ α) ≤ a)
    (hb : ∀ s t, 0 ≤ s → s < t → t ≤ T →
      ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ₑ /
        ENNReal.ofReal ((t - s) ^ (2 * α)) ≤ b) :
    controlledDist α T X Y Y' Xt Yt Yt' ≤ a + b :=
  add_le_add (iSup₂_le fun s t ↦ iSup_le fun h ↦ ha s t h.1 h.2.1 h.2.2)
    (iSup₂_le fun s t ↦ iSup_le fun h ↦ hb s t h.1 h.2.1 h.2.2)

/-- For `T ≤ 0` the controlled distance is zero because no pair satisfies `0 ≤ s < t ≤ T`. -/
@[simp]
theorem controlledDist_of_nonpos (hT : T ≤ 0) (X Xt : ℝ → Vec d) (Y Yt : ℝ → W)
    (Y' Yt' : ℝ → Vec d →L[ℝ] W) : controlledDist α T X Y Y' Xt Yt Yt' = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← add_zero (0 : ℝ≥0∞)]
  apply controlledDist_le <;> intro s t hs hst ht <;>
    exact absurd (hs.trans_lt hst) (ht.trans hT).not_gt

/-- The triangle inequality for `controlledDist`. -/
theorem controlledDist_triangle (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W)
    (Xt : ℝ → Vec d) (Yt : ℝ → W) (Yt' : ℝ → Vec d →L[ℝ] W)
    (Xu : ℝ → Vec d) (Yu : ℝ → W) (Yu' : ℝ → Vec d →L[ℝ] W) :
    controlledDist α T X Y Y' Xu Yu Yu' ≤
      controlledDist α T X Y Y' Xt Yt Yt' + controlledDist α T Xt Yt Yt' Xu Yu Yu' := by
  simp only [controlledDist]
  rw [add_add_add_comm]
  exact add_le_add (iSup_enorm_sub_div_triangle α T (fun s t ↦ Y' t - Y' s)
    (fun s t ↦ Yt' t - Yt' s) (fun s t ↦ Yu' t - Yu' s))
    (iSup_enorm_sub_div_triangle (2 * α) T (fun s t ↦ Y t - Y s - Y' s (X t - X s))
      (fun s t ↦ Yt t - Yt s - Yt' s (Xt t - Xt s))
      (fun s t ↦ Yu t - Yu s - Yu' s (Xu t - Xu s)))

/-- The difference of the increments of two controlled paths, bounded by the differences of the
Gubinelli derivatives, of the drivers and of the remainders. -/
theorem norm_sub_increment_le_of_remainders {X Xt : ℝ → Vec d}
    (Y Yt : ℝ → W) (Y' Yt' : ℝ → Vec d →L[ℝ] W) (s t : ℝ) :
    ‖(Y t - Y s) - (Yt t - Yt s)‖ ≤
      ‖Y' s - Yt' s‖ * ‖X t - X s‖ + ‖Yt' s‖ * ‖(X t - X s) - (Xt t - Xt s)‖ +
        ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ := by
  have hsplit : (Y t - Y s) - (Yt t - Yt s) =
      (Y' s - Yt' s) (X t - X s) + Yt' s ((X t - X s) - (Xt t - Xt s)) +
        ((Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hsplit]
  refine norm_add₃_le.trans ?_
  gcongr <;> exact ContinuousLinearMap.le_opNorm _ _

end ControlledDist

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Controlled

/-- `(Y, Y')` is controlled by `X` on `[0, T]`: the Gubinelli derivative `Y'` is `α`-Hölder and
the remainder `Y t - Y s - Y' s (X t - X s)` is bounded by `C |t - s| ^ (2α)`. -/
structure IsControlled (α T : ℝ) (X : ℝ → Vec d) (Y : ℝ → W) (Y' : ℝ → Vec d →L[ℝ] W) :
    Prop where
  /-- The `α`-Hölder bound of the Gubinelli derivative. -/
  deriv_holder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α
  /-- The `2α`-Hölder bound of the remainder. -/
  remainder : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * |t - s| ^ (2 * α)

/-- A path is controlled by itself, with Gubinelli derivative the identity and remainder `0`. -/
theorem isControlled_self (α T : ℝ) (X : ℝ → Vec d) :
    IsControlled α T X X fun _ ↦ ContinuousLinearMap.id ℝ (Vec d) :=
  ⟨⟨0, fun _ _ _ _ ↦ by simp⟩, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- If `X` and `Y'` are `α`-Hölder on `[0, T]`, then `(Y, Y')` is controlled by `X` as soon as
the remainder bound `‖Y t - Y s - Y' s (X t - X s)‖ ≤ C (t - s) ^ (2α)` holds for ordered times
`0 ≤ s ≤ t ≤ T`. -/
theorem IsControlled.of_remainder_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W}
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    (hY' : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ C * |t - s| ^ α)
    (hR : ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ C * (t - s) ^ (2 * α)) :
    IsControlled α T X Y Y' := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY'
  obtain ⟨Cr, hCr⟩ := hR
  refine ⟨⟨Cd, hCd⟩, |Cr| + |Cd| * |Cx|, fun s hs t ht ↦ ?_⟩
  have hC : Cr ≤ |Cr| + |Cd| * |Cx| := le_add_of_le_of_nonneg (le_abs_self Cr) (by positivity)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact (hCr s t hs.1 hst ht.2).trans (by gcongr)
  rcases eq_or_lt_of_le hts with rfl | hts
  · simp only [sub_self, map_zero, norm_zero]
    positivity
  have hr : 0 < s - t := sub_pos.2 hts
  have hrem : Y t - Y s - Y' s (X t - X s) =
      -(Y s - Y t - Y' t (X s - X t)) + (Y' s - Y' t) (X s - X t) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hrem, abs_sub_comm, abs_of_pos hr, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact (hCr t s ht.1 hts.le hs.2).trans (by gcongr; exact le_abs_self Cr)
  · have hd := hCd t ht s hs
    have hx := hCx t ht s hs
    rw [abs_of_pos hr] at hd hx
    calc ‖(Y' s - Y' t) (X s - X t)‖ ≤ ‖Y' s - Y' t‖ * ‖X s - X t‖ := (Y' s - Y' t).le_opNorm _
      _ ≤ (|Cd| * (s - t) ^ α) * (|Cx| * (s - t) ^ α) := by
          gcongr
          · exact hd.trans (by gcongr; exact le_abs_self Cd)
          · exact hx.trans (by gcongr; exact le_abs_self Cx)
      _ = |Cd| * |Cx| * (s - t) ^ (2 * α) := by rw [two_mul, Real.rpow_add hr]; ring

/-- On the bounded interval `[0, T]`, a path controlled with exponent `α` is controlled with every
smaller exponent `β ≤ α`. -/
theorem IsControlled.of_exponent_le {α β T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y') (hβα : β ≤ α) :
    IsControlled β T X Y Y' := by
  -- on `[0, T]` a bound by `|t - s| ^ a` gives one by `|t - s| ^ b` for `b ≤ a`
  have hpow {n C a b s t : ℝ} (hba : b ≤ a) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
      (hn : s = t → n = 0) (h : n ≤ C * |t - s| ^ a) : n ≤ |C| * T ^ (a - b) * |t - s| ^ b := by
    have hT : |t - s| ≤ T := by
      simpa using abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2
    have hT0 : 0 ≤ T := hs.1.trans hs.2
    rcases eq_or_ne s t with hst | hst
    · rw [hn hst]
      positivity
    have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hst.symm)
    have hle : |t - s| ^ a ≤ T ^ (a - b) * |t - s| ^ b :=
      Real.rpow_le_rpow_sub_mul_rpow hpos (Real.rpow_le_rpow hpos.le hT (sub_nonneg.2 hba))
    rw [mul_assoc]
    exact h.trans (mul_le_mul (le_abs_self C) hle (by positivity) (abs_nonneg C))
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  obtain ⟨Cr, hCr⟩ := hY.remainder
  exact ⟨⟨_, fun s hs t ht ↦ hpow hβα hs ht (by rintro rfl; simp) (hCd s hs t ht)⟩,
    ⟨_, fun s hs t ht ↦ hpow (by gcongr) hs ht (by rintro rfl; simp) (hCr s hs t ht)⟩⟩

/-- A path controlled by an `α`-Hölder path on `[0, T]`, `α ≥ 0`, is itself `α`-Hölder there. -/
theorem IsControlled.exists_norm_sub_le {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hα : 0 ≤ α) (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s‖ ≤ C * |t - s| ^ α := by
  obtain ⟨Cx, hCx⟩ := hX
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  obtain ⟨Cr, hCr⟩ := hY.remainder
  set M := ‖Y' 0‖ + |Cd| * T ^ α
  refine ⟨M * |Cx| + |Cr| * T ^ α, fun s hs t ht ↦ ?_⟩
  have hM : ‖Y' s‖ ≤ M := norm_le_norm_zero_add_mul_rpow_of_holder hα hCd hs
  have hsplit : Y t - Y s = Y' s (X t - X s) + (Y t - Y s - Y' s (X t - X s)) := by abel
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖Y' s (X t - X s)‖ ≤ ‖Y' s‖ * ‖X t - X s‖ := (Y' s).le_opNorm _
      _ ≤ M * (|Cx| * |t - s| ^ α) :=
          mul_le_mul hM ((hCx s hs t ht).trans (by gcongr; exact le_abs_self Cx))
            (norm_nonneg _) ((norm_nonneg _).trans hM)
      _ = M * |Cx| * |t - s| ^ α := by ring
  · calc ‖Y t - Y s - Y' s (X t - X s)‖ ≤ |Cr| * |t - s| ^ (2 * α) :=
          (hCr s hs t ht).trans (by gcongr; exact le_abs_self Cr)
      _ ≤ |Cr| * (T ^ α * |t - s| ^ α) := by
          rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα hα]
          gcongr
          rw [abs_sub_le_iff]
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      _ = |Cr| * T ^ α * |t - s| ^ α := by ring

/-- A controlled path has finite distance to zero for any driver. -/
theorem IsControlled.controlledDist_ne_top {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y') :
    controlledDist α T X Y Y' X 0 0 ≠ ⊤ := by
  obtain ⟨⟨Cd, hCd⟩, ⟨Cr, hCr⟩⟩ := hY
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal Cd + ENNReal.ofReal Cr) (by finiteness)
    (controlledDist_le (fun s t hs hst ht ↦ ?_) (fun s t hs hst ht ↦ ?_))
  · simpa using enorm_div_le_of_norm_le_mul_rpow hst.le
      (hCd s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)
  · simpa using enorm_div_le_of_norm_le_mul_rpow hst.le
      (hCr s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩)

/-- Over an `α`-Hölder driver `X`, the pair `(Y, Y')` is controlled by `X` on `[0, T]` if and only
if its controlled distance to the zero path is finite. -/
theorem isControlled_iff_controlledDist_ne_top {α T : ℝ} {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W}
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α) :
    IsControlled α T X Y Y' ↔ controlledDist α T X Y Y' X 0 0 ≠ ⊤ := by
  constructor
  · exact IsControlled.controlledDist_ne_top
  · intro h
    refine .of_remainder_le hX ⟨_, norm_sub_le_of_enorm_div_le h fun s t hs hst ht ↦ ?_⟩
      ⟨(controlledDist α T X Y Y' X 0 0).toReal, fun s t hs hst ht ↦ ?_⟩
    · simpa using enorm_sub_div_le_controlledDist X Y Y' X 0 0 hs hst ht
    · refine (enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst) _) h).1 ?_
      simpa using enorm_sub_div_le_controlledDist₂ X Y Y' X 0 0 hs hst ht

end Controlled

section RoughIntegral

variable {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {Y : ℝ → Vec d →L[ℝ] W}
  {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}

/-- The compensated increment `Y u (X v - X u) + contract2 (Y' u) (XX u v)` of the integrand
`Y : ℝ → ℝ^d →L[ℝ] W` with Gubinelli derivative `Y'` against the rough path `(X, XX)`: the germ
whose sewing is the rough integral. -/
def roughIncrement (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (u v : ℝ) : W :=
  Y u (X v - X u) + contract2 (Y' u) (XX u v)

theorem roughIncrement_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (u v : ℝ) :
    roughIncrement X XX Y Y' u v = Y u (X v - X u) + contract2 (Y' u) (XX u v) :=
  (rfl)

/-- The rough integral `∫_s^t Y dX` of `Y : ℝ → ℝ^d →L[ℝ] W` with Gubinelli derivative `Y'`
against the rough path `(X, XX)`: the sewing of the compensated increments
`roughIncrement X XX Y Y'`. It is a junk value when the dyadic sums of the increments diverge. -/
def roughIntegral (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) : W :=
  sewing (roughIncrement X XX Y Y') s t

theorem roughIntegral_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (Y : ℝ → Vec d →L[ℝ] W)
    (Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s t : ℝ) :
    roughIntegral X XX Y Y' s t = sewing (roughIncrement X XX Y Y') s t :=
  (rfl)

/-- The rough integral over a trivial interval `[s, s]` is `0` if the second level vanishes at
`(s, s)`, as it does for a rough path. For `h : IsHolderRoughPath α T X XX` and `hs : s ∈ Icc 0 T`,
the diagonal hypothesis follows by `simpa using h.chen s hs s hs s hs`. -/
@[simp]
theorem roughIntegral_self {s : ℝ} (hXX : XX s s = 0) :
    roughIntegral X XX Y Y' s s = 0 := by
  rw [roughIntegral_def]
  exact sewing_self (by simp [roughIncrement_def, hXX])

/-- The rough integral of a constant integrand `f₀` with Gubinelli derivative `0` is
`f₀ (X t - X s)`, whatever the second level. -/
@[simp]
theorem roughIntegral_const_zero (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (f₀ : Vec d →L[ℝ] W)
    (s t : ℝ) : roughIntegral X XX (fun _ ↦ f₀) 0 s t = f₀ (X t - X s) := by
  rw [roughIntegral_def, sewing_def]
  refine (tendsto_const_nhds.congr fun n ↦ ?_).limUnder_eq
  simp only [dyadicSum_eq_sum_dyadicNode, roughIncrement_def, Pi.zero_apply, contract2_zero_left,
    add_zero, map_sub]
  rw [Finset.sum_range_sub fun k ↦ f₀ (X (dyadicNode s t n k)), dyadicNode_zero,
    dyadicNode_two_pow]

/-- The Hölder constants of the rough integral's hypotheses are nonnegative as soon as `[0, T]`
contains two distinct times. -/
private theorem holder_constants_nonneg {α T Kx Kxx Kd Kr : ℝ}
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t) :
    0 ≤ Kx ∧ 0 ≤ Kxx ∧ 0 ≤ Kd ∧ 0 ≤ Kr := by
  have hr : 0 < |t - s| := abs_pos.2 (sub_pos.2 hst).ne'
  exact ⟨nonneg_of_mul_nonneg_left ((norm_nonneg (X t - X s)).trans (hX s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (XX s t)).trans (hXX s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (Y' t - Y' s)).trans (hY' s hs t ht))
      (Real.rpow_pos_of_pos hr _),
    nonneg_of_mul_nonneg_left ((norm_nonneg (Y t - Y s - Y' s (X t - X s))).trans (hR s hs t ht))
      (Real.rpow_pos_of_pos hr _)⟩

/-- The defect of the compensated increments over `s, u, t`: when Chen's relation holds at
`(s, u, t)`, it is `-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)`,
a product of the remainder of `Y` with an increment of `X` plus a product of an increment of `Y'`
with the second level. -/
theorem roughIncrement_defect_eq {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    roughIncrement X XX Y Y' s t - roughIncrement X XX Y Y' s u -
        roughIncrement X XX Y Y' u t =
      -(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t) := by
  rw [roughIncrement_def, roughIncrement_def, roughIncrement_def, hchen, contract2_add_right,
    contract2_add_right, contract2_outer, contract2_sub_left]
  simp only [sub_apply, map_sub]
  abel

/-- The defect of the compensated increments over `0 ≤ s ≤ u ≤ t ≤ T` is at most
`(Kx Kr + d ^ 2 Kxx Kd) (t - s) ^ (3α)` when `X`, `XX`, `Y'` and the remainder of `Y` satisfy
Hölder bounds with constants `Kx`, `Kxx`, `Kd`, `Kr` and Chen's relation holds at `(s, u, t)`. -/
theorem norm_roughIncrement_defect_le {α T Kx Kxx Kd Kr : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T)
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    ‖roughIncrement X XX Y Y' s t - roughIncrement X XX Y Y' s u -
        roughIncrement X XX Y Y' u t‖ ≤
      (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
  rw [roughIncrement_defect_eq hchen]
  rcases eq_or_lt_of_le (hsu.trans hut) with rfl | hst
  · obtain rfl : u = s := le_antisymm hut hsu
    simp [Real.zero_rpow (mul_pos three_pos hα).ne']
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have huI : u ∈ Icc 0 T := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX hY' hR hsI htI hst
  -- Each Hölder bound on a subinterval of `[s, t]` is a bound by a power of `t - s`.
  have hmono : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ t → ∀ γ : ℝ, 0 ≤ γ →
      |b - a| ^ γ ≤ (t - s) ^ γ :=
    fun hsa hab hbt γ hγ ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 hab)]
      exact Real.rpow_le_rpow (sub_nonneg.2 hab) (by linarith) hγ
  have hRsu := (hR s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ (by positivity)) hKr)
  have hXut := (hX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ hα.le) hKx)
  have hY'su := (hY' s hsI u huI).trans (mul_le_mul_of_nonneg_left
    (hmono le_rfl hsu hut _ hα.le) hKd)
  have hXXut := (hXX u huI t htI).trans (mul_le_mul_of_nonneg_left
    (hmono hsu hut le_rfl _ (by positivity)) hKxx)
  calc ‖-(Y u - Y s - Y' s (X u - X s)) (X t - X u) - contract2 (Y' u - Y' s) (XX u t)‖
      ≤ ‖Y u - Y s - Y' s (X u - X s)‖ * ‖X t - X u‖ + d ^ 2 * ‖Y' u - Y' s‖ * ‖XX u t‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_contract2_le _ _))
        rw [norm_neg]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Kr * (t - s) ^ (2 * α)) * (Kx * (t - s) ^ α) +
          d ^ 2 * (Kd * (t - s) ^ α) * (Kxx * (t - s) ^ (2 * α)) := by
        gcongr
    _ = (Kx * Kr + d ^ 2 * Kxx * Kd) * (t - s) ^ (3 * α) := by
        rw [show 3 * α = 2 * α + α by ring, Real.rpow_add (sub_pos.2 hst)]
        ring

/-- If the rough integral is additive on `[0, T]` and within `K (t - s) ^ (3α)` of the
compensated increment, then `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
private theorem isControlled_roughIntegral_of_norm_sub_le {α T Kx Kxx Kd Kr K : ℝ} (hα : 0 < α)
    (hX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α)
    (hXX : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α))
    (hY' : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α)
    (hR : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α))
    (hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t)
    (hI : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        K * (t - s) ^ (3 * α)) :
    IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨CY, hCY⟩ := IsControlled.exists_norm_sub_le hα.le ⟨⟨Kd, hY'⟩, ⟨Kr, hR⟩⟩ ⟨Kx, hX⟩
  set M := ‖Y' 0‖ + |Kd| * T ^ α
  refine IsControlled.of_remainder_le ⟨Kx, hX⟩ ⟨CY, hCY⟩
    ⟨|K| * T ^ α + d ^ 2 * M * |Kxx|, fun s t hs hst ht ↦ ?_⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  rw [hadd 0 s t le_rfl hs hst ht, add_sub_cancel_left, ← sub_add_cancel
    (roughIntegral X XX Y Y' s t - Y s (X t - X s)) (contract2 (Y' s) (XX s t)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ K * (t - s) ^ (3 * α) := hI s t hs hst ht
      _ ≤ |K| * (T ^ α * (t - s) ^ (2 * α)) := by
          rw [show 3 * α = α + 2 * α by ring, Real.rpow_add' hts (by positivity)]
          gcongr
          · exact le_abs_self K
          · linarith [hsI.1]
      _ = |K| * T ^ α * (t - s) ^ (2 * α) := by ring
  · have hXXst : ‖XX s t‖ ≤ |Kxx| * (t - s) ^ (2 * α) := by
      refine (hXX s hsI t htI).trans ?_
      rw [abs_of_nonneg hts]
      gcongr
      exact le_abs_self Kxx
    have hM : ‖Y' s‖ ≤ M := norm_le_norm_zero_add_mul_rpow_of_holder (f := Y') hα.le hY' hsI
    calc _ ≤ d ^ 2 * ‖Y' s‖ * ‖XX s t‖ := norm_contract2_le _ _
      _ ≤ d ^ 2 * M * (|Kxx| * (t - s) ^ (2 * α)) :=
          mul_le_mul (by gcongr) hXXst (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg (Y' s)).trans hM))
      _ = d ^ 2 * M * |Kxx| * (t - s) ^ (2 * α) := by ring

/-- **Gubinelli's theorem**: for `α > 1/3` there is a constant `C`, depending only on `α` and `d`,
such that for every `α`-Hölder rough path `(X, XX)` on `[0, T]` and every integrand `Y` with
Gubinelli derivative `Y'`, where `X`, `XX`, `Y'` and the remainder of `Y` satisfy Hölder bounds
with constants `Kx`, `Kxx`, `Kd`, `Kr`, the rough integral is additive on `[0, T]`,
`‖∫_s^t Y dX - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤ C (Kx Kr + Kxx Kd) (t - s) ^ (3α)`,
and `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
theorem roughIntegral_spec [CompleteSpace W] {α : ℝ} (hα : 1 / 3 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T Kx Kxx Kd Kr : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}
      {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W},
      IsHolderRoughPath α T X XX →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ Kx * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖XX s t‖ ≤ Kxx * |t - s| ^ (2 * α)) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Kd * |t - s| ^ α) →
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s - Y' s (X t - X s)‖ ≤ Kr * |t - s| ^ (2 * α)) →
      (∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
        roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
          C * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α)) ∧
      IsControlled α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y := by
  have hγ : 1 < 3 * α := by linarith
  have hα0 : 0 < α := by linarith
  have hr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set C := max 1 ((d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α))
  refine ⟨C, div_pos (lt_max_of_lt_left one_pos) hr, ?_⟩
  intro T Kx Kxx Kd Kr X XX Y Y' hXX hX hXX₂ hY' hR
  have hδ := fun (s u t : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) ↦
    norm_roughIncrement_defect_le hα0 hX hXX₂ hY' hR hs hsu hut ht
      (hXX.chen s ⟨hs, (hsu.trans hut).trans ht⟩ u ⟨hs.trans hsu, hut.trans ht⟩ t
        ⟨(hs.trans hsu).trans hut, ht⟩)
  have hadd : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      roughIntegral X XX Y Y' s t = roughIntegral X XX Y Y' s u + roughIntegral X XX Y Y' u t :=
    fun s u t hs hsu hut ht ↦ (sewing_add_adjacent hγ hδ hs hsu hut ht).symm
  have hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖roughIntegral X XX Y Y' s t - Y s (X t - X s) - contract2 (Y' s) (XX s t)‖ ≤
        C * (Kx * Kr + Kxx * Kd) * (t - s) ^ (3 * α) := by
    intro s t hs hst ht
    have h := norm_sewing_sub_le hγ hδ hs hst ht
    rw [← roughIntegral_def, roughIncrement_def, ← sub_sub] at h
    rcases eq_or_lt_of_le hst with rfl | hst
    · simpa [Real.zero_rpow (mul_pos three_pos hα0).ne'] using h
    have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
    have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
    obtain ⟨hKx, hKxx, hKd, hKr⟩ := holder_constants_nonneg hX hXX₂ hY' hR hsI htI hst
    have hC : Kx * Kr + d ^ 2 * Kxx * Kd ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) := by
      rw [mul_add, mul_assoc _ Kxx]
      exact add_le_add (le_mul_of_one_le_left (mul_nonneg hKx hKr) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hKxx hKd))
    refine h.trans ?_
    calc _ ≤ max 1 ((d : ℝ) ^ 2) * (Kx * Kr + Kxx * Kd) / (1 - 2 ^ (1 - 3 * α)) *
          (t - s) ^ (3 * α) := by gcongr
      _ = _ := by ring
  exact ⟨hadd, hbound, isControlled_roughIntegral_of_norm_sub_le hα0 hX hXX₂ hY' hR hadd hbound⟩

/-- The rough integral of a controlled integrand against an `α`-Hölder rough path, `α > 1/3`, is
controlled: `t ↦ ∫_0^t Y dX` is controlled by `X` with Gubinelli derivative `Y`. -/
theorem IsControlled.roughIntegral [CompleteSpace W] {α T : ℝ} (hα : 1 / 3 < α)
    (hXX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Y') :
    IsControlled α T X (fun t ↦ TauCeti.roughIntegral X XX Y Y' 0 t) Y := by
  obtain ⟨C, -, h⟩ := roughIntegral_spec (d := d) (W := W) hα
  obtain ⟨Kx, hX⟩ := hXX.holder
  obtain ⟨Kxx, hXX₂⟩ := hXX.holder₂
  obtain ⟨Kd, hY'⟩ := hY.deriv_holder
  obtain ⟨Kr, hR⟩ := hY.remainder
  exact (h hXX hX hXX₂ hY' hR).2.2

end RoughIntegral

end TauCeti
