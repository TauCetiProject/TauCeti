/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Topology.Algebra.Order.Floor

/-!
# Smoothness of periodizations

A `C^n` map `G : X × ℝ → M` which is periodic in its second coordinate near `0`, in the sense that
`G (y, t + 1) = G (y, t)` for `t` slightly below `0`, has a `C^n` periodization
`(y, t) ↦ G (y, fract t)` (`ContMDiff.comp_fract_snd`): near every point it is a translate of `G`
(`TauCeti.apply_fract_snd_eventuallyEq`).

The same holds with a twist. Let `ψ` be a homeomorphism of `M` which is `C^n` with a `C^n` inverse,
so that its integer powers are `C^n` (`Homeomorph.contMDiff_zpow`). If `G (y, t + 1) = ψ (G (y, t))`
for `t` slightly below `0`, then the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` is
`C^n` (`ContMDiff.zpow_floor_comp_fract_snd`): near every point it is a translate of `G` followed
by a power of `ψ` (`TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`). It satisfies the seam
relation `u (y, t + 1) = ψ (u (y, t))` for every `t`, and agrees with `G` on `X × [0, 1)`.
-/

public section

open scoped Manifold ContDiff

variable {E F HX H X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace HX] {J : ModelWithCorners ℝ E HX} [TopologicalSpace X]
  [ChartedSpace HX X] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞} {G : X × ℝ → M} {ε : ℝ}

/-- The periodization `(y, t) ↦ G (y, fract t)` in the second coordinate of a `C^n` map `G` which
is periodic in its second coordinate near `0` is `C^n`. -/
theorem ContMDiff.comp_fract_snd (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n G) (hε : 0 < ε)
    (hper : ∀ y {t : ℝ}, -ε < t → t < 0 → G (y, t + 1) = G (y, t)) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n fun w : X × ℝ ↦ G (w.1, Int.fract w.2) := fun z ↦
  ((hG.comp (contMDiff_fst.prodMk
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd))) z).congr_of_eventuallyEq
    (TauCeti.apply_fract_snd_eventuallyEq hε hper z)

/-! ### Twisted periodizations -/

open Filter Topology

/-- The integer powers of a homeomorphism which is `C^n` with a `C^n` inverse are `C^n`. -/
theorem Homeomorph.contMDiff_zpow {ψ : M ≃ₜ M} (hψ : ContMDiff I I n ψ)
    (hψ' : ContMDiff I I n ψ.symm) (k : ℤ) : ContMDiff I I n ⇑(ψ ^ k) := by
  induction k using Int.induction_on with
  | zero => exact contMDiff_id
  | succ k hk =>
    rw [zpow_add_one]
    exact hk.comp hψ
  | pred k hk =>
    rw [zpow_sub_one]
    exact hk.comp hψ'

/-- Near every point `z`, the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` of a map
`G` with `G (y, t + 1) = ψ (G (y, t))` for `t` slightly below `0` is the map
`(y, t) ↦ ψ^⌊z.2⌋ (G (y, t - ⌊z.2⌋))`. -/
theorem TauCeti.apply_zpow_floor_fract_snd_eventuallyEq {Y : Type*} [TopologicalSpace Y]
    {ψ : M ≃ₜ M} {G : Y × ℝ → M} (hε : 0 < ε)
    (hG : ∀ y {t : ℝ}, -ε < t → t < 0 → G (y, t + 1) = ψ (G (y, t))) (z : Y × ℝ) :
    (fun w : Y × ℝ ↦ (ψ ^ ⌊w.2⌋) (G (w.1, Int.fract w.2))) =ᶠ[𝓝 z]
      fun w ↦ (ψ ^ ⌊z.2⌋) (G (w.1, w.2 - ⌊z.2⌋)) := by
  have hz₁ : z.2 < ⌊z.2⌋ + 1 := Int.lt_floor_add_one _
  have hz₀ : (⌊z.2⌋ : ℝ) ≤ z.2 := Int.floor_le _
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hδε : min ε 1 ≤ ε := min_le_left _ _
  have hδ₁ : min ε 1 ≤ 1 := min_le_right _ _
  by_cases h : Int.fract z.2 = 0
  · -- At the seam the floor drops by `1` from the right to the left, which `ψ` compensates.
    rw [← Int.self_sub_floor, sub_eq_zero] at h
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (by linarith : (⌊z.2⌋ : ℝ) - min ε 1 < z.2),
      (isOpen_lt continuous_snd continuous_const).mem_nhds
        (by linarith : z.2 < ⌊z.2⌋ + min ε 1)] with w hw₀ hw₁
    rcases le_or_gt (⌊z.2⌋ : ℝ) w.2 with hw | hw
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw, by linarith⟩
      rw [h', h'']
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋ - 1, by push_cast; ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h', h'', hG _ (by linarith) (by linarith), ← Homeomorph.mul_apply, ← zpow_add_one,
        sub_add_cancel]
  · -- Off the seam, the floor is locally constant and `fract` is a translation.
    have hz : (⌊z.2⌋ : ℝ) < z.2 :=
      lt_of_le_of_ne hz₀ fun h' ↦ h (by rw [← Int.self_sub_floor]; linarith)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hz₁] with w hw₀ hw₁
    have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
    have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw₀.le, hw₁⟩
    rw [h', h'']

/-- **Twisted periodizations.** Let `ψ` be a homeomorphism which is `C^n` with a `C^n` inverse,
and `G : X × ℝ → M` a `C^n` map with `G (y, t + 1) = ψ (G (y, t))` for `t` slightly below `0`.
Then the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` is `C^n`: near every point it is
`G` translated in `t` and followed by a power of `ψ`. -/
theorem ContMDiff.zpow_floor_comp_fract_snd {ψ : M ≃ₜ M} (hψ : ContMDiff I I n ψ)
    (hψ' : ContMDiff I I n ψ.symm) (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n G) (hε : 0 < ε)
    (hper : ∀ y {t : ℝ}, -ε < t → t < 0 → G (y, t + 1) = ψ (G (y, t))) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n fun w : X × ℝ ↦ (ψ ^ ⌊w.2⌋) (G (w.1, Int.fract w.2)) :=
  fun z ↦ (((Homeomorph.contMDiff_zpow hψ hψ' ⌊z.2⌋).comp (hG.comp (contMDiff_fst.prodMk
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)))) z).congr_of_eventuallyEq
    (TauCeti.apply_zpow_floor_fract_snd_eventuallyEq hε hper z)
