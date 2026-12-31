/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Stability of the rough integral

The controlled distance compares two controlled paths `(Y, Y')` and `(Yt, Yt')` over two possibly
different drivers `X` and `Xt`: it adds the `α`-Hölder seminorm of `Y' - Yt'` and the
`2α`-Hölder seminorm of the difference of the two remainders, each taken with respect to its own
driver. Against the zero path over the same driver it is the seminorm of `(Y, Y')`.

Rough integration is locally Lipschitz when the sum of the rough path and controlled distances
is augmented by `‖Y' 0 - Yt' 0‖`. For `α > 1/3`, on bounded sets of
rough paths and controlled integrands over `[0, T]`, `T ≤ T₀`, the controlled distance between
`∫ Y dX` and `∫ Yt dXt` is at most a constant times
`roughPathDist (X, XX) (Xt, XXt) + ‖Y' 0 - Yt' 0‖ + T ^ α * controlledDist (Y, Y') (Yt, Yt')`.
The factor `T ^ α` makes the last term small on short intervals. The initial values `Y 0` and
`Yt 0` do not enter: the distance of the integrals involves only the increments of `Y - Yt` and the
remainders of the integrals.

## Main results

* `TauCeti.roughIntegral_lipschitz`: **stability of rough integration**.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, §4.4 and
  Theorem 4.17, p. 75.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

open RoughPath

universe u

variable {d : ℕ} {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Stability

variable {X Xt : ℝ → Vec d} {XX XXt : ℝ → ℝ → Ten2 d}

variable {Y Yt : ℝ → Vec d →L[ℝ] W} {Y' Yt' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}

/-- The defect of the difference of two compensated increments, bounded by the differences of the
data. -/
private theorem norm_defect_roughIncrement_sub_le {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u))
    (hchent : XXt s t = XXt s u + XXt u t + outer (Xt u - Xt s) (Xt t - Xt u)) :
    ‖(roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s u -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') u t‖ ≤
      ‖(Y u - Y s - Y' s (X u - X s)) - (Yt u - Yt s - Yt' s (Xt u - Xt s))‖ * ‖X t - X u‖ +
        ‖Yt u - Yt s - Yt' s (Xt u - Xt s)‖ * ‖(X t - X u) - (Xt t - Xt u)‖ +
        d ^ 2 * ‖(Y' u - Y' s) - (Yt' u - Yt' s)‖ * ‖XX u t‖ +
        d ^ 2 * ‖Yt' u - Yt' s‖ * ‖XX u t - XXt u t‖ := by
  have h := roughIncrement_defect_eq (Y := Y) (Y' := Y') hchen
  have ht := roughIncrement_defect_eq (Y := Yt) (Y' := Yt') hchent
  set R := Y u - Y s - Y' s (X u - X s)
  set Rt := Yt u - Yt s - Yt' s (Xt u - Xt s)
  have hsplit : (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s u -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') u t =
      -((R - Rt) (X t - X u) + Rt ((X t - X u) - (Xt t - Xt u)) +
        contract2 ((Y' u - Y' s) - (Yt' u - Yt' s)) (XX u t) +
        contract2 (Yt' u - Yt' s) (XX u t - XXt u t)) := by
    calc _ = (roughIncrement X XX Y Y' s t - roughIncrement X XX Y Y' s u -
            roughIncrement X XX Y Y' u t) - (roughIncrement Xt XXt Yt Yt' s t -
            roughIncrement Xt XXt Yt Yt' s u - roughIncrement Xt XXt Yt Yt' u t) := by
          simp only [Pi.sub_apply]
          abel
      _ = _ := by
          rw [h, ht, contract2_sub_left _ (Yt' u - Yt' s), contract2_sub_right, sub_apply R Rt,
            map_sub Rt (X t - X u)]
          abel
  rw [hsplit, norm_neg]
  refine norm_add₄_le.trans ?_
  gcongr
  · exact ContinuousLinearMap.le_opNorm _ _
  · exact ContinuousLinearMap.le_opNorm _ _
  · exact norm_contract2_le _ _
  · exact norm_contract2_le _ _

/-- If the rough integral `∫ Yt dXt` exists by the sewing lemma and the defect of the difference
of two compensated increments is `O((t - s) ^ (3α))`, then the difference of the two integrals is
the sewing of this difference. -/
private theorem roughIntegral_sub_eq_sewing [CompleteSpace W] {α T K : ℝ} (hα : 1 / 3 < α)
    (hXXt : IsHolderRoughPath α T Xt XXt) (hYt : IsControlled α T Xt Yt Yt')
    (hδ : ∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
      ‖(roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s u -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') u t‖ ≤ K * (t - s) ^ (3 * α))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    roughIntegral X XX Y Y' s t - roughIntegral Xt XXt Yt Yt' s t =
      sewing (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t := by
  have hγ : 1 < 3 * α := by linarith
  obtain ⟨Kx, hX⟩ := hXXt.holder
  obtain ⟨Kxx, hXX⟩ := hXXt.holder₂
  obtain ⟨⟨Kd, hY'⟩, ⟨Kr, hR⟩⟩ := hYt
  have hC := fun (s u t : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ T) ↦
    norm_roughIncrement_defect_le (by linarith) hX hXX hY' hR hs hsu hut ht
      (hXXt.chen s ⟨hs, hsu.trans (hut.trans ht)⟩ u ⟨hs.trans hsu, hut.trans ht⟩ t
        ⟨hs.trans (hsu.trans hut), ht⟩)
  rw [roughIntegral_def, roughIntegral_def, sub_eq_iff_eq_add,
    ← sewing_add (tendsto_dyadicSum_sewing hγ hδ hs hst ht)
      (tendsto_dyadicSum_sewing hγ hC hs hst ht), sub_add_cancel]

/-- The real bounds used in the stability estimate: `R` bounds the data, `ρ` the difference of the
rough paths, `D` the difference of the controlled paths and `δ` the difference of the Gubinelli
derivatives at time `0`; the last two fields bound the Gubinelli derivatives on `[0, T]`. -/
private structure StabilityBounds (α T R ρ D δ : ℝ) (X Xt : ℝ → Vec d) (XX XXt : ℝ → ℝ → Ten2 d)
    (Y Yt : ℝ → Vec d →L[ℝ] W) (Y' Yt' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) : Prop where
  T_nonneg : 0 ≤ T
  R_nonneg : 0 ≤ R
  ρ_nonneg : 0 ≤ ρ
  D_nonneg : 0 ≤ D
  δ_nonneg : 0 ≤ δ
  path {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T → ‖X t - X s‖ ≤ R * (t - s) ^ α
  path_sub {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T →
    ‖(X t - X s) - (Xt t - Xt s)‖ ≤ ρ * (t - s) ^ α
  second {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T → ‖XX s t‖ ≤ R * (t - s) ^ (2 * α)
  second_sub {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T → ‖XX s t - XXt s t‖ ≤ ρ * (t - s) ^ (2 * α)
  deriv {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T → ‖Yt' t - Yt' s‖ ≤ R * (t - s) ^ α
  deriv_sub {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T →
    ‖(Y' t - Y' s) - (Yt' t - Yt' s)‖ ≤ D * (t - s) ^ α
  remainder {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T →
    ‖Yt t - Yt s - Yt' s (Xt t - Xt s)‖ ≤ R * (t - s) ^ (2 * α)
  remainder_sub {s t : ℝ} : 0 ≤ s → s ≤ t → t ≤ T →
    ‖(Y t - Y s - Y' s (X t - X s)) - (Yt t - Yt s - Yt' s (Xt t - Xt s))‖ ≤
      D * (t - s) ^ (2 * α)
  bound {s : ℝ} : s ∈ Icc 0 T → ‖Yt' s‖ ≤ R + R * T ^ α
  bound_sub {s : ℝ} : s ∈ Icc 0 T → ‖Y' s - Yt' s‖ ≤ δ + D * T ^ α

namespace StabilityBounds

variable {α T R ρ D δ : ℝ}

private theorem nonneg (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt') :
    0 ≤ T ∧ 0 ≤ R ∧ 0 ≤ ρ ∧ 0 ≤ D ∧ 0 ≤ δ :=
  ⟨h.T_nonneg, h.R_nonneg, h.ρ_nonneg, h.D_nonneg, h.δ_nonneg⟩

private theorem isControlled (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt') :
    IsControlled α T Xt Yt Yt' := by
  refine .of_remainder_le ⟨R + ρ, norm_sub_le_mul_abs_rpow_of_le (f := Xt) ?_⟩
    ⟨R, norm_sub_le_mul_abs_rpow_of_le fun _ _ ↦ h.deriv⟩ ⟨R, fun _ _ ↦ h.remainder⟩
  intro s t hs hst ht
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub (X t - X s) (Xt t - Xt s)).trans
    (add_le_add (h.path hs hst ht) (h.path_sub hs hst ht))

/-- The increments of the integrands differ by `O((t - s) ^ α)`. -/
private theorem norm_sub_sub_sub_le (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt')
    (hα : 0 ≤ α) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖(Y t - Y s) - (Yt t - Yt s)‖ ≤
      ((δ + D * T ^ α) * R + (R + R * T ^ α) * ρ + D * T ^ α) * (t - s) ^ α := by
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ⟨hT, hR, _, hD, hδ⟩ := h.nonneg
  have hpow : (t - s) ^ (2 * α) ≤ T ^ α * (t - s) ^ α := by
    rcases hα.eq_or_lt with h0 | hpos
    · simp [← h0]
    simpa only [show 2 * α - α = α by ring] using
      Real.rpow_le_rpow_sub_mul_rpow_of_le (sub_nonneg.2 hst) (show t - s ≤ T by linarith)
        (show α ≤ 2 * α by linarith) (by positivity)
  calc _ ≤ _ := norm_sub_increment_le_of_remainders (X := X) (Xt := Xt) Y Yt Y' Yt' s t
    _ ≤ (δ + D * T ^ α) * (R * (t - s) ^ α) + (R + R * T ^ α) * (ρ * (t - s) ^ α) +
          D * (T ^ α * (t - s) ^ α) := by
        gcongr
        · exact h.bound_sub hsI
        · exact h.path hs hst ht
        · exact h.bound hsI
        · exact h.path_sub hs hst ht
        · exact (h.remainder_sub hs hst ht).trans (by gcongr)
    _ = _ := by ring

/-- The defect of the difference of the compensated increments is `O((t - s) ^ (3α))`. -/
private theorem norm_defect_le (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt')
    (hα : 0 ≤ α) (hXX : IsHolderRoughPath α T X XX)
    (hXXt : IsHolderRoughPath α T Xt XXt) {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t)
    (ht : t ≤ T) :
    ‖(roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s u -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') u t‖ ≤
      (1 + d ^ 2) * R * (D + ρ) * (t - s) ^ (3 * α) := by
  have ⟨_, hR, hρ, hD, _⟩ := h.nonneg
  have hu : 0 ≤ u := hs.trans hsu
  have huT : u ≤ T := hut.trans ht
  have hsI : s ∈ Icc 0 T := ⟨hs, hsu.trans huT⟩
  have huI : u ∈ Icc 0 T := ⟨hu, huT⟩
  have htI : t ∈ Icc 0 T := ⟨hu.trans hut, ht⟩
  have : 0 ≤ u - s := sub_nonneg.2 hsu
  have : 0 ≤ t - u := sub_nonneg.2 hut
  have hst' : 0 ≤ t - s := by linarith
  calc _ ≤ _ := norm_defect_roughIncrement_sub_le (hXX.chen s hsI u huI t htI)
        (hXXt.chen s hsI u huI t htI)
    _ ≤ (D * (u - s) ^ (2 * α)) * (R * (t - u) ^ α) +
          (R * (u - s) ^ (2 * α)) * (ρ * (t - u) ^ α) +
          d ^ 2 * (D * (u - s) ^ α) * (R * (t - u) ^ (2 * α)) +
          d ^ 2 * (R * (u - s) ^ α) * (ρ * (t - u) ^ (2 * α)) := by
        gcongr
        · exact h.remainder_sub hs hsu huT
        · exact h.path hu hut ht
        · exact h.remainder hs hsu huT
        · exact h.path_sub hu hut ht
        · exact h.deriv_sub hs hsu huT
        · exact h.second hu hut ht
        · exact h.deriv hs hsu huT
        · exact h.second_sub hu hut ht
    _ ≤ (D * (t - s) ^ (2 * α)) * (R * (t - s) ^ α) +
          (R * (t - s) ^ (2 * α)) * (ρ * (t - s) ^ α) +
          d ^ 2 * (D * (t - s) ^ α) * (R * (t - s) ^ (2 * α)) +
          d ^ 2 * (R * (t - s) ^ α) * (ρ * (t - s) ^ (2 * α)) := by gcongr
    _ = _ := by
        rw [show 3 * α = 2 * α + α by ring, Real.rpow_add_of_nonneg hst' (by positivity) hα]
        ring

/-- The remainders of the two rough integrals differ by `O((t - s) ^ (2α))`. -/
private theorem norm_remainder_le [CompleteSpace W]
    (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt') (hα : 1 / 3 < α)
    (hXX : IsHolderRoughPath α T X XX) (hXXt : IsHolderRoughPath α T Xt XXt)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖(roughIntegral X XX Y Y' 0 t - roughIntegral X XX Y Y' 0 s - Y s (X t - X s)) -
        (roughIntegral Xt XXt Yt Yt' 0 t - roughIntegral Xt XXt Yt Yt' 0 s -
          Yt s (Xt t - Xt s))‖ ≤
      ((1 + d ^ 2) * R * (D + ρ) / (1 - 2 ^ (1 - 3 * α)) * T ^ α +
        d ^ 2 * ((δ + D * T ^ α) * R + (R + R * T ^ α) * ρ)) * (t - s) ^ (2 * α) := by
  have hα0 : 0 ≤ α := by linarith
  have hγ : 1 < 3 * α := by linarith
  have ⟨hT, hR, hρ, hD, hδ⟩ := h.nonneg
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have hr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hpow : (t - s) ^ (3 * α) ≤ T ^ α * (t - s) ^ (2 * α) := by
    simpa only [show 3 * α - 2 * α = α by ring] using
      Real.rpow_le_rpow_sub_mul_rpow_of_le (sub_nonneg.2 hst) (show t - s ≤ T by linarith)
        (show 2 * α ≤ 3 * α by linarith) (by linarith)
  have hdef := fun s u t ↦ h.norm_defect_le hα0 hXX hXXt (s := s) (u := u) (t := t)
  have hI := norm_sewing_sub_le hγ hdef hs hst ht
  have hJ {t : ℝ} := roughIntegral_sub_eq_sewing hα hXXt h.isControlled hdef (t := t) le_rfl
  have hsplit : (roughIntegral X XX Y Y' 0 t - roughIntegral X XX Y Y' 0 s - Y s (X t - X s)) -
        (roughIntegral Xt XXt Yt Yt' 0 t - roughIntegral Xt XXt Yt Yt' 0 s -
          Yt s (Xt t - Xt s)) =
      (sewing (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t -
        (roughIncrement X XX Y Y' - roughIncrement Xt XXt Yt Yt') s t) +
      contract2 (Y' s - Yt' s) (XX s t) + contract2 (Yt' s) (XX s t - XXt s t) := by
    rw [← sub_eq_of_eq_add' (sewing_add_adjacent hγ hdef le_rfl hs hst ht).symm,
      ← hJ (hs.trans hst) ht, ← hJ hs hsI.2]
    simp only [Pi.sub_apply, roughIncrement_def, contract2_sub_left, contract2_sub_right]
    abel
  rw [hsplit]
  calc _ ≤ _ := norm_add₃_le.trans (add_le_add (add_le_add hI (norm_contract2_le _ _))
        (norm_contract2_le _ _))
    _ ≤ (1 + d ^ 2) * R * (D + ρ) / (1 - 2 ^ (1 - 3 * α)) * (T ^ α * (t - s) ^ (2 * α)) +
          d ^ 2 * (δ + D * T ^ α) * (R * (t - s) ^ (2 * α)) +
          d ^ 2 * (R + R * T ^ α) * (ρ * (t - s) ^ (2 * α)) := by
        gcongr
        · exact h.bound_sub hsI
        · exact h.second hs hst ht
        · exact h.bound hsI
        · exact h.second_sub hs hst ht
    _ = _ := by ring

end StabilityBounds

/-- The terms of two controlled paths of finite distance satisfy the real bounds of
`StabilityBounds`, with the distances as constants. -/
private theorem stabilityBounds_of_dist_le {α T : ℝ} {R : ℝ≥0∞} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (hR : R ≠ ⊤) (hXX : ∀ {s}, s ∈ Icc 0 T → XX s s = 0)
    (hXXt : ∀ {s}, s ∈ Icc 0 T → XXt s s = 0)
    (hX : roughPathDist α T X XX 0 0 ≤ R)
    (hYt : ‖Yt' 0‖ₑ + controlledDist α T Xt Yt Yt' Xt 0 0 ≤ R)
    (hρ : roughPathDist α T X XX Xt XXt ≠ ⊤)
    (hD : controlledDist α T X Y Y' Xt Yt Yt' ≠ ⊤) :
    StabilityBounds α T R.toReal (roughPathDist α T X XX Xt XXt).toReal
      (controlledDist α T X Y Y' Xt Yt Yt').toReal ‖Y' 0 - Yt' 0‖ X Xt XX XXt Y Yt Y' Yt' := by
  have hYt₀ := (le_add_right le_rfl).trans hYt
  have hYt := (le_add_left le_rfl).trans hYt
  have hd := norm_sub_le_of_enorm_div_le (f := Yt') hR fun s t hs hst ht ↦ by
    simpa using (enorm_sub_div_le_controlledDist Xt Yt Yt' Xt 0 0 hs hst ht).trans hYt
  have hds := norm_sub_le_of_enorm_div_le (f := fun s ↦ Y' s - Yt' s) hD fun s t hs hst ht ↦ by
    simpa only [sub_sub_sub_comm] using
      enorm_sub_div_le_controlledDist X Y Y' Xt Yt Yt' hs hst ht
  exact
  { T_nonneg := hT
    R_nonneg := ENNReal.toReal_nonneg
    ρ_nonneg := ENNReal.toReal_nonneg
    D_nonneg := ENNReal.toReal_nonneg
    δ_nonneg := norm_nonneg (Y' 0 - Yt' 0)
    path := fun hs hst ht ↦ norm_le_of_enorm_div_le hR hst (by rintro rfl; simp) fun hst ↦ by
      simpa using (enorm_sub_div_le_roughPathDist X XX 0 0 hs hst ht).trans hX
    path_sub := fun hs hst ht ↦ norm_le_of_enorm_div_le hρ hst (by rintro rfl; simp) fun hst ↦
      enorm_sub_div_le_roughPathDist X XX Xt XXt hs hst ht
    second := fun hs hst ht ↦ norm_le_of_enorm_div_le hR hst
      (by rintro rfl; exact hXX ⟨hs, ht⟩) fun hst ↦ by
        simpa using (enorm_sub_div_le_roughPathDist₂ X XX 0 0 hs hst ht).trans hX
    second_sub := fun hs hst ht ↦ norm_le_of_enorm_div_le hρ hst
      (by rintro rfl; rw [hXX ⟨hs, ht⟩, hXXt ⟨hs, ht⟩, sub_zero]) fun hst ↦
        enorm_sub_div_le_roughPathDist₂ X XX Xt XXt hs hst ht
    deriv := fun {s t} hs hst ht ↦ by
      simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using
        hd s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩
    deriv_sub := fun {s t} hs hst ht ↦ by
      simpa only [abs_of_nonneg (sub_nonneg.2 hst), sub_sub_sub_comm] using
        hds s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩
    remainder := fun hs hst ht ↦ by
      refine (enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst) _) hR).1 ?_
      simpa using (enorm_sub_div_le_controlledDist₂ Xt Yt Yt' Xt 0 0 hs hst ht).trans hYt
    remainder_sub := fun hs hst ht ↦
      (enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst) _) hD).1 <|
        enorm_sub_div_le_controlledDist₂ X Y Y' Xt Yt Yt' hs hst ht
    bound := fun hs ↦ by
      refine (norm_le_norm_zero_add_mul_rpow_of_holder (f := Yt') hα hd hs).trans ?_
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      gcongr
      exact (toReal_eNorm (Yt' 0)).symm.trans_le (ENNReal.toReal_mono hR hYt₀)
    bound_sub := fun hs ↦ by
      simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using
        norm_le_norm_zero_add_mul_rpow_of_holder (f := fun s ↦ Y' s - Yt' s) hα hds hs }

/-- The constants of the two terms of the controlled distance add up to a multiple of
`ρ + δ + p * D`. -/
private theorem stability_constant_le {R ρ D δ p τ k c : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hpτ : p ≤ τ) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    ((δ + D * p) * R + (R + R * p) * ρ + D * p) +
        (k * (R * (D + ρ) * p) + c * ((δ + D * p) * R + (R + R * p) * ρ)) ≤
      ((R + R * τ) * (1 + k + c) + 1) * (ρ + δ + p * D) := by
  have hτ : 0 ≤ τ := hp.trans hpτ
  have h₁ : R * p * ρ ≤ R * τ * ρ := by gcongr
  have hA : (δ + D * p) * R + (R + R * p) * ρ ≤ (R + R * τ) * (ρ + δ + p * D) := by
    have : 0 ≤ R * τ * (δ + p * D) := by positivity
    linarith
  have hB : R * (D + ρ) * p ≤ (R + R * τ) * (ρ + δ + p * D) := by
    have : 0 ≤ R * (ρ + δ) + R * τ * (δ + p * D) := by positivity
    linarith
  have : 0 ≤ ρ + δ := by positivity
  linarith [mul_le_mul_of_nonneg_left hA hc, mul_le_mul_of_nonneg_left hB hk]

/-- The stability estimate with real constants. -/
private theorem StabilityBounds.controlledDist_roughIntegral_le [CompleteSpace W]
    {α T R ρ D δ τ : ℝ} (h : StabilityBounds α T R ρ D δ X Xt XX XXt Y Yt Y' Yt')
    (hα : 1 / 3 < α) (hτ : T ^ α ≤ τ) (hXX : IsHolderRoughPath α T X XX)
    (hXXt : IsHolderRoughPath α T Xt XXt) :
    controlledDist α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y
        Xt (fun t ↦ roughIntegral Xt XXt Yt Yt' 0 t) Yt ≤
      ENNReal.ofReal (((R + R * τ) * (1 + (1 + d ^ 2) / (1 - 2 ^ (1 - 3 * α)) + d ^ 2) + 1) *
        (ρ + δ + T ^ α * D)) := by
  have ⟨hT, hR, hρ, hD, hδ⟩ := h.nonneg
  have hr : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hp : 0 ≤ T ^ α := Real.rpow_nonneg hT α
  set k := (1 + (d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α)) with hk
  have hk0 : 0 ≤ k := by positivity
  set A := (δ + D * T ^ α) * R + (R + R * T ^ α) * ρ + D * T ^ α
  set B := k * (R * (D + ρ) * T ^ α) + d ^ 2 * ((δ + D * T ^ α) * R + (R + R * T ^ α) * ρ) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine (controlledDist_le (a := ENNReal.ofReal A) (b := ENNReal.ofReal B)
    (fun s t hs hst ht ↦ ?_) (fun s t hs hst ht ↦ ?_)).trans ?_
  · rw [enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst.le) _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hA0]
    exact h.norm_sub_sub_sub_le (by linarith) hs hst.le ht
  · rw [enorm_div_ofReal_le_iff (Real.rpow_nonneg (sub_nonneg.2 hst.le) _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB0]
    refine (h.norm_remainder_le hα hXX hXXt hs hst.le ht).trans_eq ?_
    rw [hB, hk]
    ring
  · rw [← ENNReal.ofReal_add hA0 hB0]
    exact ENNReal.ofReal_le_ofReal
      (stability_constant_le hR hρ hD hδ hp hτ hk0 (by positivity))

/-- **Stability of rough integration.** Let `α > 1/3`, and let `(X, XX)` and `(Xt, XXt)` be
`α`-Hölder rough paths and `(Y, Y')` and `(Yt, Yt')` operator-valued integrands on `[0, T]`,
`T ≤ T₀`, with `roughPathDist (X, XX) 0 ≤ R` and `‖Yt' 0‖ + controlledDist (Yt, Yt') 0 ≤ R`. Then
the controlled distance between the rough integrals `∫ Y dX` and `∫ Yt dXt`, with their Gubinelli
derivatives `Y` and `Yt`, is at most
`C (roughPathDist (X, XX) (Xt, XXt) + ‖Y' 0 - Yt' 0‖ + T ^ α controlledDist (Y, Y') (Yt, Yt'))`,
with a finite constant `C` that does not depend on the paths or on `T ≤ T₀`. No bound is needed for
`(Xt, XXt)` and `(Y, Y')`: for `T > 0` the right-hand side is infinite when their distance to the
other pair is, and for `T ≤ 0` the left-hand side is `0`. -/
theorem roughIntegral_lipschitz [CompleteSpace W] {α T₀ R : ℝ} (hα : 1 / 3 < α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {T : ℝ} {X Xt : ℝ → Vec d} {XX XXt : ℝ → ℝ → Ten2 d}
      {Y Yt : ℝ → Vec d →L[ℝ] W} {Y' Yt' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}, T ≤ T₀ →
      IsHolderRoughPath α T X XX → IsHolderRoughPath α T Xt XXt →
      roughPathDist α T X XX 0 0 ≤ ENNReal.ofReal R →
      ‖Yt' 0‖ₑ + controlledDist α T Xt Yt Yt' Xt 0 0 ≤ ENNReal.ofReal R →
      controlledDist α T X (fun t ↦ roughIntegral X XX Y Y' 0 t) Y
          Xt (fun t ↦ roughIntegral Xt XXt Yt Yt' 0 t) Yt ≤
        C * (roughPathDist α T X XX Xt XXt + ‖Y' 0 - Yt' 0‖ₑ +
          ENNReal.ofReal (T ^ α) * controlledDist α T X Y Y' Xt Yt Yt') := by
  have hα0 : 0 < α := by linarith
  set r := (ENNReal.ofReal R).toReal
  have : 0 ≤ r := ENNReal.toReal_nonneg
  have : 0 < 1 - (2 : ℝ) ^ (1 - 3 * α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨ENNReal.ofReal ((r + r * T₀ ^ α) * (1 + (1 + d ^ 2) / (1 - 2 ^ (1 - 3 * α)) + d ^ 2) + 1),
    ENNReal.ofReal_ne_top, ?_⟩
  intro T X Xt XX XXt Y Yt Y' Yt' hT hXX hXXt hX hYt
  rcases le_or_gt T 0 with hT0 | hT0
  · rw [controlledDist_of_nonpos hT0]
    exact bot_le
  have hp : 0 < T ^ α := Real.rpow_pos_of_pos hT0 α
  have : 0 < T₀ := hT0.trans_le hT
  have hC := (ENNReal.ofReal_pos.2 (show 0 < (r + r * T₀ ^ α) *
    (1 + (1 + (d : ℝ) ^ 2) / (1 - 2 ^ (1 - 3 * α)) + d ^ 2) + 1 by positivity)).ne'
  -- the right-hand side is infinite when one of the two distances is
  by_cases hρ : roughPathDist α T X XX Xt XXt = ⊤
  · simp [hρ, hC]
  by_cases hD : controlledDist α T X Y Y' Xt Yt Yt' = ⊤
  · simp [hD, hC, hp]
  have hsum : ENNReal.ofReal ((roughPathDist α T X XX Xt XXt).toReal + ‖Y' 0 - Yt' 0‖ +
      T ^ α * (controlledDist α T X Y Y' Xt Yt Yt').toReal) = roughPathDist α T X XX Xt XXt +
        ‖Y' 0 - Yt' 0‖ₑ + ENNReal.ofReal (T ^ α) * controlledDist α T X Y Y' Xt Yt Yt' := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (norm_nonneg (Y' 0 - Yt' 0)),
      ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hρ, ENNReal.ofReal_toReal hD, ofReal_norm]
  rw [← hsum, ← ENNReal.ofReal_mul (by positivity)]
  exact (stabilityBounds_of_dist_le hα0.le hT0.le ENNReal.ofReal_ne_top hXX.second_diag
    hXXt.second_diag hX hYt hρ hD).controlledDist_roughIntegral_le hα
      (Real.rpow_le_rpow hT0.le hT hα0.le) hXX hXXt

end Stability

end TauCeti
