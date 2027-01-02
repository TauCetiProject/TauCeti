/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Contraction
public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
public import TauCeti.Analysis.RoughPath.YoungIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Taylor.UniformOnCompact
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.RoughPath.Composition
import TauCeti.Topology.MetricSpace.Holder

/-!
# The Itô formula for rough integrals

Let `(X, XX)` be an `α`-Hölder rough path over `ℝ^d` on `[0, T]` with `α > 1/3`, let `(Z, Z')` be an
integrand controlled by `X`, and let `Y t = ξ + ∫_0^t Z dX` be its rough integral. For a function
`F` of class `C²` with locally Lipschitz second derivative, for example of class `C³`,

  `F(Y t) - F(Y s) = ∫_s^t DF(Y) Z dX + ½ ∫_s^t D²F(Y)(Z ·, Z ·) d[X]`.

The first integral is a rough integral, whose integrand `DF(Y) Z` has the Gubinelli derivative
`DF(Y) Z' + D²F(Y)(Z ·, Z ·)`. The second is a Young integral against the *bracket*
`[X]_{s,t} = ΔX ⊗ ΔX - (XX s t + (XX s t)ᵀ)`, an additive function of `(s, t)` of order `2α`. The
bracket vanishes exactly when the rough path is weakly geometric, and then the ordinary chain rule
holds.

## Main declarations

* `TauCeti.roughBracket X XX s t`: the bracket of a rough path.
* `TauCeti.itoDeriv F Y Z Z'`: the Gubinelli derivative `DF(Y) Z' + D²F(Y)(Z ·, Z ·)`.
* `TauCeti.rough_ito_formula`: the Itô formula.
* `TauCeti.rough_ito_formula_of_isWeaklyGeometric`: the chain rule for a weakly geometric rough
  path.

## Implementation notes

By Taylor's formula and the symmetry of `D²F`, the increment `F(Y t) - F(Y s)` differs from the sum
of the compensated increment of the rough integral and the increment of the Young integral by
`O((t - s) ^ (3α))`. As a function of `(s, t)` it is additive, so the uniqueness part of the sewing
lemma identifies it with the sum of the two integrals.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Definition 5.5,
  p. 93 (the bracket), and Theorem 7.7, p. 125 (the Itô formula).
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti

open RoughPath

variable {d : ℕ} {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {α T : ℝ} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d}

section Bracket

/-- The bracket `[X]_{s,t} = (X t - X s) ⊗ (X t - X s) - (XX s t + (XX s t)ᵀ)` of a rough path. -/
def roughBracket (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (s t : ℝ) : Ten2 d :=
  outer (X t - X s) (X t - X s) - (XX s t + transpose2 (XX s t))

theorem roughBracket_def (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (s t : ℝ) :
    roughBracket X XX s t = outer (X t - X s) (X t - X s) - (XX s t + transpose2 (XX s t)) :=
  (rfl)

/-- The bracket is additive over adjacent intervals wherever Chen's relation holds. -/
theorem roughBracket_add_adjacent {s u t : ℝ}
    (hchen : XX s t = XX s u + XX u t + outer (X u - X s) (X t - X u)) :
    roughBracket X XX s u + roughBracket X XX u t = roughBracket X XX s t := by
  rw [roughBracket_def X XX s t, hchen, ← sub_add_sub_cancel' (X u) (X s) (X t)]
  simp only [roughBracket_def, outer_add_left, outer_add_right, transpose2_add, transpose2_outer]
  abel

/-- A rough path is weakly geometric on `[0, T]` if and only if its bracket vanishes there. -/
theorem isWeaklyGeometric_iff_roughBracket_eq_zero :
    IsWeaklyGeometric T X XX ↔ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, roughBracket X XX s t = 0 := by
  simp only [isWeaklyGeometric_iff, roughBracket_def, sub_eq_zero, eq_comm]

/-- The bracket of an `α`-Hölder rough path is `O(|t - s| ^ (2α))`. -/
theorem IsHolderRoughPath.exists_norm_roughBracket_le (hX : IsHolderRoughPath α T X XX) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖roughBracket X XX s t‖ ≤ C * |t - s| ^ (2 * α) := by
  obtain ⟨Cx, hCx⟩ := hX.holder
  obtain ⟨Cxx, hCxx⟩ := hX.holder₂
  refine ⟨Cx ^ 2 + 2 * Cxx, fun s hs t ht ↦ ?_⟩
  have ht2 : ‖transpose2 (XX s t)‖ = ‖XX s t‖ := by
    rw [transpose2_eq, LinearIsometryEquiv.norm_map]
  calc ‖roughBracket X XX s t‖
      ≤ ‖X t - X s‖ ^ 2 + (‖XX s t‖ + ‖XX s t‖) := by
        rw [roughBracket_def, sq, ← norm_outer]
        exact (norm_sub_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans_eq (by rw [ht2]))
    _ ≤ (Cx * |t - s| ^ α) ^ 2 + (Cxx * |t - s| ^ (2 * α) + Cxx * |t - s| ^ (2 * α)) := by
        gcongr
        exacts [hCx s hs t ht, hCxx s hs t ht, hCxx s hs t ht]
    _ = _ := by
        rw [mul_comm 2 α, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
        ring

end Bracket

/-- The Gubinelli derivative `DF(Y) Z' + D²F(Y)(Z ·, Z ·)` of the integrand `DF(Y) Z`, when `Y` has
Gubinelli derivative `Z` and `Z` has Gubinelli derivative `Z'`. -/
def itoDeriv (F : W → U) (Y : ℝ → W) (Z : ℝ → Vec d →L[ℝ] W) (Z' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W)
    (s : ℝ) : Vec d →L[ℝ] Vec d →L[ℝ] U :=
  (ContinuousLinearMap.compL ℝ (Vec d) W U (fderiv ℝ F (Y s))).comp (Z' s) +
    (fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s)

@[simp]
theorem itoDeriv_apply (F : W → U) (Y : ℝ → W) (Z : ℝ → Vec d →L[ℝ] W)
    (Z' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W) (s : ℝ) (x x' : Vec d) :
    itoDeriv F Y Z Z' s x x' =
      fderiv ℝ F (Y s) (Z' s x x') + fderiv ℝ (fderiv ℝ F) (Y s) (Z s x) (Z s x') :=
  (rfl)

variable {F : W → U} {ξ : W} {Y : ℝ → W} {Z : ℝ → Vec d →L[ℝ] W}
  {Z' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}

/-- The compensated increment of `∫ DF(Y) Z dX` plus half the contraction of the bracket is the
second-order Taylor polynomial of `F` at `Y s`, evaluated at the germ of `∫ Z dX` and with only the
first level of the germ in the quadratic term. -/
private theorem roughIncrement_add_contract2_roughBracket (hF : ContDiff ℝ 2 F) (s t : ℝ) :
    roughIncrement X XX (fun r ↦ (fderiv ℝ F (Y r)).comp (Z r)) (itoDeriv F Y Z Z') s t +
        (1 / 2 : ℝ) • contract2 ((fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s))
          (roughBracket X XX s t) =
      fderiv ℝ F (Y s) (roughIncrement X XX Z Z' s t) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (Y s) (Z s (X t - X s)) (Z s (X t - X s)) := by
  set B := (fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s) with hB
  have hflip : B.flip = B := by
    ext x y
    exact (hF.contDiffAt (x := Y s)).isSymmSndFDerivAt (by simp) _ _
  have h1 : contract2 (itoDeriv F Y Z Z' s) (XX s t) =
      fderiv ℝ F (Y s) (contract2 (Z' s) (XX s t)) + contract2 B (XX s t) := by
    rw [itoDeriv, contract2_add_left, map_contract2]
  rw [roughIncrement_def, roughIncrement_def, h1, roughBracket_def, contract2_sub_right,
    contract2_add_right, contract2_transpose2, hflip, contract2_outer, map_add, hB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply]
  module

/-- Taylor's formula of order two for `F z - F y`, with the increment `z - y` replaced by an
approximation `G` in the linear term and by a coarser one `k` in the quadratic term. -/
private theorem norm_sub_sub_taylor_le (hF : ContDiff ℝ 2 F) {y z G k : W}
    {L M₁ M₂ a a' b g : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ segment ℝ y z,
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ L * ‖z - y‖)
    (hM₁ : ‖fderiv ℝ F y‖ ≤ M₁) (hM₂ : ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M₂) (ha : ‖z - y‖ ≤ a)
    (hk : ‖k‖ ≤ a') (hb : ‖z - y - k‖ ≤ b) (hg : ‖z - y - G‖ ≤ g) :
    ‖F z - F y - (fderiv ℝ F y G + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) y k k)‖ ≤
      L * a / 2 * a ^ 2 + M₁ * g + 1 / 2 * (M₂ * b * a + M₂ * a' * b) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hR := hF.norm_taylorRemainder_fderiv_le hL
  set D := fderiv ℝ (fderiv ℝ F) y
  have hD (x x' : W) {r r' : ℝ} (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r') : ‖D x x'‖ ≤ M₂ * r * r' :=
    (D x).le_of_opNorm_le_of_le (D.le_of_opNorm_le_of_le hM₂ hx) hx'
  have hsplit : F z - F y - (fderiv ℝ F y G + (1 / 2 : ℝ) • D k k) =
      (F z - F y - fderiv ℝ F y (z - y) - (2⁻¹ : ℝ) • D (z - y) (z - y)) +
        fderiv ℝ F y (z - y - G) + (1 / 2 : ℝ) • (D (z - y - k) (z - y) + D k (z - y - k)) := by
    simp only [map_sub, sub_apply]
    module
  rw [hsplit]
  refine norm_add₃_le.trans (add_le_add_three (hR.trans (by gcongr))
    ((fderiv ℝ F y).le_of_opNorm_le_of_le hM₁ hg) ?_)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  gcongr
  exact (norm_add_le _ _).trans (add_le_add (hD _ _ hb ha) (hD _ _ hk hb))

/-- The increment of `F(Y)` agrees with the germ of the right side of the Itô formula up to
`O((t - s) ^ (3α))`. -/
private theorem exists_norm_comp_sub_germ_le (hα : 0 < α) (hX : IsHolderRoughPath α T X XX)
    (hY : IsControlled α T X Y Z)
    (hYZ : ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖Y t - Y s - roughIncrement X XX Z Z' s t‖ ≤ C * (t - s) ^ (3 * α))
    (hF : ContDiff ℝ 2 F) (hF' : LocallyLipschitz (fderiv ℝ (fderiv ℝ F))) :
    ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖F (Y t) - F (Y s) -
          (roughIncrement X XX (fun r ↦ (fderiv ℝ F (Y r)).comp (Z r)) (itoDeriv F Y Z Z') s t +
            (1 / 2 : ℝ) • contract2 ((fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s))
              (roughBracket X XX s t))‖ ≤ C * (t - s) ^ (3 * α) := by
  obtain ⟨A, hA⟩ := hY.exists_norm_sub_le hα.le hX.holder
  obtain ⟨B, hB⟩ := hY.remainder
  obtain ⟨K, hK⟩ := hYZ
  have hc : ContinuousOn Y (Icc 0 T) :=
    continuousOn_of_norm_sub_le_mul_rpow hα fun s hs t ht ↦ hA s hs t ht
  have hYc := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨L, hL⟩ := hF'.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hYc.convexJoin (𝕜 := ℝ) hYc)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF.continuous_fderiv two_ne_zero).comp_continuousOn hc)
  obtain ⟨C₂, hC₂⟩ := exists_norm_comp_sub_le_of_locallyLipschitz hα ⟨A, hA⟩ hF'
  obtain ⟨M₂, hM₂⟩ : ∃ M, ∀ s ∈ Icc 0 T, ‖fderiv ℝ (fderiv ℝ F) (Y s)‖ ≤ M :=
    ⟨_, fun s hs ↦ norm_le_norm_zero_add_mul_rpow_of_holder
      (f := fun r ↦ fderiv ℝ (fderiv ℝ F) (Y r)) hα.le hC₂ hs⟩
  obtain ⟨Cx, hCx⟩ := hX.holder
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  obtain ⟨M₀, hM₀⟩ : ∃ M, ∀ s ∈ Icc 0 T, ‖Z s‖ ≤ M :=
    ⟨_, fun s hs ↦ norm_le_norm_zero_add_mul_rpow_of_holder hα.le hCd hs⟩
  refine ⟨L * A ^ 3 / 2 + M₁ * K + (M₂ * B * A + M₂ * (M₀ * Cx) * B) / 2,
    fun s t hs hst ht ↦ ?_⟩
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  rw [roughIncrement_add_contract2_roughBracket hF]
  set p := (t - s) ^ α
  have hp2 : (t - s) ^ (2 * α) = p ^ 2 := by
    rw [mul_comm, Real.rpow_mul (sub_nonneg.2 hst), Real.rpow_two]
  have hp3 : (t - s) ^ (3 * α) = p ^ 3 := by
    rw [mul_comm, Real.rpow_mul (sub_nonneg.2 hst)]
    exact_mod_cast Real.rpow_natCast p 3
  have hA' := hA s hsI t htI
  have hB' := hB s hsI t htI
  have hCx' := hCx s hsI t htI
  have hK' := hK s t hs hst ht
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at hA' hB' hCx'
  rw [hp2] at hB'
  rw [hp3] at hK' ⊢
  have hS := segment_subset_convexJoin (𝕜 := ℝ) (mem_image_of_mem Y hsI)
    (mem_image_of_mem Y htI)
  refine (norm_sub_sub_taylor_le hF L.coe_nonneg (fun z hz ↦ ?_) (hM₁ s hsI) (hM₂ s hsI) hA'
    ((Z s).le_of_opNorm_le_of_le (hM₀ s hsI) hCx') hB' hK').trans_eq (by ring)
  refine (hL.norm_sub_le (hS hz) (hS (left_mem_segment ℝ _ _))).trans ?_
  gcongr
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (Y t)]
  simpa using segment_subset_closedBall_left (Y s) (Y t) hz

/-- The rough integral `Y t = ξ + ∫_0^t Z dX` is controlled by `X` with Gubinelli derivative `Z`,
and its increments are within `O((t - s) ^ (3α))` of the compensated increments. -/
private theorem isControlled_and_exists_norm_sub_le [CompleteSpace W] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hZ : IsControlled α T X Z Z')
    (hY : ∀ t ∈ Icc 0 T, Y t = ξ + roughIntegral X XX Z Z' 0 t) :
    IsControlled α T X Y Z ∧ ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖Y t - Y s - roughIncrement X XX Z Z' s t‖ ≤ C * (t - s) ^ (3 * α) := by
  obtain ⟨C, -, h⟩ := roughIntegral_spec (d := d) (W := W) hα
  obtain ⟨Kx, hKx⟩ := hX.holder
  obtain ⟨Kxx, hKxx⟩ := hX.holder₂
  obtain ⟨Kd, hKd⟩ := hZ.deriv_holder
  obtain ⟨Kr, hKr⟩ := hZ.remainder
  obtain ⟨hadd, hloc, hc⟩ := h hX hKx hKxx hKd hKr
  refine ⟨⟨hc.deriv_holder, ?_⟩, C * (Kx * Kr + Kxx * Kd), fun s t hs hst ht ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hc.remainder
    exact ⟨K, fun s hs t ht ↦ by simpa [hY s hs, hY t ht] using hK s hs t ht⟩
  · have := hloc s t hs hst ht
    rwa [hY t ⟨hs.trans hst, ht⟩, hY s ⟨hs, hst.trans ht⟩, add_sub_add_left_eq_sub,
      hadd 0 s t le_rfl hs hst ht, add_sub_cancel_left, roughIncrement_def, ← sub_sub]

/-- **The Itô formula for a weakly geometric rough path**: the chain rule without correction. Let
`(X, XX)` be a weakly geometric `α`-Hölder rough path on `[0, T]`, `α > 1/3`, let `(Z, Z')` be
controlled by `X` and `Y t = ξ + ∫_0^t Z dX`. For `F` of class `C²` with locally Lipschitz second
derivative, `F(Y t) - F(Y s) = ∫_s^t DF(Y) Z dX` for `0 ≤ s ≤ t ≤ T`, where `DF(Y) Z` has the
Gubinelli derivative `itoDeriv F Y Z Z'`. -/
theorem rough_ito_formula_of_isWeaklyGeometric [CompleteSpace W] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hg : IsWeaklyGeometric T X XX) (hZ : IsControlled α T X Z Z')
    (hY : ∀ t ∈ Icc 0 T, Y t = ξ + roughIntegral X XX Z Z' 0 t)
    (hF : ContDiff ℝ 2 F) (hF' : LocallyLipschitz (fderiv ℝ (fderiv ℝ F)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    F (Y t) - F (Y s) =
      roughIntegral X XX (fun r ↦ (fderiv ℝ F (Y r)).comp (Z r)) (itoDeriv F Y Z Z') s t := by
  obtain ⟨hYc, hYZ⟩ := isControlled_and_exists_norm_sub_le hα hX hZ hY
  obtain ⟨C, hC⟩ := exists_norm_comp_sub_germ_le (by linarith) hX hYc hYZ hF hF'
  rw [roughIntegral_def]
  refine eq_sewing (I := fun s t ↦ F (Y t) - F (Y s)) (γ := 3 * α) (K := C) (by linarith)
    (fun _ _ _ _ _ _ _ ↦ (sub_add_sub_cancel' _ _ _).symm) (fun s t hs hst ht ↦ ?_) hs hst ht
  simpa [isWeaklyGeometric_iff_roughBracket_eq_zero.1 hg s ⟨hs, hst.trans ht⟩ t
    ⟨hs.trans hst, ht⟩] using hC s t hs hst ht

/-- The integrand of the Itô correction is a smooth function of `D²F(Y)` and `Z`. -/
private theorem contDiff_contract2CLM_bilinearComp :
    ContDiff ℝ 1 fun p : (W →L[ℝ] W →L[ℝ] U) × (Vec d →L[ℝ] W) ↦
      contract2CLM (p.1.bilinearComp p.2 p.2) := by
  have heq (B : W →L[ℝ] W →L[ℝ] U) (z : Vec d →L[ℝ] W) : B.bilinearComp z z =
      (((ContinuousLinearMap.compL ℝ (Vec d) W U).flip z).comp B).comp z := by
    ext x y
    simp
  simp only [heq]
  exact contract2CLM.contDiff.comp ((((ContinuousLinearMap.compL ℝ (Vec d) W U).flip.contDiff.comp
    contDiff_snd).clm_comp contDiff_fst).clm_comp contDiff_snd)

/-- The integrand of the Itô correction is a locally Lipschitz function of `(Y, Z)`. -/
private theorem locallyLipschitz_contract2CLM_bilinearComp {D : W → W →L[ℝ] W →L[ℝ] U}
    (hD : LocallyLipschitz D) :
    LocallyLipschitz fun p : W × (Vec d →L[ℝ] W) ↦
      contract2CLM ((D p.1).bilinearComp p.2 p.2) := by
  have h₁ : LocallyLipschitz fun p : W × (Vec d →L[ℝ] W) ↦ (D p.1, p.2) :=
    (hD.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk LipschitzWith.prod_snd.locallyLipschitz
  have h₂ := (contDiff_contract2CLM_bilinearComp (d := d) (W := W) (U := U)).locallyLipschitz
  have h := h₂.comp h₁
  exact h

/-- The Young integral of the Itô correction: it is additive and within `O((t - s) ^ (3α))` of
its germ. -/
private theorem youngIntegral_roughBracket_spec [CompleteSpace U] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hY : IsControlled α T X Y Z)
    (hF' : LocallyLipschitz (fderiv ℝ (fderiv ℝ F))) :
    let I := youngIntegral (roughBracket X XX 0)
      (fun r ↦ contract2CLM ((fderiv ℝ (fderiv ℝ F) (Y r)).bilinearComp (Z r) (Z r)))
    (∀ s u t, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T → I s t = I s u + I u t) ∧
      ∃ C, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖I s t - contract2 ((fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s))
          (roughBracket X XX s t)‖ ≤ C * (t - s) ^ (3 * α) := by
  have hα0 : 0 < α := by linarith
  have hadd {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      roughBracket X XX 0 t - roughBracket X XX 0 s = roughBracket X XX s t :=
    sub_eq_of_eq_add' (roughBracket_add_adjacent
      (hX.chen 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs t ht)).symm
  obtain ⟨Cb, hCb⟩ := hX.exists_norm_roughBracket_le
  obtain ⟨C₁, h₁⟩ := exists_holderOnWith_of_exists_norm_sub_le (f := roughBracket X XX 0)
    (S := Icc 0 T) (r := (2 * α).toNNReal) ⟨Cb, fun s hs t ht ↦ by
      rw [hadd hs ht, Real.coe_toNNReal _ (by positivity)]
      exact hCb s hs t ht⟩
  obtain ⟨A, hA⟩ := hY.exists_norm_sub_le hα0.le hX.holder
  obtain ⟨B, hB⟩ := hY.deriv_holder
  -- the integrand is a locally Lipschitz function of the Hölder path `(Y, Z)`
  have hYZ := exists_norm_comp_sub_le_of_locallyLipschitz (f := fun r ↦ (Y r, Z r)) hα0
    ⟨max A B, fun s hs t ht ↦ by
      rw [Prod.mk_sub_mk, Prod.norm_mk]
      exact max_le ((hA s hs t ht).trans (by gcongr; exact le_max_left _ _))
        ((hB s hs t ht).trans (by gcongr; exact le_max_right _ _))⟩
    (locallyLipschitz_contract2CLM_bilinearComp hF')
  rw [← Real.coe_toNNReal α hα0.le] at hYZ
  obtain ⟨C₂, h₂⟩ := exists_holderOnWith_of_exists_norm_sub_le hYZ
  have hexp : ((2 * α).toNNReal : ℝ) + α.toNNReal = 3 * α := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hα0.le]
    ring
  obtain ⟨h₃, h₄⟩ := youngIntegral_holder (by rw [hexp]; linarith) h₁ h₂
  refine ⟨h₃, C₁ * C₂ / (1 - 2 ^ (1 - 3 * α)), fun s t hs hst ht ↦ ?_⟩
  have := h₄ s t hs hst ht
  rwa [hadd ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩, hexp, contract2CLM_apply] at this

/-- **The Itô formula for rough integrals.** Let `(X, XX)` be an `α`-Hölder rough path on `[0, T]`,
`α > 1/3`, let `(Z, Z')` be controlled by `X` and `Y t = ξ + ∫_0^t Z dX`. For `F` of class `C²` with
locally Lipschitz second derivative and `0 ≤ s ≤ t ≤ T`,
`F(Y t) - F(Y s) = ∫_s^t DF(Y) Z dX + ½ ∫_s^t D²F(Y)(Z ·, Z ·) d[X]`: a rough integral, whose
integrand has the Gubinelli derivative `itoDeriv F Y Z Z'`, and a Young integral against the bracket
`r ↦ [X]_{0,r}`. -/
theorem rough_ito_formula [CompleteSpace W] [CompleteSpace U] (hα : 1 / 3 < α)
    (hX : IsHolderRoughPath α T X XX) (hZ : IsControlled α T X Z Z')
    (hY : ∀ t ∈ Icc 0 T, Y t = ξ + roughIntegral X XX Z Z' 0 t)
    (hF : ContDiff ℝ 2 F) (hF' : LocallyLipschitz (fderiv ℝ (fderiv ℝ F)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    F (Y t) - F (Y s) =
      roughIntegral X XX (fun r ↦ (fderiv ℝ F (Y r)).comp (Z r)) (itoDeriv F Y Z Z') s t +
        (1 / 2 : ℝ) • youngIntegral (roughBracket X XX 0)
          (fun r ↦ contract2CLM ((fderiv ℝ (fderiv ℝ F) (Y r)).bilinearComp (Z r) (Z r))) s t := by
  obtain ⟨hYc, hYZ⟩ := isControlled_and_exists_norm_sub_le hα hX hZ hY
  obtain ⟨C, hC⟩ := exists_norm_comp_sub_germ_le (by linarith) hX hYc hYZ hF hF'
  obtain ⟨hadd, C', hC'⟩ := youngIntegral_roughBracket_spec hα hX hYc hF'
  set J := youngIntegral (roughBracket X XX 0)
    (fun r ↦ contract2CLM ((fderiv ℝ (fderiv ℝ F) (Y r)).bilinearComp (Z r) (Z r)))
  rw [← sub_eq_iff_eq_add, roughIntegral_def]
  refine eq_sewing (I := fun s t ↦ F (Y t) - F (Y s) - (1 / 2 : ℝ) • J s t) (γ := 3 * α)
    (K := C + 1 / 2 * C') (by linarith) (fun s u t hs hsu hut ht ↦ ?_)
    (fun s t hs hst ht ↦ ?_) hs hst ht
  · rw [hadd s u t hs hsu hut ht, smul_add]
    abel
  · have h₁ := hC s t hs hst ht
    have h₂ := hC' s t hs hst ht
    set G := roughIncrement X XX (fun r ↦ (fderiv ℝ F (Y r)).comp (Z r)) (itoDeriv F Y Z Z') s t
    set c := contract2 ((fderiv ℝ (fderiv ℝ F) (Y s)).bilinearComp (Z s) (Z s))
      (roughBracket X XX s t)
    calc ‖F (Y t) - F (Y s) - (1 / 2 : ℝ) • J s t - G‖
        = ‖(F (Y t) - F (Y s) - (G + (1 / 2 : ℝ) • c)) - (1 / 2 : ℝ) • (J s t - c)‖ := by
          congr 1
          module
      _ ≤ C * (t - s) ^ (3 * α) + 1 / 2 * (C' * (t - s) ^ (3 * α)) := by
          refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          gcongr
      _ = _ := by ring

end TauCeti
