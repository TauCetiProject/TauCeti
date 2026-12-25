/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedDescent
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Disc pullbacks at the level-one elliptic points

For `z ∈ ℍ`, the weight-`k` disc pullback of `f` is
`w ↦ (1 - w) ^ (-k) • f ((z - conj z * w) / (1 - w))`.

If an element of `SL(2, ℝ)` fixes `z` and `f` satisfies its weight-`k` transformation law, this
pullback transforms by a constant character. Its Taylor support therefore lies in one congruence
class. The general fixed-point theorem is specialized here to the level-one stabilizers `S` at
`i` and `S * T` at `ρ`; consequently the final divisibility statements concern only level one.

The factor removed by `UpperHalfPlane.discPullback` is the same untwisting factor used by
`Subgroup.LinearizingCoordinate.automorphyUntwist` in the general elliptic-descent API.

## References

* H. Larson and G. Smith, *Congruence Properties of Taylor Coefficients of Modular Forms*,
  arXiv:1406.2999v1, equation (1) and Example 1.4.
-/

public section

noncomputable section

open Complex Filter Matrix.SpecialLinearGroup Metric ModularGroup UpperHalfPlane
open scoped ComplexConjugate Manifold MatrixGroups ModularForm Topology

namespace UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The weight-`k` pullback of a function on the upper half-plane along the inverse disc
coordinate centred at `z`. -/
public noncomputable def discPullback (z : ℍ) (k : ℤ) (f : ℍ → E) (w : ℂ) : E :=
  (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)))

theorem discPullback_def (z : ℍ) (k : ℤ) (f : ℍ → E) (w : ℂ) :
    z.discPullback k f w =
      (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w))) :=
  by rw [discPullback]

@[simp]
theorem discPullback_zero (z : ℍ) (k : ℤ) : z.discPullback k (0 : ℍ → E) = 0 := by
  funext w
  simp [discPullback]

/-- The disc pullback of a holomorphic function is analytic at the centre of the disc. -/
theorem analyticAt_discPullback_zero [CompleteSpace E] (z : ℍ) (k : ℤ) (f : ℍ → E)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) : AnalyticAt ℂ (z.discPullback k f) 0 := by
  let q : ℂ → ℂ := fun w ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w)
  have hq : AnalyticAt ℂ q 0 :=
    analyticOnNhd_discCoordinateHomeomorph_symm z 0 (by simp [Metric.mem_ball])
  have hq0 : q 0 = (z : ℂ) := by simp [q]
  have hF : AnalyticAt ℂ (fun w ↦ f (ofComplex (q w))) 0 := by
    have hfq := (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf
      (show 0 < (q 0).im by rw [hq0]; exact z.im_pos)).comp hq
    simpa only [Function.comp_def] using hfq
  have hp : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (-k)) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simp)
  rw [show z.discPullback k f = fun w ↦
      (1 - w) ^ (-k) • f (ofComplex (((z : ℂ) - conj (z : ℂ) * w) / (1 - w))) by
    funext w
    rw [discPullback_def]]
  have h := hp.smul hF
  rw [show (fun w : ℂ ↦ (1 - w) ^ (-k)) • (fun w ↦ f (ofComplex (q w))) =
      fun w ↦ (1 - w) ^ (-k) • f (ofComplex (q w)) by rfl] at h
  simpa only [q] using h

/-- At a point represented by its disc coordinate, the disc pullback is a fixed nonzero scalar
times the untwisted local section `((τ : ℂ) - conj z) ^ k • f τ`. -/
theorem discPullback_discCoordinate (z τ : ℍ) (k : ℤ) (f : ℍ → E) :
    z.discPullback k f (discCoordinate z τ) =
      ((z : ℂ) - conj (z : ℂ)) ^ (-k) •
        (((τ : ℂ) - conj (z : ℂ)) ^ k • f τ) := by
  have hτ : (τ : ℂ) - conj (z : ℂ) ≠ 0 := coe_sub_conj_ne_zero z τ
  have hnorm := norm_discCoordinate_lt_one z τ
  have hinv :
      ofComplex (((z : ℂ) - conj (z : ℂ) * discCoordinate z τ) /
        (1 - discCoordinate z τ)) = τ := by
    rw [ofComplex_discCoordinateInv z hnorm]
    have hm : Complex.UnitDisc.mk (discCoordinate z τ) hnorm = discCoordinateHomeomorph z τ := by
      apply Subtype.ext
      exact (coe_discCoordinateHomeomorph_apply z τ).symm
    rw [hm]
    exact (discCoordinateHomeomorph z).symm_apply_apply τ
  rw [discPullback, hinv, discCoordinate_def]
  have hone : 1 - (((τ : ℂ) - (z : ℂ)) / ((τ : ℂ) - conj (z : ℂ))) =
      ((z : ℂ) - conj (z : ℂ)) / ((τ : ℂ) - conj (z : ℂ)) := by
    field_simp
    ring
  rw [hone, div_zpow]
  simp only [zpow_neg, smul_smul]
  congr 1
  simp only [div_eq_mul_inv, inv_inv]

/-- A fixed element acts on the disc pullback by the constant weight character. This packages
the common fixed-point algebra used by all elliptic-point specializations. -/
theorem discPullback_discCoordinate_smul {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z)
    {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ) (τ : ℍ) :
    z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * discCoordinate z τ) =
      denom (mapGL ℝ g) z ^ k • z.discPullback k f (discCoordinate z τ) := by
  let c := denom (mapGL ℝ g) z
  let D := denom (mapGL ℝ g) τ
  have hD : D ≠ 0 := denom_ne_zero _ _
  have hcoord : discCoordinate z (g • τ) = c ^ (-2 : ℤ) * discCoordinate z τ := by
    rw [discCoordinate_specialLinearGroup_smul_of_smul_eq_self hg]
    have hmap : mapGL ℝ g = toGL g := by
      ext i j
      simp [mapGL_coe_matrix]
    rw [← hmap]
    rw [Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hg]
    change c⁻¹ / c * discCoordinate z τ = c ^ (-2 : ℤ) * discCoordinate z τ
    rw [div_eq_mul_inv]
    norm_num [zpow_neg, pow_two, mul_inv_rev]
  rw [← hcoord, discPullback_discCoordinate, discPullback_discCoordinate, hf]
  have hdisp := coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hg τ
  have hscalar : (((g • τ : ℍ) : ℂ) - conj (z : ℂ)) ^ k * D ^ k =
      c ^ k * ((τ : ℂ) - conj (z : ℂ)) ^ k := by
    rw [hdisp, mul_zpow, mul_zpow, inv_zpow']
    change ((τ : ℂ) - conj (z : ℂ)) ^ k * D ^ (-k) * c ^ k * D ^ k = _
    calc
      _ = ((τ : ℂ) - conj (z : ℂ)) ^ k * c ^ k * (D ^ (-k) * D ^ k) := by ring
      _ = c ^ k * ((τ : ℂ) - conj (z : ℂ)) ^ k := by
        rw [zpow_neg_mul_zpow_self k hD]
        ring
  simp only [smul_smul]
  congr 1
  rw [hscalar]
  ring

/-- The pointwise fixed-element character law, expressed on the whole open unit disc. -/
theorem discPullback_smul {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * w) =
      denom (mapGL ℝ g) z ^ k • z.discPullback k f w := by
  let τ := (discCoordinateHomeomorph z).symm (Complex.UnitDisc.mk w hw)
  have hwτ : discCoordinate z τ = w := by
    simpa only [τ, Complex.UnitDisc.coe_mk] using
      discCoordinate_discCoordinateHomeomorph_symm z (Complex.UnitDisc.mk w hw)
  simpa only [hwτ] using discPullback_discCoordinate_smul hg hf τ

/-- The germ form of `UpperHalfPlane.discPullback_smul`. -/
theorem discPullback_eventuallyEq_smul {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z)
    {k : ℤ} {f : ℍ → E}
    (hf : ∀ τ : ℍ, f (g • τ) = denom (mapGL ℝ g) τ ^ k • f τ) :
    (fun w ↦ z.discPullback k f (denom (mapGL ℝ g) z ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ denom (mapGL ℝ g) z ^ k • z.discPullback k f w := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  exact discPullback_smul hg hf (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

end UpperHalfPlane

namespace TauCeti

private lemma denom_S_I : denom (mapGL ℝ S) UpperHalfPlane.I = Complex.I := by
  simp [denom, coe_S, mapGL_coe_matrix]

private lemma denom_S_mul_T_ρ : denom (mapGL ℝ (S * T)) ρ = ρ + 1 := by
  simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The disc pullback at `i` transforms under `S` by the weight character. -/
theorem discPullback_I_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) :
    (fun w ↦ UpperHalfPlane.I.discPullback k f (-w)) =ᶠ[𝓝 0]
      fun w ↦ Complex.I ^ k • UpperHalfPlane.I.discPullback k f w := by
  let sR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) S
  have hGL : mapGL ℝ sR = mapGL ℝ S := by
    ext i j
    simp [sR, mapGL_coe_matrix]
  have hfix : sR • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [MulAction.compHom_smul_def, hGL]
    exact stabilizer_I.mpr (by simp)
  have hslashR : f ∣[k] mapGL ℝ sR = f := by
    rw [hGL]
    exact hslash
  have hlaw := (Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff sR k f).mp hslashR
  simpa only [hGL, denom_S_I,
    show Complex.I ^ (-2 : ℤ) = -1 by norm_num [Complex.I_sq],
    neg_one_mul] using UpperHalfPlane.discPullback_eventuallyEq_smul hfix hlaw

/-- The disc pullback at `ρ` transforms under `S * T` by the weight character. -/
theorem discPullback_ρ_eventuallyEq_smul {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) :
    (fun w ↦ (ρ : ℍ).discPullback k f ((ρ + 1 : ℂ) ^ (-2 : ℤ) * w)) =ᶠ[𝓝 0]
      fun w ↦ (ρ + 1 : ℂ) ^ k • (ρ : ℍ).discPullback k f w := by
  let stR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (S * T)
  have hGL : mapGL ℝ stR = mapGL ℝ (S * T) := by
    ext i j
    simp [stR, mapGL_coe_matrix]
  have hfix : stR • ρ = ρ := by
    rw [MulAction.compHom_smul_def, hGL]
    exact stabilizer_ρ.mpr (by simp)
  have hslashR : f ∣[k] mapGL ℝ stR = f := by
    rw [hGL]
    exact hslash
  have hlaw := (Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff stR k f).mp hslashR
  simpa only [hGL, denom_S_mul_T_ρ] using
    UpperHalfPlane.discPullback_eventuallyEq_smul hfix hlaw

/-- The `n`-th disc-pullback coefficient at `i` vanishes when its rotation character and weight
character differ. -/
theorem iteratedDeriv_discPullback_I_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) {n : ℕ} (hn : (-1 : ℂ) ^ n ≠ Complex.I ^ k) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 := by
  apply iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (show (fun u ↦ UpperHalfPlane.I.discPullback k f ((-1 : ℂ) * u)) =ᶠ[𝓝 0]
      fun u ↦ Complex.I ^ k • UpperHalfPlane.I.discPullback k f u by
        simpa only [neg_one_mul] using discPullback_I_eventuallyEq_smul hslash) hn

/-- **Disc-pullback support at `i`.** The `n`-th coefficient of a function satisfying the
weight-`k` `S`-slash equation vanishes if `4 ∤ k - 2n`. -/
theorem iteratedDeriv_discPullback_I_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ S = f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 := by
  apply iteratedDeriv_discPullback_I_eq_zero_of_pow_ne hslash
  intro heq
  have heqz : Complex.I ^ (2 * (n : ℤ)) = Complex.I ^ k := by
    rw [← heq, show (-1 : ℂ) = Complex.I ^ (2 : ℤ) by norm_num [Complex.I_sq],
      ← zpow_natCast, ← zpow_mul]
  have hroot : Complex.I ^ (2 * (n : ℤ) - k) = 1 := by
    rw [zpow_sub₀ (Complex.isPrimitiveRoot_I.ne_zero (by norm_num)), heqz,
      div_self (zpow_ne_zero _ Complex.I_ne_zero)]
  have hd := (Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd _).mp hroot
  apply hn
  rcases hd with ⟨c, hc⟩
  exact ⟨-c, by linear_combination -hc⟩

/-- The `n`-th disc-pullback coefficient at `ρ` vanishes when its rotation character and weight
character differ. -/
theorem iteratedDeriv_discPullback_ρ_eq_zero_of_pow_ne {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) {n : ℕ}
    (hn : (((ρ : ℂ) + 1) ^ (-2 : ℤ)) ^ n ≠ ((ρ : ℂ) + 1) ^ k) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 :=
  iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne
    (discPullback_ρ_eventuallyEq_smul hslash) hn

/-- **Disc-pullback support at `ρ`.** The `n`-th coefficient of a function satisfying the
weight-`k` `(S * T)`-slash equation vanishes if `6 ∤ k + 2n`. -/
theorem iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hslash : f ∣[k] mapGL ℝ (S * T) = f) {n : ℕ}
    (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 := by
  apply iteratedDeriv_discPullback_ρ_eq_zero_of_pow_ne hslash
  intro heq
  have heqz : ((ρ : ℂ) + 1) ^ (-2 * (n : ℤ)) = ((ρ : ℂ) + 1) ^ k := by
    rw [← heq, ← zpow_natCast, ← zpow_mul]
  have hroot : ((ρ : ℂ) + 1) ^ (-2 * (n : ℤ) - k) = 1 := by
    rw [zpow_sub₀ (isPrimitiveRoot_ρ_add_one.ne_zero (by norm_num)), heqz,
      div_self (zpow_ne_zero _ (isPrimitiveRoot_ρ_add_one.ne_zero (by norm_num)))]
  have hd := (isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd _).mp hroot
  apply hn
  rcases hd with ⟨c, hc⟩
  exact ⟨-c, by linear_combination -hc⟩

/-- The level-one weak-form wrapper for disc-pullback support at `i`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(4 : ℤ) ∣ k - 2 * (n : ℤ)) :
    iteratedDeriv n (UpperHalfPlane.I.discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_I_eq_zero_of_not_dvd
    (hf.slash_eq S (by simp)) hn

/-- The level-one weak-form wrapper for disc-pullback support at `ρ`. -/
theorem IsWeakForm.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) {n : ℕ} (hn : ¬(6 : ℤ) ∣ k + 2 * (n : ℤ)) :
    iteratedDeriv n ((ρ : ℍ).discPullback k f) 0 = 0 :=
  _root_.TauCeti.iteratedDeriv_discPullback_ρ_eq_zero_of_not_dvd
    (hf.slash_eq (S * T) (by simp)) hn

end TauCeti

end
