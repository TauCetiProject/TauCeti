/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic

/-!
# Optimal Fourier multiplier bounds

The extended multiplier norm is the infimum of all finite bounds on inverse transforms of
integrable frequency data whose inverse transforms belong to `Lᵖ`. It is infinite when no bound
exists. Every finite upper bound on this infimum is itself admissible. Addition requires `1 ≤ p`,
and composition requires both multiplier norms to be finite. The fibres are complex Banach
spaces; neither Hilbert structure nor reflexivity is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- The optimal Fourier multiplier bound, with value infinity when there is no finite bound. -/
def fourierMultiplierNorm (p : ℝ≥0∞) (m : V → X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // FourierMultiplierBound p m C}, (C.val : ℝ≥0∞)

variable {p : ℝ≥0∞} {m n : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- The infimum characterization of the multiplier norm. -/
theorem fourierMultiplierNorm_def : fourierMultiplierNorm p m =
    ⨅ C : {C : ℝ≥0 // FourierMultiplierBound p m C}, (C.val : ℝ≥0∞) := (rfl)

/-- An admissible bound bounds the optimal multiplier norm. -/
theorem FourierMultiplierBound.norm_le (h : FourierMultiplierBound p m C) :
    fourierMultiplierNorm p m ≤ C := by
  rw [fourierMultiplierNorm_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- A lower bound on the multiplier norm can be checked on all admissible constants. -/
theorem le_fourierMultiplierNorm_iff {b : ℝ≥0∞} : b ≤ fourierMultiplierNorm p m ↔
    ∀ C : ℝ≥0, FourierMultiplierBound p m C → b ≤ C := by
  simp only [fourierMultiplierNorm_def, le_iInf_iff, Subtype.forall]

/-- A finite constant bounds the multiplier norm exactly when it is admissible. In particular,
a finite optimal multiplier norm is attained. -/
-- The attainment argument follows `TauCeti.UMD.cubeBound_iff_beta_le`, using finiteness
-- of the input seminorm of each core test.
theorem fourierMultiplierBound_iff_norm_le : FourierMultiplierBound p m C ↔
    fourierMultiplierNorm p m ≤ C := by
  refine ⟨FourierMultiplierBound.norm_le, fun h ↦ ?_⟩
  have hlt : fourierMultiplierNorm p m < ∞ := h.trans_lt ENNReal.coe_lt_top
  rw [fourierMultiplierNorm_def] at hlt
  obtain ⟨D, _⟩ := iInf_lt_iff.mp hlt
  have : Nonempty {D : ℝ≥0 // FourierMultiplierBound p m D} := ⟨D⟩
  refine fourierMultiplierBound_iff.2
    ⟨D.property.isFourierSymbol, fun a ha hap ↦ ⟨(D.property.memLp_and_eLpNorm_le ha hap).1, ?_⟩⟩
  calc
    _ ≤ fourierMultiplierNorm p m * eLpNorm (𝓕⁻ a) p volume := by
      rw [fourierMultiplierNorm_def, ENNReal.iInf_mul (by simp [hap.eLpNorm_ne_top])]
      exact le_iInf fun K ↦ (K.property.memLp_and_eLpNorm_le ha hap).2
    _ ≤ C * eLpNorm (𝓕⁻ a) p volume := by gcongr

/-- The nonnegative real value of a finite multiplier norm is an admissible bound. -/
theorem fourierMultiplierBound_norm_toNNReal (h : fourierMultiplierNorm p m ≠ ∞) :
    FourierMultiplierBound p m (fourierMultiplierNorm p m).toNNReal := by
  rw [fourierMultiplierBound_iff_norm_le, ENNReal.coe_toNNReal h]

/-- Finiteness of the multiplier norm is equivalent to existence of a finite bound. -/
theorem fourierMultiplierNorm_ne_top_iff : fourierMultiplierNorm p m ≠ ∞ ↔
    ∃ C : ℝ≥0, FourierMultiplierBound p m C :=
  ⟨fun h ↦ ⟨_, fourierMultiplierBound_norm_toNNReal h⟩,
    fun ⟨_, h⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top h.norm_le⟩

/-- Almost-everywhere equal symbols have equal multiplier norms. -/
theorem fourierMultiplierNorm_congr (hmn : m =ᵐ[volume] n) :
    fourierMultiplierNorm p m = fourierMultiplierNorm p n := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.2 fun C h ↦ (h.congr hmn.symm).norm_le
  · exact le_fourierMultiplierNorm_iff.2 fun C h ↦ (h.congr hmn).norm_le

/-- The zero multiplier has norm zero at every exponent. -/
@[simp]
theorem fourierMultiplierNorm_zero : fourierMultiplierNorm p (0 : V → X →L[ℂ] Y) = 0 :=
  le_antisymm (by simpa only [ENNReal.coe_zero] using
    (fourierMultiplierBound_zero (p := p) (V := V) (X := X) (Y := Y) (C := 0)).norm_le) zero_le

/-- Subadditivity of the Fourier multiplier norm for `1 ≤ p`, including the infinite exponent. -/
theorem fourierMultiplierNorm_add_le (hp : 1 ≤ p) (m n : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (m + n) ≤ fourierMultiplierNorm p m + fourierMultiplierNorm p n := by
  rw [fourierMultiplierNorm_def (m := m), fourierMultiplierNorm_def (m := n)]
  refine ENNReal.le_iInf_add_iInf fun C D ↦ ?_
  simpa only [ENNReal.coe_add] using (C.property.add D.property hp).norm_le

/-- The multiplier norm is homogeneous under complex scalar multiplication. -/
@[simp]
theorem fourierMultiplierNorm_smul (c : ℂ) (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (c • m) = ‖c‖ₑ * fourierMultiplierNorm p m := by
  by_cases hc : c = 0
  · simp [hc]
  have hscale (d : ℂ) (hd : d ≠ 0) (k : V → X →L[ℂ] Y) :
      fourierMultiplierNorm p (d • k) ≤ ‖d‖ₑ * fourierMultiplierNorm p k := by
    rw [fourierMultiplierNorm_def (m := k),
      ENNReal.mul_iInf_of_ne (by simpa using hd) (by simp)]
    refine le_iInf fun C ↦ ?_
    simpa only [ENNReal.coe_mul, eNorm_eq_nnNorm] using (C.property.smul d).norm_le
  refine le_antisymm (hscale c hc m) ?_
  have h := hscale c⁻¹ (inv_ne_zero hc) (c • m)
  simp only [inv_smul_smul₀ hc, eNorm_inv hc] at h
  calc
    ‖c‖ₑ * fourierMultiplierNorm p m ≤
        ‖c‖ₑ * (‖c‖ₑ⁻¹ * fourierMultiplierNorm p (c • m)) := mul_le_mul_right h _
    _ = fourierMultiplierNorm p (c • m) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using hc) (by simp), one_mul]

/-- Negating a symbol preserves its multiplier norm. -/
@[simp]
theorem fourierMultiplierNorm_neg (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (-m) = fourierMultiplierNorm p m := by
  simpa using fourierMultiplierNorm_smul (p := p) (-1) m

/-- The triangle inequality for the multiplier norm of a difference when `1 ≤ p`. -/
theorem fourierMultiplierNorm_sub_le (hp : 1 ≤ p) (m n : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (m - n) ≤ fourierMultiplierNorm p m + fourierMultiplierNorm p n := by
  simpa only [sub_eq_add_neg, fourierMultiplierNorm_neg] using
    fourierMultiplierNorm_add_le hp m (-n)

/-- Submultiplicativity for composable symbols with finite multiplier norms. No restriction on
the exponent is needed for the composition rule. -/
theorem fourierMultiplierNorm_comp_le (m : V → X →L[ℂ] Y) (n : V → Y →L[ℂ] Z)
    (hm : fourierMultiplierNorm p m ≠ ∞) (hn : fourierMultiplierNorm p n ≠ ∞) :
    fourierMultiplierNorm p (fun ξ ↦ (n ξ).comp (m ξ)) ≤
      fourierMultiplierNorm p n * fourierMultiplierNorm p m := by
  obtain ⟨C, hC⟩ := fourierMultiplierNorm_ne_top_iff.mp hm
  obtain ⟨D, hD⟩ := fourierMultiplierNorm_ne_top_iff.mp hn
  rw [fourierMultiplierNorm_def (m := n), fourierMultiplierNorm_def (m := m)]
  refine ENNReal.le_iInf_mul_iInf ⟨⟨D, hD⟩, ENNReal.coe_ne_top⟩
    ⟨⟨C, hC⟩, ENNReal.coe_ne_top⟩ fun D C ↦ ?_
  simpa only [ENNReal.coe_mul] using (D.property.comp C.property).norm_le

/-- Composing a symbol on both sides with bounded operators between Banach fibres multiplies its
multiplier norm by at most the operator norms of the outer factors. -/
theorem fourierMultiplierNorm_comp_comp_le {X' Y' : Type*} [NormedAddCommGroup X']
    [NormedSpace ℂ X'] [CompleteSpace X'] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    [CompleteSpace Y'] (A : X' →L[ℂ] X) (B : Y →L[ℂ] Y') (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ ↦ B.comp ((m ξ).comp A)) ≤
      ‖B‖ₑ * fourierMultiplierNorm p m * ‖A‖ₑ := by
  by_cases hm : fourierMultiplierNorm p m = ∞
  · by_cases hBA : B = 0 ∨ A = 0
    · rcases hBA with rfl | rfl <;> simp [← Pi.zero_def]
    · push Not at hBA
      rw [hm, ENNReal.mul_top (by simpa [eNorm_eq_nnNorm] using hBA.1),
        ENNReal.top_mul (by simpa [eNorm_eq_nnNorm] using hBA.2)]
      exact le_top
  · simpa [ENNReal.coe_toNNReal hm, eNorm_eq_nnNorm, mul_assoc] using
      ((B.fourierMultiplierBound_const (V := V) (p := p)).comp
        ((fourierMultiplierBound_norm_toNNReal hm).comp
          (A.fourierMultiplierBound_const (V := V) (p := p)))).norm_le

/-- **Conjugation by isometric isomorphisms of the fibres preserves the multiplier norm.** For
`e : X ≃ₗᵢ X'` and `f : Y ≃ₗᵢ Y'`, the symbol `ξ ↦ f ∘ m ξ ∘ e⁻¹` between `X'` and `Y'` has the
same multiplier norm as `m`. -/
theorem fourierMultiplierNorm_conj {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℂ X']
    [CompleteSpace X'] [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] [CompleteSpace Y']
    (e : X ≃ₗᵢ[ℂ] X') (f : Y ≃ₗᵢ[ℂ] Y') (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ ↦ (f.toContinuousLinearEquiv : Y →L[ℂ] Y').comp
      ((m ξ).comp (e.symm.toContinuousLinearEquiv : X' →L[ℂ] X))) = fourierMultiplierNorm p m := by
  -- Linear isometries are contractions, so the general bound has both outer factors at most one.
  have hle {r s : ℝ≥0} (hr : (r : ℝ) ≤ 1) (hs : (s : ℝ) ≤ 1) (N : ℝ≥0∞) :
      (r : ℝ≥0∞) * N * s ≤ N := by
    simpa using mul_le_mul' (mul_le_mul_left (by exact_mod_cast hr : (r : ℝ≥0∞) ≤ 1) N)
      (by exact_mod_cast hs : (s : ℝ≥0∞) ≤ 1)
  refine le_antisymm ((fourierMultiplierNorm_comp_comp_le _ _ m).trans
    (hle (by exact LinearIsometry.norm_toContinuousLinearMap_le _)
      (by exact LinearIsometry.norm_toContinuousLinearMap_le _) _)) ?_
  convert (fourierMultiplierNorm_comp_comp_le (p := p) (e.toContinuousLinearEquiv : X →L[ℂ] X')
    (f.symm.toContinuousLinearEquiv : Y' →L[ℂ] Y) _).trans
    (hle (by exact LinearIsometry.norm_toContinuousLinearMap_le _)
      (by exact LinearIsometry.norm_toContinuousLinearMap_le _) _) using 3 with ξ
  ext x
  simp

/-- The multiplier norm of a scalar symbol `m • id` is the same on isometrically isomorphic
fibres. -/
theorem fourierMultiplierNorm_smul_id_congr {X' : Type*} [NormedAddCommGroup X']
    [NormedSpace ℂ X'] [CompleteSpace X'] (e : X ≃ₗᵢ[ℂ] X') (m : V → ℂ) :
    fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X') =
      fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) := by
  rw [← fourierMultiplierNorm_conj e e]
  refine congrArg (fourierMultiplierNorm p) (funext fun ξ ↦ ContinuousLinearMap.ext fun x ↦ ?_)
  simp

/-- **Scalar symbols on complemented subspaces.** If `R ∘ J = id_X` for bounded operators
`J : X → X'` and `R : X' → X`, then the multiplier norm of a scalar symbol `m • id` on the fibre
`X` is at most `‖R‖ ‖J‖` times its multiplier norm on the fibre `X'`. In particular a scalar
multiplier norm does not increase on passing to a contractively complemented subspace. -/
theorem fourierMultiplierNorm_smul_id_le_of_comp_eq_id {X' : Type*} [NormedAddCommGroup X']
    [NormedSpace ℂ X'] [CompleteSpace X'] (J : X →L[ℂ] X') (R : X' →L[ℂ] X)
    (hRJ : R ∘L J = ContinuousLinearMap.id ℂ X) (m : V → ℂ) :
    fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) ≤
      ‖R‖ₑ * fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X') * ‖J‖ₑ := by
  convert fourierMultiplierNorm_comp_comp_le (p := p) J R
    (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X') using 3 with ξ
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_smul,
    hRJ]

end TauCeti
