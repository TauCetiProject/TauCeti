/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.KernelBound
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramFiber
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.StandardPosition
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# The open cell bound

Let the frame Gram matrix `Z` of `γ` have positive discriminant `g`, and let `y` and `γ⁻¹ y` lie in
the frame box of size `ρ ≥ b`. Every `γ` in the open cell is `s γ_Z t⁻¹` with `s` in the Bessel
subgroup and `t` fixing the frame, so the kernel bound at the Gram section at the scale
`M = ρ ^ (9 (ϱ + 1)) / g` gives (`TauCeti.BesselSystem.IsOpenCellBound`) a compact set, a
measurable family of shifts `t(x)` fixing the frame, and a finite measure of mass at most
`TauCeti.besselPairingBoundSq` that bound the kernels `W(γ t(x) z) ⊗ conj W(t(x) z)` on average.

## Main results

* `TauCeti.exists_mul_eq_mul_besselGramSection_mul`: reduction to the Gram section.
* `TauCeti.BesselSystem.IsOpenCellBound`, `TauCeti.besselPairingBoundSq`: the bound.
* `TauCeti.BesselSystem.exists_isOpenCellBound`: SM 3.12 (b).

## References

* Adapted from `New.exists_mul_eq_mul_gramSection_mul`, `New.gramDiscReal_le_pow`,
  `New.le_pow_div_gramDiscReal`, `New.BesselSystem.IsOpenCellBound` and
  `New.BesselSystem.exists_isOpenCellBound`
  in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory TauCeti.Matrix ComplexConjugate ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- **Reduction to the Gram section.** If the frame Gram matrix `Z` of `γ` lies in the open cell,
there are `s` in the Bessel subgroup and a continuous map `t` from `U⁰ × U(κ)` into the frame fixer
with `γ t(u, h) = s γ_Z (u ι(h))⁻¹`. -/
theorem exists_mul_eq_mul_besselGramSection_mul (k : κ) {γ : G}
    (hγ : frameGram T₁ mat(γ) ∈ besselOpenCell ℂ ϱ) :
    ∃ s ∈ besselS ϱ T₁, ∃ t : besselU0 ϱ T₁ × unitaryGroup κ ℂ → G,
      Continuous t ∧ (∀ x, t x ∈ frameFixingSubgroup ϱ T₁) ∧
      ∀ x, γ * t x = s * (besselGramSection k (frameGram T₁ mat(γ)) *
        (x.1.val * splitInclusion ϱ 1 x.2)⁻¹) := by
  have hZ : frameGram T₁ mat(besselGramSection k (frameGram T₁ mat(γ))) = frameGram T₁ mat(γ) :=
    frameGram_besselGramSection k hγ
  obtain ⟨a, ha, c, hc, hγeq⟩ := (frameGram_eq_iff_exists_mul_mul_of_mem_besselOpenCell
    (besselGramSection k (frameGram T₁ mat(γ))) γ (hZ.symm ▸ hγ)).1 hZ
  refine ⟨a, frameFixingSubgroup_le_besselS ha,
    fun x ↦ c⁻¹ * (x.1.val * splitInclusion ϱ 1 x.2)⁻¹,
    continuous_const.mul (((continuous_subtypeVal.comp continuous_fst).mul
      ((continuous_splitInclusion ϱ (1 : ℂ)).comp continuous_snd)).inv),
    fun x ↦ Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) (Subgroup.inv_mem _
      (Subgroup.mul_mem _ (besselU0_le_frameFixingSubgroup _ _ x.1.prop)
        (splitInclusion_mem_frameFixingSubgroup 1 x.2))), fun x ↦ ?_⟩
  conv_lhs => rw [hγeq]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- A matrix of size `ϱ + 1 ≤ ρ` with entries of norm at most `ρ ^ 2` has discriminant at most
`ρ ^ (8 (ϱ + 1))`. -/
private theorem gramDisc_le_pow {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {ρ : ℝ}
    (hρ : (ϱ + 1 : ℝ) ≤ ρ) (hZ : ∀ a c, ‖Z a c‖ ≤ ρ ^ 2) : gramDisc 1 Z ≤ ρ ^ (8 * (ϱ + 1)) := by
  have hρ1 : 1 ≤ ρ := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  have hdet : ‖Z.det‖ ≤ ρ ^ (3 * (ϱ + 1)) := by
    have h := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (‖·‖ : ℂ → ℝ)) hZ
    simp only [IsAbsoluteValue.toAbsoluteValue_apply, Fintype.card_fin, nsmul_eq_mul] at h
    refine h.trans ?_
    have hfac : ((ϱ + 1).factorial : ℝ) ≤ ρ ^ (ϱ + 1) := by
      calc ((ϱ + 1).factorial : ℝ) ≤ ((ϱ + 1 : ℕ) : ℝ) ^ (ϱ + 1) := by
            exact_mod_cast Nat.factorial_le_pow (ϱ + 1)
        _ ≤ ρ ^ (ϱ + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; exact hρ) _
    calc ((ϱ + 1).factorial : ℝ) * (ρ ^ 2) ^ (ϱ + 1) ≤ ρ ^ (ϱ + 1) * (ρ ^ 2) ^ (ϱ + 1) := by
          gcongr
      _ = ρ ^ (3 * (ϱ + 1)) := by ring
  calc gramDisc 1 Z ≤ ‖Z.det‖ ^ 2 := by
        rw [gramDisc_def]
        nlinarith [norm_nonneg (Z.submatrix Fin.castSucc Fin.castSucc).det]
    _ ≤ (ρ ^ (3 * (ϱ + 1))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdet 2
    _ = ρ ^ (6 * (ϱ + 1)) := by ring
    _ ≤ ρ ^ (8 * (ϱ + 1)) := pow_le_pow_right₀ hρ1 (by omega)

/-- If `0 < gramDisc 1 Z`, `ϱ + 1 ≤ ρ` and the entries of `Z` have norm at most `ρ ^ 2`, then
`ρ ≤ ρ ^ (9 (ϱ + 1)) / gramDisc 1 Z`. -/
private theorem le_pow_div_gramDisc {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {ρ : ℝ}
    (hZ0 : 0 < gramDisc 1 Z) (hρ : (ϱ + 1 : ℝ) ≤ ρ) (hZ : ∀ a c, ‖Z a c‖ ≤ ρ ^ 2) :
    ρ ≤ ρ ^ (9 * (ϱ + 1)) / gramDisc 1 Z := by
  have hρ1 : 1 ≤ ρ := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  rw [le_div_iff₀ hZ0]
  calc ρ * gramDisc 1 Z ≤ ρ * ρ ^ (8 * (ϱ + 1)) :=
        mul_le_mul_of_nonneg_left (gramDisc_le_pow hρ hZ) (by linarith)
    _ = ρ ^ (8 * (ϱ + 1) + 1) := (pow_succ' ρ _).symm
    _ ≤ ρ ^ (9 * (ϱ + 1)) := pow_le_pow_right₀ hρ1 (by omega)

/-- Entries of the frame Gram matrix of `γ` are at most `ρ ^ 2` when `y` and `γ⁻¹ y` lie in the
frame box of size `ρ`. -/
private theorem norm_frameGram_apply_le_of_mem_besselFrameBox {ρ : ℝ} {γ y : G}
    (hy : y ∈ besselFrameBox ϱ κ ρ) (hγy : γ⁻¹ * y ∈ besselFrameBox ϱ κ ρ) (a c : Fin (ϱ + 1)) :
    ‖frameGram T₁ mat(γ) a c‖ ≤ ρ ^ 2 := by
  have h := norm_frameGram_mul_inv_apply_le (mem_besselFrameBox.1 hy) (mem_besselFrameBox.1 hγy) a c
  have he : mat(y) * mat((γ⁻¹ * y)⁻¹) = mat(γ) := by
    -- `mat(·)` is multiplicative: the coercions to `GL` and to matrices are monoid maps.
    rw [show mat(y) * mat((γ⁻¹ * y)⁻¹) = mat(y * (γ⁻¹ * y)⁻¹) from rfl,
      show y * (γ⁻¹ * y)⁻¹ = γ by simp only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]]
  rwa [he] at h

variable (ϱ κ) in
/-- The squared mass bound of the open cell bound at `γ` and scale `ρ`, for a Bessel system of
degree `deg` with `d` coordinates: with `g = gramDisc 1 Z` for the frame Gram matrix `Z` of `γ`,
`n = ϱ + 1` and `k = |κ|`, it is
`(ρ ^ (9 n) / g) ^ (10⁵ n⁴) d² / (deg · besselOpenCellConstant · (g / 2) ^ (k - 1))`. -/
noncomputable def besselPairingBoundSq (γ : G) (deg ρ d : ℝ) : ℝ :=
  (ρ ^ (9 * (ϱ + 1)) / gramDisc 1 (frameGram T₁ mat(γ))) ^ (10 ^ 5 * (ϱ + 1) ^ 4) *
    (d ^ 2 / (deg * besselOpenCellConstant ϱ (Fintype.card κ) *
      (gramDisc 1 (frameGram T₁ mat(γ)) / 2) ^ (Fintype.card κ - 1)))

/-- The defining formula of `TauCeti.besselPairingBoundSq`. -/
theorem besselPairingBoundSq_def (γ : G) (deg ρ d : ℝ) :
    besselPairingBoundSq ϱ κ γ deg ρ d =
      (ρ ^ (9 * (ϱ + 1)) / gramDisc 1 (frameGram T₁ mat(γ))) ^ (10 ^ 5 * (ϱ + 1) ^ 4) *
        (d ^ 2 / (deg * besselOpenCellConstant ϱ (Fintype.card κ) *
          (gramDisc 1 (frameGram T₁ mat(γ)) / 2) ^ (Fintype.card κ - 1))) := (rfl)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} (X : BesselSystem ϱ 1 μ μq b f)

/-- The conclusion of the open cell bound at `γ` and scale `ρ`: the shifts `t x` are measurable
and fix the frame, and the kernels `W(γ t(x) z) ⊗ conj W(t(x) z)` on `A` are bounded on average by
`ν`, of mass at most `besselPairingBoundSq`. -/
structure IsOpenCellBound (γ : G) (ρ : ℝ) {T : Type*} [MeasurableSpace T] (A : Set G)
    (ν : Measure G) (m : Measure T) (t : T → G) : Prop extends
    X.IsKernelBound (fun x ↦ γ * t x) t ρ
      (besselPairingBoundSq ϱ κ γ X.deg ρ (Fintype.card X.Index)) A ν m where
  /-- The shift is measurable. -/
  measurable : Measurable t
  /-- Every shift fixes the frame. -/
  mem_frameFixingSubgroup (x : T) : t x ∈ frameFixingSubgroup ϱ T₁

/-- **The open cell bound** (SM 3.12 (b)). Let `μ` be the Haar measure of `G` normalized by the
Cayley measure, `μq` its quotient by `U` and `μU` a Haar probability measure on `U(κ)`. Let the
frame Gram matrix of `γ` have positive discriminant, let `b ≤ ρ`, and let `y` and `γ⁻¹ y` lie in
the frame box of size `ρ`. Then there are `A`, `ν`, `m` and `t` with `IsOpenCellBound`. -/
theorem exists_isOpenCellBound [μ.IsHaarMeasure] {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μU : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μU] [μU.IsHaarMeasure]
    (hμ : μ = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ •
      cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
        ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {ρ : ℝ} {γ y : G} (hγ : 0 < gramDisc 1 (frameGram T₁ mat(γ)))
    (hy : y ∈ besselFrameBox ϱ κ ρ) (hγy : γ⁻¹ * y ∈ besselFrameBox ϱ κ ρ) (hρ : b ≤ ρ) :
    ∃ (A : Set G) (ν : Measure G) (m : Measure (besselU0 ϱ T₁ × unitaryGroup κ ℂ))
      (t : besselU0 ϱ T₁ × unitaryGroup κ ℂ → G), X.IsOpenCellBound γ ρ A ν m t := by
  have hb8 : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ b := X.eight_mul_card_le
  have hr : ((ϱ : ℝ) + 1) ≤ Fintype.card (BesselIndex ϱ κ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]
  have hρn : (ϱ + 1 : ℝ) ≤ ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  have hZρ := norm_frameGram_apply_le_of_mem_besselFrameBox hy hγy
  have hρM := le_pow_div_gramDisc hγ hρn hZρ
  set M := ρ ^ (9 * (ϱ + 1)) / gramDisc 1 (frameGram T₁ mat(γ))
  have hZM (a c : Fin (ϱ + 1)) : ‖frameGram T₁ mat(γ) a c‖ ≤ M ^ 2 :=
    (hZρ a c).trans (pow_le_pow_left₀ (by linarith) hρM 2)
  have h_disc : M⁻¹ ≤ gramDisc 1 (frameGram T₁ mat(γ)) :=
    (inv_div _ _).trans_le (div_le_self hγ.le (one_le_pow₀ hρ1))
  obtain ⟨s, hs, t, ht_cont, ht_fix, h_shift⟩ :=
    exists_mul_eq_mul_besselGramSection_mul k (mem_besselOpenCell_iff_gramDisc_pos.2 hγ)
  obtain ⟨A, ν, m, hK⟩ := X.exists_isKernelBound_besselGramSection e k μU hμ hμq
    (hρ.trans hρM) h_disc hZM hs (t := t) fun x ↦ frameFixingSubgroup_le_besselS (ht_fix x)
  refine ⟨A, ν, m, t,
    { isCompact := hK.isCompact
      isL2Contraction := by simpa only [h_shift] using hK.isL2Contraction
      isProbabilityMeasure := hK.isProbabilityMeasure
      isFiniteMeasure := hK.isFiniteMeasure
      measureReal_univ_le := hK.measureReal_univ_le
      ae_mem := ?_
      measurable := ht_cont.measurable
      mem_frameFixingSubgroup := ht_fix }⟩
  filter_upwards [hK.ae_mem] with x hx z hz hgz
  refine hx z (mem_besselFrameBox.2 fun a ↦ (mem_besselFrameBox.1 hz a).trans hρM) ?_
  rw [← h_shift]
  exact hgz.trans hρM

end BesselSystem

end TauCeti
