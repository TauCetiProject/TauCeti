/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Cut.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Cut.Pair
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OrbitalMajorant

/-!
# Cut pairs from Bessel functions with a decaying kernel

Let `G` be the unitary group of the split form of `diag(1_κ, -N)` with `ϱ` hyperbolic planes, `S`
its Bessel subgroup with a right-invariant measure `ν`, `ℓ` the right coset length of `S`,
`n = ϱ + 1` and `r = #(BesselIndex ϱ κ)`. The cut of a continuous function `F` at scale `b` is
`S.rightCosetCut (b ^ (6 n + 2)) F` (`Subgroup.rightCosetCut`), written `F♭` in the source.

A continuous Bessel function `W` that is dominated by the orbital integral
`∫ ‖k(x⁻¹ s y)‖ dν(s)` of a decaying kernel `k` has a real multiple `c W` that forms a cut pair
with its cut, provided that the unit ball `{s ∈ S : ‖x⁻¹ s x - 1‖ ≤ 1}` is not too large compared
with `‖W‖₂²`. In the source `W` is the Bessel average of a discrete series coefficient with a large
gap and `k` is that coefficient; here only the decay of `k` is used.

## Main results

* `TauCeti.IsBesselFunction.rightCosetCut`: the cut of a continuous Bessel function is a Bessel
  function of the same type.
* `TauCeti.IsCutPair.of_isDecayMajorant`: a normalised continuous Bessel function with a decay
  majorant forms a cut pair with its cut.
* `TauCeti.IsBesselFunction.exists_isCutPair_smul`: a Bessel function dominated by the orbital
  integral of a decaying kernel has a real multiple that forms a cut pair with its cut.

## References

* Adapted from `New.IsBesselFunction.smul_of_invariant`, `New.IsBesselFunction.besselCut`,
  `New.scaledBesselLength_pow_mul_enorm_besselAverage_le`,
  `New.exists_isDecayMajorant_besselAverage` and `New.exists_isCutPair_besselAverage` in
  `grh/src/New/Spanning/Bessel/CutTailBound.lean` of [lsernau/grh-lean][short-proof] (revision
  `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the kernel is the discrete series
  coefficient `c_λ`, the measure is fixed and `N = 1`. The multiple is also fixed by convolution
  with `deg · c_λ` there; that holds for every multiple of `W` once it holds for `W`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open Matrix MeasureTheory Module
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram N : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ))
local notation "S" => besselS ϱ (middleGram N : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ)
local notation "M" => Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}

namespace IsBesselFunction

/-- The cut of a continuous Bessel function is a Bessel function of the same type. -/
theorem rightCosetCut [BorelSpace G] {F : C(G, E)} (hF : IsBesselFunction ϱ N π F) (R : ℝ) :
    IsBesselFunction ϱ N π ((S).rightCosetCut R F) := by
  rw [show ⇑((S).rightCosetCut R F) = _ from funext ((S).rightCosetCut_apply R F)]
  refine hF.smul_of_apply_mul_left (K := 1) (a := fun y ↦ 1 - ramp (R / 2) (R / 2)
    ((S).rightCosetLength y)) (continuous_const.sub
      ((continuous_ramp _ _).comp (S).continuous_rightCosetLength)).stronglyMeasurable
    (fun _ ↦ norm_one_sub_ramp_le_one _ _ _) fun s y ↦ by rw [Subgroup.rightCosetLength_mul_left]

end IsBesselFunction

/-- **A normalised Bessel function with a decay majorant forms a cut pair with its cut.** Let `F`
be a continuous Bessel function of type `π` with `‖F‖₂² = dim E` and a decay majorant for
the weight `max(1, ℓ(y) / b ^ (6 n)) ^ (3 r³ f)` and the bound `b ^ (400 r²) · dim E`. If `2 ≤ b`
and `100 ≤ r`, then `F` and its cut at `b ^ (6 n + 2)` are a cut pair with parameters `(b, f)`. -/
theorem IsCutPair.of_isDecayMajorant [BorelSpace G] {μq : Measure G} {F : C(G, E)} {b : ℝ} {f : ℕ}
    {A : G → ℝ≥0∞} {a : ℝ≥0∞}
    (hF : IsBesselFunction ϱ N π F)
    (hsq : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂μq = finrank ℂ E)
    (hA : IsDecayMajorant (S).subtype μq (fun y ↦ ENNReal.ofReal
        ((S).scaledRightCosetLength (b ^ (6 * (ϱ + 1))) y ^
          (3 * Fintype.card (BesselIndex ϱ κ) ^ 3 * f)))
      (ENNReal.ofReal (b ^ (400 * Fintype.card (BesselIndex ϱ κ) ^ 2)) * finrank ℂ E)
      (fun _ : Unit ↦ F) A a)
    (hb : 2 ≤ b) (hr : 100 ≤ Fintype.card (BesselIndex ϱ κ)) :
    IsCutPair ϱ N μq π b f F ((S).rightCosetCut (b ^ (6 * (ϱ + 1) + 2)) F) where
  isBesselFunction := hF
  isBesselFunction_cut := hF.rightCosetCut _
  integrable := ⟨hF.stronglyMeasurable.aestronglyMeasurable, hA.lintegral_enorm_lt_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
    (fun y ↦ ENNReal.one_le_ofReal.mpr
      (one_le_pow₀ ((S).one_le_scaledRightCosetLength _ y))) ()⟩
  lintegral_sq_eq := hsq
  lintegral_sq_cut_le := (lintegral_mono fun y ↦
    pow_le_pow_left ((S).eNorm_rightCosetCut_le _ F y) 2).trans_eq hsq
  apply_cut_eq_zero _ hy := (S).rightCosetCut_eq_zero (by positivity) F hy.le
  lintegral_sq_sub_le := by
    rcases f.eq_zero_or_pos with rfl | hf
    · -- For `f = 0` the bound is `dim E`, and the difference is dominated by `F`.
      simpa [hsq] using lintegral_mono (μ := μq) fun y ↦
        pow_le_pow_left ((S).eNorm_rightCosetCut_sub_le (b ^ (6 * (ϱ + 1) + 2)) F y) 2
    rw [pow_add]
    exact hA.lintegral_sq_rightCosetCut_sub_le (t := ()) (fun _ ↦ le_rfl) hb
      (by positivity) hr hf
  apply_cut_eq _ hy := (S).rightCosetCut_eq_self (by positivity) F hy
  exists_isDecayMajorant := ⟨A, a, hA.of_enorm_le fun t y ↦ ⟨(), by
    fin_cases t
    exacts [le_rfl, (S).eNorm_rightCosetCut_le _ F y]⟩⟩

/-- **Cut pairs from a decaying kernel.** Write `n = ϱ + 1`, `r = #(BesselIndex ϱ κ)`, `d` for the
real dimension of the `r × r` matrices, `‖g‖` for the operator norm and `ℓ` for the right coset
length of the Bessel subgroup `S`. Let the form be unitary, `μ` a left-invariant measure on `G`, `ν`
an s-finite right-invariant measure on `S`, and let `(y, s) ↦ s y` carry `μq × ν` to `μ`. Let `W` be
a continuous Bessel function of type `π` with `‖W y‖ ≤ ∫ ‖k(x⁻¹ s y)‖ dν(s)`, where
* `max(1, ‖g‖ / τ) ^ (3 r³ f) · ‖k g‖ ≤ C ‖g‖ ^ (-p)` for all `g`, with `p > 2 d` and `τ > 0`;
* `τ ℓ(x) ≤ b ^ (6 n)`;
* the ball `{s ∈ S : ‖x⁻¹ s x - 1‖ ≤ 1}` has nonzero measure, at most `B ‖W‖₂²`;
* `C · (3 ^ d · p / (p - 2 d)) · B · ∫ C ‖g‖ ^ (-p) dμ ≤ b ^ (400 r²)`.

If `2 ≤ b` and `100 ≤ r`, then some real multiple of `W` and its cut at `b ^ (6 n + 2)` are a cut
pair with parameters `(b, f)`. -/
theorem IsBesselFunction.exists_isCutPair_smul [BorelSpace G] {μq μ : Measure G}
    [μ.IsMulLeftInvariant] {ν : Measure S} [SFinite ν] [ν.IsMulRightInvariant]
    (hunfold : MeasurePreserving (fun a : G × S ↦ a.2.val * a.1) (μq.prod ν) μ)
    (hJ : splitGram ϱ (middleGram (κ := κ) N) ∈ unitary M)
    {W : C(G, E)} (hW : IsBesselFunction ϱ N π W)
    {E' : Type*} [ENorm E'] {k : G → E'} {x : G} {b τ p : ℝ} {f : ℕ} {B C : ℝ≥0}
    (hWk : ∀ y, ‖W y‖ₑ ≤ ∫⁻ s : S, ‖k (x⁻¹ * (s.val * y))‖ₑ ∂ν)
    (hk : ∀ g : G, ENNReal.ofReal (max 1 (‖(g.val : M)‖ / τ) ^
        (3 * Fintype.card (BesselIndex ϱ κ) ^ 3 * f)) * ‖k g‖ₑ ≤
      C * ENNReal.ofReal (‖(g.val : M)‖ ^ (-p)))
    (hp : 2 * finrank ℝ M < p) (hτ : 0 < τ) (hx : τ * (S).rightCosetLength x ≤ b ^ (6 * (ϱ + 1)))
    (hpos : ν {s : S | ‖((x⁻¹ * s.val * x).val : M) - 1‖ ≤ 1} ≠ 0)
    (hball : ν {s : S | ‖((x⁻¹ * s.val * x).val : M) - 1‖ ≤ 1} ≤ B * ∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq)
    (hC : C * ENNReal.ofReal (3 ^ finrank ℝ M * p /
          (p - 2 * finrank ℝ M)) * B *
        ∫⁻ g : G, C * ENNReal.ofReal (‖(g.val : M)‖ ^ (-p)) ∂μ ≤
      ENNReal.ofReal (b ^ (400 * Fintype.card (BesselIndex ϱ κ) ^ 2)))
    (hb : 2 ≤ b) (hr : 100 ≤ Fintype.card (BesselIndex ϱ κ)) :
    ∃ c : ℝ, IsCutPair ϱ N μq π b f (c • W)
      ((S).rightCosetCut (b ^ (6 * (ϱ + 1) + 2)) (c • W)) := by
  -- The length of `y` is at most `ℓ(x) ‖x⁻¹ s y‖`, so the weight can be moved onto the kernel.
  have hdecay (y : G) : ENNReal.ofReal ((S).scaledRightCosetLength (b ^ (6 * (ϱ + 1))) y ^
        (3 * Fintype.card (BesselIndex ϱ κ) ^ 3 * f)) * ‖W y‖ₑ ≤
      ∫⁻ s : S, C * ENNReal.ofReal (‖((x⁻¹ * ((S).subtype s * y)).val : M)‖ ^ (-p)) ∂ν := by
    refine (mul_le_mul_right (hWk y) _).trans ((lintegral_const_mul_le _ _).trans
      (lintegral_mono fun s ↦ le_trans ?_ (hk _)))
    gcongr
    · exact zero_le_one.trans ((S).one_le_scaledRightCosetLength _ y)
    · exact (S).scaledRightCosetLength_le_max hτ hx s
        (one_le_norm_val_of_mem_unitaryGroupOf hJ (x⁻¹ * (s.val * y)).property)
    · exact le_rfl
  -- The majorant unfolds to the kernel integral, which is finite by `hC`; so `W` is integrable.
  have hone : ∫⁻ y, ‖W y‖ₑ ∂μq ≠ ∞ := by
    set φ : G → ℝ≥0∞ := fun g ↦ C * ENNReal.ofReal (‖(g.val : M)‖ ^ (-p)) with hφdef
    have hφ : Measurable φ := measurable_const.mul
      ((Units.continuous_val.comp continuous_subtypeVal).norm.measurable.pow_const _).ennreal_ofReal
    have hφx : Measurable fun g ↦ φ (x⁻¹ * g) := hφ.comp (measurable_const_mul x⁻¹)
    have hle : ∫⁻ y, ‖W y‖ₑ ∂μq ≤ ∫⁻ g, φ g ∂μ := by
      calc ∫⁻ y, ‖W y‖ₑ ∂μq ≤ ∫⁻ y, ∫⁻ s : S, φ (x⁻¹ * (s.val * y)) ∂ν ∂μq :=
            lintegral_mono fun y ↦ (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
              (one_le_pow₀ ((S).one_le_scaledRightCosetLength _ y)))).trans (hdecay y)
        _ = ∫⁻ g, φ (x⁻¹ * g) ∂μ := (lintegral_prod _
            (hφx.comp hunfold.measurable).aemeasurable).symm.trans (hunfold.lintegral_comp hφx)
        _ = ∫⁻ g, φ g ∂μ := lintegral_mul_left_eq_self φ x⁻¹
    refine ne_top_of_le_ne_top (fun htop ↦ ?_) hle
    have hd : 0 < 3 ^ finrank ℝ M * p / (p - 2 * finrank ℝ M) :=
      div_pos (mul_pos (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans_lt hp)) (sub_pos.2 hp)
    have hC0 : (C : ℝ≥0∞) ≠ 0 := fun h ↦ by simp [hφdef, h] at htop
    have hB0 : (B : ℝ≥0∞) ≠ 0 := fun h ↦ hpos (nonpos_iff_eq_zero.1 (by simpa [h] using hball))
    rw [htop, ENNReal.mul_top (mul_ne_zero
      (mul_ne_zero hC0 (ENNReal.ofReal_pos.2 hd).ne') hB0)] at hC
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hC)
  obtain ⟨K, hK⟩ := hW.exists_norm_le
  have hfin : ∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) hone) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y ↦ by
      rw [sq, ← ofReal_norm (W y)]
      gcongr
      exact hK y
  obtain ⟨c, A, a, hn, hA⟩ := Matrix.unitaryGroupOf.exists_normalized_orbital_norm_majorant
    (j := (S).subtype) hunfold hJ x hp C (finrank ℂ E) hfin hpos hball hdecay
  refine ⟨c, IsCutPair.of_isDecayMajorant (F := c • W)
    (by simpa using hW.const_smul (c : ℂ)) (hn.trans (by simp)) (hA.mono_bound ?_) hb hr⟩
  rw [mul_right_comm _ ((finrank ℂ E : ℝ≥0) : ℝ≥0∞), ENNReal.coe_natCast]
  gcongr

end TauCeti
