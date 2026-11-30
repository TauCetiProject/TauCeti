/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The embedding `H¹(E, F) → L⁴(E, F)` in dimensions two to four

Let `E` be a real inner product space of dimension `d ∈ {2, 3, 4}` with its volume measure and `F`
a real Hilbert space. A field `u ∈ L²(E, F)` with a weak derivative `∇u ∈ L²` lies in `L⁴`, with
Ladyzhenskaya's inequality

`‖u‖₄ ≤ C(d) ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4)`.

The constant `C(d) = TauCeti.ladyzhenskayaConst d` depends only on the dimension, and `C(2) = 1`.
The norm `‖∇u‖₂` is the `L²` norm of the pointwise operator norm of `∇u(x) : E →L[ℝ] F`. The
operator norm is at most the Hilbert–Schmidt norm, so the inequality also holds with the
Hilbert–Schmidt norm, for which the classical constant in dimension two is `2 ^ (1 / 4)`. The two
cases `d = 2` and `d = 3`, with exponents `(1 / 2, 1 / 2)` and `(1 / 4, 3 / 4)`, are the ones used
for the Navier–Stokes equations. In the limiting case `d = 4` the inequality is the Sobolev
inequality `‖u‖₄ ≤ C(4) ‖∇u‖₂`.

Let `u(t)` be a family in `H¹(E, F)`, the graph space `TauCeti.WeakDerivStep` over `L²(E, F)`,
indexed by an arbitrary measure space. Integrating the inequality in `t` gives

`‖u‖_{L^{8/d}(L⁴)} ≤ C(d) ‖u‖_{L^∞(L²)} ^ (1 - d / 4) ‖∇u‖_{L²(L²)} ^ (d / 4)`.

Hence the energy class `L^∞(L²) ∩ L²(H¹)` lies in `L⁴(L⁴)` in dimension two and in `L^{8/3}(L⁴)` in
dimension three.

## Main declarations

* `TauCeti.HasWeakFDerivOn.eLpNorm_four_le`, `TauCeti.HasWeakFDerivOn.memLp_four`: the inequality
  and the resulting membership in `L⁴`, with the constant `TauCeti.ladyzhenskayaConst`.
* `TauCeti.WeakDerivStep.toLpFourL`: the embedding `H¹(E, F) → L⁴(E, F)`.
* `TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le`, `TauCeti.WeakDerivStep.memLp_toLpFourL_comp`:
  the energy class lies in `L^{8/d}(L⁴)`.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The exponent `4` is at least `1`, so `L⁴` is a normed space. -/
instance fact_one_le_four_ennreal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The constant `C(d)` in Ladyzhenskaya's inequality
`‖u‖₄ ≤ C(d) ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4)`, for `d ∈ {2, 3, 4}`. It is `1` for `d = 2`, and
otherwise the power `d / 4` of the constant of the Sobolev inequality `‖u‖_{2⋆} ≤ C ‖∇u‖₂`. -/
def ladyzhenskayaConst (d : ℕ) : ℝ≥0 := if d = 2 then 1 else sobolevConst d 2 ^ (d / 4 : ℝ)

/-- In dimension two Ladyzhenskaya's inequality holds with constant `1`. -/
@[simp]
theorem ladyzhenskayaConst_two : ladyzhenskayaConst 2 = 1 := by
  simp [ladyzhenskayaConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem ladyzhenskayaConst_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    ladyzhenskayaConst d = sobolevConst d 2 ^ (d / 4 : ℝ) := by
  simp [ladyzhenskayaConst, hd]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For `d ≤ 4` the exponent `d / 4` lies in `[0, 1]`. -/
private theorem div_four_mem_Icc {d : ℕ} (hd : d ≤ 4) : (d / 4 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one four_pos]; exact_mod_cast hd⟩

/-- **Ladyzhenskaya's inequality** in dimension `d ∈ {2, 3, 4}`: a field `u ∈ L²` with values in a
real Hilbert space and with a weak derivative `U ∈ L²` satisfies
`‖u‖₄ ≤ C(d) ‖u‖₂ ^ (1 - d / 4) ‖U‖₂ ^ (d / 4)` with `C(d) = TauCeti.ladyzhenskayaConst d`. -/
theorem HasWeakFDerivOn.eLpNorm_four_le (hd : finrank ℝ E ∈ Icc 2 4) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u 4 volume ≤ ladyzhenskayaConst (finrank ℝ E) *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / 4 : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / 4 : ℝ) := by
  have hθ := div_four_mem_Icc hd.2
  rcases hd.1.eq_or_lt with h2 | h3
  · rw [← h2, ladyzhenskayaConst_two, ENNReal.coe_one, one_mul, Nat.cast_ofNat,
      (by norm_num : (1 - 2 / 4 : ℝ) = 2 / 4), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      (by norm_num : (2 / 4 : ℝ) = 2⁻¹), ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
    exact hu.eLpNorm_four_sq_le_of_finrank_eq_two h2.symm hu2 hU
  · rw [ladyzhenskayaConst_of_ne_two h3.ne', ENNReal.coe_rpow_of_nonneg _ hθ.1]
    have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank ℝ E ≠ 0)
    exact hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ (q := 4)
      (by rw [NNReal.coe_ofNat]; field_simp; norm_num) hu2 hU

/-- In dimension `d ∈ {2, 3, 4}`, a field in `L²` with a weak derivative in `L²` lies in `L⁴`. -/
theorem HasWeakFDerivOn.memLp_four (hd : finrank ℝ E ∈ Icc 2 4) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    MemLp u 4 := by
  have hθ := div_four_mem_Icc hd.2
  refine memLp_iff.2 ((hu.eLpNorm_four_le hd hu2 hU).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg hθ.1 hU.eLpNorm_ne_top

namespace WeakDerivStep

variable [CompleteSpace F]

/-- A field in `H¹(E, F)` lies in `L⁴` when `E` has dimension two, three or four. -/
theorem memLp_prev_four (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp (⇑(prev _ u)) 4 volume :=
  (hasWeakFDerivOn_base_prev _ u).memLp_four hd (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _)

/-- Ladyzhenskaya's inequality for the class in `L⁴` of a field in `H¹(E, F)`, as a bound in
`ℝ≥0∞`. -/
private theorem eNorm_toLp_prev_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_four hd u).toLp _‖ₑ ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / 4 : ℝ) := by
  rw [Lp.eNorm_toLp, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top,
    eLpNorm_restrict_coe_opens_top]
  exact (hasWeakFDerivOn_base_prev _ u).eLpNorm_four_le hd (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _)

/-- Ladyzhenskaya's inequality for the class in `L⁴` of a field in `H¹(E, F)`. -/
private theorem norm_toLp_prev_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_four hd u).toLp _‖ ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ ^ (finrank ℝ E / 4 : ℝ) := by
  have hθ := div_four_mem_Icc hd.2
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) eNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 eNorm_ne_top)) (eNorm_toLp_prev_le hd u)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    toReal_eNorm] using h

/-- **The embedding `H¹(E, F) → L⁴(E, F)`** in dimension `d ∈ {2, 3, 4}`. -/
def toLpFourL (hd : finrank ℝ E ∈ Icc 2 4) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F 4 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_prev_four hd u).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Measure.ae_le_ae_restrict_coe_opens_top ?_)
        rw [prev_add]
        exact Lp.coeFn_add _ _
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Measure.ae_le_ae_restrict_coe_opens_top ?_)
        rw [prev_smul]
        exact Lp.coeFn_smul _ _ }
    (ladyzhenskayaConst (finrank ℝ E)) fun u ↦ by
      have hθ := div_four_mem_Icc hd.2
      refine (norm_toLp_prev_le hd u).trans ?_
      rw [mul_assoc]
      gcongr
      calc ‖prev _ u‖ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ ^ (finrank ℝ E / 4 : ℝ)
          ≤ ‖u‖ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖u‖ ^ (finrank ℝ E / 4 : ℝ) := by
            gcongr
            · exact sub_nonneg.2 hθ.2
            · exact norm_prev_le _ u
            · exact norm_weakFDeriv_le _ u
        _ = ‖u‖ := by
            rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (sub_nonneg.2 hθ.2) hθ.1,
              sub_add_cancel, Real.rpow_one]

/-- The embedding into `L⁴` does not change the field. -/
theorem coeFn_toLpFourL (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(toLpFourL hd u) =ᵐ[volume] ⇑(prev _ u) :=
  (memLp_prev_four hd u).coeFn_toLp

/-- **Ladyzhenskaya's inequality on `H¹(E, F)`** in dimension `d ∈ {2, 3, 4}`:
`‖u‖₄ ≤ C(d) ‖u‖₂ ^ (1 - d / 4) ‖∇u‖₂ ^ (d / 4)`. -/
theorem norm_toLpFourL_apply_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpFourL hd u‖ ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ ^ (finrank ℝ E / 4 : ℝ) :=
  norm_toLp_prev_le hd u

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **Parabolic interpolation in `L⁴`** in dimension `d ∈ {2, 3, 4}`. An almost everywhere strongly
measurable family `u(t)` in `H¹(E, F)`, indexed by a measure space, satisfies
`‖u‖_{L^{8/d}(L⁴)} ≤ C(d) ‖u‖_{L^∞(L²)} ^ (1 - d / 4) ‖∇u‖_{L²(L²)} ^ (d / 4)`. -/
theorem eLpNorm_toLpFourL_comp_le (hd : finrank ℝ E ∈ Icc 2 4) (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ toLpFourL hd (u t)) (8 / finrank ℝ E) ν ≤
      ladyzhenskayaConst (finrank ℝ E) *
        eLpNorm (fun t ↦ prev _ (u t)) ∞ ν ^ (1 - finrank ℝ E / 4 : ℝ) *
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 ν ^ (finrank ℝ E / 4 : ℝ) := by
  set θ : ℝ := finrank ℝ E / 4 with hθ_def
  have hθ : θ ∈ Icc (0 : ℝ) 1 := div_four_mem_Icc hd.2
  have hθ0 : 0 < θ := div_pos (by exact_mod_cast two_pos.trans_le hd.1) four_pos
  -- Absorb the constant into the gradient factor, as `C ‖∇u‖ ^ θ = ‖c ∇u‖ ^ θ`.
  set c : ℝ≥0 := ladyzhenskayaConst (finrank ℝ E) ^ θ⁻¹ with hc_def
  have hc (x : ℝ≥0∞) : (c * x) ^ θ = ladyzhenskayaConst (finrank ℝ E) * x ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1, ← ENNReal.coe_rpow_of_nonneg _ hθ.1, hc_def,
      NNReal.rpow_inv_rpow hθ0.ne']
  have hcs : ‖(c : ℝ)‖ₑ = c := by
    rw [Real.eNorm_eq_ofReal c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hexp : (8 / finrank ℝ E : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inr (by norm_num)), ENNReal.inv_top,
      mul_zero, zero_add, hθ_def, ENNReal.ofReal_div_of_pos four_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (p₀ := ∞) (p₁ := 2)
    (p := 8 / finrank ℝ E) (g := fun t ↦ toLpFourL hd (u t)) hθ hexp
    ((toLpFourL hd).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [prevL_apply] using (prevL _).continuous.comp_aestronglyMeasurable hu)
    (AEStronglyMeasurable.const_smul (by simpa only [weakFDerivL_apply] using
      (weakFDerivL _).continuous.comp_aestronglyMeasurable hu) (c : ℝ)) (.of_forall fun t ↦ ?_)
  · rw [eLpNorm_const_smul, hcs, hc] at h
    exact h.trans_eq (by ring)
  · rw [Pi.smul_apply, eNorm_smul, hcs, hc]
    exact (eNorm_toLp_prev_le hd (u t)).trans_eq (by ring)

/-- **The energy class lies in `L^{8/d}(L⁴)`** in dimension `d ∈ {2, 3, 4}`: an almost everywhere
strongly measurable family in `H¹(E, F)` with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)` lies in
`L^{8/d}(L⁴)`. -/
theorem memLp_toLpFourL_comp (hd : finrank ℝ E ∈ Icc 2 4) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    MemLp (fun t ↦ toLpFourL hd (u t)) (8 / finrank ℝ E) ν := by
  have hθ := div_four_mem_Icc hd.2
  exact memLp_iff.2 ((eLpNorm_toLpFourL_comp_le hd hu).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hu2.eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg hθ.1 hU.eLpNorm_ne_top)))

end WeakDerivStep

end TauCeti
