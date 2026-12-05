/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The embedding `H¹(E, F) → L^{2 + 4 / d}(E, F)` and the energy class

Let `E` be a real inner product space of dimension `d ≥ 2` with its volume measure and `F` a real
Hilbert space. A field `u ∈ L²(E, F)` with a weak derivative `∇u ∈ L²` lies in `L^q`,
`q = 2 + 4 / d`, with the Gagliardo–Nirenberg inequality

`‖u‖_q ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))`.

The constant `C(d) = TauCeti.energyClassConst d` depends only on the dimension, and `C(2) = 1`. The
norm `‖∇u‖₂` is the `L²` norm of the pointwise operator norm of `∇u(x) : E →L[ℝ] F`. In dimension
two `q = 4` and this is Ladyzhenskaya's inequality; in dimension three `q = 10 / 3`.

The exponent `q = 2 + 4 / d` is the one for which the energy class
`L^∞(0, T; L²) ∩ L²(0, T; H¹)` of the Navier–Stokes equations lies in `L^q` of space-time: since
`q (d / (d + 2)) = 2`, integrating the `q`-th power of the inequality in time gives, for a family
`u(t)` in `H¹(E, F)` indexed by an arbitrary measure space,

`‖u‖_{L^q(L^q)} ≤ C(d) ‖u‖_{L^∞(L²)} ^ (2 / (d + 2)) ‖∇u‖_{L²(L²)} ^ (d / (d + 2))`.

For real-valued functions in `W^{1,2}_0(Ω)` the same space-time bound is
`TauCeti.W1p0.exists_memLp_prod_ae_ae_eq_value` in dimension at least three. This file treats
fields with values in a Hilbert space, in every dimension `d ≥ 2`, through the graph space
`TauCeti.WeakDerivStep` over `L²(E, F)`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.eLpNorm_two_add_four_div_le`,
  `TauCeti.HasWeakFDerivOn.memLp_two_add_four_div`: the inequality and the resulting membership in
  `L^{2 + 4 / d}`, with the constant `TauCeti.energyClassConst`.
* `TauCeti.WeakDerivStep.toLpTwoAddFourDivL`: the embedding `H¹(E, F) → L^{2 + 4 / d}(E, F)`.
* `TauCeti.WeakDerivStep.eLpNorm_toLpTwoAddFourDivL_comp_le`,
  `TauCeti.WeakDerivStep.memLp_toLpTwoAddFourDivL_comp`: the energy class lies in
  `L^{2 + 4 / d}(L^{2 + 4 / d})`.

## Implementation notes

The construction of `TauCeti.WeakDerivStep.toLpTwoAddFourDivL` and the proof of
`TauCeti.WeakDerivStep.eLpNorm_toLpTwoAddFourDivL_comp_le` are adapted from the `L⁴` embedding
`TauCeti.WeakDerivStep.toLpFourL` and its space-time bound
`TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le` in
`TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding`.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem A.26.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The constant `C(d)` in the Gagliardo–Nirenberg inequality
`‖u‖_{2 + 4 / d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))`, for `d ≥ 2`. It is `1` for
`d = 2`, where the inequality is Ladyzhenskaya's, and otherwise the power `d / (d + 2)` of the
constant of the Sobolev inequality `‖u‖_{2⋆} ≤ C ‖∇u‖₂`. -/
def energyClassConst (d : ℕ) : ℝ≥0 :=
  if d = 2 then 1 else sobolevConst d 2 ^ (d / (d + 2) : ℝ)

/-- In dimension two the inequality holds with constant `1`. -/
@[simp]
theorem energyClassConst_two : energyClassConst 2 = 1 := by
  simp [energyClassConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem energyClassConst_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    energyClassConst d = sobolevConst d 2 ^ (d / (d + 2) : ℝ) := by
  simp [energyClassConst, hd]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The Gagliardo–Nirenberg inequality in `L^{2 + 4 / d}`** in dimension `d ≥ 2`: a field
`u ∈ L²` with values in a real Hilbert space and with a weak derivative `U ∈ L²` satisfies
`‖u‖_{2 + 4 / d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖U‖₂ ^ (d / (d + 2))` with
`C(d) = TauCeti.energyClassConst d`. -/
theorem HasWeakFDerivOn.eLpNorm_two_add_four_div_le (hd : 2 ≤ finrank ℝ E) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u (2 + 4 / finrank ℝ E) volume ≤ energyClassConst (finrank ℝ E) *
      eLpNorm u 2 volume ^ (2 / (finrank ℝ E + 2) : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rcases hd.eq_or_lt with h2 | h3
  · have h := hu.eLpNorm_four_le ⟨hd, by omega⟩ hu2 hU
    rw [← h2] at h ⊢
    rw [Nat.cast_ofNat, ← (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2
      (by norm_num : (2 : ℝ≥0∞) * 2 = 4)]
    norm_num at h ⊢
    exact h
  · have hd0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
    have hθ : (finrank ℝ E / (finrank ℝ E + 2) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have hq : ((2 + 4 / finrank ℝ E : ℝ≥0) : ℝ≥0∞) = 2 + 4 / finrank ℝ E := by
      push_cast [ENNReal.coe_div (by exact_mod_cast hd0.ne' : (finrank ℝ E : ℝ≥0) ≠ 0)]
      rfl
    have h1θ : 1 - (finrank ℝ E / (finrank ℝ E + 2) : ℝ) = 2 / (finrank ℝ E + 2) := by
      field_simp
      ring
    have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ
      (q := 2 + 4 / finrank ℝ E) (by push_cast; field_simp; ring) hu2 hU
    rw [hq, ← ENNReal.coe_rpow_of_nonneg _ hθ.1, ← energyClassConst_of_ne_two h3.ne', h1θ] at h
    exact h

/-- In dimension `d ≥ 2`, a field in `L²` with a weak derivative in `L²` lies in `L^{2 + 4 / d}`. -/
theorem HasWeakFDerivOn.memLp_two_add_four_div (hd : 2 ≤ finrank ℝ E) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    MemLp u (2 + 4 / finrank ℝ E) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by simp)).2
    ((hu.eLpNorm_two_add_four_div_le hd hu2 hU).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

namespace WeakDerivStep

variable [CompleteSpace F]

/-- A field in `H¹(E, F)` lies in `L^{2 + 4 / d}` when `E` has dimension `d ≥ 2`. -/
theorem memLp_prev_two_add_four_div (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp (⇑(prev _ u)) (2 + 4 / finrank ℝ E) volume :=
  (hasWeakFDerivOn_base_prev _ u).memLp_two_add_four_div hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- The Gagliardo–Nirenberg inequality for the class in `L^{2 + 4 / d}` of a field in `H¹(E, F)`,
as a bound in `ℝ≥0∞`. -/
private theorem eNorm_toLp_prev_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_two_add_four_div hd u).toLp _‖ₑ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (2 / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rw [Lp.eNorm_toLp, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top,
    eLpNorm_restrict_coe_opens_top]
  exact (hasWeakFDerivOn_base_prev _ u).eLpNorm_two_add_four_div_le hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- The Gagliardo–Nirenberg inequality for the class in `L^{2 + 4 / d}` of a field in `H¹(E, F)`. -/
private theorem norm_toLp_prev_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_two_add_four_div hd u).toLp _‖ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top)) (eNorm_toLp_prev_le hd u)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    toReal_eNorm] using h

/-- **The embedding `H¹(E, F) → L^{2 + 4 / d}(E, F)`** in dimension `d ≥ 2`. -/
def toLpTwoAddFourDivL (hd : 2 ≤ finrank ℝ E) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F (2 + 4 / finrank ℝ E) (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_prev_two_add_four_div hd u).toLp _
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
    (energyClassConst (finrank ℝ E)) fun u ↦ by
      refine (norm_toLp_prev_le hd u).trans ?_
      rw [mul_assoc]
      gcongr
      calc ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
            ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)
          ≤ ‖u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
              ‖u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
            gcongr
            · exact norm_prev_le _ u
            · exact norm_weakFDeriv_le _ u
        _ = ‖u‖ := by
            rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (by positivity) (by positivity),
              ← add_div, add_comm (2 : ℝ), div_self (by positivity), Real.rpow_one]

/-- The embedding into `L^{2 + 4 / d}` does not change the field. -/
theorem coeFn_toLpTwoAddFourDivL (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(toLpTwoAddFourDivL hd u) =ᵐ[volume] ⇑(prev _ u) :=
  (memLp_prev_two_add_four_div hd u).coeFn_toLp

/-- **The Gagliardo–Nirenberg inequality on `H¹(E, F)`** in dimension `d ≥ 2`:
`‖u‖_{2 + 4 / d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))`. -/
theorem norm_toLpTwoAddFourDivL_apply_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpTwoAddFourDivL hd u‖ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) :=
  norm_toLp_prev_le hd u

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **Parabolic interpolation in `L^{2 + 4 / d}`** in dimension `d ≥ 2`. An almost everywhere
strongly measurable family `u(t)` in `H¹(E, F)`, indexed by a measure space, satisfies
`‖u‖_{L^q(L^q)} ≤ C(d) ‖u‖_{L^∞(L²)} ^ (2 / (d + 2)) ‖∇u‖_{L²(L²)} ^ (d / (d + 2))` for
`q = 2 + 4 / d`. -/
theorem eLpNorm_toLpTwoAddFourDivL_comp_le (hd : 2 ≤ finrank ℝ E)
    (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) ν ≤
      energyClassConst (finrank ℝ E) *
        eLpNorm (fun t ↦ prev _ (u t)) ∞ ν ^ (2 / (finrank ℝ E + 2) : ℝ) *
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 ν ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  set θ : ℝ := finrank ℝ E / (finrank ℝ E + 2) with hθ_def
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hθ0 : 0 < θ := by positivity
  have h1θ : 1 - θ = 2 / (finrank ℝ E + 2) := by
    rw [hθ_def]
    field_simp
    ring
  -- Absorb the constant into the gradient factor, as `C ‖∇u‖ ^ θ = ‖c ∇u‖ ^ θ`.
  set c : ℝ≥0 := energyClassConst (finrank ℝ E) ^ θ⁻¹ with hc_def
  have hc (x : ℝ≥0∞) : (c * x) ^ θ = energyClassConst (finrank ℝ E) * x ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1, ← ENNReal.coe_rpow_of_nonneg _ hθ.1, hc_def,
      NNReal.rpow_inv_rpow hθ0.ne']
  have hcs : ‖(c : ℝ)‖ₑ = c := by
    rw [Real.eNorm_eq_ofReal c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hexp : (2 + 4 / finrank ℝ E : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, ENNReal.inv_two_add_four_div_natCast (by omega)]
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (p₀ := ∞) (p₁ := 2)
    (p := 2 + 4 / finrank ℝ E) (g := fun t ↦ toLpTwoAddFourDivL hd (u t)) hθ hexp
    ((toLpTwoAddFourDivL hd).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [prevL_apply] using (prevL _).continuous.comp_aestronglyMeasurable hu)
    (AEStronglyMeasurable.const_smul (by simpa only [weakFDerivL_apply] using
      (weakFDerivL _).continuous.comp_aestronglyMeasurable hu) (c : ℝ)) (.of_forall fun t ↦ ?_)
  · rw [eLpNorm_const_smul, hcs, hc, h1θ] at h
    exact h.trans_eq (by ring)
  · rw [Pi.smul_apply, eNorm_smul, hcs, hc, h1θ]
    exact (eNorm_toLp_prev_le hd (u t)).trans_eq (by ring)

/-- **The energy class lies in `L^{2 + 4 / d}(L^{2 + 4 / d})`** in dimension `d ≥ 2`: an almost
everywhere strongly measurable family in `H¹(E, F)` with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)` lies in
`L^{2 + 4 / d}(L^{2 + 4 / d})`. -/
theorem memLp_toLpTwoAddFourDivL_comp (hd : 2 ≤ finrank ℝ E) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    MemLp (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) ν := by
  exact (memLp_iff_eLpNorm_of_ne_zero (by simp)).2
    ((eLpNorm_toLpTwoAddFourDivL_comp_le hd hu).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top)))

end WeakDerivStep

end TauCeti
