/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The energy class of vector fields lies in `L^{2 + 4/d}` of space-time

Let `E` be a real inner product space of dimension `d ≥ 2` with its Lebesgue measure, `F` a real
Hilbert space, and `q = 2 + 4 / d`. A field `u ∈ L²(E, F)` with a weak derivative `∇u ∈ L²` lies
in `L^q`, with the Gagliardo–Nirenberg inequality

`‖u‖_q ≤ C ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))`.

In dimension two `q = 4` and this is Ladyzhenskaya's inequality, with `C = 1`; in dimension
`d ≥ 3` it is the Gagliardo–Nirenberg inequality with
`C = TauCeti.sobolevConst d 2 ^ (d / (d + 2))`.
The exponent `q` is the one for which the energy class `L^∞(L²) ∩ L²(H¹)` of a parabolic equation
lies in `L^q` in time and space: the power `d / (d + 2) = 2 / q` of `‖∇u(t)‖₂` lies in `L^q` in time
because `∇u ∈ L²(L²)`. In dimension two this gives `L⁴` of space-time, and in dimension three
`L^{10/3}`.

The space `H¹(E, F)` is the weak-derivative graph `TauCeti.WeakDerivStep` over `L²(E, F)`, and the
embedding `H¹(E, F) → L^q(E, F)` is `TauCeti.WeakDerivStep.lpEmbeddingL`. The scalar statements on
`W^{1,2}_0(Ω)`, for `d ≥ 3` and for `d = 2`, are `TauCeti.W1p0.exists_memLp_prod_ae_ae_eq_value`
and `TauCeti.W1p0.exists_memLp_four_prod_ae_ae_eq_value_of_finrank_eq_two`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.eLpNorm_two_add_four_div_le`: the inequality, with the constant
  `TauCeti.energyClassConst`.
* `TauCeti.WeakDerivStep.lpEmbeddingL`: the embedding `H¹(E, F) → L^{2 + 4/d}(E, F)`, which does not
  change the field (`TauCeti.WeakDerivStep.coeFn_lpEmbeddingL`), with the interpolation bound
  `TauCeti.WeakDerivStep.norm_lpEmbeddingL_apply_le`.
* `TauCeti.WeakDerivStep.eLpNorm_le_mul_eLpNorm_prev_rpow_mul_eLpNorm_weakFDeriv_rpow_of_ae_le`:
  Hölder's inequality in time, which turns an interpolation inequality in space into one in
  space-time.
* `TauCeti.WeakDerivStep.memLp_lpEmbeddingL_comp`: the energy class lies in `L^q(L^q)`.
* `TauCeti.WeakDerivStep.exists_memLp_prod_ae_ae_eq_prev`: the energy class lies in `L^q` of
  space-time.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022,
  Theorem A.26.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The interpolation parameter `d / (d + 2)` lies in `[0, 1]`. -/
private theorem div_add_two_mem_Icc (d : ℕ) : (d / (d + 2) : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The constant `C(d)` in the Gagliardo–Nirenberg inequality
`‖u‖_{2 + 4/d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))`, for `d ≥ 2`. It is `1` for
`d = 2`, by Ladyzhenskaya's inequality, and otherwise the power `d / (d + 2)` of the constant of the
Sobolev inequality `‖u‖_{2⋆} ≤ C ‖∇u‖₂`. -/
def energyClassConst (d : ℕ) : ℝ≥0 :=
  if d = 2 then 1 else sobolevConst d 2 ^ (d / (d + 2) : ℝ)

/-- In dimension two the constant is `1`. -/
@[simp]
theorem energyClassConst_two : energyClassConst 2 = 1 := by
  simp [energyClassConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem energyClassConst_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    energyClassConst d = sobolevConst d 2 ^ (d / (d + 2) : ℝ) := by
  simp [energyClassConst, hd]

/-- **The Gagliardo–Nirenberg inequality at the exponent `2 + 4 / d`**, in dimension `d ≥ 2`: a
field `u ∈ L²` with values in a real Hilbert space and with a weak derivative `U ∈ L²` satisfies
`‖u‖_{2 + 4/d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖U‖₂ ^ (d / (d + 2))` with
`C(d) = TauCeti.energyClassConst d`. In dimension two this is Ladyzhenskaya's inequality
`TauCeti.HasWeakFDerivOn.eLpNorm_four_le`. -/
theorem HasWeakFDerivOn.eLpNorm_two_add_four_div_le (hd : 2 ≤ finrank ℝ E) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u (ENNReal.ofReal (2 + 4 / finrank ℝ E)) volume ≤ energyClassConst (finrank ℝ E) *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rcases hd.eq_or_lt with h2 | h3
  · have h := hu.eLpNorm_four_le ⟨hd, by omega⟩ hu2 hU
    rw [← h2] at h ⊢
    norm_num at h ⊢
    exact h
  · have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 (div_add_two_mem_Icc _)
      (q := (2 + 4 / finrank ℝ E : ℝ).toNNReal)
      (by rw [Real.coe_toNNReal _ (by positivity)]; field_simp; ring) hu2 hU
    rw [energyClassConst_of_ne_two h3.ne', ENNReal.coe_rpow_of_nonneg _ (div_add_two_mem_Icc _).1]
    exact h

namespace WeakDerivStep

variable [CompleteSpace F] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- A field in `H¹(E, F)` lies in `L^{2 + 4/d}` when `E` has dimension `d ≥ 2`. -/
theorem memLp_prev_of_eq_two_add_four_div (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp (⇑(prev _ u)) q volume := by
  have hθ := div_add_two_mem_Icc (finrank ℝ E)
  subst hq
  refine memLp_iff.2 (((hasWeakFDerivOn_base_prev _ u).eLpNorm_two_add_four_div_le hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2)
      (Lp.memLp_of_restrict_coe_opens_top _).eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg hθ.1
      (Lp.memLp_of_restrict_coe_opens_top _).eLpNorm_ne_top

/-- The Gagliardo–Nirenberg inequality at the exponent `2 + 4 / d` for the class in `L^q` of a
field in `H¹(E, F)`, as a bound in `ℝ≥0∞`. -/
private theorem eNorm_toLp_prev_le (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_of_eq_two_add_four_div hd hq u).toLp _‖ₑ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rw [Lp.eNorm_toLp, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top,
    eLpNorm_restrict_coe_opens_top, hq]
  exact (hasWeakFDerivOn_base_prev _ u).eLpNorm_two_add_four_div_le hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- The Gagliardo–Nirenberg inequality at the exponent `2 + 4 / d` for the class in `L^q` of a
field in `H¹(E, F)`. -/
private theorem norm_toLp_prev_le (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖(memLp_prev_of_eq_two_add_four_div hd hq u).toLp _‖ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  have hθ := div_add_two_mem_Icc (finrank ℝ E)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) eNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 eNorm_ne_top)) (eNorm_toLp_prev_le hd hq u)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    toReal_eNorm] using h

/-- **The embedding `H¹(E, F) → L^{2 + 4/d}(E, F)`** in dimension `d ≥ 2`. It does not change the
field (`TauCeti.WeakDerivStep.coeFn_lpEmbeddingL`). In dimension two its target is `L⁴`, as for
`TauCeti.WeakDerivStep.toLpFourL`. -/
def lpEmbeddingL (hd : 2 ≤ finrank ℝ E) (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E)) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F q (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_prev_of_eq_two_add_four_div hd hq u).toLp _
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
      have hθ := div_add_two_mem_Icc (finrank ℝ E)
      refine (norm_toLp_prev_le hd hq u).trans ?_
      rw [mul_assoc]
      gcongr
      calc ‖prev _ u‖ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
            ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)
          ≤ ‖u‖ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
            ‖u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
            gcongr
            · exact sub_nonneg.2 hθ.2
            · exact norm_prev_le _ u
            · exact norm_weakFDeriv_le _ u
        _ = ‖u‖ := by
            rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (sub_nonneg.2 hθ.2) hθ.1,
              sub_add_cancel, Real.rpow_one]

/-- The embedding into `L^{2 + 4/d}` sends a field to its class. -/
private theorem lpEmbeddingL_apply (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    lpEmbeddingL hd hq u = (memLp_prev_of_eq_two_add_four_div hd hq u).toLp _ :=
  (rfl)

/-- The embedding into `L^{2 + 4/d}` does not change the field. -/
theorem coeFn_lpEmbeddingL (hd : 2 ≤ finrank ℝ E) (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(lpEmbeddingL hd hq u) =ᵐ[volume] ⇑(prev _ u) := by
  rw [lpEmbeddingL_apply]
  exact (memLp_prev_of_eq_two_add_four_div hd hq u).coeFn_toLp

/-- **The Gagliardo–Nirenberg inequality on `H¹(E, F)`** at the exponent `2 + 4 / d`, in
dimension `d ≥ 2`: `‖u‖_{2 + 4/d} ≤ C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2))` with
`C(d) = TauCeti.energyClassConst d`. -/
theorem norm_lpEmbeddingL_apply_le (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E))
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖lpEmbeddingL hd hq u‖ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rw [lpEmbeddingL_apply]
  exact norm_toLp_prev_le hd hq u

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **Hölder's inequality in time for the energy class.** Let `0 ≤ θ ≤ 1` and `1 / r = θ / 2`.
Let `u` be an almost everywhere strongly measurable family in `H¹(E, F)`, indexed by a measure
space. If `‖g t‖ ≤ C ‖u t‖₂ ^ (1 - θ) ‖∇(u t)‖₂ ^ θ` for almost every `t`, then

`‖g‖_{L^r} ≤ C ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`.

This turns an interpolation inequality in space into a parabolic interpolation inequality. For
real-valued functions in `W^{1,2}_0(Ω)` it is
`TauCeti.W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le`. -/
theorem eLpNorm_le_mul_eLpNorm_prev_rpow_mul_eLpNorm_weakFDeriv_rpow_of_ae_le {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ≥0∞}
    (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {C : ℝ≥0} (hu : AEStronglyMeasurable u ν) {g : α → ε}
    (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ t ∂ν, ‖g t‖ₑ ≤ C * ‖prev _ (u t)‖ₑ ^ (1 - θ) * ‖weakFDeriv _ (u t)‖ₑ ^ θ) :
    eLpNorm g r ν ≤ C * eLpNorm (fun t ↦ prev _ (u t)) ∞ ν ^ (1 - θ) *
      eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 ν ^ θ := by
  have hC : ‖(C : ℝ)‖ₑ = C := by rw [Real.eNorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hmul (a b : ℝ≥0∞) : (C * a) ^ (1 - θ) * (C * b) ^ θ = C * a ^ (1 - θ) * b ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hθ.2), ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
      mul_mul_mul_comm, mul_comm ((C : ℝ≥0∞) ^ _), ENNReal.rpow_mul_rpow_one_sub _ hθ.1 hθ.2,
      mul_assoc]
  have hprev : AEStronglyMeasurable (fun t ↦ prev _ (u t)) ν := by
    simpa only [prevL_apply] using (prevL _).continuous.comp_aestronglyMeasurable hu
  have hD : AEStronglyMeasurable (fun t ↦ weakFDeriv _ (u t)) ν := by
    simpa only [weakFDerivL_apply] using (weakFDerivL _).continuous.comp_aestronglyMeasurable hu
  have key := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (p₀ := ∞) (p₁ := 2) (p := r) hθ
    (by simpa [hr, div_eq_mul_inv] using ENNReal.ofReal_div_of_pos (x := θ) two_pos)
    hg (hprev.const_smul (C : ℝ)) (hD.const_smul (C : ℝ)) (h.mono fun t ht ↦ ?_)
  · rwa [eLpNorm_const_smul, eLpNorm_const_smul, hC, hmul] at key
  · rwa [Pi.smul_apply, Pi.smul_apply, eNorm_smul, eNorm_smul, hC, hmul]

/-- **Parabolic interpolation in `L^{2 + 4/d}`** in dimension `d ≥ 2`. An almost everywhere strongly
measurable family `u(t)` in `H¹(E, F)`, indexed by a measure space, with `u ∈ L^∞(L²)` and
`∇u ∈ L²(L²)`, lies in `L^q(L^q)` for `q = 2 + 4 / d`. In dimension two `q = 4`, and in dimension
three `q = 10 / 3`. -/
theorem memLp_lpEmbeddingL_comp (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E)) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    MemLp (fun t ↦ lpEmbeddingL hd hq (u t)) q ν := by
  have hθ := div_add_two_mem_Icc (finrank ℝ E)
  have hr : q⁻¹ = ENNReal.ofReal (finrank ℝ E / (finrank ℝ E + 2) / 2) := by
    rw [hq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
    ring
  refine memLp_iff.2 ((eLpNorm_le_mul_eLpNorm_prev_rpow_mul_eLpNorm_weakFDeriv_rpow_of_ae_le hθ hr
    hu ((lpEmbeddingL hd hq).continuous.comp_aestronglyMeasurable hu)
    (.of_forall fun t ↦ lpEmbeddingL_apply hd hq (u t) ▸ eNorm_toLp_prev_le hd hq (u t))).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg hθ.1 hU.eLpNorm_ne_top

/-- **The energy class lies in `L^{2 + 4/d}` of space-time** in dimension `d ≥ 2`. Let `u` be an
almost everywhere strongly measurable family in `H¹(E, F)`, indexed by a measure space `α`, with
`u ∈ L^∞(L²)` and `∇u ∈ L²(L²)`, and let `q = 2 + 4 / d`. Then `u` is represented by a function
`w ∈ L^q(α × E)`. In dimension two `q = 4`, and in dimension three `q = 10 / 3`. -/
theorem exists_memLp_prod_ae_ae_eq_prev (hd : 2 ≤ finrank ℝ E)
    (hq : q = ENNReal.ofReal (2 + 4 / finrank ℝ E)) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    ∃ w : α × E → F, MemLp w q (ν.prod volume) ∧
      ∀ᵐ t ∂ν, (fun x ↦ w (t, x)) =ᵐ[volume] ⇑(prev _ (u t)) := by
  obtain ⟨w, hw, hwu, -⟩ := (memLp_lpEmbeddingL_comp hd hq hu hu2 hU).exists_memLp_prod_ae_ae_eq
    (hq ▸ ENNReal.ofReal_ne_top) (.of_forall fun t ↦ coeFn_lpEmbeddingL hd hq (u t))
  exact ⟨w, hw, hwu⟩

end WeakDerivStep

end TauCeti
