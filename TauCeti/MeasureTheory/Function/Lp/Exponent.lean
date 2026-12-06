/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Lowering the exponent of `Lᵖ` functions on a finite measure space

On a finite measure space `ν`, `L^q(ν) ⊆ Lᵖ(ν)` for `p ≤ q` (Mathlib's
`MeasureTheory.Lp.antitone`), with `‖f‖_p ≤ ν(univ) ^ (1/p - 1/q) ‖f‖_q`
(`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`). This file bundles the inclusion as a
continuous linear map, which does not change the underlying almost everywhere equivalence class,
lowers the exponent of uniform `Lᵖ` bounds on families of functions, and reads an `Lᵖ` operator
that is bounded in the `L^q` norm as an operator on `L^q`.

## Main definitions

* `MeasureTheory.Lp.ofExponentLEL`: the continuous `𝕜`-linear inclusion `L^q(ν) → Lᵖ(ν)` for
  `p ≤ q`, for any bounded scalar action of a normed ring `𝕜`.

## Main results

* `MeasureTheory.Lp.coeFn_ofExponentLEL`, `MeasureTheory.Lp.ofExponentLEL_toLp`: the inclusion
  does not change the underlying function.
* `MeasureTheory.Lp.ofExponentLEL_injective`: the inclusion is injective.
* `MeasureTheory.Lp.opNorm_ofExponentLEL_le`, `MeasureTheory.Lp.norm_ofExponentLEL_apply_le`: the
  bound `ν(univ) ^ (1/p - 1/q)` on the operator norm.
* `MeasureTheory.Lp.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow`: the norms of the inclusions
  are logarithmically convex in `1 / p`.
* `MeasureTheory.Lp.ofExponentLEL_self`, `MeasureTheory.Lp.ofExponentLEL_ofExponentLEL`: the
  identity at `p = q` and transitivity.
* `ContinuousLinearMap.compLpL_ofExponentLEL`: the inclusion commutes with postcomposition by a
  continuous linear map.
* `ContinuousLinearMap.restrictExponent`: an operator on `Lᵖ(ν)` that is bounded in the `L^q` norm
  on `Lᵖ ∩ L^q` restricts to an operator on `L^q(ν)` with the same bound.
* `MeasureTheory.exists_eLpNorm_le_mul_enorm_of_eLpNorm_le`: a bound `‖v u‖_p ≤ K ‖u‖` for every
  `u` gives, for each `q ≤ p`, a constant `C` with `‖v u‖_q ≤ C ‖u‖` for every `u`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 2.14.
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α 𝕜 F : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
  [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

omit [Fact (1 ≤ q)] in
/-- The norm bound of the inclusion `L^q(ν) → Lᵖ(ν)`, on the underlying class. -/
private theorem norm_mk_le (hpq : p ≤ q) (f : Lp F q ν) :
    ‖(⟨f, Lp.antitone hpq f.property⟩ : Lp F p ν)‖ ≤
      (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ := by
  have hc : ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hpq) (measure_ne_top ν _)
  rw [Lp.norm_def, Lp.norm_def, mul_comm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hc)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f))

section NormedRing

variable [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

variable (𝕜 F) in
/-- The continuous inclusion `L^q(ν) → Lᵖ(ν)` for a finite measure `ν` and `p ≤ q`, with norm at
most `ν(univ) ^ (1/p - 1/q)`; it does not change the underlying almost everywhere equivalence
class. -/
def ofExponentLEL (hpq : p ≤ q) : Lp F q ν →L[𝕜] Lp F p ν :=
  LinearMap.mkContinuous
    { toFun f := ⟨f, Lp.antitone hpq f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal (norm_mk_le hpq)

/-- Lowering the exponent keeps the underlying almost everywhere equivalence class. -/
theorem ofExponentLEL_apply (hpq : p ≤ q) (f : Lp F q ν) :
    ofExponentLEL 𝕜 F hpq f = ⟨f, Lp.antitone hpq f.property⟩ :=
  (rfl)

/-- Lowering the exponent does not change the underlying function. -/
@[simp]
theorem coeFn_ofExponentLEL (hpq : p ≤ q) (f : Lp F q ν) : ⇑(ofExponentLEL 𝕜 F hpq f) = ⇑f :=
  (rfl)

/-- Lowering the exponent of the class of a function `f` gives the class of `f`. -/
@[simp]
theorem ofExponentLEL_toLp (hpq : p ≤ q) {f : α → F} (hf : MemLp f q ν) :
    ofExponentLEL 𝕜 F hpq (hf.toLp f) = (hf.mono_exponent hpq).toLp f :=
  (rfl)

/-- Lowering the exponent is injective. -/
theorem ofExponentLEL_injective (hpq : p ≤ q) :
    Function.Injective (ofExponentLEL (ν := ν) 𝕜 F hpq) := fun f g h =>
  Lp.ext (by rw [← coeFn_ofExponentLEL (𝕜 := 𝕜) hpq f, h, coeFn_ofExponentLEL])

/-- Lowering the exponent multiplies the norm by at most `ν(univ) ^ (1/p - 1/q)`. -/
theorem norm_ofExponentLEL_apply_le (hpq : p ≤ q) (f : Lp F q ν) :
    ‖ofExponentLEL 𝕜 F hpq f‖ ≤ (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ :=
  norm_mk_le hpq f

/-- **Logarithmic convexity of the `Lᵖ` norms under lowering the exponent.** If `p, q ≤ r` and
`1 / q = (1 - θ) / p + θ / r` with `0 ≤ θ ≤ 1`, then
`‖f‖_q ≤ ‖f‖_p ^ (1 - θ) ‖f‖_r ^ θ` for every `f ∈ L^r(ν)`. -/
theorem norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow (hpr : p ≤ r) (hqr : q ≤ r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * r⁻¹) (f : Lp F r ν) :
    ‖ofExponentLEL 𝕜 F hqr f‖ ≤ ‖ofExponentLEL 𝕜 F hpr f‖ ^ (1 - θ) * ‖f‖ ^ θ :=
  Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq hθ hq
    (.of_eq (by rw [coeFn_ofExponentLEL, coeFn_ofExponentLEL])) (.of_eq (coeFn_ofExponentLEL _ _))

/-- Lowering the exponent from `p` to itself is the identity. -/
@[simp]
theorem ofExponentLEL_self (f : Lp F p ν) : ofExponentLEL 𝕜 F le_rfl f = f :=
  (rfl)

/-- Exponent inclusions compose transitively. -/
@[simp]
theorem ofExponentLEL_ofExponentLEL (hpq : p ≤ q) (hqr : q ≤ r) (f : Lp F r ν) :
    ofExponentLEL 𝕜 F hpq (ofExponentLEL 𝕜 F hqr f) = ofExponentLEL 𝕜 F (hpq.trans hqr) f :=
  (rfl)

end NormedRing

/-- The operator norm of the inclusion `L^q(ν) → Lᵖ(ν)` is at most `ν(univ) ^ (1/p - 1/q)`. -/
theorem opNorm_ofExponentLEL_le [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] (hpq : p ≤ q) :
    ‖ofExponentLEL (ν := ν) 𝕜 F hpq‖ ≤ (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Lowering the exponent commutes with postcomposition by a continuous (semi)linear map. -/
theorem _root_.ContinuousLinearMap.compLpL_ofExponentLEL {𝕜' E : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] (L : E →SL[σ] F)
    (hpq : p ≤ q) (f : Lp E q ν) :
    L.compLpL p ν (ofExponentLEL 𝕜 E hpq f) = ofExponentLEL 𝕜' F hpq (L.compLpL q ν f) := by
  ext1
  filter_upwards [L.coeFn_compLpL (ofExponentLEL 𝕜 E hpq f), L.coeFn_compLpL f] with x hp hq
  rw [hp, coeFn_ofExponentLEL, coeFn_ofExponentLEL, hq]

end MeasureTheory.Lp

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal NNReal

variable {α 𝕜 F : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- An operator on `Lᵖ(ν)` that is bounded in the `L^q` norm on `Lᵖ ∩ L^q` maps the image of
`f ∈ L^q ⊆ Lᵖ` into `L^q`. -/
private theorem memLp_apply_ofExponentLEL (hpq : p ≤ q) (T : Lp F p ν →L[𝕜] Lp F p ν)
    {K : ℝ≥0} (hT : ∀ f : Lp F p ν, MemLp f q ν → eLpNorm (T f) q ν ≤ K * eLpNorm f q ν)
    (g : Lp F q ν) : MemLp (T (Lp.ofExponentLEL 𝕜 F hpq g)) q ν := by
  have hg : MemLp (Lp.ofExponentLEL 𝕜 F hpq g) q ν := by
    rw [Lp.coeFn_ofExponentLEL]
    exact Lp.memLp g
  exact (hT _ hg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)

/-- **An `Lᵖ` operator bounded in the `L^q` norm, read on `L^q`.** For a finite measure `ν` and
`p ≤ q`, an operator `T` on `Lᵖ(ν)` with `‖T f‖_q ≤ K ‖f‖_q` for every `f ∈ Lᵖ ∩ L^q` restricts to
the operator `f ↦ T f` on `L^q(ν) ⊆ Lᵖ(ν)`, of norm at most `K`
(`ContinuousLinearMap.norm_restrictExponent_le`). It agrees with `T` on common elements
(`ContinuousLinearMap.coeFn_restrictExponent_ae_eq`). -/
def restrictExponent (hpq : p ≤ q) (T : Lp F p ν →L[𝕜] Lp F p ν) {K : ℝ≥0}
    (hT : ∀ f : Lp F p ν, MemLp f q ν → eLpNorm (T f) q ν ≤ K * eLpNorm f q ν) :
    Lp F q ν →L[𝕜] Lp F q ν :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_apply_ofExponentLEL hpq T hT g).toLp _
      map_add' := fun g g' => by
        refine Lp.ext ?_
        filter_upwards [(memLp_apply_ofExponentLEL hpq T hT (g + g')).coeFn_toLp,
          Lp.coeFn_add ((memLp_apply_ofExponentLEL hpq T hT g).toLp _)
            ((memLp_apply_ofExponentLEL hpq T hT g').toLp _),
          (memLp_apply_ofExponentLEL hpq T hT g).coeFn_toLp,
          (memLp_apply_ofExponentLEL hpq T hT g').coeFn_toLp,
          Lp.coeFn_add (T (Lp.ofExponentLEL 𝕜 F hpq g)) (T (Lp.ofExponentLEL 𝕜 F hpq g'))]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, map_add, map_add, h5, Pi.add_apply]
      map_smul' := fun c g => by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(memLp_apply_ofExponentLEL hpq T hT (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_apply_ofExponentLEL hpq T hT g).toLp _),
          (memLp_apply_ofExponentLEL hpq T hT g).coeFn_toLp,
          Lp.coeFn_smul c (T (Lp.ofExponentLEL 𝕜 F hpq g))] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, map_smul, map_smul, h4, Pi.smul_apply] } K fun g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def,
      eLpNorm_congr_ae (memLp_apply_ofExponentLEL hpq T hT g).coeFn_toLp]
    rw [← ENNReal.coe_toReal K, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top g)) ?_
    simpa only [Lp.coeFn_ofExponentLEL] using
      hT (Lp.ofExponentLEL 𝕜 F hpq g) (by rw [Lp.coeFn_ofExponentLEL]; exact Lp.memLp g)

/-- The restriction of `T` to `L^q` agrees with `T` on functions in both spaces. -/
theorem coeFn_restrictExponent_ae_eq (hpq : p ≤ q) (T : Lp F p ν →L[𝕜] Lp F p ν) {K : ℝ≥0}
    (hT : ∀ f : Lp F p ν, MemLp f q ν → eLpNorm (T f) q ν ≤ K * eLpNorm f q ν)
    (f₀ : Lp F p ν) (f₁ : Lp F q ν) (h : ⇑f₀ =ᵐ[ν] ⇑f₁) :
    ⇑(T f₀) =ᵐ[ν] ⇑(T.restrictExponent hpq hT f₁) := by
  have heq : Lp.ofExponentLEL 𝕜 F hpq f₁ = f₀ :=
    Lp.ext (by rw [Lp.coeFn_ofExponentLEL]; exact h.symm)
  have h1 : ⇑(T.restrictExponent hpq hT f₁) =ᵐ[ν] ⇑(T (Lp.ofExponentLEL 𝕜 F hpq f₁)) :=
    (memLp_apply_ofExponentLEL hpq T hT f₁).coeFn_toLp
  rw [heq] at h1
  exact h1.symm

/-- The restriction of `T` to `L^q` has norm at most the `L^q` bound `K`. -/
theorem norm_restrictExponent_le (hpq : p ≤ q) (T : Lp F p ν →L[𝕜] Lp F p ν) {K : ℝ≥0}
    (hT : ∀ f : Lp F p ν, MemLp f q ν → eLpNorm (T f) q ν ≤ K * eLpNorm f q ν) :
    ‖T.restrictExponent hpq hT‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ K.coe_nonneg _

end ContinuousLinearMap

namespace MeasureTheory

open scoped ENNReal NNReal

/-- **Lowering the exponent of a uniform bound.** Let `μ` be a finite measure and `q ≤ p`. If
`‖v u‖_{Lᵖ(μ)} ≤ K ‖u‖` for every `u`, then there is a constant `C`, depending on `q` but not on
`u`, with `‖v u‖_{L^q(μ)} ≤ C ‖u‖` for every `u`, by Hölder's inequality. -/
theorem exists_eLpNorm_le_mul_enorm_of_eLpNorm_le {α X F : Type*} [MeasurableSpace α]
    {μ : Measure α} [ENorm X] [TopologicalSpace F] [ContinuousENorm F] {p q : ℝ≥0∞}
    (hμ : μ Set.univ ≠ ∞) (hq : q ≤ p) {v : X → α → F} {K : ℝ≥0}
    (hv : ∀ u, eLpNorm (v u) p μ ≤ K * ‖u‖ₑ) :
    ∃ C : ℝ≥0, ∀ u, eLpNorm (v u) q μ ≤ C * ‖u‖ₑ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · -- `eLpNorm f 0 μ` vanishes for an a.e. strongly measurable `f`; otherwise both sides are `∞`.
    refine ⟨K, fun u ↦ le_trans ?_ (hv u)⟩
    by_cases hf : AEStronglyMeasurable (v u) μ
    · simp [hf]
    · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  set c := μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq0 hq) hμ
  refine ⟨K * c.toNNReal, fun u ↦ ?_⟩
  calc eLpNorm (v u) q μ ≤ eLpNorm (v u) p μ * c :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hq (pos_iff_ne_zero.2 hq0)
    _ ≤ K * ‖u‖ₑ * c := by gcongr; exact hv u
    _ = ↑(K * c.toNNReal) * ‖u‖ₑ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hc]
        ring

end MeasureTheory
