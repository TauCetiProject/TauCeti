/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Hölder's inequality and its norming form for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finite families in a seminormed ring, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` has norm at most `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely, over `ℝ` or `ℂ` the unit ball of `PiLp q` norms `PiLp p`:
every `x` is paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`).
Both statements include the endpoint exponents `1` and `∞`. For a Hölder triple `1/p + 1/q = 1/r`
the coordinatewise product satisfies `‖(aᵢ • xᵢ)ᵢ‖_r ≤ ‖a‖_p * ‖x‖_q` (`PiLp.norm_toLp_smul_le`).

These are the finite forms of the isometric duality between sequence spaces. The proofs
transfer to `lp` along `lpPiLpₗᵢ`: the bound is the finite Hölder inequality
`lp.sum_norm_mul_norm_le` for the real families of coordinate norms, and the norming statement
combines the Hahn–Banach theorem with the bound
`ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` on the coordinates of a functional on
`lp`. The inequality for Hölder triples is Hölder's inequality for `eLpNorm` with respect to
counting measure.
-/

public section

noncomputable section

open scoped ENNReal

namespace PiLp

section NonUnitalSeminormedRing

variable {𝕜 ι : Type*} [NonUnitalSeminormedRing 𝕜] [Fintype ι] {p q : ℝ≥0∞}
  [hpq : p.HolderConjugate q]

/-- **Hölder's inequality** for finite sums of products in a seminormed ring, not necessarily
unital, at Hölder conjugate exponents `p` and `q`, including `p = 1` and `p = ∞`. -/
theorem norm_sum_mul_le (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    ‖∑ i, x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have h := lp.sum_norm_mul_norm_le
    ((lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ).symm (WithLp.toLp p fun i ↦ ‖x i‖))
    ((lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ).symm (WithLp.toLp q fun i ↦ ‖y i‖)) Finset.univ
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, PiLp.norm_norm x,
    PiLp.norm_norm y] at h
  calc ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
        norm_sum_le_of_le _ fun i _ ↦ norm_mul_le (x i) (y i)
    _ ≤ ‖x‖ * ‖y‖ := by
        simpa only [coe_lpPiLpₗᵢ_symm, WithLp.ofLp_toLp, _root_.norm_norm] using h

end NonUnitalSeminormedRing

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]

/-- The unit ball of `PiLp q` norms `PiLp p` for Hölder conjugate exponents `p` and `q`:
every `x` is paired to its norm by some `y` of norm at most one. -/
theorem exists_sum_mul_eq_norm (x : PiLp p fun _ : ι ↦ 𝕜) :
    ∃ y : PiLp q (fun _ : ι ↦ 𝕜), ‖y‖ ≤ 1 ∧ ∑ i, x i * y i = (‖x‖ : 𝕜) := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  let e := lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)
  let f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := g.comp (e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] _)
  let y : PiLp q (fun _ : ι ↦ 𝕜) := WithLp.toLp q fun i ↦ g (single p i 1)
  refine ⟨y, ?_, ?_⟩
  · have hfy (i : ι) : (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y i = f (lp.single p i 1) := by
      have hsingle : e (lp.single p i 1) = single p i 1 := by
        rw [← lpPiLpₗᵢ_symm_single (𝕜 := 𝕜)]
        exact e.apply_symm_apply _
      simp only [f, ContinuousLinearMap.comp_apply, coe_lpPiLpₗᵢ_symm, y,
        LinearIsometryEquiv.coe_coe'', hsingle]
    rw [← (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm.norm_map y]
    exact (ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single f _ hfy).trans
      ((g.opNorm_comp_linearIsometryEquiv e).trans_le hg)
  · rw [← hgx, ← g.sum_comp_piLpSingleCLM x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : single p i (x i) = x i • single (β := fun _ : ι ↦ 𝕜) p i 1 := by
      rw [← single_smul, smul_eq_mul, mul_one]
    rw [ContinuousLinearMap.comp_apply, singleCLM_apply, hsingle, map_smul, smul_eq_mul,
      PiLp.toLp_apply]

end PiLp

namespace PiLp

/-- **Hölder's inequality** for the coordinatewise product of a finite family of scalars and a
finite family of vectors, at exponents with `1/p + 1/q = 1/r`, including infinite exponents. -/
theorem norm_toLp_smul_le {ι R E : Type*} [Fintype ι] [NormedRing R] [NormedAddCommGroup E]
    [MulActionWithZero R E] [IsBoundedSMul R E] (p q : ℝ≥0∞) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    [hpqr : p.HolderTriple q r] (a : ι → R) (x : ι → E) :
    ‖WithLp.toLp r fun i ↦ a i • x i‖ ≤ ‖WithLp.toLp p a‖ * ‖WithLp.toLp q x‖ := by
  have hr : 1 ≤ r := Fact.out
  have : Fact (1 ≤ p) := ⟨hr.trans (ENNReal.HolderTriple.le p q r)⟩
  have : Fact (1 ≤ q) := ⟨hr.trans (ENNReal.HolderTriple.le q p r)⟩
  let _ : MeasurableSpace ι := ⊤
  have h : ‖WithLp.toLp r (a • x)‖ₑ ≤ ‖WithLp.toLp p a‖ₑ * ‖WithLp.toLp q x‖ₑ := by
    simpa only [MeasureTheory.eLpNorm_count_eq_enorm_toLp] using
      MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (μ := MeasureTheory.Measure.count)
        (p := p) (q := q) (r := r) (φ := a) (f := x) .of_discrete .of_discrete
  rw [← toReal_eNorm (WithLp.toLp p a), ← toReal_eNorm (WithLp.toLp q x), ← ENNReal.toReal_mul,
    ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h

end PiLp
