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
import TauCeti.Analysis.SpecialFunctions.Pow.Real.WeightedProduct

/-!
# Hölder's inequality and its norming form for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finite families in a seminormed ring, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` has norm at most `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely, over `ℝ` or `ℂ` the unit ball of `PiLp q` norms `PiLp p`:
every `x` is paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`).
Both statements include the endpoint exponents `1` and `∞`. For a Hölder triple `1/p + 1/q = 1/r`
the coordinatewise product satisfies `‖(aᵢ • xᵢ)ᵢ‖_r ≤ ‖a‖_p * ‖x‖_q` (`PiLp.norm_toLp_smul_le`).
The power weights `|σᵢ|^(r/q)` give `PiLp.norm_toLp_mul_weight_mul` and
`PiLp.norm_toLp_weight_mul_le`, used to estimate the norms of weighted test vectors.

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

open WithLp (toLp)

/-- **Hölder's inequality** for the coordinatewise product of a finite family of scalars and a
finite family of vectors, at exponents with `1/p + 1/q = 1/r`, including infinite exponents. -/
theorem norm_toLp_smul_le {ι R E : Type*} [Fintype ι] [SeminormedAddGroup R]
    [SeminormedAddGroup E] [SMulZeroClass R E] [IsBoundedSMul R E] (p q : ℝ≥0∞)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] [p.HolderTriple q r] (a : ι → R) (x : ι → E) :
    ‖toLp r fun i ↦ a i • x i‖ ≤ ‖toLp p a‖ * ‖toLp q x‖ := by
  have hr : 1 ≤ r := Fact.out
  have : Fact (1 ≤ p) := ⟨hr.trans (ENNReal.HolderTriple.le p q r)⟩
  have : Fact (1 ≤ q) := ⟨hr.trans (ENNReal.HolderTriple.le q p r)⟩
  let _ : MeasurableSpace ι := ⊤
  have h : ‖toLp r (fun i ↦ ‖a i‖ * ‖x i‖)‖ₑ ≤
      ‖toLp p (fun i ↦ ‖a i‖)‖ₑ * ‖toLp q (fun i ↦ ‖x i‖)‖ₑ := by
    have hmul : ((fun i ↦ ‖a i‖) • fun i ↦ ‖x i‖) = (fun i ↦ ‖a i‖ * ‖x i‖) :=
      funext fun i ↦ by rw [smul_eq_mul, Pi.mul_apply]
    simpa only [MeasureTheory.eLpNorm_count_eq_enorm_toLp, hmul] using
      MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (μ := MeasureTheory.Measure.count)
        (p := p) (q := q) (r := r) (φ := fun i ↦ ‖a i‖) (f := fun i ↦ ‖x i‖)
        .of_discrete .of_discrete
  calc
    ‖toLp r (fun i ↦ a i • x i)‖ ≤ ‖toLp r (fun i ↦ ‖a i‖ * ‖x i‖)‖ :=
      norm_mono fun i ↦ by
        simpa only [toLp_apply,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          using norm_smul_le (a i) (x i)
    _ ≤ ‖toLp p a‖ * ‖toLp q x‖ := by
      rw [← norm_norm (toLp p a), ← norm_norm (toLp q x)]
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h
      simpa only [ENNReal.toReal_mul, toReal_eNorm, toLp_apply] using h'

section WeightedProducts

open Finset

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The norm of `(σᵢ |σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^p`, for `1/p = 1/r + 1/q`. -/
theorem norm_toLp_mul_weight_mul {p q r : ℝ≥0∞} (hR : 0 < r.toReal)
    (hinv : p.toReal⁻¹ = r.toReal⁻¹ + q.toReal⁻¹) (σ e : ι → 𝕜) :
    ‖toLp p fun i ↦ σ i * (((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i)‖ =
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  have hP : 0 < p.toReal := by
    rw [← inv_pos, hinv]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 hR) (by positivity)
  rw [norm_eq_sum hP, one_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact Real.mul_rpow_mul_rpow_of_inv_eq_add (P := p.toReal) hR hinv
    (by positivity) (norm_nonneg _) (norm_nonneg _)

/-- The norm of `(|σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^q`, for `|eᵢ| ≤ 1` and `p ≤ q`. -/
theorem norm_toLp_weight_mul_le {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hpq : p ≤ q)
    (σ : ι → 𝕜) {e : ι → 𝕜} (he : ∀ i, ‖e i‖ ≤ 1) :
    ‖toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i‖ ≤
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ q.toReal⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa [norm_eq_ciSup] using Real.iSup_le he zero_le_one
  have hpq' := ENNReal.toReal_mono hq hpq
  have hQ : 0 < q.toReal := hP.trans_le hpq'
  rw [norm_eq_sum hQ, one_div]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
    (by positivity)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel_right₀ hQ.ne']
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (he i) hP.le hpq'

end WeightedProducts

end PiLp
